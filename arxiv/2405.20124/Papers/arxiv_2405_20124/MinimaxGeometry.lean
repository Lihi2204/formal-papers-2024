module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v1),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PositiveDefiniteGeometry
public import PaperLib.Optimization.Minimax.GeodesicSion
public import Papers.arxiv_2405_20124.Divergences

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Riemannian Hadamard Geometry and Ambiguity Set Compactness

This module formalizes the Riemannian geometry, geodesic convexity, and Hadamard Sion minimax
results together with the compactness, convexity, and minimax bridge theorems for the structured
covariance ambiguity sets of `arXiv:2405.20124v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_20124.prop_level_set_geodesic_convex`, `exam_Euclidean_Hadamard`,
  `exam_PD_Hadamard`, `rmk_manifold_topology`, `lem_FR_compact_g_convex`, `lem_convex_inner`,
  `thm_Sion_manifold`: Hadamard geometry, Fisher--Rao balls, and geodesic Sion minimax.
- `Papers.arxiv_2405_20124.minimaxProp_of_compact_convex_euclidean`,
  `minimaxProp_of_compact_geodesic_hadamard`, `kl_uncertaintySet_compact_convex`,
  `symmStein_uncertaintySet_compact_convex`, `wasserstein_uncertaintySet_compact_convex`,
  `inverseStein_uncertaintySet_compact`: minimax bridges and ambiguity set geometry.

## Source correspondence

- `Appendix D.2`: `\label{prop:level_set_geodesic_convex}`, `\label{lemma:convex-inner}`.
- `Appendix D.3`: `thm_Sion_manifold`.
- `Appendix D`: ambiguity set compactness and minimax bridges.
-/

public section

namespace Papers.arxiv_2405_20124

noncomputable section

open Finset Filter Set Topology
open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Riemannian Geometry and Geodesic Sion Minimax -/

/-- Every sublevel set of a geodesically quasiconvex function on a pseudometric space is
geodesically convex. -/
theorem prop_level_set_geodesic_convex {X : Type*} [PseudoMetricSpace X]
    {ψ : X → ℝ} (hψ : Metric.GeodesicQuasiconvexOn Set.univ ψ) (α : ℝ) :
    Metric.IsGeodesicallyConvex {u : X | ψ u ≤ α} := by
  simpa using hψ.isGeodesicallyConvex_sublevel α

/-- Real inner product spaces are `CAT(0)` spaces where geodesic convexity coincides with
Euclidean convexity. -/
theorem exam_Euclidean_Hadamard {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (f : E → ℝ) :
    TauCeti.IsCATZeroSpace E ∧
      (Metric.IsGeodesicallyConvex C ↔ Convex ℝ C) ∧
      (Metric.GeodesicConvexOn C f ↔ ConvexOn ℝ C f) :=
  ⟨inferInstance, Metric.isGeodesicallyConvex_iff_convex, Metric.geodesicConvexOn_iff_convexOn⟩

/-- `Matrix.PosDefMatrix (Fin p)` equipped with its affine-invariant metric is a proper geodesic
`CAT(0)` (Hadamard) space. -/
theorem exam_PD_Hadamard (p : ℕ) :
    Nonempty (MetricSpace (Matrix.PosDefMatrix (Fin p))) ∧
      ProperSpace (Matrix.PosDefMatrix (Fin p)) ∧
      TauCeti.IsGeodesicSpace (Matrix.PosDefMatrix (Fin p)) ∧
      TauCeti.IsCATZeroSpace (Matrix.PosDefMatrix (Fin p)) :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, inferInstance⟩

/-- The canonical embedding `PosDefMatrix.val : PosDefMatrix (Fin p) → Matrix (Fin p) (Fin p) ℝ`
is a topological embedding. -/
theorem rmk_manifold_topology (p : ℕ) :
    Topology.IsEmbedding
      (Matrix.PosDefMatrix.val : Matrix.PosDefMatrix (Fin p) → Matrix (Fin p) (Fin p) ℝ) :=
  Matrix.PosDefMatrix.isEmbedding_coe

private lemma forstnerDistSq_eq_dist_sq {p : ℕ} (P Q : Matrix.PosDefMatrix (Fin p)) :
    Matrix.forstnerDistSq (P : Matrix (Fin p) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) =
      dist P Q ^ 2 := by
  have hsqrt_inv : (CFC.sqrt (P : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (P : Matrix (Fin p) (Fin p) ℝ) ^ (-(1 / 2 : ℝ)) := by
    open scoped Matrix.Norms.L2Operator in
    refine Matrix.inv_eq_right_inv ?_
    rw [CFC.sqrt_eq_rpow]
    exact CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) P.prop.isStrictlyPositive
  have hmid : Matrix.forstnerMiddle (P : Matrix (Fin p) (Fin p) ℝ)
      (Q : Matrix (Fin p) (Fin p) ℝ) =
      (P : Matrix (Fin p) (Fin p) ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix (Fin p) (Fin p) ℝ) *
        (P : Matrix (Fin p) (Fin p) ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Matrix.forstnerMiddle_def, hsqrt_inv]
  set Z := Matrix.forstnerMiddle (P : Matrix (Fin p) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
  have hc_herm : (cfc Real.log Z).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Z)
  have hcfc_sq : (cfc Real.log Z)ᵀ * cfc Real.log Z = cfc (fun t : ℝ ↦ Real.log t ^ 2) Z := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hc_herm.eq,
      ← cfc_mul Real.log Real.log Z (Z.finite_real_spectrum.continuousOn _)
        (Z.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun t _ ↦ (sq (Real.log t)).symm
  rw [Matrix.forstnerDistSq_def, RCLike.re_to_real, Matrix.PosDefMatrix.dist_def,
    ← hmid, Matrix.PosDefMatrix.frobNorm_sq,
    Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hcfc_sq]

/-- Every Fisher--Rao closed ball `{Q : PosDefMatrix (Fin p) | forstnerDistSq Q' Q ≤ ε ^ 2}` is
compact and geodesically convex. -/
theorem lem_FR_compact_g_convex {p : ℕ} (Q' : Matrix.PosDefMatrix (Fin p)) (ε : ℝ) :
    IsCompact {Q : Matrix.PosDefMatrix (Fin p) |
        Matrix.forstnerDistSq (Q' : Matrix (Fin p) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) ≤
          ε ^ 2} ∧
      Metric.IsGeodesicallyConvex {Q : Matrix.PosDefMatrix (Fin p) |
        Matrix.forstnerDistSq (Q' : Matrix (Fin p) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) ≤
          ε ^ 2} := by
  have hset : {Q : Matrix.PosDefMatrix (Fin p) |
      Matrix.forstnerDistSq (Q' : Matrix (Fin p) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) ≤
        ε ^ 2} = Metric.closedBall Q' |ε| := by
    ext Q
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_comm Q Q', forstnerDistSq_eq_dist_sq]
    rw [← sq_abs ε, sq_le_sq₀ dist_nonneg (abs_nonneg ε)]
  rw [hset]
  exact ⟨isCompact_closedBall Q' |ε|, Metric.isGeodesicallyConvex_closedBall Q' |ε|⟩

/-- On `Matrix.PosDefMatrix (Fin p)` with `X.PosSemidef`, `Q ↦ (X * Q).trace` and
`Q ↦ (X * Q⁻¹).trace` are geodesically convex, and `Q ↦ Real.log Q.det` is geodesically linear. -/
theorem lem_convex_inner {p : ℕ} {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.PosSemidef) :
    Metric.GeodesicConvexOn Set.univ
        (fun Q : Matrix.PosDefMatrix (Fin p) ↦ (X * (Q : Matrix (Fin p) (Fin p) ℝ)).trace) ∧
      Metric.GeodesicConvexOn Set.univ
        (fun Q : Matrix.PosDefMatrix (Fin p) ↦ (X * (Q : Matrix (Fin p) (Fin p) ℝ)⁻¹).trace) ∧
      Metric.GeodesicConvexOn Set.univ
        (fun Q : Matrix.PosDefMatrix (Fin p) ↦ Real.log (Q : Matrix (Fin p) (Fin p) ℝ).det) ∧
      Metric.GeodesicConcaveOn Set.univ
        (fun Q : Matrix.PosDefMatrix (Fin p) ↦ Real.log (Q : Matrix (Fin p) (Fin p) ℝ).det) := by
  have huniv : Metric.IsGeodesicallyConvex (Set.univ : Set (Matrix.PosDefMatrix (Fin p))) :=
    Metric.isGeodesicallyConvex_univ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [skip; skip;
    (rw [Metric.geodesicConvexOn_iff_catZeroGeodesic]; refine ⟨huniv, fun P _ Q _ t ht ↦ ?_⟩;
      rw [Matrix.PosDefMatrix.catZeroGeodesic_eq_geodesic P Q ht,
        Matrix.PosDefMatrix.log_det_geodesic_eq_affine]);
    (rw [Metric.geodesicConcaveOn_iff_neg, Metric.geodesicConvexOn_iff_catZeroGeodesic];
      refine ⟨huniv, fun P _ Q _ t ht ↦ ?_⟩;
      rw [Matrix.PosDefMatrix.catZeroGeodesic_eq_geodesic P Q ht,
        Matrix.PosDefMatrix.log_det_geodesic_eq_affine]; linarith)]
  · rw [Metric.geodesicConvexOn_iff_catZeroGeodesic]
    refine ⟨huniv, fun P _ Q _ t ht ↦ ?_⟩
    rw [Matrix.PosDefMatrix.catZeroGeodesic_eq_geodesic P Q ht]
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, Matrix.PosDefMatrix.geodesic_zero,
      Matrix.PosDefMatrix.geodesic_one] using (Matrix.PosDefMatrix.convexOn_trace_mul_geodesic
      hX P Q).2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  · rw [Metric.geodesicConvexOn_iff_catZeroGeodesic]
    refine ⟨huniv, fun P _ Q _ t ht ↦ ?_⟩
    rw [Matrix.PosDefMatrix.catZeroGeodesic_eq_geodesic P Q ht]
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, Matrix.PosDefMatrix.geodesic_zero,
      Matrix.PosDefMatrix.geodesic_one] using (Matrix.PosDefMatrix.convexOn_trace_mul_inv_geodesic
      hX P Q).2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Sion's minimax theorem on geodesic / Hadamard spaces (compact right domain version). -/
theorem thm_Sion_manifold {E F : Type*} [PseudoMetricSpace E] [TauCeti.IsGeodesicSpace E]
    [PseudoMetricSpace F] [TauCeti.IsGeodesicSpace F] {U : Set E} {V : Set F} {ψ : E → F → ℝ}
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hV_comp : IsCompact V)
    (hbdd_below : ∀ v ∈ V, BddBelow ((fun u ↦ ψ u v) '' U))
    (hlsc : ∀ v ∈ V, LowerSemicontinuousOn (fun u ↦ ψ u v) U)
    (hqconv : ∀ v ∈ V, Metric.GeodesicQuasiconvexOn U (fun u ↦ ψ u v))
    (husc : ∀ u ∈ U, UpperSemicontinuousOn (fun v ↦ ψ u v) V)
    (hqconc : ∀ u ∈ U, Metric.GeodesicQuasiconcaveOn V (fun v ↦ ψ u v)) :
    sInf ((fun u ↦ sSup ((fun v ↦ ψ u v) '' V)) '' U) =
      sSup ((fun v ↦ sInf ((fun u ↦ ψ u v) '' U)) '' V) :=
  Optimization.minimax_sInf_sSup_of_geodesicQuasiconvexOn_compact_right
    hU_ne hV_ne hV_comp hbdd_below hlsc hqconv husc hqconc

/-! ### 2. Ambiguity Set Compactness, Convexity, and Minimax Bridges -/

section AmbiguitySetGeometry

/-- A closed set of real matrices with bounded squared Frobenius norm is compact. -/
theorem isCompact_of_isClosed_frobNormSq_le {p : ℕ} {Y : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hclosed : IsClosed Y) {R : ℝ} (hbound : ∀ S ∈ Y, frobNormSq S ≤ R) : IsCompact Y := by
  let M : ℝ := Real.sqrt (max R 0)
  have hB : IsCompact (Set.univ.pi fun _ : Fin p ↦ Set.univ.pi fun _ : Fin p ↦ Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hB.of_isClosed_subset hclosed fun S hS i _ j _ ↦ ?_
  have hij : S i j ^ 2 ≤ max R 0 := by
    calc S i j ^ 2 ≤ ∑ j' : Fin p, S i j' ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin p, ∑ j' : Fin p, S i' j' ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i)
      _ = frobNormSq S := (frobNormSq_eq_sum_sq S).symm
      _ ≤ R := hbound S hS
      _ ≤ max R 0 := le_max_left R 0
  exact abs_le.mp <| by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hij

/-- Submultiplicativity of the squared Frobenius norm on real square matrices. -/
theorem frobNormSq_mul_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq]
  have hcs : ∀ i j : Fin p, (A * B) i j ^ 2 ≤
      (∑ k : Fin p, A i k ^ 2) * (∑ k : Fin p, B k j ^ 2) := fun i j ↦ by
    simpa [Matrix.mul_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
  calc ∑ i : Fin p, ∑ j : Fin p, (A * B) i j ^ 2
      ≤ ∑ i : Fin p, ∑ j : Fin p, (∑ k : Fin p, A i k ^ 2) * (∑ k : Fin p, B k j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
    _ = (∑ i : Fin p, ∑ k : Fin p, A i k ^ 2) * (∑ j : Fin p, ∑ k : Fin p, B k j ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin p, ∑ k : Fin p, A i k ^ 2) * (∑ k : Fin p, ∑ j : Fin p, B k j ^ 2) := by
        congr 1; exact Finset.sum_comm

/-- Triangle-square bound for the squared Frobenius norm:
`frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B`. -/
theorem frobNormSq_add_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply]; nlinarith [sq_nonneg (A i j - B i j)]

private lemma convex_posSemidef_set (p : ℕ) :
    Convex ℝ {X : Matrix (Fin p) (Fin p) ℝ | X.PosSemidef} :=
  fun _ hX₁ _ hX₂ _ _ ha hb _ ↦ (hX₁.smul ha).add (hX₂.smul hb)

/-- Convexity of the squared Frobenius norm on real square matrices. -/
theorem convexOn_frobNormSq (p : ℕ) :
    ConvexOn ℝ (Set.univ : Set (Matrix (Fin p) (Fin p) ℝ)) frobNormSq := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  simp only [frobNormSq_eq_sum_sq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  have hid : a * A i j ^ 2 + (1 - a) * B i j ^ 2 - (a * A i j + (1 - a) * B i j) ^ 2 =
      a * (1 - a) * (A i j - B i j) ^ 2 := by ring
  linarith [show 0 ≤ a * (1 - a) * (A i j - B i j) ^ 2 by positivity]

private lemma convexOn_cseLoss_left {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    ConvexOn ℝ {X : Matrix (Fin p) (Fin p) ℝ | X.PosSemidef} (fun X ↦ cseLoss S X) := by
  refine ⟨convex_posSemidef_set p, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
  have hdiff_t : (X₁ - X₂)ᵀ = X₁ - X₂ := by
    rw [Matrix.transpose_sub, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hX₁.1.eq, hX₂.1.eq]
  have hid : a * cseLoss S X₁ + b * cseLoss S X₂ - cseLoss S (a • X₁ + b • X₂) =
      a * b * frobNormSq (X₁ - X₂) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [cseLoss_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm X₂ X₁,
      ← show ((X₁ - X₂) * (X₁ - X₂)).trace = frobNormSq (X₁ - X₂) by rw [frobNormSq_def, hdiff_t],
      Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    ring
  dsimp only; simp only [smul_eq_mul]
  linarith [mul_nonneg (mul_nonneg ha hb) (frobNormSq_nonneg (X₁ - X₂))]

private lemma concaveOn_cseLoss_right {p : ℕ} {Y : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hY : Convex ℝ Y) (X : Matrix (Fin p) (Fin p) ℝ) :
    ConcaveOn ℝ Y (fun S ↦ cseLoss S X) := by
  refine ⟨hY, fun S₁ _ S₂ _ a b _ _ hab ↦ ?_⟩
  dsimp only; simp only [cseLoss_def, smul_eq_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul]
  linarith [show a * (X * X).trace + b * (X * X).trace = (X * X).trace by
    rw [← add_mul, hab, one_mul]]

private lemma continuous_cseLoss_left {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun X : Matrix (Fin p) (Fin p) ℝ ↦ cseLoss S X) := by
  simp_rw [cseLoss_def]; fun_prop

private lemma continuous_cseLoss_right {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ cseLoss S X) := by
  simp_rw [cseLoss_def]; fun_prop

/-- Euclidean Sion minimax bridge: a nonempty, compact, convex ambiguity set yields `MinimaxProp`.
-/
theorem minimaxProp_of_compact_convex_euclidean {p : ℕ} (k : DivergenceKind)
    (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (hne : (UncertaintySet (matrixDiv k) Shat ε).Nonempty)
    (hcomp : IsCompact (UncertaintySet (matrixDiv k) Shat ε))
    (hconv : Convex ℝ (UncertaintySet (matrixDiv k) Shat ε)) :
    MinimaxProp (matrixDiv k) Shat ε := by
  have hbdd : ∀ S ∈ UncertaintySet (matrixDiv k) Shat ε,
      BddBelow ((fun X ↦ cseLoss S X) '' {X : Matrix (Fin p) (Fin p) ℝ | X.PosSemidef}) :=
    fun S hS ↦ ⟨-frobNormSq S, (cseLoss_inner_sInf (mem_uncertaintySet_iff.mp hS).1).1⟩
  exact (Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    (L := fun X S ↦ cseLoss S X) ⟨0, Matrix.PosSemidef.zero⟩ hne hcomp hbdd
    (fun S _ ↦ (continuous_cseLoss_left S).continuousOn) (fun S _ ↦ convexOn_cseLoss_left S)
    (fun X _ ↦ (continuous_cseLoss_right X).continuousOn)
    (fun X _ ↦ concaveOn_cseLoss_right hconv X)).symm

/-- Riemannian Hadamard Sion minimax bridge: a nonempty ambiguity set contained in `PD^p` whose
`PosDefMatrix` lift is compact and geodesically convex yields `MinimaxProp`. -/
theorem minimaxProp_of_compact_geodesic_hadamard {p : ℕ} (k : DivergenceKind)
    (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (hne : (UncertaintySet (matrixDiv k) Shat ε).Nonempty)
    (hpd : ∀ S ∈ UncertaintySet (matrixDiv k) Shat ε, S.PosDef)
    (hcomp : IsCompact {Q : Matrix.PosDefMatrix (Fin p) |
      matrixDiv k (Q : Matrix (Fin p) (Fin p) ℝ) Shat ≤ (ε : WithTop ℝ)})
    (hgconv : Metric.IsGeodesicallyConvex {Q : Matrix.PosDefMatrix (Fin p) |
      matrixDiv k (Q : Matrix (Fin p) (Fin p) ℝ) Shat ≤ (ε : WithTop ℝ)}) :
    MinimaxProp (matrixDiv k) Shat ε := by
  let E := EuclideanSpace ℝ (Fin p × Fin p)
  let ofEucl : E →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    { toFun := fun u i j ↦ u.ofLp (i, j), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let toEucl : Matrix (Fin p) (Fin p) ℝ → E :=
    fun X ↦ (EuclideanSpace.equiv (Fin p × Fin p) ℝ).symm (fun ij ↦ X ij.1 ij.2)
  have hof_to : ∀ X, ofEucl (toEucl X) = X := fun _ ↦ rfl
  have hof_cont : Continuous ofEucl := continuous_pi fun i ↦ continuous_pi fun j ↦
    PiLp.continuous_apply 2 (fun _ : Fin p × Fin p ↦ ℝ) (i, j)
  let X_set : Set (Matrix (Fin p) (Fin p) ℝ) := {X | X.PosSemidef}
  let X_eucl : Set E := {u | (ofEucl u).PosSemidef}
  let Y := UncertaintySet (matrixDiv k) Shat ε
  let Y_pd : Set (Matrix.PosDefMatrix (Fin p)) :=
    {Q | matrixDiv k (Q : Matrix (Fin p) (Fin p) ℝ) Shat ≤ (ε : WithTop ℝ)}
  let L : E → Matrix.PosDefMatrix (Fin p) → ℝ :=
    fun u Q ↦ cseLoss (Q : Matrix (Fin p) (Fin p) ℝ) (ofEucl u)
  have hto : ∀ X ∈ X_set, toEucl X ∈ X_eucl := fun X hX ↦ by
    change (ofEucl (toEucl X)).PosSemidef; rwa [hof_to]
  have hX_ne : X_eucl.Nonempty := ⟨0, by simp [X_eucl, Matrix.PosSemidef.zero]⟩
  have hY_ne : Y_pd.Nonempty := by
    obtain ⟨S, hS⟩ := hne; exact ⟨⟨S, hpd S hS⟩, (mem_uncertaintySet_iff.mp hS).2⟩
  have hbdd : ∀ Q ∈ Y_pd, BddBelow ((fun u ↦ L u Q) '' X_eucl) := fun Q _ ↦
    ⟨-frobNormSq (Q : Matrix (Fin p) (Fin p) ℝ), fun _ ⟨u, hu, heq⟩ ↦
      heq ▸ (cseLoss_inner_sInf Q.prop.posSemidef).1 ⟨ofEucl u, hu, rfl⟩⟩
  have hlsc : ∀ Q ∈ Y_pd, LowerSemicontinuousOn (fun u ↦ L u Q) X_eucl := fun Q _ ↦
    ((continuous_cseLoss_left (Q : Matrix (Fin p) (Fin p) ℝ)).comp hof_cont).continuousOn
      |>.lowerSemicontinuousOn
  have hqconv : ∀ Q ∈ Y_pd, Metric.GeodesicQuasiconvexOn X_eucl (fun u ↦ L u Q) := fun Q _ ↦ by
    rw [Metric.geodesicQuasiconvexOn_iff_quasiconvexOn]
    refine ConvexOn.quasiconvexOn ?_
    simpa only [X_eucl, Set.preimage_ofPred_eq, Function.comp_def] using
      (convexOn_cseLoss_left (Q : Matrix (Fin p) (Fin p) ℝ)).comp_linearMap ofEucl
  have husc : ∀ u ∈ X_eucl, UpperSemicontinuousOn (fun Q ↦ L u Q) Y_pd := fun u _ ↦
    ((continuous_cseLoss_right (ofEucl u)).comp
      Matrix.PosDefMatrix.isEmbedding_coe.continuous).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ u ∈ X_eucl, Metric.GeodesicQuasiconcaveOn Y_pd (fun Q ↦ L u Q) := fun u hu ↦ by
    have hconc_univ : Metric.GeodesicConcaveOn (Set.univ : Set (Matrix.PosDefMatrix (Fin p)))
        (fun Q ↦ L u Q) := by
      rw [Metric.geodesicConcaveOn_iff_neg]
      have hfn : (fun Q : Matrix.PosDefMatrix (Fin p) ↦ -L u Q) =
          fun Q : Matrix.PosDefMatrix (Fin p) ↦ -(ofEucl u * ofEucl u).trace +
            2 * (ofEucl u * (Q : Matrix (Fin p) (Fin p) ℝ)).trace := by
        funext Q; simp only [L, cseLoss_def, Matrix.trace_mul_comm Q.val]; ring
      rw [hfn]; exact ((lem_convex_inner hu).1.smul zero_le_two).const_add _
    exact (Metric.geodesicConcaveOn_iff.mpr ⟨hgconv, fun γ P Q hγ _ _ ↦
      (Metric.geodesicConcaveOn_iff.mp hconc_univ).2 hγ (Set.mem_univ P) (Set.mem_univ Q)⟩
      ).geodesicQuasiconcaveOn
  have heq := thm_Sion_manifold hX_ne hY_ne hcomp hbdd hlsc hqconv husc hqconc
  have him_Y : ∀ u, (fun Q : Matrix.PosDefMatrix (Fin p) ↦ L u Q) '' Y_pd =
      (fun S ↦ cseLoss S (ofEucl u)) '' Y := fun u ↦ Set.ext fun r ↦
    ⟨fun ⟨Q, hQ, h⟩ ↦ ⟨Q.val, mem_uncertaintySet_iff.mpr ⟨Q.prop.posSemidef, hQ⟩, h⟩,
     fun ⟨S, hS, h⟩ ↦ ⟨⟨S, hpd S hS⟩, (mem_uncertaintySet_iff.mp hS).2, h⟩⟩
  have him_X : ∀ Q : Matrix.PosDefMatrix (Fin p),
      (fun u ↦ L u Q) '' X_eucl = (fun X ↦ cseLoss Q.val X) '' X_set := fun Q ↦ Set.ext fun r ↦
    ⟨fun ⟨u, hu, h⟩ ↦ ⟨ofEucl u, hu, h⟩, fun ⟨X, hX, h⟩ ↦ ⟨toEucl X, hto X hX, h⟩⟩
  have hsup_eq (u) : sSup ((fun Q ↦ L u Q) '' Y_pd) = primalObj (matrixDiv k) Shat ε (ofEucl u) :=
    by rw [primalObj_def, ← him_Y u]
  have hinf_eq (Q) : sInf ((fun u ↦ L u Q) '' X_eucl) = dualObj (Q : Matrix (Fin p) (Fin p) ℝ) :=
    by rw [dualObj_def, ← him_X Q]
  have hlhs : ((fun u ↦ sSup ((fun Q ↦ L u Q) '' Y_pd)) '' X_eucl) =
      (primalObj (matrixDiv k) Shat ε '' X_set) := Set.ext fun r ↦
    ⟨fun ⟨u, hu, h⟩ ↦ ⟨ofEucl u, hu, h ▸ (hsup_eq u).symm⟩,
     fun ⟨X, hX, h⟩ ↦ ⟨toEucl X, hto X hX, by dsimp only; rw [hsup_eq, hof_to, h]⟩⟩
  have hrhs : ((fun Q ↦ sInf ((fun u ↦ L u Q) '' X_eucl)) '' Y_pd) = (dualObj '' Y) :=
    Set.ext fun r ↦
    ⟨fun ⟨Q, hQ, h⟩ ↦ ⟨Q.val, mem_uncertaintySet_iff.mpr ⟨Q.prop.posSemidef, hQ⟩,
      h ▸ (hinf_eq Q).symm⟩,
     fun ⟨S, hS, h⟩ ↦ ⟨⟨S, hpd S hS⟩, (mem_uncertaintySet_iff.mp hS).2,
      by dsimp only; rw [hinf_eq ⟨S, hpd S hS⟩, h]⟩⟩
  rw [MinimaxProp_def, ← hlhs, ← hrhs]; exact heq

private lemma real_log_le_half {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < t / 2)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hmul : Real.log t = Real.log (t / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
  linarith

private lemma isClosed_of_posDef_det_lb_le {p : ℕ}
    {Y : Set (Matrix (Fin p) (Fin p) ℝ)} {f : Matrix (Fin p) (Fin p) ℝ → ℝ}
    {ε det_lb : ℝ} (hdet_lb_pos : 0 < det_lb)
    (hmem_iff : ∀ S, S ∈ Y ↔ S.PosDef ∧ f S ≤ ε)
    (hdet_bound : ∀ S ∈ Y, det_lb ≤ S.det)
    (hcont : ∀ L : Matrix (Fin p) (Fin p) ℝ, L.PosDef → ContinuousAt f L) :
    IsClosed Y := by
  rw [← isSeqClosed_iff_isClosed]
  intro u L hu hL
  have hpsd : L.PosSemidef := isClosed_setOfPred_posSemidef.mem_of_tendsto hL
    (Filter.Eventually.of_forall fun n ↦ ((hmem_iff (u n)).mp (hu n)).1.posSemidef)
  have hdet_lb : det_lb ≤ L.det := ge_of_tendsto ((continuous_id.matrix_det.tendsto L).comp hL)
    (Filter.Eventually.of_forall fun n ↦ hdet_bound (u n) (hu n))
  have hpd : L.PosDef := hpsd.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le hdet_lb_pos hdet_lb).ne'
  exact (hmem_iff L).mpr ⟨hpd, le_of_tendsto ((hcont L hpd).tendsto.comp hL)
    (Filter.Eventually.of_forall fun n ↦ ((hmem_iff (u n)).mp (hu n)).2)⟩

private lemma orth_mul_transpose {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) : V * Vᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV

private lemma transpose_mul_orth {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) : Vᵀ * V = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV

private lemma posDef_cfc_sqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  rw [CFC.sqrt_eq_rpow]; exact hA.rpow_posDef (1 / 2)

private lemma posDef_invSqrt_conj {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) :
    ((CFC.sqrt Shat)⁻¹ * S * (CFC.sqrt Shat)⁻¹).PosDef := by
  have hR := posDef_cfc_sqrt hShat
  have hRit : (CFC.sqrt Shat)⁻¹ᴴ = (CFC.sqrt Shat)⁻¹ := hR.inv.isHermitian.eq
  have hinj : Function.Injective ((CFC.sqrt Shat)⁻¹ᴴ *ᵥ ·) := by
    rw [hRit]; exact Matrix.mulVec_injective_of_isUnit hR.inv.isUnit
  simpa only [hRit] using hS.conjTranspose_mul_mul_same hinj

private lemma invSqrt_sq {p : ℕ} {Shat : Matrix (Fin p) (Fin p) ℝ} (hShat : Shat.PosDef) :
    (CFC.sqrt Shat)⁻¹ * (CFC.sqrt Shat)⁻¹ = Shat⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self Shat hShat.posSemidef.nonneg]

private lemma eq_sqrt_mul_invSqrt_conj_mul_sqrt {p : ℕ} {Shat : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (S : Matrix (Fin p) (Fin p) ℝ) :
    S = CFC.sqrt Shat * ((CFC.sqrt Shat)⁻¹ * S * (CFC.sqrt Shat)⁻¹) * CFC.sqrt Shat := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt hShat).isUnit
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

private lemma inv_invSqrt_conj {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) :
    ((CFC.sqrt Shat)⁻¹ * S * (CFC.sqrt Shat)⁻¹)⁻¹ = CFC.sqrt Shat * S⁻¹ * CFC.sqrt Shat := by
  have hR := posDef_cfc_sqrt hShat
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit)]

private lemma inv_orthogonal_diagonal {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) {f : Fin p → ℝ} (hf : ∀ i, f i ≠ 0) :
    (V * Matrix.diagonal f * Vᵀ)⁻¹ = V * Matrix.diagonal (fun i ↦ (f i)⁻¹) * Vᵀ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (orth_mul_transpose hV),
    Matrix.inv_eq_right_inv (transpose_mul_orth hV), Matrix.mul_assoc]
  congr 2; exact Matrix.inv_eq_right_inv (by rw [Matrix.diagonal_mul_diagonal]; simp [hf])

private lemma trace_inv_mul_eq_sum_eigAsc {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) :
    (Shat⁻¹ * S).trace = ∑ i, eigAsc (posDef_invSqrt_conj hShat hS).1 i := by
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc (posDef_invSqrt_conj hShat hS).1
  have htr : (Shat⁻¹ * S).trace = ((CFC.sqrt Shat)⁻¹ * S * (CFC.sqrt Shat)⁻¹).trace := by
    rw [← invSqrt_sq hShat, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [htr]; conv_lhs => rw [hspec]
  rw [Matrix.trace_mul_cycle, transpose_mul_orth hV, Matrix.one_mul, Matrix.trace_diagonal]

private lemma trace_mul_inv_eq_sum_eigAsc {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) :
    (Shat * S⁻¹).trace = ∑ i, (eigAsc (posDef_invSqrt_conj hShat hS).1 i)⁻¹ := by
  let R := CFC.sqrt Shat; let M := R⁻¹ * S * R⁻¹
  have hM := posDef_invSqrt_conj hShat hS
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hM.1
  have hM_inv : M⁻¹ = V * Matrix.diagonal (fun i ↦ (eigAsc hM.1 i)⁻¹) * Vᵀ := by
    conv_lhs => dsimp only [M, R]; rw [hspec]
    exact inv_orthogonal_diagonal hV fun i ↦ (eigAsc_posDef_pos hM i).ne'
  have htr : (Shat * S⁻¹).trace = M⁻¹.trace := by
    rw [← CFC.sqrt_mul_sqrt_self Shat hShat.posSemidef.nonneg, inv_invSqrt_conj hShat,
      Matrix.mul_assoc R, Matrix.trace_mul_comm R (R * S⁻¹), Matrix.mul_assoc R S⁻¹ R]
  rw [htr, hM_inv, Matrix.trace_mul_cycle, transpose_mul_orth hV, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma det_eq_det_mul_prod_eigAsc_invSqrt {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) :
    S.det = Shat.det * ∏ i, eigAsc (posDef_invSqrt_conj hShat hS).1 i := by
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc (posDef_invSqrt_conj hShat hS).1
  have hMd : ((CFC.sqrt Shat)⁻¹ * S * (CFC.sqrt Shat)⁻¹).det =
      ∏ i : Fin p, eigAsc (posDef_invSqrt_conj hShat hS).1 i := by
    conv_lhs => rw [hspec]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      orth_mul_transpose hV, Matrix.det_one, one_mul, Matrix.det_diagonal]
  conv_lhs => rw [eq_sqrt_mul_invSqrt_conj_mul_sqrt hShat S]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    CFC.sqrt_mul_sqrt_self Shat hShat.posSemidef.nonneg, hMd]

private lemma log_det_sub_eq_sum_eigAsc {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) :
    Real.log S.det - Real.log Shat.det =
      ∑ i, Real.log (eigAsc (posDef_invSqrt_conj hShat hS).1 i) := by
  have hμ_pos := eigAsc_posDef_pos (posDef_invSqrt_conj hShat hS)
  rw [det_eq_det_mul_prod_eigAsc_invSqrt hShat hS,
    Real.log_mul hShat.det_pos.ne' (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hμ_pos i).ne'),
    Real.log_prod fun i _ ↦ (hμ_pos i).ne']
  ring

private lemma frobNormSq_le_of_invSqrt_eigAsc_le {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) {B : ℝ}
    (hB : ∀ i, eigAsc (posDef_invSqrt_conj hShat hS).1 i ≤ B) :
    frobNormSq S ≤ frobNormSq (CFC.sqrt Shat) ^ 2 * ((p : ℝ) * B ^ 2) := by
  let R := CFC.sqrt Shat; let M := R⁻¹ * S * R⁻¹
  have hM := posDef_invSqrt_conj hShat hS
  have hMfrob : frobNormSq M ≤ (p : ℝ) * B ^ 2 := by
    rw [frobNormSq_eq_sum_sq_eigAsc hM.1, euclidNormSq_def]
    calc ∑ i : Fin p, eigAsc hM.1 i ^ 2
        ≤ ∑ _i : Fin p, B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (eigAsc_posDef_pos hM i).le (hB i) 2
      _ = (p : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
  calc frobNormSq S = frobNormSq (R * M * R) := by rw [← eq_sqrt_mul_invSqrt_conj_mul_sqrt hShat S]
    _ ≤ frobNormSq (R * M) * frobNormSq R := frobNormSq_mul_le _ _
    _ ≤ (frobNormSq R * frobNormSq M) * frobNormSq R :=
        mul_le_mul_of_nonneg_right (frobNormSq_mul_le _ _) (frobNormSq_nonneg _)
    _ ≤ frobNormSq R ^ 2 * ((p : ℝ) * B ^ 2) := by
        rw [sq, mul_right_comm]; exact mul_le_mul_of_nonneg_left hMfrob (mul_self_nonneg _)

private lemma det_ge_of_invSqrt_eigAsc_ge {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i, c ≤ eigAsc (posDef_invSqrt_conj hShat hS).1 i) :
    Shat.det * c ^ p ≤ S.det := by
  rw [det_eq_det_mul_prod_eigAsc_invSqrt hShat hS]
  refine mul_le_mul_of_nonneg_left ?_ hShat.det_pos.le
  calc c ^ p = ∏ _i : Fin p, c := by simp
    _ ≤ ∏ i : Fin p, eigAsc (posDef_invSqrt_conj hShat hS).1 i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hc0) fun i _ ↦ hc i

/-- Compactness and convexity of nonempty Kullback--Leibler ambiguity sets. -/
theorem kl_uncertaintySet_compact_convex {p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (hne : (UncertaintySet (matrixDiv .kl) Shat ε).Nonempty) :
    IsCompact (UncertaintySet (matrixDiv .kl) Shat ε) ∧
      Convex ℝ (UncertaintySet (matrixDiv .kl) Shat ε) := by
  obtain ⟨S₀, hS₀⟩ := hne
  have hShat : Shat.PosDef := ((matrixDivDomain_kl S₀ Shat).mp
    ((matrixDiv_ne_top_iff .kl S₀ Shat).mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top (mem_uncertaintySet_iff.mp hS₀).2))).2
  let Y := UncertaintySet (matrixDiv .kl) Shat ε
  have hmem_iff : ∀ S, S ∈ Y ↔
      S.PosDef ∧ (1 / 2 : ℝ) * ((Shat⁻¹ * S).trace - p + (Real.log Shat.det - Real.log S.det)) ≤
        ε := fun S ↦ by
    refine ⟨fun hS ↦ ?_, fun ⟨hS, hle⟩ ↦ mem_uncertaintySet_iff.mpr
      ⟨hS.posSemidef, by rw [matrixDiv_kl hS hShat, WithTop.coe_le_coe]; exact hle⟩⟩
    have hdiv := (mem_uncertaintySet_iff.mp hS).2
    have hSpd : S.PosDef := ((matrixDivDomain_kl S Shat).mp ((matrixDiv_ne_top_iff .kl S Shat).mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top hdiv))).1
    rw [matrixDiv_kl hSpd hShat, WithTop.coe_le_coe] at hdiv; exact ⟨hSpd, hdiv⟩
  have hconv : Convex ℝ Y := by
    let g : Matrix (Fin p) (Fin p) ℝ → ℝ := fun S ↦
      (1 / 2 : ℝ) * ((Shat⁻¹ * S).trace - p + Real.log Shat.det - Real.log S.det)
    have hg_conv : ConvexOn ℝ {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} g := by
      refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
      have hlog := Matrix.neg_log_det_convex_combination_le hA hB ha hb hab
      have htr : (Shat⁻¹ * (a • A + b • B)).trace =
          a * (Shat⁻¹ * A).trace + b * (Shat⁻¹ * B).trace := by
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul]
      have hc : a * ((p : ℝ) - Real.log Shat.det) + b * ((p : ℝ) - Real.log Shat.det) =
          (p : ℝ) - Real.log Shat.det := by rw [← add_mul, hab, one_mul]
      dsimp only [g]; simp only [smul_eq_mul]; rw [htr]; linarith
    rw [show Y = {S ∈ {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} | g S ≤ ε} by
      ext S; rw [hmem_iff S]; simp only [Set.mem_ofPred_eq, g]; ring_nf]
    exact hg_conv.convex_le ε
  have hspec_bounds : ∀ S ∈ Y,
      frobNormSq S ≤ frobNormSq (CFC.sqrt Shat) ^ 2 * ((p : ℝ) * (4 * ε + 2) ^ 2) ∧
      Shat.det * Real.exp (-(2 * ε + 1)) ^ p ≤ S.det := fun S hS ↦ by
    obtain ⟨hSpd, hle⟩ := (hmem_iff S).mp hS
    have hM := posDef_invSqrt_conj hShat hSpd
    set μ := eigAsc hM.1
    have hμ_pos := eigAsc_posDef_pos hM
    have hsum_le : ∑ i : Fin p, (μ i - 1 - Real.log (μ i)) ≤ 2 * ε := by
      have heq : ∑ i : Fin p, (μ i - 1 - Real.log (μ i)) =
          (Shat⁻¹ * S).trace - p + (Real.log Shat.det - Real.log S.det) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, μ, ← trace_inv_mul_eq_sum_eigAsc hShat hSpd,
          ← log_det_sub_eq_sum_eigAsc hShat hSpd]; ring
      linarith
    have hterm : ∀ i, μ i - 1 - Real.log (μ i) ≤ 2 * ε := fun i ↦
      (Finset.single_le_sum (f := fun j ↦ μ j - 1 - Real.log (μ j))
        (fun j _ ↦ by linarith [Real.log_le_sub_one_of_pos (hμ_pos j)])
        (Finset.mem_univ i)).trans hsum_le
    refine ⟨frobNormSq_le_of_invSqrt_eigAsc_le hShat hSpd fun i ↦
        by linarith [hterm i, real_log_le_half (hμ_pos i)],
      det_ge_of_invSqrt_eigAsc_ge hShat hSpd (Real.exp_pos _).le fun i ↦ ?_⟩
    have hlog_ge : -(2 * ε + 1) ≤ Real.log (μ i) := by linarith [hterm i, hμ_pos i]
    calc Real.exp (-(2 * ε + 1)) ≤ Real.exp (Real.log (μ i)) := Real.exp_le_exp.mpr hlog_ge
      _ = μ i := Real.exp_log (hμ_pos i)
  have hclosed : IsClosed Y :=
    isClosed_of_posDef_det_lb_le (mul_pos hShat.det_pos (pow_pos (Real.exp_pos _) p))
      hmem_iff (fun S hS ↦ (hspec_bounds S hS).2) fun L hL ↦ by
      have h1 : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (Shat⁻¹ * M).trace) L := by
        fun_prop
      have h2 := (Real.continuousAt_log hL.det_pos.ne').comp continuous_id.matrix_det.continuousAt
      exact ((h1.sub continuousAt_const).add (continuousAt_const.sub h2)).const_mul _
  exact ⟨isCompact_of_isClosed_frobNormSq_le hclosed fun S hS ↦ (hspec_bounds S hS).1, hconv⟩

private lemma trace_mul_inv_convexOn {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) :
    ConvexOn ℝ {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} (fun S ↦ (W * S⁻¹).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ ?_⟩
  let R := CFC.sqrt S₁
  have hR := posDef_cfc_sqrt hS₁
  have hRit : (R⁻¹)ᴴ = R⁻¹ := hR.inv.isHermitian.eq
  let A : Matrix (Fin p) (Fin p) ℝ := R⁻¹ * S₂ * R⁻¹
  have hA := posDef_invSqrt_conj hS₁ hS₂
  let W₁ : Matrix (Fin p) (Fin p) ℝ := R⁻¹ * W * R⁻¹
  have hW₁ : W₁.PosSemidef := by simpa only [W₁, hRit] using hW.mul_mul_conjTranspose_same R⁻¹
  have hRR : R * R = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hS₂_eq : S₂ = R * A * R := eq_sqrt_mul_invSqrt_conj_mul_sqrt hS₁ S₂
  have htr_conj : ∀ B : Matrix (Fin p) (Fin p) ℝ,
      (W * (R⁻¹ * (B * R⁻¹))).trace = (W₁ * B).trace := fun B ↦ by
    calc (W * (R⁻¹ * (B * R⁻¹))).trace
        = ((W * R⁻¹ * B) * R⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = (R⁻¹ * (W * R⁻¹ * B)).trace := Matrix.trace_mul_comm _ _
      _ = (W₁ * B).trace := by simp only [W₁, Matrix.mul_assoc]
  have hcombo : a • S₁ + b • S₂ = R * (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • A) * R := by
    conv_lhs => rw [← hRR, hS₂_eq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have htr_combo : (W * (a • S₁ + b • S₂)⁻¹).trace =
      (W₁ * (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • A)⁻¹).trace := by
    rw [hcombo, Matrix.mul_inv_rev, Matrix.mul_inv_rev]; exact htr_conj _
  have htr₁ : (W * S₁⁻¹).trace = W₁.trace := by
    rw [← invSqrt_sq hS₁, ← Matrix.mul_one W₁, ← htr_conj 1, Matrix.one_mul]
  have htr₂ : (W * S₂⁻¹).trace = (W₁ * A⁻¹).trace := by
    conv_lhs => rw [hS₂_eq]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]; exact htr_conj _
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hA.1
  set d := eigAsc hA.1
  have hd_pos := eigAsc_posDef_pos hA
  have hA_eq : A = V * Matrix.diagonal d * Vᵀ := by dsimp only [A, R]; exact hspec
  have hA_inv : A⁻¹ = V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ := by
    rw [hA_eq]; exact inv_orthogonal_diagonal hV fun i ↦ (hd_pos i).ne'
  have hcombo_A : a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • A =
      V * Matrix.diagonal (fun i ↦ a + b * d i) * Vᵀ := by
    calc a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • A
        = a • (V * Matrix.diagonal (fun _ ↦ 1) * Vᵀ) + b • (V * Matrix.diagonal d * Vᵀ) := by
          rw [Matrix.diagonal_one, Matrix.mul_one, orth_mul_transpose hV, hA_eq]
      _ = V * (a • Matrix.diagonal (fun _ ↦ 1) + b • Matrix.diagonal d) * Vᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
      _ = V * Matrix.diagonal (fun i ↦ a + b * d i) * Vᵀ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hden : ∀ i, 0 < a + b * d i := fun i ↦ by
    rcases eq_or_lt_of_le hb with rfl | hb' <;> nlinarith [hd_pos i]
  have hcombo_inv : (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • A)⁻¹ =
      V * Matrix.diagonal (fun i ↦ (a + b * d i)⁻¹) * Vᵀ := by
    rw [hcombo_A]; exact inv_orthogonal_diagonal hV fun i ↦ (hden i).ne'
  let W' : Matrix (Fin p) (Fin p) ℝ := Vᵀ * W₁ * V
  have hW' : W'.PosSemidef := by
    simpa only [W', Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW₁.conjTranspose_mul_mul_same V
  have htr_diag : ∀ f : Fin p → ℝ,
      (W₁ * (V * Matrix.diagonal f * Vᵀ)).trace = ∑ i, W' i i * f i := fun f ↦ by
    calc (W₁ * (V * Matrix.diagonal f * Vᵀ)).trace
        = ((W₁ * V * Matrix.diagonal f) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (W₁ * V * Matrix.diagonal f)).trace := Matrix.trace_mul_comm _ _
      _ = (W' * Matrix.diagonal f).trace := by simp only [W', Matrix.mul_assoc]
      _ = ∑ i, W' i i * f i := by simp [Matrix.trace, Matrix.mul_diagonal]
  dsimp only; simp only [smul_eq_mul]
  rw [htr_combo, htr₁, htr₂, hcombo_inv, hA_inv, htr_diag, htr_diag]
  have hW₁_tr : W₁.trace = ∑ i, W' i i := by
    simpa [Matrix.diagonal_one, orth_mul_transpose hV] using htr_diag (fun _ ↦ 1)
  rw [hW₁_tr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hWi : 0 ≤ W' i i := hW'.diag_nonneg
  have hdi : 0 < d i := hd_pos i
  have hinv_le : (a + b * d i)⁻¹ ≤ a + b * (d i)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' (hden i)]
    have hdiff : (a + b * d i) * (a + b * (d i)⁻¹) - (a + b) ^ 2 =
        a * b * ((d i - 1) ^ 2 * (d i)⁻¹) := by field_simp [hdi.ne']; ring
    rw [hab, one_pow] at hdiff
    linarith [show 0 ≤ a * b * ((d i - 1) ^ 2 * (d i)⁻¹) by positivity]
  nlinarith

/-- Compactness and convexity of nonempty symmetrized Stein ambiguity sets. -/
theorem symmStein_uncertaintySet_compact_convex {p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (hne : (UncertaintySet (matrixDiv .symmStein) Shat ε).Nonempty) :
    IsCompact (UncertaintySet (matrixDiv .symmStein) Shat ε) ∧
      Convex ℝ (UncertaintySet (matrixDiv .symmStein) Shat ε) := by
  obtain ⟨S₀, hS₀⟩ := hne
  have hS₀_mem := mem_uncertaintySet_iff.mp hS₀
  have hShat : Shat.PosDef := ((matrixDivDomain_symmStein S₀ Shat).mp
    ((matrixDiv_ne_top_iff .symmStein S₀ Shat).mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top hS₀_mem.2))).2
  have hε_nn : 0 ≤ ε := by
    have hle := (matrixDiv_nonneg .symmStein hS₀_mem.1 hShat.posSemidef).trans hS₀_mem.2
    rwa [← WithTop.coe_zero, WithTop.coe_le_coe] at hle
  let Y := UncertaintySet (matrixDiv .symmStein) Shat ε
  have hmem_iff : ∀ S, S ∈ Y ↔
      S.PosDef ∧ (1 / 2 : ℝ) * ((S * Shat⁻¹ + Shat * S⁻¹).trace - 2 * p) ≤ ε := fun S ↦ by
    refine ⟨fun hS ↦ ?_, fun ⟨hS, hle⟩ ↦ mem_uncertaintySet_iff.mpr
      ⟨hS.posSemidef, by rw [matrixDiv_symmStein hS hShat, WithTop.coe_le_coe]; exact hle⟩⟩
    have hdiv := (mem_uncertaintySet_iff.mp hS).2
    have hSpd : S.PosDef := ((matrixDivDomain_symmStein S Shat).mp
      ((matrixDiv_ne_top_iff .symmStein S Shat).mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hdiv))).1
    rw [matrixDiv_symmStein hSpd hShat, WithTop.coe_le_coe] at hdiv; exact ⟨hSpd, hdiv⟩
  have hconv : Convex ℝ Y := by
    let g : Matrix (Fin p) (Fin p) ℝ → ℝ := fun S ↦
      (1 / 2 : ℝ) * ((S * Shat⁻¹).trace + (Shat * S⁻¹).trace - 2 * p)
    have hg_conv : ConvexOn ℝ {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} g := by
      refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
      have hinv := (trace_mul_inv_convexOn hShat.posSemidef).2 hA hB ha hb hab
      have htr : ((a • A + b • B) * Shat⁻¹).trace =
          a * (A * Shat⁻¹).trace + b * (B * Shat⁻¹).trace := by
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul]
      have hc : a * (2 * (p : ℝ)) + b * (2 * (p : ℝ)) = 2 * p := by rw [← add_mul, hab, one_mul]
      dsimp only [g] at hinv ⊢; simp only [smul_eq_mul] at hinv ⊢; rw [htr]; linarith
    rw [show Y = {S ∈ {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} | g S ≤ ε} by
      ext S; rw [hmem_iff S]; simp only [Set.mem_ofPred_eq, g, Matrix.trace_add]]
    exact hg_conv.convex_le ε
  have hspec_bounds : ∀ S ∈ Y,
      frobNormSq S ≤ frobNormSq (CFC.sqrt Shat) ^ 2 * ((p : ℝ) * (2 * ε + 2) ^ 2) ∧
      Shat.det * (2 * ε + 2)⁻¹ ^ p ≤ S.det := fun S hS ↦ by
    obtain ⟨hSpd, hle⟩ := (hmem_iff S).mp hS
    have hM := posDef_invSqrt_conj hShat hSpd
    set μ := eigAsc hM.1
    have hμ_pos := eigAsc_posDef_pos hM
    have hsum_le : ∑ i : Fin p, (μ i + (μ i)⁻¹ - 2) ≤ 2 * ε := by
      have heq : ∑ i : Fin p, (μ i + (μ i)⁻¹ - 2) =
          (S * Shat⁻¹ + Shat * S⁻¹).trace - 2 * p := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ,
          ← trace_inv_mul_eq_sum_eigAsc hShat hSpd, ← trace_mul_inv_eq_sum_eigAsc hShat hSpd,
          Matrix.trace_add, Matrix.trace_mul_comm S Shat⁻¹]; ring
      linarith
    have hterm_nn : ∀ i : Fin p, 0 ≤ μ i + (μ i)⁻¹ - 2 := fun i ↦ by
      have hμi : 0 < μ i := hμ_pos i
      have h0 : 0 ≤ (μ i - 1) ^ 2 * (μ i)⁻¹ := by positivity
      have hid : (μ i - 1) ^ 2 * (μ i)⁻¹ = μ i + (μ i)⁻¹ - 2 := by field_simp [hμi.ne']; ring
      linarith
    have hterm : ∀ i, μ i + (μ i)⁻¹ - 2 ≤ 2 * ε := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)).trans hsum_le
    refine ⟨frobNormSq_le_of_invSqrt_eigAsc_le hShat hSpd fun i ↦
        by linarith [hterm i, inv_pos.mpr (hμ_pos i)],
      det_ge_of_invSqrt_eigAsc_ge hShat hSpd (by positivity) fun i ↦ ?_⟩
    have hinv : (μ i)⁻¹ ≤ 2 * ε + 2 := by linarith [hterm i, hμ_pos i]
    rwa [inv_le_comm₀ (hμ_pos i) (by positivity)] at hinv
  have hclosed : IsClosed Y :=
    isClosed_of_posDef_det_lb_le (mul_pos hShat.det_pos (pow_pos (by positivity) p))
      hmem_iff (fun S hS ↦ (hspec_bounds S hS).2) fun L hL ↦ by
      have h1 : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M * Shat⁻¹).trace) L := by
        fun_prop
      have h2 : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (Shat * M⁻¹).trace) L :=
        ((continuous_const.matrix_mul continuous_id).matrix_trace.continuousAt).comp
          (ContinuousAt.matrix_inv continuousAt_id hL.det_pos.ne')
      exact ((ContinuousAt.congr (h1.add h2) (Filter.Eventually.of_forall fun M ↦
        (Matrix.trace_add _ _).symm)).sub continuousAt_const).const_mul _
  exact ⟨isCompact_of_isClosed_frobNormSq_le hclosed fun S hS ↦ (hspec_bounds S hS).1, hconv⟩

private lemma trace_cfc_sqrt_concaveOn {p : ℕ} :
    ConcaveOn ℝ {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} (fun A ↦ (CFC.sqrt A).trace) := by
  refine ⟨convex_posSemidef_set p, fun A hA B hB a b ha hb hab ↦ ?_⟩
  let C := a • A + b • B
  have hC : C.PosSemidef := (hA.smul ha).add (hB.smul hb)
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hC.1
  set c := eigAsc hC.1
  have hc_nn : ∀ i, 0 ≤ c i := eigAsc_posSemidef_nonneg hC
  have hC_sqrt_diag : CFC.sqrt (Matrix.diagonal c) =
      Matrix.diagonal (fun i ↦ Real.sqrt (c i)) := by
    rw [CFC.sqrt_eq_rpow]
    simpa only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq, ← Real.sqrt_eq_rpow] using
      Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) hc_nn (1 / 2 : ℝ)
  have htr_C : (CFC.sqrt C).trace = ∑ i, Real.sqrt (c i) := by
    have h1 : CFC.sqrt (V * Matrix.diagonal c * Vᵀ) =
        V * CFC.sqrt (Matrix.diagonal c) * Vᵀ := by
      simpa only [CFC.sqrt_eq_rpow, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.PosSemidef.diagonal hc_nn).rpow_unitary_conj hV (1 / 2 : ℝ)
    rw [← hspec, hC_sqrt_diag] at h1
    rw [h1, Matrix.trace_mul_cycle, transpose_mul_orth hV, Matrix.one_mul, Matrix.trace_diagonal]
  have hc_eq : ∀ i, c i = a * (Vᵀ * A * V) i i + b * (Vᵀ * B * V) i i := fun i ↦ by
    have hVCV : Vᵀ * C * V = Matrix.diagonal c := by
      rw [hspec]
      calc Vᵀ * (V * Matrix.diagonal c * Vᵀ) * V
          = (Vᵀ * V) * Matrix.diagonal c * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal c := by
            rw [transpose_mul_orth hV, Matrix.one_mul, Matrix.mul_one]
    have hi := congrFun (congrFun hVCV i) i
    simp only [C, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, ↓reduceIte] at hi
    exact hi.symm
  have hsqrt_le : ∀ M : Matrix (Fin p) (Fin p) ℝ, M.PosSemidef →
      (CFC.sqrt M).trace ≤ ∑ i, Real.sqrt ((Vᵀ * M * V) i i) := fun M hM ↦ by
    let S := Vᵀ * CFC.sqrt M * V
    have hSM : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
    have hS_psd : S.PosSemidef := by
      simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSM.conjTranspose_mul_mul_same V
    have hSS : S * S = Vᵀ * M * V := by
      calc (Vᵀ * CFC.sqrt M * V) * (Vᵀ * CFC.sqrt M * V)
          = Vᵀ * (CFC.sqrt M * (V * Vᵀ) * CFC.sqrt M) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * M * V := by
            rw [orth_mul_transpose hV, Matrix.mul_one, CFC.sqrt_mul_sqrt_self M hM.nonneg]
    have htr_S : (CFC.sqrt M).trace = ∑ i, S i i := by
      rw [← show S.trace = (CFC.sqrt M).trace from by
        dsimp only [S]; rw [Matrix.trace_mul_cycle, orth_mul_transpose hV, Matrix.one_mul]]; rfl
    rw [htr_S]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : S i i ^ 2 ≤ (Vᵀ * M * V) i i := by
      have hdiag : (Vᵀ * M * V) i i = ∑ j, S i j ^ 2 := by
        rw [← hSS, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show S j i = S i j from (congrFun (congrFun hS_psd.1.eq j) i).symm, sq]
      rw [hdiag]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.sqrt_sq hS_psd.diag_nonneg] using Real.sqrt_le_sqrt hsq
  have hVA : (Vᵀ * A * V).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same V
  have hVB : (Vᵀ * B * V).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same V
  have hsqrt_conc : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := fun x y hx hy ↦ by
    have h1 : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ a * x + b * y := by
      have hsq : (a + b) * (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
          a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
        rw [sub_sq, add_sq, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
      rw [hab, one_mul] at hsq
      linarith [show 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 by positivity]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ a * Real.sqrt x + b * Real.sqrt y)] using
      Real.sqrt_le_sqrt h1
  dsimp only; simp only [smul_eq_mul]; rw [htr_C]
  calc a * (CFC.sqrt A).trace + b * (CFC.sqrt B).trace
      ≤ a * (∑ i, Real.sqrt ((Vᵀ * A * V) i i)) + b * (∑ i, Real.sqrt ((Vᵀ * B * V) i i)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hsqrt_le A hA) ha)
          (mul_le_mul_of_nonneg_left (hsqrt_le B hB) hb)
    _ = ∑ i, (a * Real.sqrt ((Vᵀ * A * V) i i) + b * Real.sqrt ((Vᵀ * B * V) i i)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ i, Real.sqrt (c i) := Finset.sum_le_sum fun i _ ↦ by
        rw [hc_eq i]; exact hsqrt_conc _ _ hVA.diag_nonneg hVB.diag_nonneg

/-- Compactness and convexity of nonempty Bures--Wasserstein ambiguity sets. -/
theorem wasserstein_uncertaintySet_compact_convex {p : ℕ}
    (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ)
    (hne : (UncertaintySet (matrixDiv .wasserstein) Shat ε).Nonempty) :
    IsCompact (UncertaintySet (matrixDiv .wasserstein) Shat ε) ∧
      Convex ℝ (UncertaintySet (matrixDiv .wasserstein) Shat ε) := by
  obtain ⟨S₀, hS₀⟩ := hne
  have hS₀_mem := mem_uncertaintySet_iff.mp hS₀
  have hShat : Shat.PosSemidef := ((matrixDivDomain_wasserstein S₀ Shat).mp
    ((matrixDiv_ne_top_iff .wasserstein S₀ Shat).mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top hS₀_mem.2))).2
  let Y := UncertaintySet (matrixDiv .wasserstein) Shat ε
  let R := CFC.sqrt Shat
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Shat)
  have hRt : Rᵀ = R := hR_psd.1.eq
  have hRR : R * R = Shat := CFC.sqrt_mul_sqrt_self Shat hShat.nonneg
  have hmem_iff : ∀ S, S ∈ Y ↔
      S.PosSemidef ∧ S.trace + Shat.trace - 2 * (CFC.sqrt (R * S * R)).trace ≤ ε := fun S ↦ by
    refine ⟨fun hS ↦ ?_, fun ⟨hS, hle⟩ ↦ mem_uncertaintySet_iff.mpr
      ⟨hS, by rw [matrixDiv_wasserstein hS hShat, WithTop.coe_le_coe]; exact hle⟩⟩
    have hS_mem := mem_uncertaintySet_iff.mp hS
    have hdiv := hS_mem.2
    rw [matrixDiv_wasserstein hS_mem.1 hShat, WithTop.coe_le_coe] at hdiv; exact ⟨hS_mem.1, hdiv⟩
  have hconv : Convex ℝ Y := fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ by
    rw [hmem_iff] at hS₁ hS₂ ⊢
    refine ⟨(hS₁.1.smul ha).add (hS₂.1.smul hb), ?_⟩
    have hR₁ : (R * S₁ * R).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] using
        hS₁.1.mul_mul_conjTranspose_same R
    have hR₂ : (R * S₂ * R).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] using
        hS₂.1.mul_mul_conjTranspose_same R
    have hconc := trace_cfc_sqrt_concaveOn.2 hR₁ hR₂ ha hb hab
    have hlin : R * (a • S₁ + b • S₂) * R = a • (R * S₁ * R) + b • (R * S₂ * R) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    dsimp only at hconc; simp only [smul_eq_mul] at hconc; rw [← hlin] at hconc
    linarith [mul_le_mul_of_nonneg_left hS₁.2 ha, mul_le_mul_of_nonneg_left hS₂.2 hb,
      show a * (Shat.trace - ε) + b * (Shat.trace - ε) = Shat.trace - ε by
        rw [← add_mul, hab, one_mul]]
  have hclosed : IsClosed Y := by
    have hcont_sqrt : ContinuousOn (fun M : Matrix (Fin p) (Fin p) ℝ ↦ CFC.sqrt M)
        {M | M.PosSemidef} := fun M hM ↦ by
      classical
      open scoped Matrix.Norms.L2Operator in
      let : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
      simpa only [Matrix.nonneg_iff_posSemidef] using CFC.continuousOn_sqrt M hM.nonneg
    have hmap : Set.MapsTo (fun S : Matrix (Fin p) (Fin p) ℝ ↦ R * S * R)
        {S | S.PosSemidef} {M | M.PosSemidef} := fun S hS ↦ by
      simpa only [Set.mem_ofPred_eq, Matrix.conjTranspose_eq_transpose_of_trivial, hRt] using
        hS.mul_mul_conjTranspose_same R
    have hcont_fn : ContinuousOn (fun S : Matrix (Fin p) (Fin p) ℝ ↦
        S.trace + Shat.trace - 2 * (CFC.sqrt (R * S * R)).trace) {S | S.PosSemidef} :=
      (by fun_prop : Continuous fun S : Matrix (Fin p) (Fin p) ℝ ↦
        S.trace + Shat.trace).continuousOn.sub (ContinuousOn.const_mul
        ((by fun_prop : Continuous fun M : Matrix (Fin p) (Fin p) ℝ ↦
          M.trace).continuousOn.comp (hcont_sqrt.comp (by fun_prop) hmap)
          fun _ _ ↦ Set.mem_univ _) 2)
    rw [show Y = {S ∈ {S : Matrix (Fin p) (Fin p) ℝ | S.PosSemidef} |
        S.trace + Shat.trace - 2 * (CFC.sqrt (R * S * R)).trace ≤ ε} from Set.ext hmem_iff]
    exact hcont_fn.preimage_isClosed_of_isClosed isClosed_setOfPred_posSemidef isClosed_Iic
  have hbound : ∀ S ∈ Y, frobNormSq S ≤ (Real.sqrt Shat.trace + Real.sqrt ε) ^ 4 := fun S hS ↦ by
    obtain ⟨hS_psd, hle⟩ := (hmem_iff S).mp hS
    let K := CFC.sqrt S
    have hKt : Kᵀ = K := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).1.eq
    have hKK : K * K = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
    have htr_nuc : (CFC.sqrt (R * S * R)).trace = Matrix.nuclearNorm (Rᵀ * K) := by
      simpa only [hRt, hKt, hRR, hKK] using
        Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm R K
    obtain ⟨U, hUtU, hUmem⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Rᵀ * K)
    have hRK_tr : (Rᵀ * (K * U)).trace = (CFC.sqrt (R * S * R)).trace := by
      rw [htr_nuc, ← (Matrix.mem_traceMaximizerSet_iff.mp hUmem).2, Matrix.mul_assoc]
    have hcs := trace_transpose_mul_sq_le R (K * U)
    have hfrob_R : frobNormSq R = Shat.trace := by rw [frobNormSq_def, hRt, hRR]
    have hfrob_KU : frobNormSq (K * U) = S.trace := by
      calc frobNormSq (K * U) = (Uᵀ * (Kᵀ * K) * U).trace := by
            rw [frobNormSq_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (U * Uᵀ * (Kᵀ * K)).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
        _ = S.trace := by rw [mul_eq_one_comm.mp hUtU, Matrix.one_mul, hKt, hKK]
    rw [hRK_tr, hfrob_R, hfrob_KU] at hcs
    have hS_tr_nn : 0 ≤ S.trace := hS_psd.trace_nonneg
    have hShat_tr_nn : 0 ≤ Shat.trace := hShat.trace_nonneg
    have hsqrt_tr : (CFC.sqrt (R * S * R)).trace ≤ Real.sqrt Shat.trace * Real.sqrt S.trace := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rwa [mul_pow, Real.sq_sqrt hShat_tr_nn, Real.sq_sqrt hS_tr_nn]
    have hdiff_sq : (Real.sqrt S.trace - Real.sqrt Shat.trace) ^ 2 ≤ ε := by
      have hid : (Real.sqrt S.trace - Real.sqrt Shat.trace) ^ 2 =
          S.trace + Shat.trace - 2 * (Real.sqrt Shat.trace * Real.sqrt S.trace) := by
        rw [sub_sq, Real.sq_sqrt hS_tr_nn, Real.sq_sqrt hShat_tr_nn]; ring
      linarith
    have hS_tr_le : S.trace ≤ (Real.sqrt Shat.trace + Real.sqrt ε) ^ 2 := by
      rw [← Real.sq_sqrt hS_tr_nn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.le_sqrt_of_sq_le hdiff_sq]) 2
    have hfrob_le_tr_sq : frobNormSq S ≤ S.trace ^ 2 := by
      obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hS_psd.1
      have hS_tr : S.trace = ∑ i, eigAsc hS_psd.1 i := by
        conv_lhs => rw [hspec]
        rw [Matrix.trace_mul_cycle, transpose_mul_orth hV, Matrix.one_mul, Matrix.trace_diagonal]
      rw [frobNormSq_eq_sum_sq_eigAsc hS_psd.1, euclidNormSq_def, hS_tr]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ eigAsc_posSemidef_nonneg hS_psd i
    exact hfrob_le_tr_sq.trans <| (pow_le_pow_left₀ hS_tr_nn hS_tr_le 2).trans_eq (by ring)
  exact ⟨isCompact_of_isClosed_frobNormSq_le hclosed hbound, hconv⟩

/-- Compactness of inverse Stein ambiguity sets for `Shat.PosDef` and `0 ≤ ε`. -/
theorem inverseStein_uncertaintySet_compact {p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (hShat : Shat.PosDef) (hε_nn : 0 ≤ ε) :
    IsCompact (UncertaintySet (matrixDiv .inverseStein) Shat ε) := by
  let Y := UncertaintySet (matrixDiv .inverseStein) Shat ε
  have hmem_iff : ∀ S, S ∈ Y ↔
      S.PosDef ∧ (1 / 2 : ℝ) * ((S⁻¹ * Shat).trace - p + (Real.log S.det - Real.log Shat.det)) ≤
        ε := fun S ↦ by
    refine ⟨fun hS ↦ ?_, fun ⟨hS, hle⟩ ↦ mem_uncertaintySet_iff.mpr ⟨hS.posSemidef, ?_⟩⟩
    · have hdiv := (mem_uncertaintySet_iff.mp hS).2
      have hSpd : S.PosDef := ((matrixDivDomain_inverseStein S Shat).mp
        ((matrixDiv_ne_top_iff .inverseStein S Shat).mp
          (ne_top_of_le_ne_top WithTop.coe_ne_top hdiv))).1
      rw [matrixDiv_inverseStein_of_posDef hSpd hShat, WithTop.coe_le_coe] at hdiv
      exact ⟨hSpd, hdiv⟩
    · rw [matrixDiv_inverseStein_of_posDef hS hShat, WithTop.coe_le_coe]; exact hle
  have hspec_bounds : ∀ S ∈ Y,
      frobNormSq S ≤ frobNormSq (CFC.sqrt Shat) ^ 2 * ((p : ℝ) * Real.exp (2 * ε + 1) ^ 2) ∧
      Shat.det * (4 * ε + 2)⁻¹ ^ p ≤ S.det := fun S hS ↦ by
    obtain ⟨hSpd, hle⟩ := (hmem_iff S).mp hS
    have hM := posDef_invSqrt_conj hShat hSpd
    set μ := eigAsc hM.1
    have hμ_pos := eigAsc_posDef_pos hM
    have hsum_le : ∑ i : Fin p, ((μ i)⁻¹ - 1 - Real.log (μ i)⁻¹) ≤ 2 * ε := by
      have heq : ∑ i : Fin p, ((μ i)⁻¹ - 1 - Real.log (μ i)⁻¹) =
          (S⁻¹ * Shat).trace - p + (Real.log S.det - Real.log Shat.det) := by
        simp_rw [Real.log_inv, sub_neg_eq_add]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Matrix.trace_mul_comm S⁻¹ Shat,
          trace_mul_inv_eq_sum_eigAsc hShat hSpd, log_det_sub_eq_sum_eigAsc hShat hSpd]
      linarith
    have hterm : ∀ i : Fin p, (μ i)⁻¹ - 1 - Real.log (μ i)⁻¹ ≤ 2 * ε := fun i ↦
      (Finset.single_le_sum (f := fun j ↦ (μ j)⁻¹ - 1 - Real.log (μ j)⁻¹)
        (fun j _ ↦ by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr (hμ_pos j))])
        (Finset.mem_univ i)).trans hsum_le
    refine ⟨frobNormSq_le_of_invSqrt_eigAsc_le hShat hSpd fun i ↦ ?_,
      det_ge_of_invSqrt_eigAsc_ge hShat hSpd (by positivity) fun i ↦ ?_⟩
    · have h1 := hterm i; rw [Real.log_inv] at h1
      calc μ i = Real.exp (Real.log (μ i)) := (Real.exp_log (hμ_pos i)).symm
        _ ≤ Real.exp (2 * ε + 1) := Real.exp_le_exp.mpr (by linarith [inv_pos.mpr (hμ_pos i)])
    · have h2 : (μ i)⁻¹ ≤ 4 * ε + 2 := by
        linarith [hterm i, real_log_le_half (inv_pos.mpr (hμ_pos i))]
      rwa [inv_le_comm₀ (hμ_pos i) (by positivity)] at h2
  have hclosed : IsClosed Y :=
    isClosed_of_posDef_det_lb_le (mul_pos hShat.det_pos (pow_pos (by positivity) p))
      hmem_iff (fun S hS ↦ (hspec_bounds S hS).2) fun L hL ↦ by
      have h1 : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M⁻¹ * Shat).trace) L :=
        ((continuous_id.matrix_mul continuous_const).matrix_trace.continuousAt).comp
          (ContinuousAt.matrix_inv continuousAt_id hL.det_pos.ne')
      have h2 := (Real.continuousAt_log hL.det_pos.ne').comp continuous_id.matrix_det.continuousAt
      exact ((h1.sub continuousAt_const).add (h2.sub continuousAt_const)).const_mul _
  exact isCompact_of_isClosed_frobNormSq_le hclosed fun S hS ↦ (hspec_bounds S hS).1

end AmbiguitySetGeometry

end

end Papers.arxiv_2405_20124
