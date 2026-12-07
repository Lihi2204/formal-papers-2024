module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samin Riasat, Hessam Mahdavifar, "Decoding
   Analog Subspace Codes: Algorithms for Character-Polynomial Codes", arXiv:2407.03606 (v3),
   https://arxiv.org/abs/2407.03606v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Grassmannian.ChordalMetric

/-!
# Analog Operator Channel, Subspace Distance, and Minimum-Distance Recovery

This module formalizes Sections 2.1–2.3 of Samin Riasat and Hessam Mahdavifar,
*Decoding Analog Subspace Codes: Algorithms for Character-Polynomial Codes* (`arXiv:2407.03606v3`,
lines 34–219).

## Main declarations

* `Papers.arxiv_2407_03606.subspaceDistFrob`, `subspaceDistFrob_eq_finrank_add_sub_two_mul_trace`,
  `trace_starProjection_comp_comm`, `subspaceDistFrob_toEuclidean_eq`,
  `subspaceDistFrob_span_singleton`: Frobenius subspace distance `‖P_U - P_V‖_F ^ 2` on arbitrary
  subspaces of `EuclideanSpace ℂ (Fin n)`, its trace expansion
  `dim U + dim V - 2 Re tr(P_U P_V)`, and exact coincidence with `2 * chordalDist U V ^ 2` on
  `TauCeti.finiteGrassmannian ℂ m n`.
* `Papers.arxiv_2407_03606.subspaceMinDist`: minimum subspace distance of a subspace code.
* `Papers.arxiv_2407_03606.IsOpChannelOutput`, `opErrorCount`, `opErasureCount`,
  `opLiteralErasureCount`, `IsMinDistDecoded`: analog operator channel relation, error and erasure
  counts, and minimum-distance decoding predicate.
* `Papers.arxiv_2407_03606.subspaceDistFrob_le_opErasureCount_add_opErrorCount`,
  `Papers.arxiv_2407_03606.subspaceDistFrob_sub_le_subspaceDistFrob`,
  `Papers.arxiv_2407_03606.mdd_recovers_of_two_mul_add_lt_subspaceMinDist`: channel distance
  inequalities and the minimum-distance decoding recovery theorem.
* `Papers.arxiv_2407_03606.literalChordalFormula`,
  `Papers.arxiv_2407_03606.chordalDist_basis_dependent_counterexample`,
  `Papers.arxiv_2407_03606.opChannel_literal_rho_counterexample`,
  `Papers.arxiv_2407_03606.opChannel_literal_rho_constDim_counterexample`: compiling
  counterexamples for source discrepancies.

## Source correspondence

- Specification: `update.tex` (`arXiv:2407.03606v3`), Sections
  2.1–2.3 (lines 34–219).
- `\label{def:chordal}` and `\label{def:dist2}`: `subspaceDistFrob`,
  `subspaceDistFrob_toEuclidean_eq`, `subspaceDistFrob_span_singleton`, `subspaceMinDist`.
- `\label{def:channel}`: `IsOpChannelOutput`, `opErrorCount`, `opErasureCount`,
  `opLiteralErasureCount`.
- `\label{thm:1}`: `subspaceDistFrob_le_opErasureCount_add_opErrorCount`,
  `subspaceDistFrob_sub_le_subspaceDistFrob`, `mdd_recovers_of_two_mul_add_lt_subspaceMinDist`,
  `mdd_unique_recovery_of_two_mul_add_lt_subspaceMinDist`.

## Formalization Notes

1. In `\label{def:chordal}`, the literal formula `√(∑ i, sin^2 (arccos |⟪u_i, v_i⟫|))` using
   arbitrary orthonormal bases `u, v` is basis-dependent and can be nonzero when `U = V`
   (`chordalDist_basis_dependent_counterexample`). The metric
   `TauCeti.finiteGrassmannian.chordalDist` is the canonical basis-independent chordal distance.
2. In `\label{def:channel}`, the erasure count is stated literally as `ρ = dim V - k` rather than
   `dim U - dim H` (equivalently `dim U - k` when `dim U ≥ k`). With the literal formula, the
   recovery condition `2 (ρ + t) < d_min(C)` fails even when `t = 0` for both mixed-dimension
   codes (`opChannel_literal_rho_counterexample`) and constant-dimension codes
   (`opChannel_literal_rho_constDim_counterexample`).
-/

@[expose] public section

open Module Set
open scoped InnerProductSpace

namespace Papers.arxiv_2407_03606

noncomputable section

/-! ### 1. Subspace Distance, Trace Formula, and Connection to Chordal Distance -/

section SubspaceDistance

/-- Subspace distance `‖P_U - P_V‖_F ^ 2` between arbitrary subspaces
`U, V ≤ EuclideanSpace ℂ (Fin n)`. -/
def subspaceDistFrob {n : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : ℝ :=
  (TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))
      ((U.starProjection - V.starProjection :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) ^ 2

/-- Definitional formula for `subspaceDistFrob`. -/
theorem subspaceDistFrob_def {n : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceDistFrob U V =
      (TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
          (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))
          ((U.starProjection - V.starProjection :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
            EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) ^ 2 :=
  (rfl)

/-- Nonnegativity of the subspace distance `subspaceDistFrob`. -/
theorem subspaceDistFrob_nonneg {n : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    0 ≤ subspaceDistFrob U V :=
  sq_nonneg _

/-- Symmetry of the subspace distance `subspaceDistFrob`. -/
theorem subspaceDistFrob_comm {n : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceDistFrob U V = subspaceDistFrob V U := by
  rw [subspaceDistFrob_def, subspaceDistFrob_def]
  have hneg : ((U.starProjection - V.starProjection :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
      -(((V.starProjection - U.starProjection :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) := by
    ext x; simp [neg_sub]
  rw [hneg, map_neg_eq_map]

/-- The subspace distance from a subspace to itself is zero. -/
@[simp, grind =]
theorem subspaceDistFrob_self {n : ℕ} (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceDistFrob U U = 0 := by
  simp [subspaceDistFrob_def]

/-- `subspaceDistFrob U V` vanishes if and only if `U = V`. -/
@[simp, grind =]
theorem subspaceDistFrob_eq_zero_iff {n : ℕ}
    {U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))} :
    subspaceDistFrob U V = 0 ↔ U = V := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact subspaceDistFrob_self U⟩
  rw [subspaceDistFrob_def, sq_eq_zero_iff] at h
  have hsq : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))
      ((U.starProjection - V.starProjection :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ^ 2 = 0 := by
    rw [h, zero_pow two_ne_zero]
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsq
  have hproj : U.starProjection = V.starProjection := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hbasis : (U.starProjection - V.starProjection).toLinearMap = 0 := by
      refine e.toBasis.ext fun i ↦ ?_
      have hi := hsq i (Finset.mem_univ i)
      rw [sq_eq_zero_iff, norm_eq_zero] at hi
      exact hi
    have hx := LinearMap.congr_fun hbasis x
    simpa [sub_eq_zero] using hx
  rw [← U.range_starProjection, ← V.range_starProjection, hproj]

/-- `subspaceDistFrob U V` is strictly positive if and only if `U ≠ V`. -/
theorem subspaceDistFrob_pos_iff {n : ℕ}
    {U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))} :
    0 < subspaceDistFrob U V ↔ U ≠ V := by
  rw [lt_iff_le_and_ne, and_iff_right (subspaceDistFrob_nonneg U V), ne_comm, ne_eq,
    subspaceDistFrob_eq_zero_iff]

/-- Trace of the orthogonal projection onto `U` equals `Module.finrank ℂ U`. -/
theorem trace_starProjection {n : ℕ} (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) (U.starProjection :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
      (Module.finrank ℂ U : ℂ) := by
  have hidem :=
    ContinuousLinearMap.IsIdempotentElem.toLinearMap U.isIdempotentElem_starProjection
  rw [(LinearMap.IsIdempotentElem.isProj_range _ hidem).trace, U.range_starProjection]

/-- Commutativity of the trace of the product of two orthogonal projections. -/
theorem trace_starProjection_comp_comm {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
        ((U.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
          (V.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) =
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
        ((V.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
          (U.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) :=
  LinearMap.trace_comp_comm' _ _

/-- Nonnegativity of `Re(tr(P_U P_V))`. -/
theorem re_trace_starProjection_comp_nonneg {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    0 ≤ (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
      ((U.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
        (V.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))).re := by
  set E := EuclideanSpace ℂ (Fin n)
  set PU : E →ₗ[ℂ] E := U.starProjection.toLinearMap
  set PV : E →ₗ[ℂ] E := V.starProjection.toLinearMap
  have hPU_sa : PU.IsSymmetric := U.starProjection_isSymmetric
  have hPV_sa : PV.IsSymmetric := V.starProjection_isSymmetric
  have hPU_idem : PU ∘ₗ PU = PU :=
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap U.isIdempotentElem_starProjection).eq
  have hPV_idem : PV ∘ₗ PV = PV :=
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap V.isIdempotentElem_starProjection).eq
  have htr : LinearMap.trace ℂ E (PU ∘ₗ PV) =
      LinearMap.trace ℂ E ((PU ∘ₗ PV).adjoint ∘ₗ (PU ∘ₗ PV)) := by
    calc LinearMap.trace ℂ E (PU ∘ₗ PV)
        = LinearMap.trace ℂ E ((PU ∘ₗ PU) ∘ₗ (PV ∘ₗ PV)) := by rw [hPU_idem, hPV_idem]
      _ = LinearMap.trace ℂ E ((PU ∘ₗ (PU ∘ₗ PV)) ∘ₗ PV) := by
          simp only [LinearMap.comp_assoc]
      _ = LinearMap.trace ℂ E (PV ∘ₗ (PU ∘ₗ (PU ∘ₗ PV))) :=
          LinearMap.trace_comp_comm' PV _
      _ = LinearMap.trace ℂ E ((PV ∘ₗ PU) ∘ₗ (PU ∘ₗ PV)) := by
          simp only [LinearMap.comp_assoc]
      _ = LinearMap.trace ℂ E ((PU ∘ₗ PV).adjoint ∘ₗ (PU ∘ₗ PV)) := by
          rw [LinearMap.adjoint_comp, hPU_sa.adjoint_eq, hPV_sa.adjoint_eq]
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  rw [htr, LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq _ e,
    ← RCLike.re_eq_complex_re, RCLike.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Upper bound `Re(tr(P_U P_V)) ≤ dim V`. -/
theorem re_trace_starProjection_comp_le_right {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
      ((U.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
        (V.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))).re ≤
      (Module.finrank ℂ V : ℝ) := by
  set E := EuclideanSpace ℂ (Fin n)
  have hsplit : (U.starProjection : E →ₗ[ℂ] E) + (Uᗮ.starProjection : E →ₗ[ℂ] E) =
      LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    exact U.starProjection_add_starProjection_orthogonal x
  have hcomp : ((U.starProjection : E →ₗ[ℂ] E) ∘ₗ (V.starProjection : E →ₗ[ℂ] E)) +
      ((Uᗮ.starProjection : E →ₗ[ℂ] E) ∘ₗ (V.starProjection : E →ₗ[ℂ] E)) =
      (V.starProjection : E →ₗ[ℂ] E) := by
    rw [← LinearMap.add_comp, hsplit, LinearMap.id_comp]
  have htr := congrArg (LinearMap.trace ℂ E) hcomp
  rw [map_add, trace_starProjection] at htr
  have hre := congrArg Complex.re htr
  rw [Complex.add_re, Complex.natCast_re] at hre
  linarith [re_trace_starProjection_comp_nonneg Uᗮ V]

/-- Upper bound `Re(tr(P_U P_V)) ≤ dim U`. -/
theorem re_trace_starProjection_comp_le_left {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
      ((U.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
        (V.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))).re ≤
      (Module.finrank ℂ U : ℝ) := by
  rw [trace_starProjection_comp_comm]
  exact re_trace_starProjection_comp_le_right V U

/-- Trace expansion of the Frobenius subspace distance:
`subspaceDistFrob U V = dim U + dim V - 2 * Re(tr(P_U P_V))`. -/
theorem subspaceDistFrob_eq_finrank_add_sub_two_mul_trace {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceDistFrob U V =
      (Module.finrank ℂ U : ℝ) + (Module.finrank ℂ V : ℝ) -
        2 * (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
          ((U.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
            (V.starProjection :
              EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))).re := by
  set E := EuclideanSpace ℂ (Fin n)
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  set PU : E →ₗ[ℂ] E := U.starProjection.toLinearMap
  set PV : E →ₗ[ℂ] E := V.starProjection.toLinearMap
  have hPU_idem : PU ∘ₗ PU = PU :=
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap U.isIdempotentElem_starProjection).eq
  have hPV_idem : PV ∘ₗ PV = PV :=
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap V.isIdempotentElem_starProjection).eq
  have hdiff_sa : (PU - PV).IsSymmetric :=
    U.starProjection_isSymmetric.sub V.starProjection_isSymmetric
  set D : E →ₗ[ℂ] E := (U.starProjection - V.starProjection).toLinearMap
  have h1 : (LinearMap.trace ℂ E (D.adjoint ∘ₗ D)).re = subspaceDistFrob U V := by
    rw [D.trace_adjoint_comp_self_eq_sum_norm_apply_sq e,
      ← RCLike.re_eq_complex_re, RCLike.ofReal_re,
      subspaceDistFrob_def, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e]
  have h2 : LinearMap.trace ℂ E (D.adjoint ∘ₗ D) =
      (Module.finrank ℂ U : ℂ) + (Module.finrank ℂ V : ℂ) -
        2 * LinearMap.trace ℂ E (PU ∘ₗ PV) := by
    have hD : D = PU - PV := ContinuousLinearMap.toLinearMap_sub _ _
    rw [hD, hdiff_sa.adjoint_eq, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub,
      hPU_idem, hPV_idem, map_sub, map_sub, map_sub,
      trace_starProjection U, trace_starProjection V, trace_starProjection_comp_comm V U]
    ring
  rw [← h1, h2]
  dsimp only [E]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]

/-- Subspace distance is bounded above by the sum of the two subspace dimensions. -/
theorem subspaceDistFrob_le_finrank_add {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceDistFrob U V ≤ (Module.finrank ℂ U : ℝ) + (Module.finrank ℂ V : ℝ) := by
  rw [subspaceDistFrob_eq_finrank_add_sub_two_mul_trace]
  linarith [re_trace_starProjection_comp_nonneg U V]

/-- When `H ≤ U`, `subspaceDistFrob U H = dim U - dim H`. -/
theorem subspaceDistFrob_of_le {n : ℕ}
    {H U : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hHU : H ≤ U) :
    subspaceDistFrob U H = (Module.finrank ℂ U : ℝ) - (Module.finrank ℂ H : ℝ) := by
  have hcomp : (U.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
      (H.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
      (H.starProjection : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    refine LinearMap.ext fun x ↦ ?_
    exact U.starProjection_eq_self_iff.2 (hHU (H.starProjection_apply_mem x))
  rw [subspaceDistFrob_eq_finrank_add_sub_two_mul_trace, hcomp, trace_starProjection,
    Complex.natCast_re]
  ring

/-- On `TauCeti.finiteGrassmannian ℂ m n`, `subspaceDistFrob U.toEuclidean V.toEuclidean` equals
`2 * chordalDist U V ^ 2`. -/
theorem subspaceDistFrob_toEuclidean_eq {m n : ℕ}
    (U V : TauCeti.finiteGrassmannian ℂ m n) :
    subspaceDistFrob U.toEuclidean V.toEuclidean =
      2 * TauCeti.finiteGrassmannian.chordalDist U V ^ 2 := by
  rw [subspaceDistFrob_def,
    ← TauCeti.finiteGrassmannian.starProjectionMap_def U,
    ← TauCeti.finiteGrassmannian.starProjectionMap_def V]
  linarith [TauCeti.finiteGrassmannian.sq_chordalDist_eq_half_sq_frobenius_starProjectionMap U V]

/-- Rank-1 specialization: for unit vectors `u, v : EuclideanSpace ℂ (Fin n)`, the subspace
distance between the lines `ℂ ∙ u` and `ℂ ∙ v` equals `2 * (1 - ‖⟪u, v⟫_ℂ‖ ^ 2)`. -/
theorem subspaceDistFrob_span_singleton {n : ℕ} {u v : EuclideanSpace ℂ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    subspaceDistFrob (Submodule.span ℂ {u}) (Submodule.span ℂ {v}) =
      2 * (1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  let U := TauCeti.finiteGrassmannian.ofUnitVec u hu
  let V := TauCeti.finiteGrassmannian.ofUnitVec v hv
  have hU : U.toEuclidean = Submodule.span ℂ {u} :=
    TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec u hu
  have hV : V.toEuclidean = Submodule.span ℂ {v} :=
    TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec v hv
  rw [← hU, ← hV, subspaceDistFrob_toEuclidean_eq,
    TauCeti.finiteGrassmannian.chordalDist_ofUnitVec_eq_sqrt_one_sub_sq hu hv]
  have hinner : ‖⟪u, v⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  have hnonneg : 0 ≤ 1 - ‖⟪u, v⟫_ℂ‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hinner)
  rw [Real.sq_sqrt hnonneg]

/-- Minimum subspace distance of a subspace code `C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))`,
defined as the infimum of `subspaceDistFrob U V` over distinct codewords `U ≠ V` in `C`
(and `0` when `C` has fewer than two codewords). -/
def subspaceMinDist {n : ℕ} (C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))) : ℝ :=
  sInf { d | ∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ subspaceDistFrob U V = d }

/-- Definitional formula for `subspaceMinDist`. -/
theorem subspaceMinDist_def {n : ℕ} (C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))) :
    subspaceMinDist C = sInf { d | ∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ subspaceDistFrob U V = d } :=
  (rfl)

/-- Lower bound property: the pairwise distance set of any subspace code is bounded below by `0`. -/
theorem bddBelow_subspaceDistFrob_set {n : ℕ}
    (C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))) :
    BddBelow { d | ∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ subspaceDistFrob U V = d } :=
  ⟨0, fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ subspaceDistFrob_nonneg _ _⟩

/-- Nonnegativity of `subspaceMinDist C`. -/
theorem subspaceMinDist_nonneg {n : ℕ}
    (C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))) :
    0 ≤ subspaceMinDist C := by
  by_cases hC : C.Nontrivial
  · obtain ⟨U, hU, V, hV, hne⟩ := hC
    exact le_csInf ⟨subspaceDistFrob U V, U, hU, V, hV, hne, rfl⟩
      fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ subspaceDistFrob_nonneg _ _
  · have hemp : { d | ∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ subspaceDistFrob U V = d } = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨U, hU, V, hV, hne, -⟩
      exact hC ⟨U, hU, V, hV, hne⟩
    rw [subspaceMinDist_def, hemp, Real.sInf_empty]

/-- Every pair of distinct codewords in `C` has subspace distance at least `subspaceMinDist C`. -/
theorem subspaceMinDist_le {n : ℕ}
    {C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))}
    {U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hU : U ∈ C) (hV : V ∈ C) (hne : U ≠ V) :
    subspaceMinDist C ≤ subspaceDistFrob U V :=
  csInf_le (bddBelow_subspaceDistFrob_set C) ⟨U, hU, V, hV, hne, rfl⟩

/-- If every distinct pair in a nontrivial code `C` has distance at least `a`, then
`a ≤ subspaceMinDist C`. -/
theorem le_subspaceMinDist {n : ℕ}
    {C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))} (hC : C.Nontrivial) {a : ℝ}
    (ha : ∀ U ∈ C, ∀ V ∈ C, U ≠ V → a ≤ subspaceDistFrob U V) :
    a ≤ subspaceMinDist C := by
  obtain ⟨U, hU, V, hV, hne⟩ := hC
  exact le_csInf ⟨subspaceDistFrob U V, U, hU, V, hV, hne, rfl⟩
    fun _ ⟨X, hX, Y, hY, hXY, hd⟩ ↦ hd ▸ ha X hX Y hY hXY

/-- For a finite nontrivial code `C`, `subspaceMinDist C` is attained by a distinct pair in `C`. -/
theorem exists_subspaceDistFrob_eq_subspaceMinDist_of_finite {n : ℕ}
    {C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))}
    (hfin : C.Finite) (hC : C.Nontrivial) :
    ∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ subspaceDistFrob U V = subspaceMinDist C := by
  let S := { d | ∃ U ∈ C, ∃ V ∈ C, U ≠ V ∧ subspaceDistFrob U V = d }
  have hS_fin : S.Finite := by
    have hsub : S ⊆ (fun p : Submodule ℂ (EuclideanSpace ℂ (Fin n)) ×
        Submodule ℂ (EuclideanSpace ℂ (Fin n)) ↦ subspaceDistFrob p.1 p.2) '' (C ×ˢ C) := by
      rintro d ⟨U, hU, V, hV, -, rfl⟩
      exact ⟨(U, V), ⟨hU, hV⟩, rfl⟩
    exact ((hfin.prod hfin).image _).subset hsub
  obtain ⟨U₀, hU₀, V₀, hV₀, hne₀⟩ := hC
  have hS_ne : S.Nonempty := ⟨subspaceDistFrob U₀ V₀, U₀, hU₀, V₀, hV₀, hne₀, rfl⟩
  have hmem : sInf S ∈ S :=
    (Set.Finite.isClosed hS_fin).csInf_mem hS_ne (bddBelow_subspaceDistFrob_set C)
  exact hmem

/-- A finite nontrivial subspace code has strictly positive minimum subspace distance. -/
theorem subspaceMinDist_pos_of_finite {n : ℕ}
    {C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))}
    (hfin : C.Finite) (hC : C.Nontrivial) :
    0 < subspaceMinDist C := by
  obtain ⟨U, -, V, -, hne, hEq⟩ := exists_subspaceDistFrob_eq_subspaceMinDist_of_finite hfin hC
  rw [← hEq]
  exact subspaceDistFrob_pos_iff.2 hne

/-- The minimum distance of a two-element code `{U, V}` with `U ≠ V` is `subspaceDistFrob U V`. -/
theorem subspaceMinDist_pair {n : ℕ}
    {U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hne : U ≠ V) :
    subspaceMinDist ({U, V} : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))) =
      subspaceDistFrob U V := by
  refine le_antisymm (subspaceMinDist_le (by simp) (by simp) hne) ?_
  refine le_subspaceMinDist ⟨U, by simp, V, by simp, hne⟩ fun X hX Y hY hXY ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
  rcases hX with hXU | hXV <;> rcases hY with hYU | hYV
  · exact (hXY (hXU.trans hYU.symm)).elim
  · rw [hXU, hYV]
  · rw [hXV, hYU]
    exact (subspaceDistFrob_comm U V).le
  · exact (hXY (hXV.trans hYV.symm)).elim

end SubspaceDistance

/-! ### 2. Analog Operator Channel and Minimum-Distance Recovery -/

section OperatorChannel

/-- Analog operator channel relation `V = H ⊔ E` with `H ≤ U`, `dim H = min (dim U) k`, and
`E ⊓ U = ⊥`. -/
def IsOpChannelOutput {n : ℕ} (k : ℕ)
    (U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : Prop :=
  H ≤ U ∧ Module.finrank ℂ H = min (Module.finrank ℂ U) k ∧ E ⊓ U = ⊥ ∧ V = H ⊔ E

/-- Definitional characterization of `IsOpChannelOutput`. -/
theorem isOpChannelOutput_iff {n : ℕ} (k : ℕ)
    (U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    IsOpChannelOutput k U V H E ↔
      H ≤ U ∧ Module.finrank ℂ H = min (Module.finrank ℂ U) k ∧ E ⊓ U = ⊥ ∧ V = H ⊔ E :=
  Iff.rfl

/-- Number of insertions/errors `t = dim E` introduced by the analog operator channel. -/
def opErrorCount {n : ℕ} (E : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : ℕ :=
  Module.finrank ℂ E

/-- Definitional formula for `opErrorCount`. -/
theorem opErrorCount_def {n : ℕ} (E : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    opErrorCount E = Module.finrank ℂ E :=
  (rfl)

/-- Corrected erasure count `ρ = dim U - dim H` dropped by the channel operator `H_k`. -/
def opErasureCount {n : ℕ} (U H : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : ℕ :=
  Module.finrank ℂ U - Module.finrank ℂ H

/-- Definitional formula for `opErasureCount`. -/
theorem opErasureCount_def {n : ℕ} (U H : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    opErasureCount U H = Module.finrank ℂ U - Module.finrank ℂ H :=
  (rfl)

/-- Under `IsOpChannelOutput k U V H E`, `opErasureCount U H = dim U - k` (in `ℕ`, hence `0` when
`dim U ≤ k`). -/
theorem opErasureCount_eq_finrank_sub {n : ℕ} {k : ℕ}
    {U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (h : IsOpChannelOutput k U V H E) :
    opErasureCount U H = Module.finrank ℂ U - k := by
  rw [opErasureCount_def, h.2.1]
  omega

/-- Literal erasure expression `dim V - k` from the source paper's channel definition. -/
def opLiteralErasureCount {n : ℕ} (k : ℕ)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : ℤ :=
  (Module.finrank ℂ V : ℤ) - k

/-- Definitional formula for `opLiteralErasureCount`. -/
theorem opLiteralErasureCount_def {n : ℕ} (k : ℕ)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    opLiteralErasureCount k V = (Module.finrank ℂ V : ℤ) - k :=
  (rfl)

/-- Minimum-distance decoding predicate: `U ∈ C` minimizes `subspaceDistFrob V ·` over `C`. -/
def IsMinDistDecoded {n : ℕ} (C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n))))
    (V U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : Prop :=
  U ∈ C ∧ ∀ U' ∈ C, subspaceDistFrob V U ≤ subspaceDistFrob V U'

/-- Definitional characterization of `IsMinDistDecoded`. -/
theorem isMinDistDecoded_iff {n : ℕ} (C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n))))
    (V U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    IsMinDistDecoded C V U ↔ U ∈ C ∧ ∀ U' ∈ C, subspaceDistFrob V U ≤ subspaceDistFrob V U' :=
  Iff.rfl

/-- Orthogonal decomposition of projections onto a direct sum `A ⊔ B` with `A ⟂ B`. -/
private theorem starProjection_sup_of_isOrtho {n : ℕ}
    {A B : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hAB : A ⟂ B) :
    (A ⊔ B).starProjection = A.starProjection + B.starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((A ⊔ B).add_mem (Submodule.mem_sup_left (A.starProjection_apply_mem x))
      (Submodule.mem_sup_right (B.starProjection_apply_mem x))) ?_
  intro w hw
  rw [Submodule.mem_sup] at hw
  rcases hw with ⟨a, ha, b, hb, rfl⟩
  have h1 : ⟪x - (A.starProjection x + B.starProjection x), a⟫_ℂ = 0 := by
    have hxa : ⟪x - A.starProjection x, a⟫_ℂ = 0 := A.starProjection_inner_eq_zero x a ha
    have hBa : ⟪B.starProjection x, a⟫_ℂ = 0 :=
      hAB.symm.inner_eq (B.starProjection_apply_mem x) ha
    calc ⟪x - (A.starProjection x + B.starProjection x), a⟫_ℂ
        = ⟪(x - A.starProjection x) - B.starProjection x, a⟫_ℂ := by
            congr 1; abel
      _ = ⟪x - A.starProjection x, a⟫_ℂ - ⟪B.starProjection x, a⟫_ℂ := inner_sub_left _ _ _
      _ = 0 := by rw [hxa, hBa, sub_zero]
  have h2 : ⟪x - (A.starProjection x + B.starProjection x), b⟫_ℂ = 0 := by
    have hxb : ⟪x - B.starProjection x, b⟫_ℂ = 0 := B.starProjection_inner_eq_zero x b hb
    have hAb : ⟪A.starProjection x, b⟫_ℂ = 0 := hAB.inner_eq (A.starProjection_apply_mem x) hb
    calc ⟪x - (A.starProjection x + B.starProjection x), b⟫_ℂ
        = ⟪(x - B.starProjection x) - A.starProjection x, b⟫_ℂ := by
            congr 1; abel
      _ = ⟪x - B.starProjection x, b⟫_ℂ - ⟪A.starProjection x, b⟫_ℂ := inner_sub_left _ _ _
      _ = 0 := by rw [hxb, hAb, sub_zero]
  rw [add_apply, inner_add_right, h1, h2, add_zero]

/-- Dimension decomposition under `IsOpChannelOutput k U V H E`: `dim V = dim H + dim E`. -/
theorem IsOpChannelOutput.finrank_eq {n : ℕ} {k : ℕ}
    {U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (h : IsOpChannelOutput k U V H E) :
    Module.finrank ℂ V = Module.finrank ℂ H + Module.finrank ℂ E := by
  rcases h with ⟨hHU, -, hEU, rfl⟩
  have hHE : H ⊓ E = ⊥ := le_bot_iff.1 ((inf_le_inf_right E hHU).trans (by
    rw [inf_comm, hEU]))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq H E
  rw [hHE, finrank_bot, add_zero] at hdim
  exact hdim

/-- Helper: when `H ≤ V`, `V` splits orthogonally as `H ⊔ (Hᗮ ⊓ V)` with `P_V = P_H + P_{Hᗮ ⊓ V}`
and `dim (Hᗮ ⊓ V) = dim V - dim H`. -/
private theorem orthogonal_split_of_le {n : ℕ}
    {H V : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hHV : H ≤ V) :
    H ⊔ (Hᗮ ⊓ V) = V ∧
      V.starProjection = H.starProjection + (Hᗮ ⊓ V).starProjection ∧
      Module.finrank ℂ ↥(Hᗮ ⊓ V) + Module.finrank ℂ H = Module.finrank ℂ V := by
  have hsup : H ⊔ (Hᗮ ⊓ V) = V := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hHV
  have hortho : H ⟂ (Hᗮ ⊓ V) := Submodule.IsOrtho.symm inf_le_left
  have hproj : V.starProjection = H.starProjection + (Hᗮ ⊓ V).starProjection := by
    conv_lhs => rw [← hsup]
    exact starProjection_sup_of_isOrtho hortho
  have hdim : Module.finrank ℂ ↥(Hᗮ ⊓ V) + Module.finrank ℂ H = Module.finrank ℂ V := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal hHV
    omega
  exact ⟨hsup, hproj, hdim⟩

/-- Channel distortion upper bound: if `V` is an output of the analog operator channel on input `U`
with `H` and `E`, then `subspaceDistFrob U V ≤ opErasureCount U H + opErrorCount E`. -/
theorem subspaceDistFrob_le_opErasureCount_add_opErrorCount {n : ℕ} {k : ℕ}
    {U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (h : IsOpChannelOutput k U V H E) :
    subspaceDistFrob U V ≤ (opErasureCount U H + opErrorCount E : ℝ) := by
  set E_amb := EuclideanSpace ℂ (Fin n)
  have hHV : H ≤ V := h.2.2.2 ▸ le_sup_left
  obtain ⟨-, hprojV, hdimK⟩ := orthogonal_split_of_le hHV
  set K : Submodule ℂ E_amb := Hᗮ ⊓ V
  have hdimV : Module.finrank ℂ V = Module.finrank ℂ H + Module.finrank ℂ E := h.finrank_eq
  have hdimK' : Module.finrank ℂ K + Module.finrank ℂ H = Module.finrank ℂ V := hdimK
  have hdimK_eq : Module.finrank ℂ K = Module.finrank ℂ E := by omega
  have hPUH : (U.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ (H.starProjection : E_amb →ₗ[ℂ] E_amb) =
      (H.starProjection : E_amb →ₗ[ℂ] E_amb) := by
    refine LinearMap.ext fun x ↦ ?_
    exact U.starProjection_eq_self_iff.2 (h.1 (H.starProjection_apply_mem x))
  have htrV : (LinearMap.trace ℂ E_amb
      ((U.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
        (V.starProjection : E_amb →ₗ[ℂ] E_amb))).re =
      (Module.finrank ℂ H : ℝ) +
        (LinearMap.trace ℂ E_amb
          ((U.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
            (K.starProjection : E_amb →ₗ[ℂ] E_amb))).re := by
    have hPV : (V.starProjection : E_amb →ₗ[ℂ] E_amb) =
        (H.starProjection : E_amb →ₗ[ℂ] E_amb) + (K.starProjection : E_amb →ₗ[ℂ] E_amb) := by
      rw [hprojV, ContinuousLinearMap.toLinearMap_add]
    rw [hPV, LinearMap.comp_add, map_add, hPUH, trace_starProjection, Complex.add_re,
      Complex.natCast_re]
  have hHU_dim : Module.finrank ℂ H ≤ Module.finrank ℂ U := Submodule.finrank_mono h.1
  have hrho : (opErasureCount U H : ℝ) = (Module.finrank ℂ U : ℝ) - (Module.finrank ℂ H : ℝ) := by
    rw [opErasureCount_def, Nat.cast_sub hHU_dim]
  rw [subspaceDistFrob_eq_finrank_add_sub_two_mul_trace, htrV, hdimV, Nat.cast_add, hrho,
    opErrorCount_def]
  linarith [re_trace_starProjection_comp_nonneg U K]

/-- Reverse channel distortion bound: for any competing subspace `U'`,
`subspaceDistFrob U U' - (opErasureCount U H + opErrorCount E) ≤ subspaceDistFrob U' V`. -/
theorem subspaceDistFrob_sub_le_subspaceDistFrob {n : ℕ} {k : ℕ}
    {U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (h : IsOpChannelOutput k U V H E)
    (U' : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceDistFrob U U' - (opErasureCount U H + opErrorCount E : ℝ) ≤
      subspaceDistFrob U' V := by
  set E_amb := EuclideanSpace ℂ (Fin n)
  have hHV : H ≤ V := h.2.2.2 ▸ le_sup_left
  obtain ⟨-, hprojV, hdimK⟩ := orthogonal_split_of_le hHV
  obtain ⟨-, hprojU, hdimR⟩ := orthogonal_split_of_le h.1
  set K : Submodule ℂ E_amb := Hᗮ ⊓ V
  set R : Submodule ℂ E_amb := Hᗮ ⊓ U
  have hdimV : Module.finrank ℂ V = Module.finrank ℂ H + Module.finrank ℂ E := h.finrank_eq
  have hdimK' : Module.finrank ℂ K + Module.finrank ℂ H = Module.finrank ℂ V := hdimK
  have hdimK_eq : Module.finrank ℂ K = Module.finrank ℂ E := by omega
  have hHU_dim : Module.finrank ℂ H ≤ Module.finrank ℂ U := Submodule.finrank_mono h.1
  have hdimR' : Module.finrank ℂ R + Module.finrank ℂ H = Module.finrank ℂ U := hdimR
  have hdimR_eq : Module.finrank ℂ R = opErasureCount U H := by
    rw [opErasureCount_def]; omega
  have hPU_split : (U.starProjection : E_amb →ₗ[ℂ] E_amb) =
      (H.starProjection : E_amb →ₗ[ℂ] E_amb) + (R.starProjection : E_amb →ₗ[ℂ] E_amb) := by
    rw [hprojU, ContinuousLinearMap.toLinearMap_add]
  have hPV_split : (V.starProjection : E_amb →ₗ[ℂ] E_amb) =
      (H.starProjection : E_amb →ₗ[ℂ] E_amb) + (K.starProjection : E_amb →ₗ[ℂ] E_amb) := by
    rw [hprojV, ContinuousLinearMap.toLinearMap_add]
  have htrUU' : (LinearMap.trace ℂ E_amb
      ((U.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
        (U'.starProjection : E_amb →ₗ[ℂ] E_amb))).re =
      (LinearMap.trace ℂ E_amb
        ((U'.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
          (H.starProjection : E_amb →ₗ[ℂ] E_amb))).re +
      (LinearMap.trace ℂ E_amb
        ((R.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
          (U'.starProjection : E_amb →ₗ[ℂ] E_amb))).re := by
    rw [hPU_split, LinearMap.add_comp, map_add, Complex.add_re,
      trace_starProjection_comp_comm H U']
  have htrU'V : (LinearMap.trace ℂ E_amb
      ((U'.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
        (V.starProjection : E_amb →ₗ[ℂ] E_amb))).re =
      (LinearMap.trace ℂ E_amb
        ((U'.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
          (H.starProjection : E_amb →ₗ[ℂ] E_amb))).re +
      (LinearMap.trace ℂ E_amb
        ((U'.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
          (K.starProjection : E_amb →ₗ[ℂ] E_amb))).re := by
    rw [hPV_split, LinearMap.comp_add, map_add, Complex.add_re]
  rw [subspaceDistFrob_eq_finrank_add_sub_two_mul_trace U U',
    subspaceDistFrob_eq_finrank_add_sub_two_mul_trace U' V,
    htrUU', htrU'V, hdimV, Nat.cast_add,
    opErasureCount_def, Nat.cast_sub hHU_dim, opErrorCount_def]
  have hK_ub : (LinearMap.trace ℂ E_amb
      ((U'.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
        (K.starProjection : E_amb →ₗ[ℂ] E_amb))).re ≤ (Module.finrank ℂ E : ℝ) := by
    dsimp only [E_amb]
    exact (re_trace_starProjection_comp_le_right U' K).trans_eq (by exact_mod_cast hdimK_eq)
  have hR_lb : 0 ≤ (LinearMap.trace ℂ E_amb
      ((R.starProjection : E_amb →ₗ[ℂ] E_amb) ∘ₗ
        (U'.starProjection : E_amb →ₗ[ℂ] E_amb))).re :=
    re_trace_starProjection_comp_nonneg R U'
  linarith

/-- Pairwise minimum-distance recovery: if `2 * (ρ + t) < subspaceDistFrob U U'`, then `V` is
strictly closer to `U` than to `U'`. -/
theorem mdd_recovers_of_two_mul_add_lt_subspaceDistFrob {n : ℕ} {k : ℕ}
    {U V H E U' : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (h : IsOpChannelOutput k U V H E)
    (hlt : 2 * ((opErasureCount U H + opErrorCount E : ℕ) : ℝ) < subspaceDistFrob U U') :
    subspaceDistFrob U V < subspaceDistFrob U' V := by
  have h1 := subspaceDistFrob_le_opErasureCount_add_opErrorCount h
  have h2 := subspaceDistFrob_sub_le_subspaceDistFrob h U'
  rw [Nat.cast_add] at hlt
  linarith

/-- Minimum-distance recovery for an analog subspace code `C`: if `U ∈ C` is transmitted over the
operator channel `(k, H, E)` producing `V`, and `2 * (ρ + t) < subspaceMinDist C` (with the
corrected erasure count `ρ = dim U - dim H` and error count `t = dim E`), then every distinct
codeword `U' ∈ C` is strictly farther from `V` than `U` is. -/
theorem mdd_recovers_of_two_mul_add_lt_subspaceMinDist {n : ℕ} {k : ℕ}
    {C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))}
    {U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hU : U ∈ C) (h : IsOpChannelOutput k U V H E)
    (hlt : 2 * ((opErasureCount U H + opErrorCount E : ℕ) : ℝ) < subspaceMinDist C) :
    ∀ U' ∈ C, U' ≠ U → subspaceDistFrob U V < subspaceDistFrob U' V := by
  intro U' hU' hne
  exact mdd_recovers_of_two_mul_add_lt_subspaceDistFrob h
    (hlt.trans_le (subspaceMinDist_le hU hU' hne.symm))

/-- Minimum-distance recovery framed via `IsMinDistDecoded`: under
`2 * (ρ + t) < subspaceMinDist C`, `U` is the unique minimum-distance codeword for `V` in `C`. -/
theorem mdd_unique_recovery_of_two_mul_add_lt_subspaceMinDist {n : ℕ} {k : ℕ}
    {C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))}
    {U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hU : U ∈ C) (h : IsOpChannelOutput k U V H E)
    (hlt : 2 * ((opErasureCount U H + opErrorCount E : ℕ) : ℝ) < subspaceMinDist C) :
    IsMinDistDecoded C V U ∧ ∀ U', IsMinDistDecoded C V U' → U' = U := by
  have hstrict := mdd_recovers_of_two_mul_add_lt_subspaceMinDist hU h hlt
  refine ⟨⟨hU, fun U' hU' ↦ ?_⟩, fun U' hdec ↦ ?_⟩
  · by_cases hne : U' = U
    · subst hne; exact le_rfl
    · rw [subspaceDistFrob_comm V U, subspaceDistFrob_comm V U']
      exact (hstrict U' hU' hne).le
  · by_contra hne
    have hlt' := hstrict U' hdec.1 hne
    have hle := hdec.2 U hU
    rw [subspaceDistFrob_comm V U', subspaceDistFrob_comm V U] at hle
    exact hlt'.not_ge hle

/-- Floor corollary: an analog subspace code can recover from `ρ + t ≤ ⌊(d_min - 1) / 2⌋` errors
and erasures. -/
theorem mdd_recovers_of_add_le_floor {n : ℕ} {k : ℕ}
    {C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin n)))}
    {U V H E : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (hU : U ∈ C) (h : IsOpChannelOutput k U V H E)
    (hle : ((opErasureCount U H + opErrorCount E : ℕ) : ℤ) ≤
      ⌊(subspaceMinDist C - 1) / 2⌋) :
    ∀ U' ∈ C, U' ≠ U → subspaceDistFrob U V < subspaceDistFrob U' V := by
  have hreal : ((opErasureCount U H + opErrorCount E : ℕ) : ℝ) ≤ (subspaceMinDist C - 1) / 2 := by
    have h1 : (((opErasureCount U H + opErrorCount E : ℕ) : ℤ) : ℝ) ≤
        (⌊(subspaceMinDist C - 1) / 2⌋ : ℝ) := Int.cast_le.2 hle
    simpa only [Int.cast_natCast] using h1.trans (Int.floor_le _)
  exact mdd_recovers_of_two_mul_add_lt_subspaceMinDist hU h (by linarith)

end OperatorChannel

/-! ### 3. Basis-Projection Helpers and Non-Vacuity / Errata Counterexamples -/

section Counterexamples

/-- Literal chordal formula from the source's `\label{def:chordal}` evaluated on chosen orthonormal
families `u, v : Fin m → EuclideanSpace ℂ (Fin n)`. -/
def literalChordalFormula {n m : ℕ}
    (u v : Fin m → EuclideanSpace ℂ (Fin n)) : ℝ :=
  √(∑ i : Fin m, Real.sin (Real.arccos ‖⟪u i, v i⟫_ℂ‖) ^ 2)

/-- Definitional formula for `literalChordalFormula`. -/
theorem literalChordalFormula_def {n m : ℕ}
    (u v : Fin m → EuclideanSpace ℂ (Fin n)) :
    literalChordalFormula u v =
      √(∑ i : Fin m, Real.sin (Real.arccos ‖⟪u i, v i⟫_ℂ‖) ^ 2) :=
  (rfl)

/-- Helper: orthogonal projection onto the span of a subset of the standard basis `e i` sends
`e j` to `e j` if `j ∈ s` and `0` if `j ∉ s`. -/
private theorem starProjection_span_single_apply {n : ℕ} (s : Finset (Fin n)) (j : Fin n) :
    Submodule.starProjection
        (Submodule.span ℂ ((fun i : Fin n ↦ EuclideanSpace.single i (1 : ℂ)) '' (s : Set (Fin n))))
        (EuclideanSpace.single j (1 : ℂ)) =
      if j ∈ s then EuclideanSpace.single j (1 : ℂ) else 0 := by
  let e : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  let S := Submodule.span ℂ (e '' (s : Set (Fin n)))
  change S.starProjection (e j) = if j ∈ s then e j else 0
  split_ifs with hj
  · exact S.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rw [S.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hu
    rcases hu with ⟨c, rfl⟩
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [e, inner_smul_left, EuclideanSpace.inner_single_left, hij]

/-- Helper: the standard vectors `e i` indexed by a subset `s : Finset (Fin n)` span a subspace
of dimension `s.card`. -/
private theorem finrank_span_single {n : ℕ} (s : Finset (Fin n)) :
    Module.finrank ℂ
        (Submodule.span ℂ
          ((fun i : Fin n ↦ EuclideanSpace.single i (1 : ℂ)) '' (s : Set (Fin n)))) =
      s.card := by
  let e : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  have hon : Orthonormal ℂ (fun i : s ↦ e i.1) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n)).comp _ Subtype.val_injective
  have hrange : Set.range (fun i : s ↦ e i.1) = e '' (s : Set (Fin n)) := by
    ext x
    simp [e]
  rw [← hrange, finrank_span_eq_card hon.linearIndependent, Fintype.card_coe]

/-- Helper: compute `subspaceDistFrob` between two coordinate-spanned subspaces `span (e '' s)` and
`span (e '' t)` as the cardinality of their symmetric difference `(s \ t ∪ t \ s).card`. -/
private theorem subspaceDistFrob_span_single {n : ℕ} (s t : Finset (Fin n)) :
    subspaceDistFrob
        (Submodule.span ℂ
          ((fun i : Fin n ↦ EuclideanSpace.single i (1 : ℂ)) '' (s : Set (Fin n))))
        (Submodule.span ℂ
          ((fun i : Fin n ↦ EuclideanSpace.single i (1 : ℂ)) '' (t : Set (Fin n)))) =
      ∑ j : Fin n, if (j ∈ s ↔ j ∈ t) then (0 : ℝ) else 1 := by
  let e : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  rw [subspaceDistFrob_def, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : b j = e j := EuclideanSpace.basisFun_apply (Fin n) ℂ j
  rw [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply, hbj]
  change ‖Submodule.starProjection (Submodule.span ℂ (e '' (s : Set (Fin n)))) (e j) -
      Submodule.starProjection (Submodule.span ℂ (e '' (t : Set (Fin n)))) (e j)‖ ^ 2 = _
  rw [starProjection_span_single_apply s j, starProjection_span_single_apply t j]
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht]

/-- Non-vacuity witness for `mdd_recovers_of_two_mul_add_lt_subspaceMinDist` with positive erasure
count (`ρ = 1`) and positive error count (`t = 1`). -/
theorem opChannel_nonvacuous_recovery_witness :
    let e : Fin 6 → EuclideanSpace ℂ (Fin 6) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
    let U₁ := Submodule.span ℂ (e '' ({0, 1, 2} : Set (Fin 6)))
    let U₂ := Submodule.span ℂ (e '' ({3, 4, 5} : Set (Fin 6)))
    let H := Submodule.span ℂ (e '' ({0, 1} : Set (Fin 6)))
    let E := Submodule.span ℂ (e '' ({3} : Set (Fin 6)))
    let V := H ⊔ E
    IsOpChannelOutput 2 U₁ V H E ∧
      opErasureCount U₁ H = 1 ∧ opErrorCount E = 1 ∧
      subspaceMinDist {U₁, U₂} = 6 ∧
      2 * ((opErasureCount U₁ H + opErrorCount E : ℕ) : ℝ) < subspaceMinDist {U₁, U₂} ∧
      subspaceDistFrob U₁ V < subspaceDistFrob U₂ V := by
  intro e U₁ U₂ H E V
  have hU₁ : U₁ = Submodule.span ℂ (e '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))) := by
    simp [U₁]
  have hU₂ : U₂ = Submodule.span ℂ (e '' (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6))) := by
    simp [U₂]
  have hH : H = Submodule.span ℂ (e '' (({0, 1} : Finset (Fin 6)) : Set (Fin 6))) := by
    simp [H]
  have hE : E = Submodule.span ℂ (e '' (({3} : Finset (Fin 6)) : Set (Fin 6))) := by
    simp [E]
  have hdimU₁ : Module.finrank ℂ U₁ = 3 := by rw [hU₁, finrank_span_single]; decide
  have hdimH : Module.finrank ℂ H = 2 := by rw [hH, finrank_span_single]; decide
  have hdimE : Module.finrank ℂ E = 1 := by rw [hE, finrank_span_single]; decide
  have hHU₁ : H ≤ U₁ := Submodule.span_mono (Set.image_mono fun x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp)
  have hEU₁ : E ⊓ U₁ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxE, hxU₁⟩
    rw [SetLike.mem_coe, hE, Submodule.mem_span_image_finset_iff_exists_fun'] at hxE
    rw [SetLike.mem_coe, hU₁, Submodule.mem_span_image_finset_iff_exists_fun'] at hxU₁
    rcases hxE with ⟨c, rfl⟩
    rcases hxU₁ with ⟨d, hd⟩
    have hcoord := congrArg (fun z : EuclideanSpace ℂ (Fin 6) ↦ ⟪e 3, z⟫_ℂ) hd
    have hLHS : ⟪e 3, ∑ i ∈ ({0, 1, 2} : Finset (Fin 6)), d i • e i⟫_ℂ = 0 := by
      simp [e, EuclideanSpace.inner_single_left]
    have hRHS : ⟪e 3, ∑ i ∈ ({3} : Finset (Fin 6)), c i • e i⟫_ℂ = c 3 := by
      simp [e, EuclideanSpace.inner_single_left]
    have hc3 : c 3 = 0 := hRHS.symm.trans (hcoord.symm.trans hLHS)
    simp [hc3]
  have hchan : IsOpChannelOutput 2 U₁ V H E := ⟨hHU₁, by omega, hEU₁, rfl⟩
  have hne : U₁ ≠ U₂ := by
    intro hEq
    have he0 : e 0 ∈ U₁ := Submodule.subset_span ⟨0, by simp, rfl⟩
    rw [hEq, hU₂, Submodule.mem_span_image_finset_iff_exists_fun'] at he0
    rcases he0 with ⟨d, hd⟩
    have hcoord := congrArg (fun z : EuclideanSpace ℂ (Fin 6) ↦ ⟪e 0, z⟫_ℂ) hd
    simp [e, EuclideanSpace.inner_single_left] at hcoord
  have hd12 : subspaceDistFrob U₁ U₂ = 6 := by
    rw [hU₁, hU₂, subspaceDistFrob_span_single]
    norm_num [Fin.sum_univ_six]
  have hmin : subspaceMinDist {U₁, U₂} = 6 := by
    rw [subspaceMinDist_pair hne, hd12]
  have hρ : opErasureCount U₁ H = 1 := by rw [opErasureCount_def, hdimU₁, hdimH]
  have ht : opErrorCount E = 1 := by rw [opErrorCount_def, hdimE]
  have hlt : 2 * ((opErasureCount U₁ H + opErrorCount E : ℕ) : ℝ) < subspaceMinDist {U₁, U₂} := by
    rw [hρ, ht, hmin]; norm_num
  refine ⟨hchan, hρ, ht, hmin, hlt, ?_⟩
  exact mdd_recovers_of_two_mul_add_lt_subspaceMinDist (by simp) hchan hlt U₂ (by simp) hne.symm

/-- Counterexample for `\label{def:chordal}`: on `U = V = ⊤ ≤ EuclideanSpace ℂ (Fin 2)` with the
standard orthonormal basis `(e 0, e 1)` and swapped orthonormal basis `(e 1, e 0)`, the literal
formula evaluates to `√2 ≠ 0`, whereas `subspaceDistFrob ⊤ ⊤ = 0` and
`TauCeti.finiteGrassmannian.chordalDist W W = 0`. -/
theorem chordalDist_basis_dependent_counterexample :
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1]
    Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range u) = ⊤ ∧ Submodule.span ℂ (Set.range v) = ⊤ ∧
      literalChordalFormula u v = √2 ∧ literalChordalFormula u v ≠ 0 ∧
      subspaceDistFrob (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ⊤ = 0 ∧
      ∀ W : TauCeti.finiteGrassmannian ℂ 2 2, TauCeti.finiteGrassmannian.chordalDist W W = 0 := by
  intro u v
  have hsingle := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have hu_eq : u = fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℂ) := by
    ext i; fin_cases i <;> rfl
  have hv_eq : v = fun i : Fin 2 ↦ EuclideanSpace.single (Equiv.swap (0 : Fin 2) 1 i) (1 : ℂ) := by
    ext i; fin_cases i <;> rfl
  have hu : Orthonormal ℂ u := by rw [hu_eq]; exact hsingle
  have hv : Orthonormal ℂ v := by
    rw [hv_eq]; exact hsingle.comp _ (Equiv.injective _)
  have hspan_u : Submodule.span ℂ (Set.range u) = ⊤ := by
    rw [hu_eq]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hsingle.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  have hspan_v : Submodule.span ℂ (Set.range v) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  have h0 : ⟪u 0, v 0⟫_ℂ = 0 := by
    simp [u, v, EuclideanSpace.inner_single_left]
  have h1 : ⟪u 1, v 1⟫_ℂ = 0 := by
    simp [u, v, EuclideanSpace.inner_single_left]
  have hform : literalChordalFormula u v = √2 := by
    rw [literalChordalFormula_def, Fin.sum_univ_two, h0, h1, norm_zero, Real.arccos_zero,
      Real.sin_pi_div_two]
    norm_num
  have hne0 : literalChordalFormula u v ≠ 0 := by
    rw [hform]
    exact ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  exact ⟨hu, hv, hspan_u, hspan_v, hform, hne0, subspaceDistFrob_self ⊤,
    fun W ↦ TauCeti.finiteGrassmannian.chordalDist_self W⟩

/-- Counterexample for `\label{def:channel}` / `\label{thm:1}` (mixed-dimension code): on
`EuclideanSpace ℂ (Fin 2)` with `C = {⊤, span {e 1}}`, `k = 1`, `U = ⊤`, `H = V = span {e 1}`,
`E = ⊥`, we have `opLiteralErasureCount 1 V = 0`, `opErrorCount E = 0`,
`subspaceMinDist C = 1`, and `2 * (0 + 0) < 1`, yet `span {e 1}` is strictly closer to `V` than
`U` is (`0 < 1`), so minimum-distance decoding returns `span {e 1} ≠ U`. -/
theorem opChannel_literal_rho_counterexample :
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
    let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ⊤
    let U' : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e 1}
    let C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin 2))) := {U, U'}
    let H := U'
    let V := U'
    let E : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ⊥
    U' ≠ U ∧
      IsOpChannelOutput 1 U V H E ∧
      opLiteralErasureCount 1 V = 0 ∧
      opErrorCount E = 0 ∧
      subspaceMinDist C = 1 ∧
      2 * ((opLiteralErasureCount 1 V + (opErrorCount E : ℤ) : ℤ) : ℝ) < subspaceMinDist C ∧
      subspaceDistFrob U' V = 0 ∧
      subspaceDistFrob U V = 1 ∧
      subspaceDistFrob U' V < subspaceDistFrob U V ∧
      IsMinDistDecoded C V U' ∧ ¬ IsMinDistDecoded C V U := by
  intro e U U' C H V E
  have he1 : e 1 ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) h
    simp [e] at h1
  have hdimU : Module.finrank ℂ U = 2 := by
    rw [show U = ⊤ from rfl, finrank_top, finrank_euclideanSpace_fin]
  have hdimU' : Module.finrank ℂ U' = 1 := finrank_span_singleton he1
  have hne : U' ≠ U := by
    intro hEq
    have hfin := congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) ↦ Module.finrank ℂ S) hEq
    rw [hdimU', hdimU] at hfin
    omega
  have hchan : IsOpChannelOutput 1 U V H E :=
    ⟨le_top, by dsimp only [H]; rw [hdimU', hdimU]; decide, by simp [E], by simp [V, H, E]⟩
  have hlit : opLiteralErasureCount 1 V = 0 := by
    rw [opLiteralErasureCount_def]
    dsimp only [V]
    rw [hdimU']
    norm_num
  have herr : opErrorCount E = 0 := by simp [opErrorCount_def, E]
  have hdistUV : subspaceDistFrob U V = 1 := by
    have hle : V ≤ U := le_top
    rw [subspaceDistFrob_of_le hle, hdimU]
    dsimp only [V]
    rw [hdimU']
    norm_num
  have hmin : subspaceMinDist C = 1 := by
    rw [subspaceMinDist_pair hne.symm, hdistUV]
  have hlt : 2 * ((opLiteralErasureCount 1 V + (opErrorCount E : ℤ) : ℤ) : ℝ) <
      subspaceMinDist C := by
    rw [hlit, herr, hmin]; norm_num
  have hdistU'V : subspaceDistFrob U' V = 0 := subspaceDistFrob_self U'
  have hdecU' : IsMinDistDecoded C V U' := by
    refine ⟨by simp [C], fun X hX ↦ ?_⟩
    rw [hdistU'V]
    exact subspaceDistFrob_nonneg V X
  have hndecU : ¬ IsMinDistDecoded C V U := by
    intro hdec
    have hle := hdec.2 U' (by simp [C])
    rw [subspaceDistFrob_comm V U, hdistUV, subspaceDistFrob_comm V U', hdistU'V] at hle
    norm_num at hle
  exact ⟨hne, hchan, hlit, herr, hmin, hlt, hdistU'V, hdistUV, by linarith, hdecU', hndecU⟩

/-- Constant-dimension counterexample for `\label{def:channel}` / `\label{thm:1}` in
`finiteGrassmannian ℂ 3 4`: with `U₁ = span {e 0, e 1, e 2}`, `U₂ = span {e 1, e 2, e 3}`, `k = 2`,
`H = V = span {e 1, e 2}`, `E = ⊥`, we have `opLiteralErasureCount 2 V = 0`, `opErrorCount E = 0`,
`subspaceMinDist {U₁, U₂} = 2`, and `2 * (0 + 0) < 2`, yet `subspaceDistFrob U₂ V =
subspaceDistFrob U₁ V = 1`, so minimum-distance decoding does not uniquely recover `U₁`. -/
theorem opChannel_literal_rho_constDim_counterexample :
    let e : Fin 4 → EuclideanSpace ℂ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
    let U₁ := Submodule.span ℂ ({e 0, e 1, e 2} : Set (EuclideanSpace ℂ (Fin 4)))
    let U₂ := Submodule.span ℂ ({e 1, e 2, e 3} : Set (EuclideanSpace ℂ (Fin 4)))
    let C : Set (Submodule ℂ (EuclideanSpace ℂ (Fin 4))) := {U₁, U₂}
    let H := Submodule.span ℂ ({e 1, e 2} : Set (EuclideanSpace ℂ (Fin 4)))
    let V := H
    let E : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := ⊥
    (∃ G₁ G₂ : TauCeti.finiteGrassmannian ℂ 3 4, G₁.toEuclidean = U₁ ∧ G₂.toEuclidean = U₂) ∧
      U₁ ≠ U₂ ∧
      IsOpChannelOutput 2 U₁ V H E ∧
      opLiteralErasureCount 2 V = 0 ∧
      opErrorCount E = 0 ∧
      subspaceMinDist C = 2 ∧
      2 * ((opLiteralErasureCount 2 V + (opErrorCount E : ℤ) : ℤ) : ℝ) < subspaceMinDist C ∧
      subspaceDistFrob U₁ V = 1 ∧
      subspaceDistFrob U₂ V = 1 ∧
      IsMinDistDecoded C V U₁ ∧ IsMinDistDecoded C V U₂ := by
  intro e U₁ U₂ C H V E
  have hU₁ : U₁ = Submodule.span ℂ (e '' (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))) := by
    ext x; simp [U₁, Set.image_insert_eq, Set.image_singleton]
  have hU₂ : U₂ = Submodule.span ℂ (e '' (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))) := by
    ext x; simp [U₂, Set.image_insert_eq, Set.image_singleton]
  have hH : H = Submodule.span ℂ (e '' (({1, 2} : Finset (Fin 4)) : Set (Fin 4))) := by
    ext x; simp [H, Set.image_insert_eq, Set.image_singleton]
  have hdimU₁ : Module.finrank ℂ U₁ = 3 := by rw [hU₁, finrank_span_single]; decide
  have hdimU₂ : Module.finrank ℂ U₂ = 3 := by rw [hU₂, finrank_span_single]; decide
  have hdimH : Module.finrank ℂ H = 2 := by rw [hH, finrank_span_single]; decide
  let G₁ : TauCeti.finiteGrassmannian ℂ 3 4 :=
    ⟨U₁.comap (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).symm.toLinearMap, by
      rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
      exact ((WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).finrank_map_eq _).trans hdimU₁⟩
  let G₂ : TauCeti.finiteGrassmannian ℂ 3 4 :=
    ⟨U₂.comap (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).symm.toLinearMap, by
      rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
      exact ((WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).finrank_map_eq _).trans hdimU₂⟩
  have hG₁ : G₁.toEuclidean = U₁ := by
    ext x; rw [TauCeti.finiteGrassmannian.mem_toEuclidean]; exact Iff.rfl
  have hG₂ : G₂.toEuclidean = U₂ := by
    ext x; rw [TauCeti.finiteGrassmannian.mem_toEuclidean]; exact Iff.rfl
  have hne : U₁ ≠ U₂ := by
    intro hEq
    have he0 : e 0 ∈ U₁ := Submodule.subset_span (by simp)
    rw [hEq, hU₂, Submodule.mem_span_image_finset_iff_exists_fun'] at he0
    rcases he0 with ⟨d, hd⟩
    have hcoord := congrArg (fun z : EuclideanSpace ℂ (Fin 4) ↦ ⟪e 0, z⟫_ℂ) hd
    simp [e, EuclideanSpace.inner_single_left] at hcoord
  have hHU₁ : H ≤ U₁ := Submodule.span_mono fun x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hchan : IsOpChannelOutput 2 U₁ V H E :=
    ⟨hHU₁, by rw [hdimH, hdimU₁]; decide, by simp [E], by simp [V, H, E]⟩
  have hlit : opLiteralErasureCount 2 V = 0 := by
    rw [opLiteralErasureCount_def]
    dsimp only [V]
    rw [hdimH]
    norm_num
  have herr : opErrorCount E = 0 := by simp [opErrorCount_def, E]
  have hd12 : subspaceDistFrob U₁ U₂ = 2 := by
    rw [hU₁, hU₂, subspaceDistFrob_span_single]
    norm_num [Fin.sum_univ_four]
  have hmin : subspaceMinDist C = 2 := by
    rw [subspaceMinDist_pair hne, hd12]
  have hlt : 2 * ((opLiteralErasureCount 2 V + (opErrorCount E : ℤ) : ℤ) : ℝ) <
      subspaceMinDist C := by
    rw [hlit, herr, hmin]; norm_num
  have hd1V : subspaceDistFrob U₁ V = 1 := by
    rw [hU₁, show V = H from rfl, hH, subspaceDistFrob_span_single]
    norm_num [Fin.sum_univ_four]
  have hd2V : subspaceDistFrob U₂ V = 1 := by
    rw [hU₂, show V = H from rfl, hH, subspaceDistFrob_span_single]
    norm_num [Fin.sum_univ_four]
  have hdec1 : IsMinDistDecoded C V U₁ := by
    refine ⟨by simp [C], fun X hX ↦ ?_⟩
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl
    · exact le_rfl
    · rw [subspaceDistFrob_comm V U₁, subspaceDistFrob_comm V U₂, hd1V, hd2V]
  have hdec2 : IsMinDistDecoded C V U₂ := by
    refine ⟨by simp [C], fun X hX ↦ ?_⟩
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl
    · rw [subspaceDistFrob_comm V U₂, subspaceDistFrob_comm V U₁, hd2V, hd1V]
    · exact le_rfl
  exact ⟨⟨G₁, G₂, hG₁, hG₂⟩, hne, hchan, hlit, herr, hmin, hlt, hd1V, hd2V, hdec1, hdec2⟩

end Counterexamples

end

end Papers.arxiv_2407_03606
