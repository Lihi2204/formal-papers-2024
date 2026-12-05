module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SemiSymmetricNonmetric

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Canonical Semi-Symmetric Non-Metric Connections and Ambient Curvature in $\mathbb{R}^3$

Ambient connection and curvature foundations in `EuclideanSpace ℝ (Fin 3)` with a canonical
semi-symmetric non-metric (snm) connection under standard Lean axioms:

1. **Canonical snm-connections on $\mathbb{R}^3$**: constant fields `constFieldEuclid3`,
   `canonicalSnmConnection`, `IsCanonicalSnmConnection`, non-metricity, nonzero torsion, and
   coordinate unit vectors `euclid3UnitX`, `euclid3UnitY`, `euclid3UnitZ`.
2. **Ambient curvature**: curvature tensor, symmetrized and plane sectional curvatures,
   basepoint constancy, $0 \le \widetilde{K}(P_0) \le 1/2$, perpendicular ($0$) and parallel
   ($1/2$) characterizations, and `snmScalarCurvature3` ($\rho = 1$).

## Main declarations

* Canonical connections & coordinate generators: `constFieldEuclid3`, `canonicalSnmConnection`,
  `IsCanonicalSnmConnection`, `euclid3UnitX`, `euclid3UnitY`, `euclid3UnitZ`,
  `isCanonicalSnmConnection_euclid3UnitX`, `isCanonicalSnmConnection_euclid3UnitY`,
  `isCanonicalSnmConnection_euclid3UnitZ`.
* Ambient curvature & bounds: `curvatureTensor_canonicalSnmConnection`,
  `curvatureTensor_canonicalSnmConnection_self_right`,
  `symmSectionalCurvature_canonicalSnmConnection_of_orthonormal`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_of_orthonormal`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_eq_norm_sq_sub_of_unit_normal`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_of_unit_normal`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_orthonormal`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_unit_normal`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_map_symm`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_nonneg`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_le_half`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_mem_Icc`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_eq_zero_iff`,
  `symmPlaneSectionalCurvature_canonicalSnmConnection_eq_half_iff`,
  `IsCanonicalSnmConnection.symmPlaneSectionalCurvature_mem_Icc`, `snmScalarCurvature3`,
  `snmScalarCurvature3_canonicalSnmConnection_eq_norm_sq`,
  `snmScalarCurvature3_canonicalSnmConnection`,
  `IsCanonicalSnmConnection.snmScalarCurvature3_eq_one`.

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 1 (`\label{intro}`, Def. 1.2):
    `constFieldEuclid3`, `canonicalSnmConnection`, `IsCanonicalSnmConnection`,
    `euclid3UnitX`, `euclid3UnitY`, `euclid3UnitZ`.
  - Sec. 2 (`\label{s2}`, Prop. 2.1 `\label{pr-21}`, Remark 2.2):
    `curvatureTensor_canonicalSnmConnection`,
    `symmPlaneSectionalCurvature_canonicalSnmConnection_*`,
    `IsCanonicalSnmConnection.symmPlaneSectionalCurvature_mem_Icc`, `snmScalarCurvature3*`,
    `IsCanonicalSnmConnection.snmScalarCurvature3_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12831

open Bundle CovariantDerivative Function Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Part 1: Canonical semi-symmetric non-metric connections on `ℝ³` -/

/-- The constant vector field on `EuclideanSpace ℝ (Fin 3)` with value `C` in the canonical
model-space trivialization at every point. -/
def constFieldEuclid3 (C : E3) : Π x : E3, TangentSpace 𝓘(ℝ, E3) x :=
  fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm C

/-- Unfolding identity for `constFieldEuclid3`. -/
theorem constFieldEuclid3_def (C : E3) (x : E3) :
    constFieldEuclid3 C x = (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm C := by rfl

@[simp, grind =]
theorem tangentSpaceCastModel_constFieldEuclid3 (C : E3) (x : E3) :
    tangentSpaceCastModel 𝓘(ℝ, E3) x (constFieldEuclid3 C x) = C := by simp [constFieldEuclid3_def]

@[simp, grind =]
theorem constFieldEuclid3_zero : constFieldEuclid3 0 = 0 := by
  funext x; simp [constFieldEuclid3_def]

@[simp, grind =]
theorem constFieldEuclid3_eq_zero_iff (C : E3) : constFieldEuclid3 C = 0 ↔ C = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ constFieldEuclid3_zero⟩
  simpa using congrArg (tangentSpaceCastModel 𝓘(ℝ, E3) (0 : E3)) (congrFun h 0)

@[simp, grind =]
theorem norm_constFieldEuclid3 (C : E3) (x : E3) : ‖constFieldEuclid3 C x‖ = ‖C‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, constFieldEuclid3_def]; rfl

/-- Inner product of a tangent vector with `constFieldEuclid3 C x` read in `E3`. -/
theorem inner_constFieldEuclid3_right {x : E3} (u : TangentSpace 𝓘(ℝ, E3) x) (C : E3) :
    ⟪u, constFieldEuclid3 C x⟫_ℝ = ⟪tangentSpaceCastModel 𝓘(ℝ, E3) x u, C⟫_ℝ := by
  rw [constFieldEuclid3_def]; rfl

/-- Inner product of `constFieldEuclid3 C x` with a tangent vector read in `E3`. -/
theorem inner_constFieldEuclid3_left (C : E3) {x : E3} (u : TangentSpace 𝓘(ℝ, E3) x) :
    ⟪constFieldEuclid3 C x, u⟫_ℝ = ⟪C, tangentSpaceCastModel 𝓘(ℝ, E3) x u⟫_ℝ := by
  rw [constFieldEuclid3_def]; rfl

@[simp, grind =] theorem inner_symm_constFieldEuclid3_right (v C : E3) (x : E3) :
    ⟪(tangentSpaceCastModel 𝓘(ℝ, E3) x).symm v, constFieldEuclid3 C x⟫_ℝ = ⟪v, C⟫_ℝ := by
  rw [constFieldEuclid3_def]; rfl

@[simp, grind =] theorem inner_constFieldEuclid3_symm_right (C v : E3) (x : E3) :
    ⟪constFieldEuclid3 C x, (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm v⟫_ℝ = ⟪C, v⟫_ℝ := by
  rw [constFieldEuclid3_def]; rfl

@[simp, grind =] theorem inner_constFieldEuclid3_self (C D : E3) (x : E3) :
    ⟪constFieldEuclid3 C x, constFieldEuclid3 D x⟫_ℝ = ⟪C, D⟫_ℝ := by
  rw [constFieldEuclid3_def, constFieldEuclid3_def]; rfl

/-- Every constant vector field `constFieldEuclid3 C` on `ℝ³` is smooth. -/
theorem contMDiff_constFieldEuclid3 (C : E3) : CMDiff ∞ (T% (constFieldEuclid3 C)) := by
  rw [show constFieldEuclid3 C = fun _ ↦ C from funext fun _ ↦ by rw [constFieldEuclid3_def]; rfl]
  exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- Every constant vector field `constFieldEuclid3 C` is parallel for the Euclidean Levi-Civita
connection on `ℝ³`. -/
@[simp] theorem leviCivitaConnection_constFieldEuclid3_eq_zero (C : E3) (x : E3) :
    leviCivitaConnection 𝓘(ℝ, E3) E3 (constFieldEuclid3 C) x = 0 := by
  rw [show constFieldEuclid3 C = fun _ ↦ C from funext fun _ ↦ by rw [constFieldEuclid3_def]; rfl]
  exact TauCeti.Manifold.leviCivitaConnection_const_model_space C x

/-- Smoothness instance for the semi-symmetric non-metric connection generated by
`constFieldEuclid3 C`. -/
instance instContMDiffCovariantDerivativeSnmConstFieldEuclid3 (C : E3) :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 (constFieldEuclid3 C)) ∞ :=
  contMDiffCovariantDerivative_semiSymmetricNonMetricConnection (contMDiff_constFieldEuclid3 C)

/-- The semi-symmetric non-metric connection on `EuclideanSpace ℝ (Fin 3)` generated by the
constant vector field `constFieldEuclid3 C`. When `‖C‖ = 1`, this is a canonical semi-symmetric
non-metric connection on `ℝ³`. -/
def canonicalSnmConnection (C : E3) :
    CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 (constFieldEuclid3 C)

/-- Unfolding identity for `canonicalSnmConnection`. -/
theorem canonicalSnmConnection_def (C : E3) :
    canonicalSnmConnection C =
      semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 (constFieldEuclid3 C) := by rfl

@[simp, grind =] theorem canonicalSnmConnection_apply (C : E3)
    (Y : Π x : E3, TangentSpace 𝓘(ℝ, E3) x) (x : E3) (v : TangentSpace 𝓘(ℝ, E3) x) :
    canonicalSnmConnection C Y x v =
      leviCivitaConnection 𝓘(ℝ, E3) E3 Y x v + ⟪Y x, constFieldEuclid3 C x⟫_ℝ • v := by
  rw [canonicalSnmConnection_def, semiSymmetricNonMetricConnection_apply]

/-- Smoothness instance for `canonicalSnmConnection C`. -/
instance instContMDiffCovariantDerivativeCanonicalSnm (C : E3) :
    ContMDiffCovariantDerivative (canonicalSnmConnection C) ∞ := by
  rw [canonicalSnmConnection_def]; infer_instance

/-- A covariant derivative on `EuclideanSpace ℝ (Fin 3)` is a **canonical semi-symmetric
non-metric connection** if it is generated via `canonicalSnmConnection` by a constant unit vector
`C` (`‖C‖ = 1`). -/
def IsCanonicalSnmConnection
    (cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)) : Prop :=
  ∃ C : E3, ‖C‖ = 1 ∧ cov = canonicalSnmConnection C

/-- Unfolding identity for `IsCanonicalSnmConnection`. -/
theorem isCanonicalSnmConnection_def
    (cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)) :
    IsCanonicalSnmConnection cov = (∃ C : E3, ‖C‖ = 1 ∧ cov = canonicalSnmConnection C) := by rfl

@[simp, grind =]
theorem isCanonicalSnmConnection_iff
    (cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)) :
    IsCanonicalSnmConnection cov ↔ ∃ C : E3, ‖C‖ = 1 ∧ cov = canonicalSnmConnection C := by rfl

/-- For any unit vector `C` in `ℝ³`, `canonicalSnmConnection C` is a canonical semi-symmetric
non-metric connection. -/
theorem isCanonicalSnmConnection_canonicalSnmConnection {C : E3} (hC : ‖C‖ = 1) :
    IsCanonicalSnmConnection (canonicalSnmConnection C) := ⟨C, hC, rfl⟩

/-- Torsion formula for `canonicalSnmConnection C`:
`T̃(u, v) = ⟪v, C_x⟫ u - ⟪u, C_x⟫ v`. -/
theorem canonicalSnmConnection_torsion (C : E3) (x : E3) (u v : TangentSpace 𝓘(ℝ, E3) x) :
    (canonicalSnmConnection C).torsion x u v =
      ⟪v, constFieldEuclid3 C x⟫_ℝ • u - ⟪u, constFieldEuclid3 C x⟫_ℝ • v := by
  rw [canonicalSnmConnection_def, semiSymmetricNonMetricConnection_torsion]

/-- `canonicalSnmConnection C` is semi-symmetric with generator `constFieldEuclid3 C`. -/
theorem canonicalSnmConnection_isSemiSymmetric (C : E3) :
    (canonicalSnmConnection C).IsSemiSymmetric (constFieldEuclid3 C) := by
  rw [canonicalSnmConnection_def]
  exact semiSymmetricNonMetricConnection_isSemiSymmetric (constFieldEuclid3 C)

/-- `canonicalSnmConnection C` is metric-compatible if and only if `C = 0`. -/
@[simp, grind =]
theorem isMetricCompatible_canonicalSnmConnection_iff (C : E3) :
    CovariantDerivative.IsMetricCompatible (V := fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)
      (canonicalSnmConnection C) ↔ C = 0 := by
  rw [canonicalSnmConnection_def,
    isMetricCompatible_semiSymmetricNonMetricConnection_iff (by simp),
    constFieldEuclid3_eq_zero_iff]

/-- Every canonical semi-symmetric non-metric connection (`‖C‖ = 1`) is genuinely non-metric. -/
theorem canonicalSnmConnection_not_isMetricCompatible {C : E3} (hC : ‖C‖ = 1) :
    ¬ CovariantDerivative.IsMetricCompatible (V := fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)
      (canonicalSnmConnection C) := by
  rw [isMetricCompatible_canonicalSnmConnection_iff]; rintro rfl; simp at hC

/-- The torsion of `canonicalSnmConnection C` vanishes if and only if `C = 0`. -/
@[simp, grind =]
theorem torsion_canonicalSnmConnection_eq_zero_iff (C : E3) :
    (canonicalSnmConnection C).torsion = 0 ↔ C = 0 := by
  rw [canonicalSnmConnection_def,
    torsion_semiSymmetricNonMetricConnection_eq_zero_iff (by simp : 2 ≤ Module.finrank ℝ E3),
    constFieldEuclid3_eq_zero_iff]

/-- Every canonical semi-symmetric non-metric connection (`‖C‖ = 1`) has nonzero torsion. -/
theorem canonicalSnmConnection_torsion_ne_zero {C : E3} (hC : ‖C‖ = 1) :
    (canonicalSnmConnection C).torsion ≠ 0 := by
  rw [ne_eq, torsion_canonicalSnmConnection_eq_zero_iff]; rintro rfl; simp at hC

/-- Every connection satisfying `IsCanonicalSnmConnection` is smooth. -/
theorem IsCanonicalSnmConnection.contMDiffCovariantDerivative
    {cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)}
    (hcov : IsCanonicalSnmConnection cov) : ContMDiffCovariantDerivative cov ∞ := by
  rcases hcov with ⟨C, -, rfl⟩; infer_instance

/-- Every connection satisfying `IsCanonicalSnmConnection` is not metric-compatible. -/
theorem IsCanonicalSnmConnection.not_isMetricCompatible
    {cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)}
    (hcov : IsCanonicalSnmConnection cov) :
    ¬ CovariantDerivative.IsMetricCompatible (V := fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) cov := by
  rcases hcov with ⟨C, hC, rfl⟩; exact canonicalSnmConnection_not_isMetricCompatible hC

/-- Every connection satisfying `IsCanonicalSnmConnection` has nonzero torsion. -/
theorem IsCanonicalSnmConnection.torsion_ne_zero
    {cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)}
    (hcov : IsCanonicalSnmConnection cov) : cov.torsion ≠ 0 := by
  rcases hcov with ⟨C, hC, rfl⟩; exact canonicalSnmConnection_torsion_ne_zero hC

/-- The first standard coordinate unit vector `(1, 0, 0)` in `EuclideanSpace ℝ (Fin 3)`,
representing `∂_x`. -/
def euclid3UnitX : E3 := EuclideanSpace.single 0 1

/-- Unfolding identity for `euclid3UnitX`. -/
theorem euclid3UnitX_def : euclid3UnitX = EuclideanSpace.single 0 1 := by rfl

/-- The second standard coordinate unit vector `(0, 1, 0)` in `EuclideanSpace ℝ (Fin 3)`,
representing `∂_y`. -/
def euclid3UnitY : E3 := EuclideanSpace.single 1 1

/-- Unfolding identity for `euclid3UnitY`. -/
theorem euclid3UnitY_def : euclid3UnitY = EuclideanSpace.single 1 1 := by rfl

/-- The third standard coordinate unit vector `(0, 0, 1)` in `EuclideanSpace ℝ (Fin 3)`,
representing `∂_z`. -/
def euclid3UnitZ : E3 := EuclideanSpace.single 2 1

/-- Unfolding identity for `euclid3UnitZ`. -/
theorem euclid3UnitZ_def : euclid3UnitZ = EuclideanSpace.single 2 1 := by rfl

@[simp, grind =] theorem euclid3UnitX_apply (i : Fin 3) :
    euclid3UnitX i = if i = 0 then 1 else 0 := by simp [euclid3UnitX_def, PiLp.single_apply]

@[simp, grind =] theorem euclid3UnitY_apply (i : Fin 3) :
    euclid3UnitY i = if i = 1 then 1 else 0 := by simp [euclid3UnitY_def, PiLp.single_apply]

@[simp, grind =] theorem euclid3UnitZ_apply (i : Fin 3) :
    euclid3UnitZ i = if i = 2 then 1 else 0 := by simp [euclid3UnitZ_def, PiLp.single_apply]

@[simp, grind =] theorem norm_euclid3UnitX : ‖euclid3UnitX‖ = 1 := by simp [euclid3UnitX_def]
@[simp, grind =] theorem norm_euclid3UnitY : ‖euclid3UnitY‖ = 1 := by simp [euclid3UnitY_def]
@[simp, grind =] theorem norm_euclid3UnitZ : ‖euclid3UnitZ‖ = 1 := by simp [euclid3UnitZ_def]

@[simp, grind =] theorem inner_euclid3UnitX_right (v : E3) : ⟪v, euclid3UnitX⟫_ℝ = v 0 := by
  rw [real_inner_comm, euclid3UnitX_def, EuclideanSpace.inner_single_left]; simp

@[simp, grind =] theorem inner_euclid3UnitX_left (v : E3) : ⟪euclid3UnitX, v⟫_ℝ = v 0 := by
  rw [real_inner_comm, inner_euclid3UnitX_right]

@[simp, grind =] theorem inner_euclid3UnitY_right (v : E3) : ⟪v, euclid3UnitY⟫_ℝ = v 1 := by
  rw [real_inner_comm, euclid3UnitY_def, EuclideanSpace.inner_single_left]; simp

@[simp, grind =] theorem inner_euclid3UnitY_left (v : E3) : ⟪euclid3UnitY, v⟫_ℝ = v 1 := by
  rw [real_inner_comm, inner_euclid3UnitY_right]

@[simp, grind =] theorem inner_euclid3UnitZ_right (v : E3) : ⟪v, euclid3UnitZ⟫_ℝ = v 2 := by
  rw [real_inner_comm, euclid3UnitZ_def, EuclideanSpace.inner_single_left]; simp

@[simp, grind =] theorem inner_euclid3UnitZ_left (v : E3) : ⟪euclid3UnitZ, v⟫_ℝ = v 2 := by
  rw [real_inner_comm, inner_euclid3UnitZ_right]

/-- `canonicalSnmConnection euclid3UnitX` is a canonical semi-symmetric non-metric connection. -/
theorem isCanonicalSnmConnection_euclid3UnitX :
    IsCanonicalSnmConnection (canonicalSnmConnection euclid3UnitX) :=
  isCanonicalSnmConnection_canonicalSnmConnection norm_euclid3UnitX

/-- `canonicalSnmConnection euclid3UnitY` is a canonical semi-symmetric non-metric connection. -/
theorem isCanonicalSnmConnection_euclid3UnitY :
    IsCanonicalSnmConnection (canonicalSnmConnection euclid3UnitY) :=
  isCanonicalSnmConnection_canonicalSnmConnection norm_euclid3UnitY

/-- `canonicalSnmConnection euclid3UnitZ` is a canonical semi-symmetric non-metric connection. -/
theorem isCanonicalSnmConnection_euclid3UnitZ :
    IsCanonicalSnmConnection (canonicalSnmConnection euclid3UnitZ) :=
  isCanonicalSnmConnection_canonicalSnmConnection norm_euclid3UnitZ

/-! ### Part 2: Ambient plane sectional curvature and scalar curvature on `ℝ³` -/

private lemma orthonormal_stdOrthonormalBasis_pair {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P₀ : Submodule ℝ V} (hP₀ : Module.finrank ℝ P₀ = 2) :
    let b := stdOrthonormalBasis ℝ P₀
    Orthonormal ℝ ![(b ⟨0, by omega⟩ : V), (b ⟨1, by omega⟩ : V)] := by
  intro b
  have hb (i j : Fin (Module.finrank ℝ P₀)) :
      ⟪(b i : V), (b j : V)⟫_ℝ = if i = j then 1 else 0 := by
    simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal i j
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
  · change ⟪(b ⟨0, by omega⟩ : V), (b ⟨0, by omega⟩ : V)⟫_ℝ = 1; rw [hb]; simp
  · change ⟪(b ⟨0, by omega⟩ : V), (b ⟨1, by omega⟩ : V)⟫_ℝ = 0; rw [hb]; simp
  · change ⟪(b ⟨1, by omega⟩ : V), (b ⟨0, by omega⟩ : V)⟫_ℝ = 0; rw [hb]; simp
  · change ⟪(b ⟨1, by omega⟩ : V), (b ⟨1, by omega⟩ : V)⟫_ℝ = 1; rw [hb]; simp

/-- Explicit `(1, 3)` curvature tensor of `canonicalSnmConnection C` on `ℝ³`:
`R̃(u, v) w = (⟪v, C_p⟫ ⟪w, C_p⟫) u - (⟪u, C_p⟫ ⟪w, C_p⟫) v`. -/
theorem curvatureTensor_canonicalSnmConnection (C : E3) (p : E3)
    (u v w : TangentSpace 𝓘(ℝ, E3) p) :
    (canonicalSnmConnection C).curvatureTensor p u v w =
      (⟪v, constFieldEuclid3 C p⟫_ℝ * ⟪w, constFieldEuclid3 C p⟫_ℝ) • u -
        (⟪u, constFieldEuclid3 C p⟫_ℝ * ⟪w, constFieldEuclid3 C p⟫_ℝ) • v := by
  simp only [canonicalSnmConnection_def]
  rw [curvatureTensor_semiSymmetricNonMetricConnection (contMDiff_constFieldEuclid3 C) p u v w,
    semiSymmetricNonMetricAlpha_def, semiSymmetricNonMetricAlpha_def,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp only [leviCivitaConnection_constFieldEuclid3_eq_zero, LinearMap.zero_apply, zero_apply,
    inner_zero_right, zero_sub, zero_add, neg_smul, sub_neg_eq_add]
  abel

/-- Specialization of `curvatureTensor_canonicalSnmConnection` with repeated second and third
arguments: `R̃(u, v) v = ⟪v, C_p⟫² u - (⟪u, C_p⟫ ⟪v, C_p⟫) v`. -/
theorem curvatureTensor_canonicalSnmConnection_self_right (C : E3) (p : E3)
    (u v : TangentSpace 𝓘(ℝ, E3) p) :
    (canonicalSnmConnection C).curvatureTensor p u v v =
      ⟪v, constFieldEuclid3 C p⟫_ℝ ^ 2 • u -
        (⟪u, constFieldEuclid3 C p⟫_ℝ * ⟪v, constFieldEuclid3 C p⟫_ℝ) • v := by
  rw [curvatureTensor_canonicalSnmConnection, sq]

/-- Symmetrized sectional curvature of `canonicalSnmConnection C` on an orthonormal tangent pair:
`K̃(u, v) = (⟪u, C_p⟫² + ⟪v, C_p⟫²) / 2`. -/
theorem symmSectionalCurvature_canonicalSnmConnection_of_orthonormal (C : E3) (p : E3)
    {u v : TangentSpace 𝓘(ℝ, E3) p} (huv : Orthonormal ℝ ![u, v]) :
    (canonicalSnmConnection C).symmSectionalCurvature p u v =
      (⟪u, constFieldEuclid3 C p⟫_ℝ ^ 2 + ⟪v, constFieldEuclid3 C p⟫_ℝ ^ 2) / 2 := by
  simp only [canonicalSnmConnection_def]
  rw [symmSectionalCurvature_semiSymmetricNonMetricConnection_of_orthonormal
      (contMDiff_constFieldEuclid3 C) p huv,
    (leviCivitaConnection 𝓘(ℝ, E3) E3).sectionalCurvature_eq_of_orthonormal _ p u v huv,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space,
    leviCivitaConnection_constFieldEuclid3_eq_zero]
  simp [real_inner_comm (constFieldEuclid3 C p)]

/-- Plane sectional curvature of `canonicalSnmConnection C` on any `2`-plane `P₀` spanned by an
orthonormal basis `{u, v}`: `K̃(P₀) = (⟪u, C_p⟫² + ⟪v, C_p⟫²) / 2`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_of_orthonormal (C : E3) (p : E3)
    {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)} (hP₀ : Module.finrank ℝ P₀ = 2)
    {u v : TangentSpace 𝓘(ℝ, E3) p} (hu : u ∈ P₀) (hv : v ∈ P₀) (huv : Orthonormal ℝ ![u, v]) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p P₀ =
      (⟪u, constFieldEuclid3 C p⟫_ℝ ^ 2 + ⟪v, constFieldEuclid3 C p⟫_ℝ ^ 2) / 2 := by
  rw [symmPlaneSectionalCurvature_eq_symmSectionalCurvature _ p hP₀ hu hv huv.linearIndependent,
    symmSectionalCurvature_canonicalSnmConnection_of_orthonormal C p huv]

private theorem norm_sq_eq_add_inner_sq_of_orthonormal_triple {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : Module.finrank ℝ V = 3) {u v n : V} (huvn : Orthonormal ℝ ![u, v, n]) (w : V) :
    ⟪u, w⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 + ⟪n, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
  have hspan : Submodule.span ℝ (Set.range ![u, v, n]) = ⊤ :=
    huvn.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdim])
  let b : OrthonormalBasis (Fin 3) ℝ V :=
    (Module.Basis.mk huvn.linearIndependent hspan.ge).toOrthonormalBasis (by simpa using huvn)
  have hsum := b.sum_inner_mul_inner w w
  rw [Fin.sum_univ_three, show b 0 = u by simp [b], show b 1 = v by simp [b],
    show b 2 = n by simp [b], real_inner_self_eq_norm_sq,
    real_inner_comm u w, real_inner_comm v w, real_inner_comm n w, ← sq, ← sq, ← sq] at hsum
  exact hsum

private theorem orthonormal_triple_of_plane_unit_normal {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P₀ : Submodule ℝ V} {u v n : V} (hu : u ∈ P₀) (hv : v ∈ P₀)
    (huv : Orthonormal ℝ ![u, v]) (hn_orth : n ∈ P₀ᗮ) (hn_norm : ‖n‖ = 1) :
    Orthonormal ℝ ![u, v, n] := by
  have hun : ⟪u, n⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hu hn_orth
  have hvn : ⟪v, n⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hv hn_orth
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]
  have h := orthonormal_iff_ite.mp huv
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
  · simpa using h 0 0
  · simpa using h 0 1
  · exact hun
  · simpa using h 1 0
  · simpa using h 1 1
  · exact hvn
  · rw [real_inner_comm]; exact hun
  · rw [real_inner_comm]; exact hvn
  · exact hnn

/-- Unit-normal formula for the plane sectional curvature of `canonicalSnmConnection C` (for
arbitrary `C : ℝ³`): if `n ∈ P₀ᗮ` is a unit normal to a `2`-plane `P₀`, then
`K̃(P₀) = (‖C‖² - ⟪n, C_p⟫²) / 2`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_eq_norm_sq_sub_of_unit_normal
    (C : E3) (p : E3) {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)} (hP₀ : Module.finrank ℝ P₀ = 2)
    {n : TangentSpace 𝓘(ℝ, E3) p} (hn_orth : n ∈ P₀ᗮ) (hn_norm : ‖n‖ = 1) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p P₀ =
      (‖C‖ ^ 2 - ⟪n, constFieldEuclid3 C p⟫_ℝ ^ 2) / 2 := by
  let b := stdOrthonormalBasis ℝ P₀
  have huv := orthonormal_stdOrthonormalBasis_pair hP₀
  have huvn := orthonormal_triple_of_plane_unit_normal (b ⟨0, by omega⟩).2 (b ⟨1, by omega⟩).2
    huv hn_orth hn_norm
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) p) = 3 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hparseval := norm_sq_eq_add_inner_sq_of_orthonormal_triple hdim huvn (constFieldEuclid3 C p)
  rw [norm_constFieldEuclid3] at hparseval
  rw [symmPlaneSectionalCurvature_canonicalSnmConnection_of_orthonormal C p hP₀
    (b ⟨0, by omega⟩).2 (b ⟨1, by omega⟩).2 huv]; linarith

/-- Unit-normal formula for a canonical semi-symmetric non-metric connection (`‖C‖ = 1`): for any
`2`-plane `P₀` and unit normal `n ∈ P₀ᗮ`, `K̃(P₀) = (1 - ⟪n, C_p⟫²) / 2`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_of_unit_normal
    {C : E3} (hC : ‖C‖ = 1) (p : E3) {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)}
    (hP₀ : Module.finrank ℝ P₀ = 2) {n : TangentSpace 𝓘(ℝ, E3) p} (hn_orth : n ∈ P₀ᗮ)
    (hn_norm : ‖n‖ = 1) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p P₀ =
      (1 - ⟪n, constFieldEuclid3 C p⟫_ℝ ^ 2) / 2 := by
  rw [symmPlaneSectionalCurvature_canonicalSnmConnection_eq_norm_sq_sub_of_unit_normal C p hP₀
    hn_orth hn_norm, hC, one_pow]

/-- Orthonormal-basis formula for `symmPlaneSectionalCurvature` of a model `2`-plane `P₀ ≤ ℝ³`
lifted to `TangentSpace 𝓘(ℝ, ℝ³) p`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_orthonormal
    (C : E3) (p : E3) {P₀ : Submodule ℝ E3} (hP₀ : Module.finrank ℝ P₀ = 2)
    {u v : E3} (hu : u ∈ P₀) (hv : v ∈ P₀) (huv : Orthonormal ℝ ![u, v]) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p
        (P₀.map (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm.toLinearMap) =
      (⟪u, C⟫_ℝ ^ 2 + ⟪v, C⟫_ℝ ^ 2) / 2 := by
  let e := (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm
  have hdim : Module.finrank ℝ (P₀.map e.toLinearMap) = 2 := by
    rw [LinearEquiv.finrank_map_eq e.toLinearEquiv, hP₀]
  have huv' : Orthonormal ℝ ![e u, e v] := by
    rw [orthonormal_iff_ite]
    intro i j; fin_cases i <;> fin_cases j <;> exact orthonormal_iff_ite.mp huv _ _
  rw [symmPlaneSectionalCurvature_canonicalSnmConnection_of_orthonormal C p hdim
    (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv) huv']; rfl

/-- Unit-normal formula for `symmPlaneSectionalCurvature` of a model `2`-plane `P₀ ≤ ℝ³` lifted to
`TangentSpace 𝓘(ℝ, ℝ³) p` when `‖C‖ = 1`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_unit_normal
    {C : E3} (hC : ‖C‖ = 1) (p : E3) {P₀ : Submodule ℝ E3} (hP₀ : Module.finrank ℝ P₀ = 2)
    {n : E3} (hn_orth : n ∈ P₀ᗮ) (hn_norm : ‖n‖ = 1) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p
        (P₀.map (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm.toLinearMap) =
      (1 - ⟪n, C⟫_ℝ ^ 2) / 2 := by
  let e := (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm
  have hdim : Module.finrank ℝ (P₀.map e.toLinearMap) = 2 := by
    rw [LinearEquiv.finrank_map_eq e.toLinearEquiv, hP₀]
  have hn_orth' : e n ∈ (P₀.map e.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨w, hw, rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal hw hn_orth
  rw [symmPlaneSectionalCurvature_canonicalSnmConnection_of_unit_normal hC p hdim hn_orth'
    (by simpa only [e, ← constFieldEuclid3_def, norm_constFieldEuclid3] using hn_norm)]; rfl

/-- **Basepoint constancy of ambient plane sectional curvature**: for any subspace `P₀ ≤ ℝ³`, the
plane sectional curvature of `canonicalSnmConnection C` on the parallel translates of `P₀` at `p`
and `q` is identical. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_map_symm
    (C : E3) (p q : E3) (P₀ : Submodule ℝ E3) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p
        (P₀.map (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm.toLinearMap) =
      (canonicalSnmConnection C).symmPlaneSectionalCurvature q
        (P₀.map (tangentSpaceCastModel 𝓘(ℝ, E3) q).symm.toLinearMap) := by
  by_cases hP₀ : Module.finrank ℝ P₀ = 2
  · let b := stdOrthonormalBasis ℝ P₀; have huv := orthonormal_stdOrthonormalBasis_pair hP₀
    rw [symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_orthonormal C p hP₀
        (b ⟨0, by omega⟩).2 (b ⟨1, by omega⟩).2 huv,
      symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_orthonormal C q hP₀
        (b ⟨0, by omega⟩).2 (b ⟨1, by omega⟩).2 huv]
  · have hp :
        Module.finrank ℝ (P₀.map (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm.toLinearMap) ≠ 2 := by
      rwa [LinearEquiv.finrank_map_eq (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm.toLinearEquiv]
    have hq :
        Module.finrank ℝ (P₀.map (tangentSpaceCastModel 𝓘(ℝ, E3) q).symm.toLinearMap) ≠ 2 := by
      rwa [LinearEquiv.finrank_map_eq (tangentSpaceCastModel 𝓘(ℝ, E3) q).symm.toLinearEquiv]
    simp only [symmPlaneSectionalCurvature_def, hp, hq, ↓reduceDIte]

private theorem exists_unit_normal_of_finrank_two {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) {P₀ : Submodule ℝ V} (hP₀ : Module.finrank ℝ P₀ = 2) :
    ∃ n : V, n ∈ P₀ᗮ ∧ ‖n‖ = 1 ∧ P₀ᗮ = ℝ ∙ n := by
  have horth_dim : Module.finrank ℝ P₀ᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal P₀; omega
  let b := stdOrthonormalBasis ℝ P₀ᗮ; let n₀ : P₀ᗮ := b ⟨0, by omega⟩
  have hn_norm : ‖(n₀ : V)‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
  have hn₀_ne : n₀ ≠ 0 := by
    intro h0; have : ‖(n₀ : V)‖ = 0 := by simp [h0]
    linarith
  have htop : (ℝ ∙ n₀) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hn₀_ne, horth_dim])
  refine ⟨n₀.1, n₀.2, hn_norm, ?_⟩
  ext w; constructor
  · intro hw
    have hw' : (⟨w, hw⟩ : P₀ᗮ) ∈ (ℝ ∙ n₀) := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp hw' with ⟨c, hc⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  · intro hw; rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩; exact P₀ᗮ.smul_mem c n₀.2

/-- Nonnegativity of plane sectional curvature for `canonicalSnmConnection C`: `0 ≤ K̃(P₀)`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_nonneg
    (C : E3) (p : E3) {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)}
    (hP₀ : Module.finrank ℝ P₀ = 2) :
    0 ≤ (canonicalSnmConnection C).symmPlaneSectionalCurvature p P₀ := by
  let b := stdOrthonormalBasis ℝ P₀
  rw [symmPlaneSectionalCurvature_canonicalSnmConnection_of_orthonormal C p hP₀
    (b ⟨0, by omega⟩).2 (b ⟨1, by omega⟩).2 (orthonormal_stdOrthonormalBasis_pair hP₀)]
  positivity

/-- Upper bound `K̃(P₀) ≤ 1 / 2` for any canonical semi-symmetric non-metric connection (`‖C‖ = 1`)
on every `2`-plane `P₀`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_le_half
    {C : E3} (hC : ‖C‖ = 1) (p : E3) {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)}
    (hP₀ : Module.finrank ℝ P₀ = 2) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p P₀ ≤ 1 / 2 := by
  obtain ⟨n, hn_orth, hn_norm, -⟩ := exists_unit_normal_of_finrank_two
    (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]) hP₀
  rw [symmPlaneSectionalCurvature_canonicalSnmConnection_of_unit_normal hC p hP₀ hn_orth hn_norm]
  nlinarith [sq_nonneg ⟪n, constFieldEuclid3 C p⟫_ℝ]

/-- Sharp interval enclosure `K̃(P₀) ∈ [0, 1 / 2]` for any canonical semi-symmetric non-metric
connection (`‖C‖ = 1`) on every `2`-plane `P₀`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_mem_Icc
    {C : E3} (hC : ‖C‖ = 1) (p : E3) {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)}
    (hP₀ : Module.finrank ℝ P₀ = 2) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p P₀ ∈ Set.Icc 0 (1 / 2) :=
  ⟨symmPlaneSectionalCurvature_canonicalSnmConnection_nonneg C p hP₀,
    symmPlaneSectionalCurvature_canonicalSnmConnection_le_half hC p hP₀⟩

/-- Sharp interval enclosure `K̃(P₀) ∈ [0, 1 / 2]` for any connection satisfying
`IsCanonicalSnmConnection` on every `2`-plane `P₀`. -/
theorem IsCanonicalSnmConnection.symmPlaneSectionalCurvature_mem_Icc
    {cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)}
    (hcov : IsCanonicalSnmConnection cov) [ContMDiffCovariantDerivative cov ∞]
    (p : E3) {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)} (hP₀ : Module.finrank ℝ P₀ = 2) :
    cov.symmPlaneSectionalCurvature p P₀ ∈ Set.Icc 0 (1 / 2) := by
  rcases hcov with ⟨C, hC, rfl⟩
  exact symmPlaneSectionalCurvature_canonicalSnmConnection_mem_Icc hC p hP₀

/-- **Vanishing characterization (`K̃(P₀) = 0 ↔ P₀ ⊥ C`)**: on any `2`-plane `P₀`, the sectional
curvature of `canonicalSnmConnection C` vanishes if and only if every vector in `P₀` is orthogonal
to `constFieldEuclid3 C p`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_eq_zero_iff
    (C : E3) (p : E3) {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)}
    (hP₀ : Module.finrank ℝ P₀ = 2) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p P₀ = 0 ↔
      ∀ w ∈ P₀, ⟪w, constFieldEuclid3 C p⟫_ℝ = 0 := by
  let b := stdOrthonormalBasis ℝ P₀; let u : P₀ := b ⟨0, by omega⟩; let v : P₀ := b ⟨1, by omega⟩
  rw [symmPlaneSectionalCurvature_canonicalSnmConnection_of_orthonormal C p hP₀ u.2 v.2
    (orthonormal_stdOrthonormalBasis_pair hP₀)]
  constructor
  · intro h0 w hw
    have hu0 : ⟪(u : TangentSpace 𝓘(ℝ, E3) p), constFieldEuclid3 C p⟫_ℝ = 0 := by
      nlinarith [sq_nonneg ⟪(u : TangentSpace 𝓘(ℝ, E3) p), constFieldEuclid3 C p⟫_ℝ,
        sq_nonneg ⟪(v : TangentSpace 𝓘(ℝ, E3) p), constFieldEuclid3 C p⟫_ℝ]
    have hv0 : ⟪(v : TangentSpace 𝓘(ℝ, E3) p), constFieldEuclid3 C p⟫_ℝ = 0 := by
      nlinarith [sq_nonneg ⟪(u : TangentSpace 𝓘(ℝ, E3) p), constFieldEuclid3 C p⟫_ℝ,
        sq_nonneg ⟪(v : TangentSpace 𝓘(ℝ, E3) p), constFieldEuclid3 C p⟫_ℝ]
    have hrepr : w = ⟪(u : TangentSpace 𝓘(ℝ, E3) p), w⟫_ℝ • (u : TangentSpace 𝓘(ℝ, E3) p) +
        ⟪(v : TangentSpace 𝓘(ℝ, E3) p), w⟫_ℝ • (v : TangentSpace 𝓘(ℝ, E3) p) := by
      have hs := (b.sum_repr' ⟨w, hw⟩).symm
      rw [← (finCongr hP₀.symm).sum_comp, Fin.sum_univ_two] at hs; exact congrArg Subtype.val hs
    rw [hrepr, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu0, hv0]; ring
  · intro horth; rw [horth u.1 u.2, horth v.1 v.2]; norm_num

/-- **Maximal curvature characterization (`K̃(P₀) = 1 / 2 ↔ P₀ ∥ C`)**: for a canonical
semi-symmetric non-metric connection (`‖C‖ = 1`) and any `2`-plane `P₀`, the sectional curvature
equals `1 / 2` if and only if `constFieldEuclid3 C p ∈ P₀`. -/
theorem symmPlaneSectionalCurvature_canonicalSnmConnection_eq_half_iff
    {C : E3} (hC : ‖C‖ = 1) (p : E3) {P₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) p)}
    (hP₀ : Module.finrank ℝ P₀ = 2) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature p P₀ = 1 / 2 ↔
      constFieldEuclid3 C p ∈ P₀ := by
  obtain ⟨n, hn_orth, hn_norm, hspan_orth⟩ := exists_unit_normal_of_finrank_two
    (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]) hP₀
  rw [symmPlaneSectionalCurvature_canonicalSnmConnection_of_unit_normal hC p hP₀ hn_orth hn_norm]
  have hmem_iff : constFieldEuclid3 C p ∈ P₀ ↔ ⟪n, constFieldEuclid3 C p⟫_ℝ = 0 := by
    constructor
    · intro hmem; rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hmem hn_orth
    · intro hinner; rw [← P₀.orthogonal_orthogonal, hspan_orth,
        Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]; exact hinner
  rw [hmem_iff]
  constructor
  · intro h
    have hsq : ⟪n, constFieldEuclid3 C p⟫_ℝ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp hsq
  · intro h; rw [h]; norm_num

/-- The **scalar curvature** `ρ(p) = K̃(u, v) + K̃(u, w) + K̃(v, w)` at `p ∈ ℝ³` with respect to a
smooth affine connection `cov` and an orthonormal basis `b` of `TangentSpace 𝓘(ℝ, ℝ³) p`. -/
def snmScalarCurvature3
    (cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x))
    [ContMDiffCovariantDerivative cov ∞] (p : E3)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) p)) : ℝ :=
  cov.symmSectionalCurvature p (b 0) (b 1) + cov.symmSectionalCurvature p (b 0) (b 2) +
    cov.symmSectionalCurvature p (b 1) (b 2)

/-- Unfolding identity for `snmScalarCurvature3`. -/
theorem snmScalarCurvature3_def
    (cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x))
    [ContMDiffCovariantDerivative cov ∞] (p : E3)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) p)) :
    snmScalarCurvature3 cov p b = cov.symmSectionalCurvature p (b 0) (b 1) +
      cov.symmSectionalCurvature p (b 0) (b 2) + cov.symmSectionalCurvature p (b 1) (b 2) := by rfl

/-- For `canonicalSnmConnection C`, `snmScalarCurvature3` equals `‖C‖²` in every orthonormal frame
at every point of `ℝ³`. -/
theorem snmScalarCurvature3_canonicalSnmConnection_eq_norm_sq (C : E3) (p : E3)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) p)) :
    snmScalarCurvature3 (canonicalSnmConnection C) p b = ‖C‖ ^ 2 := by
  have hb (i j : Fin 3) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  have horth_pair {i j : Fin 3} (hij : i ≠ j) : Orthonormal ℝ ![b i, b j] := by
    rw [orthonormal_iff_ite]; intro a c; fin_cases a <;> fin_cases c <;> simp [hb, hij, hij.symm]
  have h01 := symmSectionalCurvature_canonicalSnmConnection_of_orthonormal C p
    (horth_pair (i := 0) (j := 1) (by decide))
  have h02 := symmSectionalCurvature_canonicalSnmConnection_of_orthonormal C p
    (horth_pair (i := 0) (j := 2) (by decide))
  have h12 := symmSectionalCurvature_canonicalSnmConnection_of_orthonormal C p
    (horth_pair (i := 1) (j := 2) (by decide))
  have hsum := b.sum_inner_mul_inner (constFieldEuclid3 C p) (constFieldEuclid3 C p)
  rw [Fin.sum_univ_three, real_inner_self_eq_norm_sq, norm_constFieldEuclid3,
    real_inner_comm (b 0) (constFieldEuclid3 C p), real_inner_comm (b 1) (constFieldEuclid3 C p),
    real_inner_comm (b 2) (constFieldEuclid3 C p), ← sq, ← sq, ← sq] at hsum
  rw [snmScalarCurvature3_def, h01, h02, h12]; linarith

/-- For every canonical semi-symmetric non-metric connection (`‖C‖ = 1`), the scalar curvature
`snmScalarCurvature3` is identically `1` at every point and in every orthonormal basis. -/
theorem snmScalarCurvature3_canonicalSnmConnection {C : E3} (hC : ‖C‖ = 1) (p : E3)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) p)) :
    snmScalarCurvature3 (canonicalSnmConnection C) p b = 1 := by
  rw [snmScalarCurvature3_canonicalSnmConnection_eq_norm_sq, hC, one_pow]

/-- Every connection satisfying `IsCanonicalSnmConnection` has scalar curvature
`snmScalarCurvature3` identically `1` at every point and in every orthonormal basis. -/
theorem IsCanonicalSnmConnection.snmScalarCurvature3_eq_one
    {cov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)}
    (hcov : IsCanonicalSnmConnection cov) [ContMDiffCovariantDerivative cov ∞] (p : E3)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) p)) :
    snmScalarCurvature3 cov p b = 1 := by
  rcases hcov with ⟨C, hC, rfl⟩; exact snmScalarCurvature3_canonicalSnmConnection hC p b

end

end Papers.arxiv_2405_12831

end
