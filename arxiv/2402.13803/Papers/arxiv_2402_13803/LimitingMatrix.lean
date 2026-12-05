module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Limiting Velocity Matrix of the Triangular Collapse

Formalization of the collision operators $A_{\mathfrak{a}}$, $A_{\mathfrak{b}}$,
$A_{\mathfrak{c}}$, limiting velocity matrix
$\mathfrak{A}_\infty = A_{\mathfrak{c}}(\omega_3) A_{\mathfrak{b}}(\omega_2)
A_{\mathfrak{a}}(\omega_1)$, invariant subspaces $E$ and $F$, coherent equilateral basis of
$F$, and explicit $4 \times 4$ matrix $\overline{\mathfrak{A}}_\infty$ from Section 3.5 of
Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension
$d \geq 2$* (`arXiv:2402.13803`).

## Main declarations

- `Papers.arxiv_2402_13803.rankOneOp`, `collisionMatrixA`, `collisionMatrixB`,
  `collisionMatrixC`, `limitingVelocityOp` (with `_def` and `_apply` lemmas).
- `Papers.arxiv_2402_13803.orthSubspace`, `mem_orthSubspace_iff`,
  `limitingVelocityOp_eq_id_on_orthSubspace`.
- `Papers.arxiv_2402_13803.planeSpanSubspace`, `mem_planeSpanSubspace_iff`,
  `limitingVelocityOp_mem_planeSpanSubspace`, `restrictedOpA`, `restrictedOpB`, `restrictedOpC`,
  `restrictedLimitingOp`, `restrictedLimitingOp_eq_comp`.
- `Papers.arxiv_2402_13803.inner_eq_half_of_equilateral`, `equilateralPerp₁`,
  `equilateralPerp₂`, `equilateralPerp₁_def`, `equilateralPerp₂_def`,
  `equilateralPerp₁_mem_span`, `equilateralPerp₂_mem_span`,
  `exists_coherentEquilateralBasis`, `equilateralPlaneBasis`.
- `Papers.arxiv_2402_13803.restrictedMatA`, `restrictedMatB`, `restrictedMatC`,
  `restrictedLimitingMat`, `restrictedLimitingMat_eq_mul`, `toMatrix_restrictedOpA`,
  `toMatrix_restrictedOpB`, `toMatrix_restrictedOpC`, `toMatrix_restrictedLimitingOp`.

## Source correspondence

Corresponds to `main.tex`, Section 3.5:
- `\eqref{EQUATSS3.5DefinMatrix_A_a}`–`\eqref{EQUATSS3.5DefinMatrix_A_c}`,
  `\label{DEFINSS3.5MatriLimitVites}`: `rankOneOp`, `collisionMatrix{A,B,C}`, `limitingVelocityOp`.
- Orthogonal subspace $E$ (`\mathfrak{A}_\infty|_E = \mathrm{id}`): `orthSubspace`,
  `limitingVelocityOp_eq_id_on_orthSubspace`.
- Plane product $F$ (`\eqref{EQUATSS3.5DefinSs-Ev__F__}`), coherent basis, and $4 \times 4$
  matrix `\eqref{EQUATSS3.5MatrixAlim_ResF}`:
  `planeSpanSubspace`, `equilateralPlaneBasis`, `restrictedMat{A,B,C}`, `restrictedLimitingMat`,
  `restrictedLimitingMat_eq_mul`, `toMatrix_restrictedLimitingOp`.

## Formalization Notes

- In Theorem `\ref{THEORSS3.5SpectMatricVitLm}` (`main.tex`,
  line 1944), $\omega_{2,\infty}^\perp$ is stated with $\omega_{2,\infty}^\perp \cdot
  \omega_{1,\infty} > 0$, whereas `\eqref{EQUATSS3.5MatrixAlim_ResF}`, the factored matrices
  $A_{\mathfrak{a}}(\omega_{1,\infty})$, $A_{\mathfrak{b}}(\omega_{2,\infty})$,
  $A_{\mathfrak{c}}(\omega_{3,\infty})$, and the $1$-eigenspace $\mathrm{span}(0,1,0,1)$
  (`\eqref{EQUATSS3.5Alim_EspPp_L=1_}`) require
  $\omega_{2,\infty}^\perp \cdot \omega_{1,\infty} = -\frac{\sqrt{3}}{2} < 0$.
- In the proof of Theorem `\ref{THEORSS3.5SpectMatricVitLm}` (`main.tex`, line 1995), the third
  collision matrix is misprinted as $A_{\mathfrak{a}}(\omega_{3,\infty})$ instead of
  $A_{\mathfrak{c}}(\omega_{3,\infty})$.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. Rank-one and collision operators -/

section CollisionOperators

variable {d : ℕ}

/-- Rank-one linear endomorphism `(u ⊗ v)(x) = ⟪u, x⟫ • v` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rankOneOp (u v : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (EuclideanSpace ℝ (Fin d)) :=
  (InnerProductSpace.rankOne ℝ v u).toLinearMap

theorem rankOneOp_def (u v : EuclideanSpace ℝ (Fin d)) :
    rankOneOp u v = (InnerProductSpace.rankOne ℝ v u).toLinearMap := rfl

@[simp, grind =]
theorem rankOneOp_apply (u v x : EuclideanSpace ℝ (Fin d)) : rankOneOp u v x = ⟪u, x⟫ • v := rfl

/-- Collision operator `A_a(ω)` for `(0, 1)` collision (`\eqref{EQUATSS3.5DefinMatrix_A_a}`). -/
noncomputable def collisionMatrixA (r : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  LinearMap.prod
    (LinearMap.fst ℝ _ _ - ((1 + r) • rankOneOp ω ω).comp (LinearMap.fst ℝ _ _))
    (LinearMap.snd ℝ _ _ - (((1 + r) / 2) • rankOneOp ω ω).comp (LinearMap.fst ℝ _ _))

theorem collisionMatrixA_def (r : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    collisionMatrixA r ω = LinearMap.prod
      (LinearMap.fst ℝ _ _ - ((1 + r) • rankOneOp ω ω).comp (LinearMap.fst ℝ _ _))
      (LinearMap.snd ℝ _ _ - (((1 + r) / 2) • rankOneOp ω ω).comp (LinearMap.fst ℝ _ _)) := rfl

@[simp, grind =]
theorem collisionMatrixA_apply (r : ℝ) (ω : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    collisionMatrixA r ω w =
      (w.1 - ((1 + r) * ⟪ω, w.1⟫) • ω, w.2 - ((1 + r) / 2 * ⟪ω, w.1⟫) • ω) := by
  simp [collisionMatrixA_def, smul_smul]

/-- Collision operator `A_b(ω)` for `(0, 2)` collision (`\eqref{EQUATSS3.5DefinMatrix_A_b}`). -/
noncomputable def collisionMatrixB (r : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  LinearMap.prod
    (LinearMap.fst ℝ _ _ - (((1 + r) / 2) • rankOneOp ω ω).comp (LinearMap.snd ℝ _ _))
    (LinearMap.snd ℝ _ _ - ((1 + r) • rankOneOp ω ω).comp (LinearMap.snd ℝ _ _))

theorem collisionMatrixB_def (r : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    collisionMatrixB r ω = LinearMap.prod
      (LinearMap.fst ℝ _ _ - (((1 + r) / 2) • rankOneOp ω ω).comp (LinearMap.snd ℝ _ _))
      (LinearMap.snd ℝ _ _ - ((1 + r) • rankOneOp ω ω).comp (LinearMap.snd ℝ _ _)) := rfl

@[simp, grind =]
theorem collisionMatrixB_apply (r : ℝ) (ω : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    collisionMatrixB r ω w =
      (w.1 - ((1 + r) / 2 * ⟪ω, w.2⟫) • ω, w.2 - ((1 + r) * ⟪ω, w.2⟫) • ω) := by
  simp [collisionMatrixB_def, smul_smul]

/-- Collision operator `A_c(ω)` for `(1, 2)` collision (`\eqref{EQUATSS3.5DefinMatrix_A_c}`). -/
noncomputable def collisionMatrixC (r : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  let diff :=
    LinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) -
      LinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  LinearMap.prod
    (LinearMap.fst ℝ _ _ - (((1 + r) / 2) • rankOneOp ω ω).comp diff)
    (LinearMap.snd ℝ _ _ + (((1 + r) / 2) • rankOneOp ω ω).comp diff)

theorem collisionMatrixC_def (r : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    collisionMatrixC r ω =
      let diff :=
        LinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) -
          LinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      LinearMap.prod
        (LinearMap.fst ℝ _ _ - (((1 + r) / 2) • rankOneOp ω ω).comp diff)
        (LinearMap.snd ℝ _ _ + (((1 + r) / 2) • rankOneOp ω ω).comp diff) := rfl

@[simp, grind =]
theorem collisionMatrixC_apply (r : ℝ) (ω : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    collisionMatrixC r ω w =
      (w.1 - ((1 + r) / 2 * ⟪ω, w.1 - w.2⟫) • ω,
        w.2 + ((1 + r) / 2 * ⟪ω, w.1 - w.2⟫) • ω) := by
  simp [collisionMatrixC_def, smul_smul]

/-- Limiting velocity operator `\mathfrak{A}_\infty = A_{\mathfrak{c}}(\omega_3)
A_{\mathfrak{b}}(\omega_2) A_{\mathfrak{a}}(\omega_1)`. -/
noncomputable def limitingVelocityOp (r : ℝ) (ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (collisionMatrixC r ω₃).comp ((collisionMatrixB r ω₂).comp (collisionMatrixA r ω₁))

theorem limitingVelocityOp_def (r : ℝ) (ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)) :
    limitingVelocityOp r ω₁ ω₂ ω₃ =
      (collisionMatrixC r ω₃).comp ((collisionMatrixB r ω₂).comp (collisionMatrixA r ω₁)) := rfl

theorem limitingVelocityOp_apply (r : ℝ) (ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    limitingVelocityOp r ω₁ ω₂ ω₃ w =
      collisionMatrixC r ω₃ (collisionMatrixB r ω₂ (collisionMatrixA r ω₁ w)) := rfl

end CollisionOperators

/-! ### 2. Orthogonal subspace `E` and invariant plane product `F` -/

section Subspaces

variable {d : ℕ}

/-- Orthogonal subspace `E = {(x, y) | x · ω₁ = x · ω₂ = 0 ∧ y · ω₁ = y · ω₂ = 0}` where
`limitingVelocityOp` acts as the identity. -/
def orthSubspace (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  carrier := {w | ⟪w.1, ω₁⟫ = 0 ∧ ⟪w.1, ω₂⟫ = 0 ∧ ⟪w.2, ω₁⟫ = 0 ∧ ⟪w.2, ω₂⟫ = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rcases hx with ⟨h11, h12, h21, h22⟩; rcases hy with ⟨k11, k12, k21, k22⟩
    exact ⟨by rw [Prod.fst_add, inner_add_left, h11, k11, add_zero],
      by rw [Prod.fst_add, inner_add_left, h12, k12, add_zero],
      by rw [Prod.snd_add, inner_add_left, h21, k21, add_zero],
      by rw [Prod.snd_add, inner_add_left, h22, k22, add_zero]⟩
  smul_mem' c {x} hx := by
    rcases hx with ⟨h11, h12, h21, h22⟩
    exact ⟨by dsimp; rw [inner_smul_left, starRingEnd_apply, star_trivial, h11, mul_zero],
      by dsimp; rw [inner_smul_left, starRingEnd_apply, star_trivial, h12, mul_zero],
      by dsimp; rw [inner_smul_left, starRingEnd_apply, star_trivial, h21, mul_zero],
      by dsimp; rw [inner_smul_left, starRingEnd_apply, star_trivial, h22, mul_zero]⟩

@[simp, grind =]
theorem mem_orthSubspace_iff (ω₁ ω₂ : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    w ∈ orthSubspace ω₁ ω₂ ↔
      ⟪w.1, ω₁⟫ = 0 ∧ ⟪w.1, ω₂⟫ = 0 ∧ ⟪w.2, ω₁⟫ = 0 ∧ ⟪w.2, ω₂⟫ = 0 := Iff.rfl

theorem collisionMatrixA_eq_self_of_mem_orthSubspace (r : ℝ) {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hz : z ∈ orthSubspace ω₁ ω₂) :
    collisionMatrixA r ω₁ z = z := by
  have h1 : ⟪ω₁, z.1⟫ = 0 := by rw [real_inner_comm]; exact ((mem_orthSubspace_iff _ _ _).mp hz).1
  simp [h1]

theorem collisionMatrixB_eq_self_of_mem_orthSubspace (r : ℝ) {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hz : z ∈ orthSubspace ω₁ ω₂) :
    collisionMatrixB r ω₂ z = z := by
  have h2 : ⟪ω₂, z.2⟫ = 0 := by
    rw [real_inner_comm]; exact ((mem_orthSubspace_iff _ _ _).mp hz).2.2.2
  simp [h2]

theorem collisionMatrixC_eq_self_of_mem_orthSubspace (r : ℝ)
    {ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)} (hω₃ : ω₃ = ω₂ - ω₁)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hz : z ∈ orthSubspace ω₁ ω₂) :
    collisionMatrixC r ω₃ z = z := by
  rcases (mem_orthSubspace_iff ω₁ ω₂ z).mp hz with ⟨h11, h12, h21, h22⟩
  have h3 : ⟪ω₃, z.1 - z.2⟫ = 0 := by
    rw [hω₃, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm z.1 ω₂, real_inner_comm z.2 ω₂,
      real_inner_comm z.1 ω₁, real_inner_comm z.2 ω₁, h12, h22, h11, h21]; ring
  simp [h3]

/-- Restriction of `limitingVelocityOp` to `orthSubspace ω₁ ω₂` is the identity whenever
`ω₃ = ω₂ - ω₁` (valid for every dimension `d : ℕ`). -/
theorem limitingVelocityOp_eq_id_on_orthSubspace (r : ℝ)
    {ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)} (hω₃ : ω₃ = ω₂ - ω₁)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hz : z ∈ orthSubspace ω₁ ω₂) :
    limitingVelocityOp r ω₁ ω₂ ω₃ z = z := by
  rw [limitingVelocityOp_apply, collisionMatrixA_eq_self_of_mem_orthSubspace r hz,
    collisionMatrixB_eq_self_of_mem_orthSubspace r hz,
    collisionMatrixC_eq_self_of_mem_orthSubspace r hω₃ hz]

/-- Four-dimensional invariant plane product `F = span {ω₁, ω₂} × span {ω₁, ω₂}`
(`\eqref{EQUATSS3.5DefinSs-Ev__F__}`). -/
def planeSpanSubspace (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ {ω₁, ω₂}).prod (Submodule.span ℝ {ω₁, ω₂})

theorem planeSpanSubspace_def (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    planeSpanSubspace ω₁ ω₂ = (Submodule.span ℝ {ω₁, ω₂}).prod (Submodule.span ℝ {ω₁, ω₂}) := rfl

@[simp, grind =]
theorem mem_planeSpanSubspace_iff (ω₁ ω₂ : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    w ∈ planeSpanSubspace ω₁ ω₂ ↔
      w.1 ∈ Submodule.span ℝ {ω₁, ω₂} ∧ w.2 ∈ Submodule.span ℝ {ω₁, ω₂} :=
  Submodule.mem_prod

theorem collisionMatrixA_mem_planeSpanSubspace (r : ℝ) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ planeSpanSubspace ω₁ ω₂) :
    collisionMatrixA r ω₁ z ∈ planeSpanSubspace ω₁ ω₂ := by
  rcases (mem_planeSpanSubspace_iff ω₁ ω₂ z).mp hz with ⟨hz1, hz2⟩
  have hω₁ : ω₁ ∈ Submodule.span ℝ {ω₁, ω₂} := Submodule.subset_span (by simp)
  exact (mem_planeSpanSubspace_iff ω₁ ω₂ _).mpr
    ⟨by simpa using Submodule.sub_mem _ hz1 (Submodule.smul_mem _ _ hω₁),
     by simpa using Submodule.sub_mem _ hz2 (Submodule.smul_mem _ _ hω₁)⟩

theorem collisionMatrixB_mem_planeSpanSubspace (r : ℝ) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ planeSpanSubspace ω₁ ω₂) :
    collisionMatrixB r ω₂ z ∈ planeSpanSubspace ω₁ ω₂ := by
  rcases (mem_planeSpanSubspace_iff ω₁ ω₂ z).mp hz with ⟨hz1, hz2⟩
  have hω₂ : ω₂ ∈ Submodule.span ℝ {ω₁, ω₂} := Submodule.subset_span (by simp)
  exact (mem_planeSpanSubspace_iff ω₁ ω₂ _).mpr
    ⟨by simpa using Submodule.sub_mem _ hz1 (Submodule.smul_mem _ _ hω₂),
     by simpa using Submodule.sub_mem _ hz2 (Submodule.smul_mem _ _ hω₂)⟩

theorem collisionMatrixC_mem_planeSpanSubspace (r : ℝ)
    {ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)} (hω₃ : ω₃ = ω₂ - ω₁)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ planeSpanSubspace ω₁ ω₂) :
    collisionMatrixC r ω₃ z ∈ planeSpanSubspace ω₁ ω₂ := by
  rcases (mem_planeSpanSubspace_iff ω₁ ω₂ z).mp hz with ⟨hz1, hz2⟩
  have hω₃mem : ω₃ ∈ Submodule.span ℝ {ω₁, ω₂} := by
    rw [hω₃]
    exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  exact (mem_planeSpanSubspace_iff ω₁ ω₂ _).mpr
    ⟨by simpa using Submodule.sub_mem _ hz1 (Submodule.smul_mem _ _ hω₃mem),
     by simpa using Submodule.add_mem _ hz2 (Submodule.smul_mem _ _ hω₃mem)⟩

/-- Invariance of `planeSpanSubspace ω₁ ω₂` under `limitingVelocityOp` when `ω₃ = ω₂ - ω₁`. -/
theorem limitingVelocityOp_mem_planeSpanSubspace (r : ℝ)
    {ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)} (hω₃ : ω₃ = ω₂ - ω₁)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ planeSpanSubspace ω₁ ω₂) :
    limitingVelocityOp r ω₁ ω₂ ω₃ z ∈ planeSpanSubspace ω₁ ω₂ :=
  collisionMatrixC_mem_planeSpanSubspace r hω₃
    (collisionMatrixB_mem_planeSpanSubspace r ω₁ ω₂
      (collisionMatrixA_mem_planeSpanSubspace r ω₁ ω₂ hz))

/-- Restriction of `collisionMatrixA r ω₁` to `planeSpanSubspace ω₁ ω₂`. -/
noncomputable def restrictedOpA (r : ℝ) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (planeSpanSubspace ω₁ ω₂) :=
  (collisionMatrixA r ω₁).restrict fun _ hz ↦ collisionMatrixA_mem_planeSpanSubspace r ω₁ ω₂ hz

/-- Restriction of `collisionMatrixB r ω₂` to `planeSpanSubspace ω₁ ω₂`. -/
noncomputable def restrictedOpB (r : ℝ) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (planeSpanSubspace ω₁ ω₂) :=
  (collisionMatrixB r ω₂).restrict fun _ hz ↦ collisionMatrixB_mem_planeSpanSubspace r ω₁ ω₂ hz

/-- Restriction of `collisionMatrixC r ω₃` to `planeSpanSubspace ω₁ ω₂` when `ω₃ = ω₂ - ω₁`. -/
noncomputable def restrictedOpC (r : ℝ) (ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d))
    (hω₃ : ω₃ = ω₂ - ω₁) : Module.End ℝ (planeSpanSubspace ω₁ ω₂) :=
  (collisionMatrixC r ω₃).restrict fun _ hz ↦ collisionMatrixC_mem_planeSpanSubspace r hω₃ hz

/-- Restriction of `limitingVelocityOp r ω₁ ω₂ ω₃` to `planeSpanSubspace ω₁ ω₂` when
`ω₃ = ω₂ - ω₁`. -/
noncomputable def restrictedLimitingOp (r : ℝ) (ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d))
    (hω₃ : ω₃ = ω₂ - ω₁) : Module.End ℝ (planeSpanSubspace ω₁ ω₂) :=
  (limitingVelocityOp r ω₁ ω₂ ω₃).restrict fun _ hz ↦
    limitingVelocityOp_mem_planeSpanSubspace r hω₃ hz

@[simp] theorem coe_restrictedOpA_apply (r : ℝ) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d))
    (z : planeSpanSubspace ω₁ ω₂) :
    (restrictedOpA r ω₁ ω₂ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =
      collisionMatrixA r ω₁ z := rfl

@[simp] theorem coe_restrictedOpB_apply (r : ℝ) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d))
    (z : planeSpanSubspace ω₁ ω₂) :
    (restrictedOpB r ω₁ ω₂ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =
      collisionMatrixB r ω₂ z := rfl

@[simp] theorem coe_restrictedOpC_apply (r : ℝ) (ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d))
    (hω₃ : ω₃ = ω₂ - ω₁) (z : planeSpanSubspace ω₁ ω₂) :
    (restrictedOpC r ω₁ ω₂ ω₃ hω₃ z :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = collisionMatrixC r ω₃ z := rfl

@[simp] theorem coe_restrictedLimitingOp_apply (r : ℝ) (ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d))
    (hω₃ : ω₃ = ω₂ - ω₁) (z : planeSpanSubspace ω₁ ω₂) :
    (restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃ z :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =
      limitingVelocityOp r ω₁ ω₂ ω₃ z := rfl

/-- Composition factorization of `restrictedLimitingOp`. -/
theorem restrictedLimitingOp_eq_comp (r : ℝ) (ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d))
    (hω₃ : ω₃ = ω₂ - ω₁) :
    restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃ =
      (restrictedOpC r ω₁ ω₂ ω₃ hω₃).comp
        ((restrictedOpB r ω₁ ω₂).comp (restrictedOpA r ω₁ ω₂)) := rfl

end Subspaces

/-! ### 3. Coherent equilateral basis construction -/

section EquilateralBasis

variable {d : ℕ}

theorem inner_eq_half_of_equilateral {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) : ⟪ω₁, ω₂⟫ = 1 / 2 := by
  have hsq : ‖ω₂ - ω₁‖ ^ 2 = ‖ω₂‖ ^ 2 - 2 * ⟪ω₂, ω₁⟫ + ‖ω₁‖ ^ 2 := norm_sub_sq_real ω₂ ω₁
  rw [h₁, h₂, h₃, one_pow, real_inner_comm] at hsq; linarith

/-- Coherent unit vector orthogonal to `ω₁` in `span {ω₁, ω₂}` satisfying `⟪ω₁⊥, ω₂⟫ > 0`. -/
noncomputable def equilateralPerp₁ (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (2 / Real.sqrt 3) • (ω₂ - (1 / 2 : ℝ) • ω₁)

/-- Coherent unit vector orthogonal to `ω₂` in `span {ω₁, ω₂}` satisfying `⟪ω₂⊥, ω₁⟫ < 0`. -/
noncomputable def equilateralPerp₂ (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (2 / Real.sqrt 3) • ((1 / 2 : ℝ) • ω₂ - ω₁)

theorem equilateralPerp₁_def (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    equilateralPerp₁ ω₁ ω₂ = (2 / Real.sqrt 3) • (ω₂ - (1 / 2 : ℝ) • ω₁) := rfl

theorem equilateralPerp₂_def (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    equilateralPerp₂ ω₁ ω₂ = (2 / Real.sqrt 3) • ((1 / 2 : ℝ) • ω₂ - ω₁) := rfl

theorem equilateralPerp₁_mem_span (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    equilateralPerp₁ ω₁ ω₂ ∈ Submodule.span ℝ {ω₁, ω₂} :=
  Submodule.smul_mem _ _ <| Submodule.sub_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem equilateralPerp₂_mem_span (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    equilateralPerp₂ ω₁ ω₂ ∈ Submodule.span ℝ {ω₁, ω₂} :=
  Submodule.smul_mem _ _ <| Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))

private theorem sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
private theorem sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem equilateral_ω₂_eq (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ω₂ = (1 / 2 : ℝ) • ω₁ + (Real.sqrt 3 / 2) • equilateralPerp₁ ω₁ ω₂ := by
  rw [equilateralPerp₁_def, smul_smul,
    show (Real.sqrt 3 / 2) * (2 / Real.sqrt 3) = 1 by field_simp [sqrt_three_ne_zero], one_smul]
  abel

theorem equilateral_ω₁_eq (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ω₁ = (1 / 2 : ℝ) • ω₂ - (Real.sqrt 3 / 2) • equilateralPerp₂ ω₁ ω₂ := by
  rw [equilateralPerp₂_def, smul_smul,
    show (Real.sqrt 3 / 2) * (2 / Real.sqrt 3) = 1 by field_simp [sqrt_three_ne_zero], one_smul]
  abel

theorem inner_equilateralPerp₁_left {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ⟪equilateralPerp₁ ω₁ ω₂, ω₁⟫ = 0 := by
  have h11 : ⟪ω₁, ω₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  rw [equilateralPerp₁_def, inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm ω₁ ω₂,
    inner_eq_half_of_equilateral h₁ h₂ h₃, h11]; ring

theorem inner_equilateralPerp₁_right {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ⟪equilateralPerp₁ ω₁ ω₂, ω₂⟫ = Real.sqrt 3 / 2 := by
  have h22 : ⟪ω₂, ω₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  rw [equilateralPerp₁_def, inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, h22, inner_eq_half_of_equilateral h₁ h₂ h₃]
  field_simp [sqrt_three_ne_zero]; rw [sq_sqrt_three]; norm_num

theorem inner_equilateralPerp₂_right {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ⟪equilateralPerp₂ ω₁ ω₂, ω₂⟫ = 0 := by
  have h22 : ⟪ω₂, ω₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  rw [equilateralPerp₂_def, inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, h22,
    inner_eq_half_of_equilateral h₁ h₂ h₃]; ring

theorem inner_equilateralPerp₂_left {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ⟪equilateralPerp₂ ω₁ ω₂, ω₁⟫ = -(Real.sqrt 3 / 2) := by
  have h11 : ⟪ω₁, ω₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  rw [equilateralPerp₂_def, inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm ω₁ ω₂,
    inner_eq_half_of_equilateral h₁ h₂ h₃, h11]
  field_simp [sqrt_three_ne_zero]; rw [sq_sqrt_three]; norm_num

theorem inner_equilateralPerp₁_equilateralPerp₂ {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ⟪equilateralPerp₁ ω₁ ω₂, equilateralPerp₂ ω₁ ω₂⟫ = 1 / 2 := by
  rw [equilateralPerp₁_def, inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_left,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm (equilateralPerp₂ ω₁ ω₂) ω₂,
    inner_equilateralPerp₂_right h₁ h₂ h₃, real_inner_comm (equilateralPerp₂ ω₁ ω₂) ω₁,
    inner_equilateralPerp₂_left h₁ h₂ h₃]
  field_simp [sqrt_three_ne_zero]; ring

theorem norm_equilateralPerp₁ {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ‖equilateralPerp₁ ω₁ ω₂‖ = 1 := by
  have hsq : ‖equilateralPerp₁ ω₁ ω₂‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, equilateralPerp₁_def, inner_smul_right, inner_sub_right,
      inner_smul_right, ← equilateralPerp₁_def, inner_equilateralPerp₁_right h₁ h₂ h₃,
      inner_equilateralPerp₁_left h₁ h₂ h₃]; field_simp [sqrt_three_ne_zero]; ring
  nlinarith [norm_nonneg (equilateralPerp₁ ω₁ ω₂)]

theorem norm_equilateralPerp₂ {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ‖equilateralPerp₂ ω₁ ω₂‖ = 1 := by
  have hsq : ‖equilateralPerp₂ ω₁ ω₂‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, equilateralPerp₂_def, inner_smul_right, inner_sub_right,
      inner_smul_right, ← equilateralPerp₂_def, inner_equilateralPerp₂_right h₁ h₂ h₃,
      inner_equilateralPerp₂_left h₁ h₂ h₃]; field_simp [sqrt_three_ne_zero]; ring
  nlinarith [norm_nonneg (equilateralPerp₂ ω₁ ω₂)]

/-- Existence and exact inner-product characterization of the coherent equilateral basis vectors
`ω₁p, ω₂p ∈ span {ω₁, ω₂}` for any equilateral unit vectors `(ω₁, ω₂)`. -/
theorem exists_coherentEquilateralBasis {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ∃ ω₁p ω₂p : EuclideanSpace ℝ (Fin d),
      ω₁p ∈ Submodule.span ℝ {ω₁, ω₂} ∧ ω₂p ∈ Submodule.span ℝ {ω₁, ω₂} ∧
      ‖ω₁p‖ = 1 ∧ ‖ω₂p‖ = 1 ∧ ⟪ω₁p, ω₁⟫ = 0 ∧ ⟪ω₁p, ω₂⟫ = Real.sqrt 3 / 2 ∧
      ⟪ω₂p, ω₂⟫ = 0 ∧ ⟪ω₂p, ω₁⟫ = -(Real.sqrt 3 / 2) ∧ ⟪ω₁p, ω₂p⟫ = 1 / 2 :=
  ⟨equilateralPerp₁ ω₁ ω₂, equilateralPerp₂ ω₁ ω₂,
    equilateralPerp₁_mem_span ω₁ ω₂, equilateralPerp₂_mem_span ω₁ ω₂,
    norm_equilateralPerp₁ h₁ h₂ h₃, norm_equilateralPerp₂ h₁ h₂ h₃,
    inner_equilateralPerp₁_left h₁ h₂ h₃, inner_equilateralPerp₁_right h₁ h₂ h₃,
    inner_equilateralPerp₂_right h₁ h₂ h₃, inner_equilateralPerp₂_left h₁ h₂ h₃,
    inner_equilateralPerp₁_equilateralPerp₂ h₁ h₂ h₃⟩

/-- The four coherent equilateral basis vectors of `planeSpanSubspace ω₁ ω₂`. -/
noncomputable def equilateralPlaneVec (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    Fin 4 → planeSpanSubspace ω₁ ω₂
  | 0 => ⟨(ω₁, 0), (mem_planeSpanSubspace_iff _ _ _).mpr
      ⟨Submodule.subset_span (by simp), zero_mem _⟩⟩
  | 1 => ⟨(equilateralPerp₁ ω₁ ω₂, 0), (mem_planeSpanSubspace_iff _ _ _).mpr
      ⟨equilateralPerp₁_mem_span ω₁ ω₂, zero_mem _⟩⟩
  | 2 => ⟨(0, ω₂), (mem_planeSpanSubspace_iff _ _ _).mpr
      ⟨zero_mem _, Submodule.subset_span (by simp)⟩⟩
  | 3 => ⟨(0, equilateralPerp₂ ω₁ ω₂), (mem_planeSpanSubspace_iff _ _ _).mpr
      ⟨zero_mem _, equilateralPerp₂_mem_span ω₁ ω₂⟩⟩

private theorem forall_fin4 (P : Fin 4 → Prop) : (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦
    match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3⟩

private theorem coord_eq_zero_of_ortho {g₀ g₁ : ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    (h : g₀ • u + g₁ • v = 0) (hu : ⟪u, u⟫ = 1) (huv : ⟪v, u⟫ = 0) : g₀ = 0 := by
  have h0 := congrArg (fun w ↦ ⟪w, u⟫) h
  rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial, inner_zero_left, hu, huv] at h0
  linarith

/-- Linear independence of `equilateralPlaneVec` for an equilateral unit pair. -/
theorem linearIndependent_equilateralPlaneVec {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    LinearIndependent ℝ (equilateralPlaneVec ω₁ ω₂) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hcoe : (∑ i : Fin 4, g i • (equilateralPlaneVec ω₁ ω₂ i :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = 0 := by
    simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using
      congrArg Subtype.val hg
  rw [Fin.sum_univ_four] at hcoe
  have hfst : g 0 • ω₁ + g 1 • equilateralPerp₁ ω₁ ω₂ = 0 := by
    simpa [equilateralPlaneVec] using congrArg Prod.fst hcoe
  have hsnd : g 2 • ω₂ + g 3 • equilateralPerp₂ ω₁ ω₂ = 0 := by
    simpa [equilateralPlaneVec] using congrArg Prod.snd hcoe
  have h11 : ⟪ω₁, ω₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have hp11 : ⟪equilateralPerp₁ ω₁ ω₂, equilateralPerp₁ ω₁ ω₂⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_equilateralPerp₁ h₁ h₂ h₃, one_pow]
  have h22 : ⟪ω₂, ω₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have hp22 : ⟪equilateralPerp₂ ω₁ ω₂, equilateralPerp₂ ω₁ ω₂⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_equilateralPerp₂ h₁ h₂ h₃, one_pow]
  have hp1 := inner_equilateralPerp₁_left h₁ h₂ h₃
  have hp2 := inner_equilateralPerp₂_right h₁ h₂ h₃
  have hfst' : g 1 • equilateralPerp₁ ω₁ ω₂ + g 0 • ω₁ = 0 := by rwa [add_comm] at hfst
  have hsnd' : g 3 • equilateralPerp₂ ω₁ ω₂ + g 2 • ω₂ = 0 := by rwa [add_comm] at hsnd
  exact (forall_fin4 _).mpr ⟨coord_eq_zero_of_ortho hfst h11 hp1,
    coord_eq_zero_of_ortho hfst' hp11 (by rw [real_inner_comm]; exact hp1),
    coord_eq_zero_of_ortho hsnd h22 hp2,
    coord_eq_zero_of_ortho hsnd' hp22 (by rw [real_inner_comm]; exact hp2)⟩

/-- Spanning property of `equilateralPlaneVec` inside `planeSpanSubspace ω₁ ω₂`. -/
theorem top_le_span_equilateralPlaneVec (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ⊤ ≤ Submodule.span ℝ (Set.range (equilateralPlaneVec ω₁ ω₂)) := by
  intro z _
  rcases (mem_planeSpanSubspace_iff ω₁ ω₂ z.1).mp z.2 with ⟨hz1, hz2⟩
  rcases Submodule.mem_span_pair.mp hz1 with ⟨c₁, c₂, hc⟩
  rcases Submodule.mem_span_pair.mp hz2 with ⟨d₁, d₂, hd⟩
  have hsum : (c₁ + c₂ / 2) • equilateralPlaneVec ω₁ ω₂ 0 +
      (c₂ * (Real.sqrt 3 / 2)) • equilateralPlaneVec ω₁ ω₂ 1 +
      (d₁ / 2 + d₂) • equilateralPlaneVec ω₁ ω₂ 2 +
      (-(d₁ * (Real.sqrt 3 / 2))) • equilateralPlaneVec ω₁ ω₂ 3 = z := by
    apply Subtype.ext; apply Prod.ext
    · have hcomb : (c₁ + c₂ / 2) • ω₁ +
          (c₂ * (Real.sqrt 3 / 2)) • equilateralPerp₁ ω₁ ω₂ = c₁ • ω₁ + c₂ • ω₂ := by
        calc _ = c₁ • ω₁ + c₂ • ((1 / 2 : ℝ) • ω₁ +
              (Real.sqrt 3 / 2) • equilateralPerp₁ ω₁ ω₂) := by ext k; simp; ring
          _ = c₁ • ω₁ + c₂ • ω₂ := by rw [← equilateral_ω₂_eq ω₁ ω₂]
      simpa [equilateralPlaneVec, hc] using hcomb
    · have hcomb : (d₁ / 2 + d₂) • ω₂ +
          (-(d₁ * (Real.sqrt 3 / 2))) • equilateralPerp₂ ω₁ ω₂ = d₁ • ω₁ + d₂ • ω₂ := by
        calc _ = d₁ • ((1 / 2 : ℝ) • ω₂ - (Real.sqrt 3 / 2) • equilateralPerp₂ ω₁ ω₂) +
              d₂ • ω₂ := by ext k; simp; ring
          _ = d₁ • ω₁ + d₂ • ω₂ := by rw [← equilateral_ω₁_eq ω₁ ω₂]
      simpa [equilateralPlaneVec, hd] using hcomb
  rw [← hsum]
  repeat' apply Submodule.add_mem _
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

/-- Coherent 4-element basis `((ω₁, 0), (ω₁⊥, 0), (0, ω₂), (0, ω₂⊥))` of
`planeSpanSubspace ω₁ ω₂` for an equilateral pair `(ω₁, ω₂)`. -/
noncomputable def equilateralPlaneBasis {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    Module.Basis (Fin 4) ℝ (planeSpanSubspace ω₁ ω₂) :=
  Module.Basis.mk (linearIndependent_equilateralPlaneVec h₁ h₂ h₃)
    (top_le_span_equilateralPlaneVec ω₁ ω₂)

@[simp] theorem coe_equilateralPlaneBasis_zero {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ((equilateralPlaneBasis h₁ h₂ h₃ 0 : planeSpanSubspace ω₁ ω₂) :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = (ω₁, 0) := by
  simp [equilateralPlaneBasis, equilateralPlaneVec]

@[simp] theorem coe_equilateralPlaneBasis_one {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ((equilateralPlaneBasis h₁ h₂ h₃ 1 : planeSpanSubspace ω₁ ω₂) :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =
      (equilateralPerp₁ ω₁ ω₂, 0) := by
  simp [equilateralPlaneBasis, equilateralPlaneVec]

@[simp] theorem coe_equilateralPlaneBasis_two {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ((equilateralPlaneBasis h₁ h₂ h₃ 2 : planeSpanSubspace ω₁ ω₂) :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = (0, ω₂) := by
  simp [equilateralPlaneBasis, equilateralPlaneVec]

@[simp] theorem coe_equilateralPlaneBasis_three {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    ((equilateralPlaneBasis h₁ h₂ h₃ 3 : planeSpanSubspace ω₁ ω₂) :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =
      (0, equilateralPerp₂ ω₁ ω₂) := by
  simp [equilateralPlaneBasis, equilateralPlaneVec]

end EquilateralBasis

/-! ### 4. Explicit 4×4 matrix representation on `F` -/

section RestrictedMatrices

variable {d : ℕ}

/-- Explicit `4 × 4` matrix of `A_a(ω₁)` in `equilateralPlaneBasis`. -/
noncomputable def restrictedMatA (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => -r
    | 1, 1 => 1
    | 2, 0 => -(1 + r) / 4
    | 2, 2 => 1
    | 3, 0 => Real.sqrt 3 * (1 + r) / 4
    | 3, 3 => 1
    | _, _ => 0

/-- Explicit `4 × 4` matrix of `A_b(ω₂)` in `equilateralPlaneBasis`. -/
noncomputable def restrictedMatB (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 2 => -(1 + r) / 4
    | 1, 1 => 1
    | 1, 2 => -(Real.sqrt 3 * (1 + r) / 4)
    | 2, 2 => -r
    | 3, 3 => 1
    | _, _ => 0

/-- Explicit `4 × 4` matrix of `A_c(ω₃)` in `equilateralPlaneBasis`. -/
noncomputable def restrictedMatC (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => (7 - r) / 8
    | 0, 1 => Real.sqrt 3 * (1 + r) / 8
    | 0, 2 => -(1 + r) / 8
    | 0, 3 => -(Real.sqrt 3 * (1 + r) / 8)
    | 1, 0 => Real.sqrt 3 * (1 + r) / 8
    | 1, 1 => (5 - 3 * r) / 8
    | 1, 2 => Real.sqrt 3 * (1 + r) / 8
    | 1, 3 => 3 * (1 + r) / 8
    | 2, 0 => -(1 + r) / 8
    | 2, 1 => Real.sqrt 3 * (1 + r) / 8
    | 2, 2 => (7 - r) / 8
    | 2, 3 => -(Real.sqrt 3 * (1 + r) / 8)
    | 3, 0 => -(Real.sqrt 3 * (1 + r) / 8)
    | 3, 1 => 3 * (1 + r) / 8
    | 3, 2 => -(Real.sqrt 3 * (1 + r) / 8)
    | 3, 3 => (5 - 3 * r) / 8

/-- Explicit `4 × 4` matrix of `\overline{\mathfrak{A}}_\infty` in `equilateralPlaneBasis`
(`\eqref{EQUATSS3.5MatrixAlim_ResF}`). -/
noncomputable def restrictedLimitingMat (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => (-r ^ 3 + 5 * r ^ 2 - 59 * r - 1) / 64
    | 0, 1 => Real.sqrt 3 * (r + 1) / 8
    | 0, 2 => (r ^ 2 - 4 * r - 5) / 16
    | 0, 3 => -(Real.sqrt 3 * (r + 1) / 8)
    | 1, 0 => Real.sqrt 3 * (r ^ 3 + 3 * r ^ 2 + 11 * r + 9) / 64
    | 1, 1 => (5 - 3 * r) / 8
    | 1, 2 => -(Real.sqrt 3 * (r ^ 2 + 4 * r + 3) / 16)
    | 1, 3 => (3 * r + 3) / 8
    | 2, 0 => (-r ^ 3 + 17 * r ^ 2 + 13 * r - 5) / 64
    | 2, 1 => Real.sqrt 3 * (r + 1) / 8
    | 2, 2 => (r ^ 2 - 16 * r - 1) / 16
    | 2, 3 => -(Real.sqrt 3 * (r + 1) / 8)
    | 3, 0 => Real.sqrt 3 * (-r ^ 3 + r ^ 2 + 13 * r + 11) / 64
    | 3, 1 => (3 * r + 3) / 8
    | 3, 2 => Real.sqrt 3 * (r ^ 2 - 1) / 16
    | 3, 3 => (5 - 3 * r) / 8

/-- Product identity `\overline{\mathfrak{A}}_\infty = A_{\mathfrak{c}} A_{\mathfrak{b}}
A_{\mathfrak{a}}` at the `4 × 4` matrix level. -/
theorem restrictedLimitingMat_eq_mul (r : ℝ) :
    restrictedLimitingMat r = restrictedMatC r * restrictedMatB r * restrictedMatA r := by
  refine Matrix.ext fun i j ↦ ?_
  revert i j
  simp only [forall_fin4, Matrix.mul_apply, Fin.sum_univ_four,
    restrictedLimitingMat, restrictedMatA, restrictedMatB, restrictedMatC, Matrix.of_apply]
  repeat' constructor
  all_goals ring_nf
  all_goals rw [sq_sqrt_three]
  all_goals ring

private theorem toMatrix_eq_of_columns {M : Type*} [AddCommGroup M] [Module ℝ M]
    (b : Module.Basis (Fin 4) ℝ M) (T : Module.End ℝ M) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h0 : T (b 0) = ∑ i : Fin 4, A i 0 • b i) (h1 : T (b 1) = ∑ i : Fin 4, A i 1 • b i)
    (h2 : T (b 2) = ∑ i : Fin 4, A i 2 • b i) (h3 : T (b 3) = ∑ i : Fin 4, A i 3 • b i) :
    LinearMap.toMatrix b b T = A := by
  have hT : T = Matrix.toLin b b A := by
    apply b.ext; intro j; rw [Matrix.toLin_self]
    match j with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  rw [hT, LinearMap.toMatrix_toLin]

/-- Matrix of `restrictedOpA r ω₁ ω₂` in `equilateralPlaneBasis` equals `restrictedMatA r`. -/
theorem toMatrix_restrictedOpA (r : ℝ) {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    LinearMap.toMatrix (equilateralPlaneBasis h₁ h₂ h₃) (equilateralPlaneBasis h₁ h₂ h₃)
        (restrictedOpA r ω₁ ω₂) = restrictedMatA r := by
  have h11 : ⟪ω₁, ω₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h1p : ⟪ω₁, equilateralPerp₁ ω₁ ω₂⟫ = 0 := by
    rw [real_inner_comm]; exact inner_equilateralPerp₁_left h₁ h₂ h₃
  refine toMatrix_eq_of_columns _ _ _ ?_ ?_ ?_ ?_ <;>
    (apply Subtype.ext; rw [coe_restrictedOpA_apply, Submodule.coe_sum, Fin.sum_univ_four];
     simp only [Submodule.coe_smul, restrictedMatA, Matrix.of_apply,
       coe_equilateralPlaneBasis_zero, coe_equilateralPlaneBasis_one,
       coe_equilateralPlaneBasis_two, coe_equilateralPlaneBasis_three])
  · rw [collisionMatrixA_apply, h11]; apply Prod.ext
    · ext k; simp; ring
    · rw [equilateralPerp₂_def]; ext k; simp; field_simp [sqrt_three_ne_zero]; ring
  · simp [h1p]
  · simp
  · simp

/-- Matrix of `restrictedOpB r ω₁ ω₂` in `equilateralPlaneBasis` equals `restrictedMatB r`. -/
theorem toMatrix_restrictedOpB (r : ℝ) {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) :
    LinearMap.toMatrix (equilateralPlaneBasis h₁ h₂ h₃) (equilateralPlaneBasis h₁ h₂ h₃)
        (restrictedOpB r ω₁ ω₂) = restrictedMatB r := by
  have h22 : ⟪ω₂, ω₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have h2p : ⟪ω₂, equilateralPerp₂ ω₁ ω₂⟫ = 0 := by
    rw [real_inner_comm]; exact inner_equilateralPerp₂_right h₁ h₂ h₃
  refine toMatrix_eq_of_columns _ _ _ ?_ ?_ ?_ ?_ <;>
    (apply Subtype.ext; rw [coe_restrictedOpB_apply, Submodule.coe_sum, Fin.sum_univ_four];
     simp only [Submodule.coe_smul, restrictedMatB, Matrix.of_apply,
       coe_equilateralPlaneBasis_zero, coe_equilateralPlaneBasis_one,
       coe_equilateralPlaneBasis_two, coe_equilateralPlaneBasis_three])
  · simp
  · simp
  · rw [collisionMatrixB_apply, h22]; apply Prod.ext
    · rw [equilateralPerp₁_def]; ext k; simp; field_simp [sqrt_three_ne_zero]; ring
    · ext k; simp; ring
  · simp [h2p]

/-- Matrix of `restrictedOpC r ω₁ ω₂ ω₃ hω₃` in `equilateralPlaneBasis` equals
`restrictedMatC r`. -/
theorem toMatrix_restrictedOpC (r : ℝ) {ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) (hω₃ : ω₃ = ω₂ - ω₁) :
    LinearMap.toMatrix (equilateralPlaneBasis h₁ h₂ h₃) (equilateralPlaneBasis h₁ h₂ h₃)
        (restrictedOpC r ω₁ ω₂ ω₃ hω₃) = restrictedMatC r := by
  have h11 : ⟪ω₁, ω₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have h22 : ⟪ω₂, ω₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have h12 : ⟪ω₁, ω₂⟫ = 1 / 2 := inner_eq_half_of_equilateral h₁ h₂ h₃
  have hc1 : ⟪ω₃, ω₁⟫ = -(1 / 2 : ℝ) := by
    rw [hω₃, inner_sub_left, real_inner_comm ω₁ ω₂, h12, h11]; ring
  have hc2 : ⟪ω₃, ω₂⟫ = 1 / 2 := by rw [hω₃, inner_sub_left, h22, h12]; ring
  have hcp1 : ⟪ω₃, equilateralPerp₁ ω₁ ω₂⟫ = Real.sqrt 3 / 2 := by
    rw [hω₃, inner_sub_left, real_inner_comm (equilateralPerp₁ ω₁ ω₂) ω₂,
      real_inner_comm (equilateralPerp₁ ω₁ ω₂) ω₁,
      inner_equilateralPerp₁_right h₁ h₂ h₃, inner_equilateralPerp₁_left h₁ h₂ h₃]; ring
  have hcp2 : ⟪ω₃, equilateralPerp₂ ω₁ ω₂⟫ = Real.sqrt 3 / 2 := by
    rw [hω₃, inner_sub_left, real_inner_comm (equilateralPerp₂ ω₁ ω₂) ω₂,
      real_inner_comm (equilateralPerp₂ ω₁ ω₂) ω₁,
      inner_equilateralPerp₂_right h₁ h₂ h₃, inner_equilateralPerp₂_left h₁ h₂ h₃]; ring
  refine toMatrix_eq_of_columns _ _ _ ?_ ?_ ?_ ?_ <;>
    (apply Subtype.ext; rw [coe_restrictedOpC_apply, Submodule.coe_sum, Fin.sum_univ_four];
     simp only [Submodule.coe_smul, restrictedMatC, Matrix.of_apply,
       coe_equilateralPlaneBasis_zero, coe_equilateralPlaneBasis_one,
       coe_equilateralPlaneBasis_two, coe_equilateralPlaneBasis_three];
     rw [collisionMatrixC_apply]; dsimp only)
  · rw [sub_zero, hc1, hω₃]; apply Prod.ext
    · rw [equilateralPerp₁_def]; ext k; simp; field_simp [sqrt_three_ne_zero]; ring
    · rw [equilateralPerp₂_def]; ext k; simp; field_simp [sqrt_three_ne_zero]; ring
  · rw [sub_zero, hcp1, hω₃]; apply Prod.ext
    · rw [equilateralPerp₁_def]; ext k; simp; field_simp [sqrt_three_ne_zero]
      rw [sq_sqrt_three]; ring
    · rw [equilateralPerp₂_def]; ext k; simp; field_simp [sqrt_three_ne_zero]
      rw [sq_sqrt_three]; ring
  · rw [inner_sub_right, inner_zero_right, zero_sub, hc2, hω₃]; apply Prod.ext
    · rw [equilateralPerp₁_def]; ext k; simp; field_simp [sqrt_three_ne_zero]; ring
    · rw [equilateralPerp₂_def]; ext k; simp; field_simp [sqrt_three_ne_zero]; ring
  · rw [inner_sub_right, inner_zero_right, zero_sub, hcp2, hω₃]; apply Prod.ext
    · rw [equilateralPerp₁_def]; ext k; simp; field_simp [sqrt_three_ne_zero]
      rw [sq_sqrt_three]; ring
    · rw [equilateralPerp₂_def]; ext k; simp; field_simp [sqrt_three_ne_zero]
      rw [sq_sqrt_three]; ring

/-- Matrix representation of `restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃` in `equilateralPlaneBasis`
equals `restrictedLimitingMat r` (`\eqref{EQUATSS3.5MatrixAlim_ResF}`). -/
theorem toMatrix_restrictedLimitingOp (r : ℝ) {ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) (hω₃ : ω₃ = ω₂ - ω₁) :
    LinearMap.toMatrix (equilateralPlaneBasis h₁ h₂ h₃) (equilateralPlaneBasis h₁ h₂ h₃)
        (restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃) = restrictedLimitingMat r := by
  rw [restrictedLimitingOp_eq_comp, LinearMap.toMatrix_comp (equilateralPlaneBasis h₁ h₂ h₃)
    (equilateralPlaneBasis h₁ h₂ h₃), LinearMap.toMatrix_comp (equilateralPlaneBasis h₁ h₂ h₃)
    (equilateralPlaneBasis h₁ h₂ h₃), toMatrix_restrictedOpA, toMatrix_restrictedOpB,
    toMatrix_restrictedOpC, ← Matrix.mul_assoc, ← restrictedLimitingMat_eq_mul]

/-- Existence of a genuine equilateral unit pair in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_equilateral_unit_pair_two :
    ∃ ω₁ ω₂ : EuclideanSpace ℝ (Fin 2), ‖ω₁‖ = 1 ∧ ‖ω₂‖ = 1 ∧ ‖ω₂ - ω₁‖ = 1 := by
  refine ⟨!₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2], ?_, ?_, ?_⟩
  · have h : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))]
  · have h : ‖(!₂[1 / 2, Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      field_simp; rw [sq_sqrt_three]; norm_num
    nlinarith [norm_nonneg (!₂[1 / 2, Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2))]
  · have h : ‖(!₂[1 / 2, Real.sqrt 3 / 2] - !₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      field_simp; rw [sq_sqrt_three]; norm_num
    nlinarith [norm_nonneg (!₂[1 / 2, Real.sqrt 3 / 2] - !₂[1, 0] : EuclideanSpace ℝ (Fin 2))]
end RestrictedMatrices

end Papers.arxiv_2402_13803
