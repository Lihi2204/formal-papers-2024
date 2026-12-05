module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabal S. Negi, "Asymptotic
   Center--Manifold for the Navier--Stokes", arXiv:2411.03727 (v1),
   https://arxiv.org/abs/2411.03727v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Problem Setup, Spatial Differential Operators, and Extended Navier--Stokes Pencil

This module formalizes Section 2 (`problem_setup`) of Prabal S. Negi,
*Asymptotic Center--Manifold for the Navier--Stokes* (`arXiv:2411.03727v1`).

## Main declarations

- `Papers.arxiv_2411_03727.spatialGrad`, `spatialDiv`, `spatialLaplacian`, `spatialAdvection`:
  concrete Fréchet-derivative differential operators on smooth complex velocity and pressure
  fields over `Fin d → ℝ`, together with the stationary Navier--Stokes residual
  `stationaryNSResidual` and exact parameter-extended deviation identity
  `extDeviationMomentum_eq_sub_stationary`.
- `Papers.arxiv_2411_03727.stdInner`, `extInner`: sesquilinear inner products (conjugate-linear
  in the first argument, linear in the second) on the standard velocity--pressure space `U × P`
  and the parameter-extended space `(U × P) × ℂ`.
- `Papers.arxiv_2411_03727.ceilVel`, `ceilState`, `ceilVelExt`: ceiling-bracket zero-padding
  embeddings $\lceil \boldsymbol{u} \rceil$, $\lceil \mathbb{u} \rceil$, and
  $\lceil \lceil \boldsymbol{u} \rceil \rceil$.
- `Papers.arxiv_2411_03727.massOpB`, `extMassOpB`: mass-projection linear operators
  $\mathsf{B}$ and $\widehat{\mathsf{B}}$ enforcing the algebraic incompressibility constraint.
- `Papers.arxiv_2411_03727.stdLinearOp`, `stdAdjointOp`, `extLinearOp`, `extAdjointOp`:
  standard and parameter-extended linearized Navier--Stokes operators $\mathcal{L}$,
  $\mathcal{L}^{\dagger}$, $\widehat{\mathcal{L}}$, $\widehat{\mathcal{L}}^{\dagger}$ and their
  exact adjoint identities `stdInner_stdAdjointOp` and `extInner_extAdjointOp`.
- `Papers.arxiv_2411_03727.nonlinearOpN`: the quadratic nonlinear operator
  $\mathcal{N}(\mathsf{x}, \boldsymbol{u}_s)$ of the decomposed extended system.

## Source correspondence

- Section 2.1 (`Notation`): `ceilVel`, `ceilState`, `ceilVelExt`, `massOpB`, `extMassOpB`.
- Section 2.2 (`The Standard Problem`, Eqs. (1)--(6)): `spatialGrad`, `spatialDiv`,
  `spatialLaplacian`, `spatialAdvection`, `stationaryNSResidual`, `stdLinearOp`, `stdAdjointOp`.
- Section 2.3 (`The Extended Problem`, Eqs. (7)--(12)): `extDeviationMomentum_eq_sub_stationary`,
  `extLinearOp`, `extAdjointOp`, `extInner_extAdjointOp`.
- Section 3.1 (`Problem Reformulation`, Eq. (15)): `nonlinearOpN`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03727

open scoped InnerProductSpace

/-! ### Concrete Spatial Differential Operators on `Fin d → ℝ` -/

/-- Partial derivative along the `i`-th coordinate of a function on `Fin d → ℝ`. -/
noncomputable def partialCoord {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) : E :=
  fderiv ℝ f x (Pi.single i 1)

lemma partialCoord_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    partialCoord i f x = fderiv ℝ f x (Pi.single i 1) := rfl

lemma partialCoord_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord i (f + g) x = partialCoord i f x + partialCoord i g x := by
  simp only [partialCoord_def, fderiv_add hf hg, add_apply]

lemma partialCoord_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (c : ℂ) {f : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (hf : DifferentiableAt ℝ f x) :
    partialCoord i (fun y ↦ c • f y) x = c • partialCoord i f x := by
  rw [partialCoord_def]
  change (fderiv ℝ (c • f) x) (Pi.single i 1) = c • partialCoord i f x
  rw [(hf.hasFDerivAt.const_smul c).fderiv]
  rfl

/-- Spatial gradient $(\nabla p)_i = \partial_i p$ of a complex scalar pressure field. -/
noncomputable def spatialGrad {d : ℕ} (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (i : Fin d) : ℂ :=
  partialCoord i p x

lemma spatialGrad_def {d : ℕ} (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (i : Fin d) :
    spatialGrad p x i = partialCoord i p x := rfl

@[simp]
lemma spatialGrad_apply {d : ℕ} (p : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (i : Fin d) :
    spatialGrad p x i = partialCoord i p x := rfl

lemma spatialGrad_add {d : ℕ} {p q : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    spatialGrad (p + q) x = spatialGrad p x + spatialGrad q x := by
  ext i
  exact partialCoord_add i hp hq

lemma spatialGrad_smul {d : ℕ} (c : ℂ) {p : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hp : DifferentiableAt ℝ p x) :
    spatialGrad (fun y ↦ c • p y) x = c • spatialGrad p x := by
  ext i
  exact partialCoord_smul i c hp

/-- Spatial divergence $\nabla \cdot \boldsymbol{u} = \sum_i \partial_i u_i$ of a complex
velocity field. -/
noncomputable def spatialDiv {d : ℕ} (u : (Fin d → ℝ) → (Fin d → ℂ)) (x : Fin d → ℝ) : ℂ :=
  ∑ i : Fin d, partialCoord i (fun y ↦ u y i) x

lemma spatialDiv_def {d : ℕ} (u : (Fin d → ℝ) → (Fin d → ℂ)) (x : Fin d → ℝ) :
    spatialDiv u x = ∑ i : Fin d, partialCoord i (fun y ↦ u y i) x := rfl

@[simp]
lemma spatialDiv_apply {d : ℕ} (u : (Fin d → ℝ) → (Fin d → ℂ)) (x : Fin d → ℝ) :
    spatialDiv u x = ∑ i : Fin d, partialCoord i (fun y ↦ u y i) x := rfl

lemma spatialDiv_add {d : ℕ} {u v : (Fin d → ℝ) → (Fin d → ℂ)} {x : Fin d → ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x)
    (hv : ∀ i, DifferentiableAt ℝ (fun y ↦ v y i) x) :
    spatialDiv (u + v) x = spatialDiv u x + spatialDiv v x := by
  simp only [spatialDiv_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact partialCoord_add i (hu i) (hv i)

lemma spatialDiv_smul {d : ℕ} (c : ℂ) {u : (Fin d → ℝ) → (Fin d → ℂ)} {x : Fin d → ℝ}
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x) :
    spatialDiv (fun y ↦ c • u y) x = c * spatialDiv u x := by
  simp only [spatialDiv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact partialCoord_smul i c (hu i)

/-- Componentwise vector Laplacian $(\nabla^2 \boldsymbol{u})_j = \sum_i \partial_i^2 u_j$. -/
noncomputable def spatialLaplacian {d : ℕ} (u : (Fin d → ℝ) → (Fin d → ℂ))
    (x : Fin d → ℝ) (j : Fin d) : ℂ :=
  ∑ i : Fin d, partialCoord i (fun y ↦ partialCoord i (fun z ↦ u z j) y) x

lemma spatialLaplacian_def {d : ℕ} (u : (Fin d → ℝ) → (Fin d → ℂ)) (x : Fin d → ℝ) (j : Fin d) :
    spatialLaplacian u x j =
      ∑ i : Fin d, partialCoord i (fun y ↦ partialCoord i (fun z ↦ u z j) y) x := rfl

@[simp]
lemma spatialLaplacian_apply {d : ℕ} (u : (Fin d → ℝ) → (Fin d → ℂ)) (x : Fin d → ℝ) (j : Fin d) :
    spatialLaplacian u x j =
      ∑ i : Fin d, partialCoord i (fun y ↦ partialCoord i (fun z ↦ u z j) y) x := rfl

lemma spatialLaplacian_add {d : ℕ} {u v : (Fin d → ℝ) → (Fin d → ℂ)} {x : Fin d → ℝ}
    (hu₁ : ∀ j y, DifferentiableAt ℝ (fun z ↦ u z j) y)
    (hv₁ : ∀ j y, DifferentiableAt ℝ (fun z ↦ v z j) y)
    (hu₂ : ∀ i j, DifferentiableAt ℝ (fun y ↦ partialCoord i (fun z ↦ u z j) y) x)
    (hv₂ : ∀ i j, DifferentiableAt ℝ (fun y ↦ partialCoord i (fun z ↦ v z j) y) x) :
    spatialLaplacian (u + v) x = spatialLaplacian u x + spatialLaplacian v x := by
  ext j
  simp only [spatialLaplacian_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ partialCoord i (fun z ↦ u z j + v z j) y) =
      (fun y ↦ partialCoord i (fun z ↦ u z j) y) +
      (fun y ↦ partialCoord i (fun z ↦ v z j) y) := by
    ext y
    exact partialCoord_add i (hu₁ j y) (hv₁ j y)
  rw [hfun]
  exact partialCoord_add i (hu₂ i j) (hv₂ i j)

lemma spatialLaplacian_smul {d : ℕ} (c : ℂ) {u : (Fin d → ℝ) → (Fin d → ℂ)} {x : Fin d → ℝ}
    (hu₁ : ∀ j y, DifferentiableAt ℝ (fun z ↦ u z j) y)
    (hu₂ : ∀ i j, DifferentiableAt ℝ (fun y ↦ partialCoord i (fun z ↦ u z j) y) x) :
    spatialLaplacian (fun y ↦ c • u y) x = c • spatialLaplacian u x := by
  ext j
  simp only [spatialLaplacian_def, Pi.smul_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ partialCoord i (fun z ↦ c • u z j) y) =
      (fun y ↦ c • partialCoord i (fun z ↦ u z j) y) := by
    ext y
    exact partialCoord_smul i c (hu₁ j y)
  rw [hfun]
  exact partialCoord_smul i c (hu₂ i j)

/-- Convective nonlinear advection $(\boldsymbol{u} \cdot \nabla \boldsymbol{v})_j =
\sum_i u_i \partial_i v_j$. -/
noncomputable def spatialAdvection {d : ℕ} (u v : (Fin d → ℝ) → (Fin d → ℂ))
    (x : Fin d → ℝ) (j : Fin d) : ℂ :=
  ∑ i : Fin d, u x i * partialCoord i (fun y ↦ v y j) x

lemma spatialAdvection_def {d : ℕ} (u v : (Fin d → ℝ) → (Fin d → ℂ)) (x : Fin d → ℝ) (j : Fin d) :
    spatialAdvection u v x j = ∑ i : Fin d, u x i * partialCoord i (fun y ↦ v y j) x := rfl

@[simp]
lemma spatialAdvection_apply {d : ℕ} (u v : (Fin d → ℝ) → (Fin d → ℂ))
    (x : Fin d → ℝ) (j : Fin d) :
    spatialAdvection u v x j = ∑ i : Fin d, u x i * partialCoord i (fun y ↦ v y j) x := rfl

lemma spatialAdvection_add_left {d : ℕ} (u₁ u₂ v : (Fin d → ℝ) → (Fin d → ℂ)) (x : Fin d → ℝ) :
    spatialAdvection (u₁ + u₂) v x = spatialAdvection u₁ v x + spatialAdvection u₂ v x := by
  ext j
  simp only [spatialAdvection_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma spatialAdvection_add_right {d : ℕ} (u : (Fin d → ℝ) → (Fin d → ℂ))
    {v₁ v₂ : (Fin d → ℝ) → (Fin d → ℂ)} {x : Fin d → ℝ}
    (hv₁ : ∀ j, DifferentiableAt ℝ (fun y ↦ v₁ y j) x)
    (hv₂ : ∀ j, DifferentiableAt ℝ (fun y ↦ v₂ y j) x) :
    spatialAdvection u (v₁ + v₂) x = spatialAdvection u v₁ x + spatialAdvection u v₂ x := by
  ext j
  simp only [spatialAdvection_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : (fun y ↦ v₁ y j + v₂ y j) = (fun y ↦ v₁ y j) + (fun y ↦ v₂ y j) := rfl
  rw [hsum, partialCoord_add i (hv₁ j) (hv₂ j), mul_add]

/-- Stationary Navier--Stokes momentum residual
$-\boldsymbol{U}^0 \cdot \nabla \boldsymbol{U}^0 - \nabla P^0 + \mathrm{Re}_c^{-1} \nabla^2
\boldsymbol{U}^0$ at point `x`. -/
noncomputable def stationaryNSResidual {d : ℕ} (invRec : ℂ)
    (U0 : (Fin d → ℝ) → (Fin d → ℂ)) (P0 : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : Fin d → ℂ :=
  -spatialAdvection U0 U0 x - spatialGrad P0 x + invRec • spatialLaplacian U0 x

lemma stationaryNSResidual_def {d : ℕ} (invRec : ℂ)
    (U0 : (Fin d → ℝ) → (Fin d → ℂ)) (P0 : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    stationaryNSResidual invRec U0 P0 x =
      -spatialAdvection U0 U0 x - spatialGrad P0 x + invRec • spatialLaplacian U0 x := rfl

/-- Exact algebraic decomposition of the parameter-extended Navier--Stokes momentum right-hand
side at $\mathrm{Re}^{-1} = \mathrm{Re}_c^{-1}(1 - \eta)$ around a stationary base flow
$(\boldsymbol{U}^0, P^0)$ satisfying `stationaryNSResidual invRec U0 P0 x = 0`. -/
theorem extDeviationMomentum_eq_sub_stationary {d : ℕ} (invRec η : ℂ)
    {U0 u : (Fin d → ℝ) → (Fin d → ℂ)} {P0 p : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hU0_stat : stationaryNSResidual invRec U0 P0 x = 0)
    (hU0_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ U0 y j) x)
    (hu_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ u y j) x)
    (hP0_diff : DifferentiableAt ℝ P0 x)
    (hp_diff : DifferentiableAt ℝ p x)
    (hU0_lap1 : ∀ j y, DifferentiableAt ℝ (fun z ↦ U0 z j) y)
    (hu_lap1 : ∀ j y, DifferentiableAt ℝ (fun z ↦ u z j) y)
    (hU0_lap2 : ∀ i j, DifferentiableAt ℝ (fun y ↦ partialCoord i (fun z ↦ U0 z j) y) x)
    (hu_lap2 : ∀ i j, DifferentiableAt ℝ (fun y ↦ partialCoord i (fun z ↦ u z j) y) x) :
    -spatialAdvection (U0 + u) (U0 + u) x - spatialGrad (P0 + p) x +
        (invRec * (1 - η)) • spatialLaplacian (U0 + u) x =
      (invRec • spatialLaplacian u x - spatialAdvection U0 u x - spatialAdvection u U0 x -
        spatialGrad p x - (invRec * η) • spatialLaplacian U0 x) -
        spatialAdvection u u x - (invRec * η) • spatialLaplacian u x := by
  rw [spatialAdvection_add_left,
    spatialAdvection_add_right U0 hU0_diff hu_diff,
    spatialAdvection_add_right u hU0_diff hu_diff,
    spatialGrad_add hP0_diff hp_diff,
    spatialLaplacian_add hU0_lap1 hu_lap1 hU0_lap2 hu_lap2]
  have hstat : -spatialAdvection U0 U0 x - spatialGrad P0 x + invRec • spatialLaplacian U0 x = 0 :=
    hU0_stat
  ext j
  have hstat_j := congr_fun hstat j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hstat_j ⊢
  linear_combination hstat_j

/-! ### Complex Inner-Product Block Spaces, Ceiling Brackets, and Mass Operators -/

/-- Standard sesquilinear inner product on `U × P` (conjugate-linear in the first argument,
linear in the second). -/
def stdInner {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (u₁ u₂ : U × P) : ℂ :=
  ⟪u₁.1, u₂.1⟫_ℂ + ⟪u₁.2, u₂.2⟫_ℂ

lemma stdInner_def {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (u₁ u₂ : U × P) :
    stdInner u₁ u₂ = ⟪u₁.1, u₂.1⟫_ℂ + ⟪u₁.2, u₂.2⟫_ℂ := rfl

@[simp]
lemma stdInner_apply {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (u₁ u₂ : U × P) :
    stdInner u₁ u₂ = ⟪u₁.1, u₂.1⟫_ℂ + ⟪u₁.2, u₂.2⟫_ℂ := rfl

lemma stdInner_smul_left {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (c : ℂ) (u₁ u₂ : U × P) :
    stdInner (c • u₁) u₂ = starRingEnd ℂ c * stdInner u₁ u₂ := by
  simp only [stdInner_def, Prod.smul_fst, Prod.smul_snd, inner_smul_left, mul_add]

lemma stdInner_smul_right {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (c : ℂ) (u₁ u₂ : U × P) :
    stdInner u₁ (c • u₂) = c * stdInner u₁ u₂ := by
  simp only [stdInner_def, Prod.smul_fst, Prod.smul_snd, inner_smul_right, mul_add]

/-- Extended sesquilinear inner product on `(U × P) × ℂ` (conjugate-linear in the first argument,
linear in the second). -/
def extInner {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (w₁ w₂ : (U × P) × ℂ) : ℂ :=
  stdInner w₁.1 w₂.1 + starRingEnd ℂ w₁.2 * w₂.2

lemma extInner_def {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (w₁ w₂ : (U × P) × ℂ) :
    extInner w₁ w₂ = stdInner w₁.1 w₂.1 + starRingEnd ℂ w₁.2 * w₂.2 := rfl

@[simp]
lemma extInner_apply {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (w₁ w₂ : (U × P) × ℂ) :
    extInner w₁ w₂ = stdInner w₁.1 w₂.1 + starRingEnd ℂ w₁.2 * w₂.2 := rfl

lemma extInner_smul_left {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (c : ℂ) (w₁ w₂ : (U × P) × ℂ) :
    extInner (c • w₁) w₂ = starRingEnd ℂ c * extInner w₁ w₂ := by
  simp only [extInner_def, Prod.smul_fst, Prod.smul_snd, stdInner_smul_left, smul_eq_mul,
    map_mul]
  ring

lemma extInner_smul_right {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (c : ℂ) (w₁ w₂ : (U × P) × ℂ) :
    extInner w₁ (c • w₂) = c * extInner w₁ w₂ := by
  simp only [extInner_def, Prod.smul_fst, Prod.smul_snd, stdInner_smul_right, smul_eq_mul]
  ring

/-- Single ceiling bracket $\lceil \boldsymbol{u} \rceil = (\boldsymbol{u}, 0)$ embedding a
velocity field into `U × P` with zero pressure component. -/
def ceilVel {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P] :
    U →ₗ[ℂ] U × P where
  toFun u := (u, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

lemma ceilVel_def {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U) : ceilVel (P := P) u = (u, 0) := rfl

@[simp]
lemma ceilVel_apply {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U) : ceilVel (P := P) u = (u, 0) := rfl

/-- Ceiling bracket $\lceil \mathbb{u} \rceil = (\mathbb{u}, 0)$ embedding a standard state
into the extended space `(U × P) × ℂ` with zero parameter component. -/
def ceilState {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P] :
    (U × P) →ₗ[ℂ] (U × P) × ℂ where
  toFun u := (u, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

lemma ceilState_def {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U × P) : ceilState u = (u, 0) := rfl

@[simp]
lemma ceilState_apply {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U × P) : ceilState u = (u, 0) := rfl

/-- Double ceiling bracket $\lceil \lceil \boldsymbol{u} \rceil \rceil = ((\boldsymbol{u}, 0), 0)$
embedding a velocity field into `(U × P) × ℂ`. -/
def ceilVelExt {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P] :
    U →ₗ[ℂ] (U × P) × ℂ :=
  ceilState.comp ceilVel

lemma ceilVelExt_def {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U) : ceilVelExt (P := P) u = ((u, 0), 0) := rfl

@[simp]
lemma ceilVelExt_apply {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U) : ceilVelExt (P := P) u = ((u, 0), 0) := rfl

/-- Mass projection matrix $\mathsf{B} = \mathrm{diag}(1, 0)$ on `U × P`. -/
def massOpB {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P] :
    (U × P) →ₗ[ℂ] (U × P) where
  toFun u := (u.1, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

lemma massOpB_def {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U × P) : massOpB u = (u.1, 0) := rfl

@[simp]
lemma massOpB_apply {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U × P) : massOpB u = (u.1, 0) := rfl

@[simp]
lemma massOpB_ceilVel {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (u : U) : massOpB (ceilVel (P := P) u) = ceilVel u := rfl

lemma stdInner_massOpB_left {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (u₁ u₂ : U × P) :
    stdInner (massOpB u₁) u₂ = ⟪u₁.1, u₂.1⟫_ℂ := by
  simp

lemma stdInner_massOpB_right {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (u₁ u₂ : U × P) :
    stdInner u₁ (massOpB u₂) = ⟪u₁.1, u₂.1⟫_ℂ := by
  simp

/-- Extended mass projection matrix $\widehat{\mathsf{B}} = \mathrm{diag}(1, 0, 1)$ on
`(U × P) × ℂ`. -/
def extMassOpB {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P] :
    ((U × P) × ℂ) →ₗ[ℂ] ((U × P) × ℂ) where
  toFun w := (massOpB w.1, w.2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

lemma extMassOpB_def {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (w : (U × P) × ℂ) : extMassOpB w = (massOpB w.1, w.2) := rfl

@[simp]
lemma extMassOpB_apply {U P : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid P] [Module ℂ P]
    (w : (U × P) × ℂ) : extMassOpB w = (massOpB w.1, w.2) := rfl

@[simp]
lemma extMassOpB_ceilState {U P : Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid P] [Module ℂ P] (u : U × P) :
    extMassOpB (ceilState u) = ceilState (massOpB u) := rfl

lemma extInner_extMassOpB_right {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (w₁ w₂ : (U × P) × ℂ) :
    extInner w₁ (extMassOpB w₂) =
      stdInner w₁.1 (massOpB w₂.1) + starRingEnd ℂ w₁.2 * w₂.2 := rfl

/-! ### Standard and Extended Linearized Operators and Adjoints -/

/-- Standard linearized Navier--Stokes block operator $\mathcal{L}(\boldsymbol{u}, p) =
(\mathcal{L}_{uu}\boldsymbol{u} - \nabla p, \nabla \cdot \boldsymbol{u})$ (Eq. (4)). -/
def stdLinearOp {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (Luu : U →ₗ[ℂ] U) (gradOp : P →ₗ[ℂ] U) (divOp : U →ₗ[ℂ] P) :
    (U × P) →ₗ[ℂ] (U × P) where
  toFun u := (Luu u.1 - gradOp u.2, divOp u.1)
  map_add' u₁ u₂ := by
    ext
    · simp [sub_eq_add_neg]; module
    · simp
  map_smul' c u := by
    ext <;> simp [smul_sub]

lemma stdLinearOp_def {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (Luu : U →ₗ[ℂ] U) (gradOp : P →ₗ[ℂ] U) (divOp : U →ₗ[ℂ] P) (u : U × P) :
    stdLinearOp Luu gradOp divOp u = (Luu u.1 - gradOp u.2, divOp u.1) := rfl

@[simp]
lemma stdLinearOp_apply {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (Luu : U →ₗ[ℂ] U) (gradOp : P →ₗ[ℂ] U) (divOp : U →ₗ[ℂ] P) (u : U × P) :
    stdLinearOp Luu gradOp divOp u = (Luu u.1 - gradOp u.2, divOp u.1) := rfl

/-- Adjoint linearized Navier--Stokes block operator $\mathcal{L}^{\dagger}(\boldsymbol{u}', p')
= (\mathcal{L}_{uu}^{\dagger}\boldsymbol{u}' + (\nabla\cdot)^{\dagger} p',
-\nabla^{\dagger}\boldsymbol{u}')$. -/
def stdAdjointOp {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (LuuAdj : U →ₗ[ℂ] U) (gradAdj : U →ₗ[ℂ] P) (divAdj : P →ₗ[ℂ] U) :
    (U × P) →ₗ[ℂ] (U × P) where
  toFun u := (LuuAdj u.1 + divAdj u.2, -gradAdj u.1)
  map_add' u₁ u₂ := by
    refine Prod.ext ?_ ?_
    · simp; module
    · simp; module
  map_smul' c u := by
    ext <;> simp

lemma stdAdjointOp_def {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (LuuAdj : U →ₗ[ℂ] U) (gradAdj : U →ₗ[ℂ] P) (divAdj : P →ₗ[ℂ] U) (u : U × P) :
    stdAdjointOp LuuAdj gradAdj divAdj u = (LuuAdj u.1 + divAdj u.2, -gradAdj u.1) := rfl

@[simp]
lemma stdAdjointOp_apply {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (LuuAdj : U →ₗ[ℂ] U) (gradAdj : U →ₗ[ℂ] P) (divAdj : P →ₗ[ℂ] U) (u : U × P) :
    stdAdjointOp LuuAdj gradAdj divAdj u = (LuuAdj u.1 + divAdj u.2, -gradAdj u.1) := rfl

/-- Adjointness relation $\langle \mathcal{L}^{\dagger}\mathbb{u}_1, \mathbb{u}_2 \rangle =
\langle \mathbb{u}_1, \mathcal{L}\mathbb{u}_2 \rangle$ for the standard block operator. -/
theorem stdInner_stdAdjointOp {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {Luu LuuAdj : U →ₗ[ℂ] U} {gradOp : P →ₗ[ℂ] U} {gradAdj : U →ₗ[ℂ] P}
    {divOp : U →ₗ[ℂ] P} {divAdj : P →ₗ[ℂ] U}
    (hLuu : ∀ u₁ u₂, ⟪LuuAdj u₁, u₂⟫_ℂ = ⟪u₁, Luu u₂⟫_ℂ)
    (hgrad : ∀ u p, ⟪gradAdj u, p⟫_ℂ = ⟪u, gradOp p⟫_ℂ)
    (hdiv : ∀ p u, ⟪divAdj p, u⟫_ℂ = ⟪p, divOp u⟫_ℂ)
    (w₁ w₂ : U × P) :
    stdInner (stdAdjointOp LuuAdj gradAdj divAdj w₁) w₂ =
      stdInner w₁ (stdLinearOp Luu gradOp divOp w₂) := by
  simp only [stdInner_def, stdAdjointOp_def, stdLinearOp_def, inner_add_left, inner_neg_left,
    inner_sub_right, hLuu, hgrad, hdiv]
  ring

/-- Extended linearized operator $\widehat{\mathcal{L}}(\mathbb{u}, \eta) =
(\mathcal{L}\mathbb{u} - \eta \lceil \boldsymbol{f}_0 \rceil, 0)$ (Eq. (9)), where
$\boldsymbol{f}_0 = \mathrm{Re}_c^{-1} \nabla^2 \boldsymbol{U}^0$. -/
def extLinearOp {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) :
    ((U × P) × ℂ) →ₗ[ℂ] ((U × P) × ℂ) where
  toFun w := (L w.1 - w.2 • ceilVel f₀, 0)
  map_add' w₁ w₂ := by
    refine Prod.ext (Prod.ext ?_ (by simp)) (by simp)
    simp [add_smul, sub_eq_add_neg]; module
  map_smul' c w := by
    refine Prod.ext ?_ (by simp)
    simp [smul_sub, mul_smul]

lemma extLinearOp_def {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (w : (U × P) × ℂ) :
    extLinearOp L f₀ w = (L w.1 - w.2 • ceilVel f₀, 0) := rfl

@[simp]
lemma extLinearOp_apply {U P : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (w : (U × P) × ℂ) :
    extLinearOp L f₀ w = (L w.1 - w.2 • ceilVel f₀, 0) := rfl

lemma extLinearOp_ceilState {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P]
    (L : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (u : U × P) :
    extLinearOp L f₀ (ceilState u) = ceilState (L u) := by
  refine Prod.ext ?_ rfl
  simp

/-- Extended adjoint operator $\widehat{\mathcal{L}}^{\dagger}(\mathbb{u}^{\dagger},
\eta^{\dagger}) = (\mathcal{L}^{\dagger}\mathbb{u}^{\dagger},
-\langle \boldsymbol{f}_0, \boldsymbol{u}^{\dagger} \rangle)$ (Eq. (11)). -/
noncomputable def extAdjointOp {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (LAdj : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) :
    ((U × P) × ℂ) →ₗ[ℂ] ((U × P) × ℂ) where
  toFun w := (LAdj w.1, -⟪f₀, w.1.1⟫_ℂ)
  map_add' w₁ w₂ := by
    refine Prod.ext (by simp) ?_
    simp [inner_add_right]; ring
  map_smul' c w := by
    refine Prod.ext (by simp) ?_
    simp [inner_smul_right]

lemma extAdjointOp_def {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (LAdj : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (w : (U × P) × ℂ) :
    extAdjointOp LAdj f₀ w = (LAdj w.1, -⟪f₀, w.1.1⟫_ℂ) := rfl

@[simp]
lemma extAdjointOp_apply {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    (LAdj : (U × P) →ₗ[ℂ] (U × P)) (f₀ : U) (w : (U × P) × ℂ) :
    extAdjointOp LAdj f₀ w = (LAdj w.1, -⟪f₀, w.1.1⟫_ℂ) := rfl

/-- Adjointness relation $\langle \widehat{\mathcal{L}}^{\dagger}\widehat{\mathbb{u}}_1,
\widehat{\mathbb{u}}_2 \rangle = \langle \widehat{\mathbb{u}}_1,
\widehat{\mathcal{L}}\widehat{\mathbb{u}}_2 \rangle$ for the extended operator (Eq. (11)). -/
theorem extInner_extAdjointOp {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {L LAdj : (U × P) →ₗ[ℂ] (U × P)} (f₀ : U)
    (hL : ∀ u₁ u₂, stdInner (LAdj u₁) u₂ = stdInner u₁ (L u₂))
    (w₁ w₂ : (U × P) × ℂ) :
    extInner (extAdjointOp LAdj f₀ w₁) w₂ = extInner w₁ (extLinearOp L f₀ w₂) := by
  simp only [extInner_def, extAdjointOp_def, extLinearOp_def, hL, stdInner_def, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, ceilVel_apply, smul_zero, sub_zero,
    inner_sub_right, inner_smul_right, map_neg, inner_conj_symm]
  ring

/-! ### Nonlinear Operator $\mathcal{N}(\mathsf{x}, \boldsymbol{u}_s)$ -/

/-- Nonlinear velocity term $\mathcal{N}(\mathsf{x}, \boldsymbol{u}_s) =
-(\boldsymbol{u}_c + \boldsymbol{u}_s)\cdot\nabla(\boldsymbol{u}_c + \boldsymbol{u}_s) -
x_0 \mathrm{Re}_c^{-1}\nabla^2(\boldsymbol{u}_c + \boldsymbol{u}_s)$ where
$\boldsymbol{u}_c = \sum_{i=0}^{m-1} x_i \boldsymbol{v}_i$ (Eq. (15)). -/
def nonlinearOpN {U : Type*} [AddCommGroup U] [Module ℂ U] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (x : Fin m → ℂ) (us : U) : U :=
  -adv ((∑ i : Fin m, x i • v i) + us) ((∑ i : Fin m, x i • v i) + us) -
    (if h : 0 < m then x ⟨0, h⟩ else 0) • visc ((∑ i : Fin m, x i • v i) + us)

lemma nonlinearOpN_def {U : Type*} [AddCommGroup U] [Module ℂ U] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (x : Fin m → ℂ) (us : U) :
    nonlinearOpN adv visc v x us =
      -adv ((∑ i : Fin m, x i • v i) + us) ((∑ i : Fin m, x i • v i) + us) -
        (if h : 0 < m then x ⟨0, h⟩ else 0) • visc ((∑ i : Fin m, x i • v i) + us) := rfl

lemma nonlinearOpN_zero_zero {U : Type*} [AddCommGroup U] [Module ℂ U] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U) :
    nonlinearOpN adv visc v 0 0 = 0 := by
  simp [nonlinearOpN_def]

end Papers.arxiv_2411_03727
