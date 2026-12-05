module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "High order multiscale
   methods for advection-diffusion equation in highly oscillatory regimes: application to
   surfactant diffusion and generalization to arbitrary domains", arXiv:2401.12226 (v1),
   https://arxiv.org/abs/2401.12226. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12226.GhostPointDiscretization
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coupled Active-Grid Ghost-Point Operators and Arbitrary-Domain Level Sets

This module formalizes the active-grid Euclidean carriers (`Ω_h ∪ 𝒢_h`), zero extensions, 16-point
Robin/Wentzell and homogeneous Dirichlet ghost stencils, coupled active-grid bounded linear
operators `ghostLaplacianOp`, `dirichletGhostLaplacianOp`, and `ghostAdvectionOp`, the Section 3
arbitrary-domain level-set geometries (`ellipsoidalLevelSet`, `flowerLevelSet`,
`cardioidLevelSet`), and non-emptiness of internal, ghost, and inactive node sets on the
perforated square `[-1, 1]^2 \ ℬ((0, 0), 3 / 10)` under standard Lean axioms (`arXiv:2401.12226v1`).

## Main declarations

- **Active-grid carriers and zero extensions**: `ActiveGridIdx`, `ActiveGridState`,
  `ActiveGridVelocity`, `activeExtendZero`, `activeVelExtendZeroX`, `activeVelExtendZeroY`.
- **Ghost stencils and coupled active-grid operators**: `ghostRobinStencil`,
  `dirichletGhostStencil`, `ghostLaplacianOp`, `dirichletGhostLaplacianOp`, `ghostAdvectionOp`.
- **Section 3 arbitrary-domain level sets and perforated-grid non-emptiness**:
  `ellipsoidalLevelSet`, `flowerLevelSet`, `cardioidLevelSet`,
  `benchmarkInternalGridFinset_nonempty`, `benchmarkGhostGridFinset_nonempty`,
  `benchmarkInactiveGridFinset_nonempty`.

## Source correspondence

- Section 2.2.1 (`arXiv:2401.12226v1`, lines 421–427, 475–562): `ActiveGridIdx`,
  `ActiveGridState`, `ActiveGridVelocity`,
  `ghostRobinStencil`, `ghostLaplacianOp`, `ghostAdvectionOp`.
- Section 3 (`arXiv:2401.12226v1`, lines 1098–1139):
  `dirichletGhostStencil`, `dirichletGhostLaplacianOp`, `ellipsoidalLevelSet`, `flowerLevelSet`,
  `cardioidLevelSet`.
-/

public section

namespace Papers.arxiv_2401_12226

/-! ### Coupled Active-Grid Bounded Linear Operators -/

/-- Subtype of active Cartesian grid nodes `p ∈ Ω_h ∪ 𝒢_h`. -/
abbrev ActiveGridIdx (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) : Type :=
  {p : GridIdx N // p ∈ activeGridFinset a h N φ}

/-- Euclidean state space `ℝ^𝒩` (`𝒩 = N_I + N_G`) over active grid nodes `Ω_h ∪ 𝒢_h`. -/
abbrev ActiveGridState (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) : Type :=
  EuclideanSpace ℝ (ActiveGridIdx a h N φ)

/-- Euclidean two-component velocity field space over active grid nodes `Ω_h ∪ 𝒢_h`. -/
abbrev ActiveGridVelocity (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) : Type :=
  EuclideanSpace ℝ (ActiveGridIdx a h N φ × Fin 2)

/-- Zero-extension of an active-grid scalar state `c : ActiveGridState a h N φ` to `ℤ × ℤ`. -/
noncomputable def activeExtendZero {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (c : ActiveGridState a h N φ) (q : ℤ × ℤ) : ℝ :=
  if hq : 0 ≤ q.1 ∧ q.1 ≤ (N : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ (N : ℤ) then
    let idx : GridIdx N := (⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩)
    if hact : idx ∈ activeGridFinset a h N φ then c.ofLp ⟨idx, hact⟩ else 0
  else 0
theorem activeExtendZero_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    activeExtendZero (a := a) (h := h) (N := N) (φ := φ) = fun c q ↦
      if hq : 0 ≤ q.1 ∧ q.1 ≤ (N : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ (N : ℤ) then
        let idx : GridIdx N := (⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩)
        if hact : idx ∈ activeGridFinset a h N φ then c.ofLp ⟨idx, hact⟩ else 0
      else 0 := by rfl
@[simp] theorem activeExtendZero_coe {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (c : ActiveGridState a h N φ) (p : ActiveGridIdx a h N φ) :
    activeExtendZero c (p.1.1.1, p.1.2.1) = c.ofLp p := by
  have h1 := p.1.1.2; have h2 := p.1.2.2
  have hb : 0 ≤ (p.1.1.1 : ℤ) ∧ (p.1.1.1 : ℤ) ≤ N ∧
      0 ≤ (p.1.2.1 : ℤ) ∧ (p.1.2.1 : ℤ) ≤ N := by omega
  simp [activeExtendZero, hb, p.2]
@[simp] theorem activeExtendZero_zero {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ} (q : ℤ × ℤ) :
    activeExtendZero (0 : ActiveGridState a h N φ) q = 0 := by
  dsimp only [activeExtendZero]; split_ifs <;> rfl
@[simp] theorem activeExtendZero_add {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (c₁ c₂ : ActiveGridState a h N φ) (q : ℤ × ℤ) :
    activeExtendZero (c₁ + c₂) q = activeExtendZero c₁ q + activeExtendZero c₂ q := by
  dsimp only [activeExtendZero]; split_ifs <;> simp
@[simp] theorem activeExtendZero_smul {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (r : ℝ) (c : ActiveGridState a h N φ) (q : ℤ × ℤ) :
    activeExtendZero (r • c) q = r * activeExtendZero c q := by
  dsimp only [activeExtendZero]; split_ifs <;> simp

/-- Zero-extension of the horizontal active-grid velocity component `u^x` to `ℤ × ℤ`. -/
noncomputable def activeVelExtendZeroX {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (u : ActiveGridVelocity a h N φ) (q : ℤ × ℤ) : ℝ :=
  if hq : 0 ≤ q.1 ∧ q.1 ≤ (N : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ (N : ℤ) then
    let idx : GridIdx N := (⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩)
    if hact : idx ∈ activeGridFinset a h N φ then u.ofLp (⟨idx, hact⟩, 0) else 0
  else 0
theorem activeVelExtendZeroX_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    activeVelExtendZeroX (a := a) (h := h) (N := N) (φ := φ) = fun u q ↦
      if hq : 0 ≤ q.1 ∧ q.1 ≤ (N : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ (N : ℤ) then
        let idx : GridIdx N := (⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩)
        if hact : idx ∈ activeGridFinset a h N φ then u.ofLp (⟨idx, hact⟩, 0) else 0
      else 0 := by rfl
@[simp] theorem activeVelExtendZeroX_coe {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (u : ActiveGridVelocity a h N φ) (p : ActiveGridIdx a h N φ) :
    activeVelExtendZeroX u (p.1.1.1, p.1.2.1) = u.ofLp (p, 0) := by
  have h1 := p.1.1.2; have h2 := p.1.2.2
  have hb : 0 ≤ (p.1.1.1 : ℤ) ∧ (p.1.1.1 : ℤ) ≤ N ∧
      0 ≤ (p.1.2.1 : ℤ) ∧ (p.1.2.1 : ℤ) ≤ N := by omega
  simp [activeVelExtendZeroX, hb, p.2]
@[simp] theorem activeVelExtendZeroX_add {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (u₁ u₂ : ActiveGridVelocity a h N φ) (q : ℤ × ℤ) :
    activeVelExtendZeroX (u₁ + u₂) q = activeVelExtendZeroX u₁ q + activeVelExtendZeroX u₂ q := by
  dsimp only [activeVelExtendZeroX]; split_ifs <;> simp
@[simp] theorem activeVelExtendZeroX_smul {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (r : ℝ) (u : ActiveGridVelocity a h N φ) (q : ℤ × ℤ) :
    activeVelExtendZeroX (r • u) q = r * activeVelExtendZeroX u q := by
  dsimp only [activeVelExtendZeroX]; split_ifs <;> simp

/-- Zero-extension of the vertical active-grid velocity component `u^y` to `ℤ × ℤ`. -/
noncomputable def activeVelExtendZeroY {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (u : ActiveGridVelocity a h N φ) (q : ℤ × ℤ) : ℝ :=
  if hq : 0 ≤ q.1 ∧ q.1 ≤ (N : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ (N : ℤ) then
    let idx : GridIdx N := (⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩)
    if hact : idx ∈ activeGridFinset a h N φ then u.ofLp (⟨idx, hact⟩, 1) else 0
  else 0
theorem activeVelExtendZeroY_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    activeVelExtendZeroY (a := a) (h := h) (N := N) (φ := φ) = fun u q ↦
      if hq : 0 ≤ q.1 ∧ q.1 ≤ (N : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ (N : ℤ) then
        let idx : GridIdx N := (⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩)
        if hact : idx ∈ activeGridFinset a h N φ then u.ofLp (⟨idx, hact⟩, 1) else 0
      else 0 := by rfl
@[simp] theorem activeVelExtendZeroY_coe {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (u : ActiveGridVelocity a h N φ) (p : ActiveGridIdx a h N φ) :
    activeVelExtendZeroY u (p.1.1.1, p.1.2.1) = u.ofLp (p, 1) := by
  have h1 := p.1.1.2; have h2 := p.1.2.2
  have hb : 0 ≤ (p.1.1.1 : ℤ) ∧ (p.1.1.1 : ℤ) ≤ N ∧
      0 ≤ (p.1.2.1 : ℤ) ∧ (p.1.2.1 : ℤ) ≤ N := by omega
  simp [activeVelExtendZeroY, hb, p.2]
@[simp] theorem activeVelExtendZeroY_add {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (u₁ u₂ : ActiveGridVelocity a h N φ) (q : ℤ × ℤ) :
    activeVelExtendZeroY (u₁ + u₂) q = activeVelExtendZeroY u₁ q + activeVelExtendZeroY u₂ q := by
  dsimp only [activeVelExtendZeroY]; split_ifs <;> simp
@[simp] theorem activeVelExtendZeroY_smul {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (r : ℝ) (u : ActiveGridVelocity a h N φ) (q : ℤ × ℤ) :
    activeVelExtendZeroY (r • u) q = r * activeVelExtendZeroY u q := by
  dsimp only [activeVelExtendZeroY]; split_ifs <;> simp

private noncomputable def mkActiveCLM {a h : ℝ} {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (f : ActiveGridState a h N φ → ActiveGridIdx a h N φ → ℝ)
    (hadd : ∀ c₁ c₂ p, f (c₁ + c₂) p = f c₁ p + f c₂ p)
    (hsmul : ∀ (r : ℝ) c p, f (r • c) p = r * f c p) :
    ActiveGridState a h N φ →L[ℝ] ActiveGridState a h N φ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ WithLp.toLp 2 (f c)
      map_add' := fun c₁ c₂ ↦ by ext p; exact hadd c₁ c₂ p
      map_smul' := fun r c ↦ by ext p; exact hsmul r c p }

/-- Sixteen-point upwind ghost-point boundary stencil evaluating `ghostRobinExpr` at `B`. -/
noncomputable def ghostRobinStencil (D M a h : ℝ) {N : ℕ}
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ) (ec : ℤ × ℤ → ℝ) (p : GridIdx N) : ℝ :=
  let G := gridCoord a h p; let B := boundaryProj p
  let sx := upwindSign (B.1 - G.1); let sy := upwindSign (B.2 - G.2)
  let θx := upwindOffset h G.1 B.1; let θy := upwindOffset h G.2 B.2
  let z : ℤ × ℤ := (p.1.1, p.2.1)
  ghostRobinExpr D M (normalAt p)
    (interp16DerivX sx sy h θx θy ec z) (interp16DerivY sx sy h θx θy ec z)
    (interp16DerivXX sx sy h θx θy ec z) (interp16DerivXY sx sy h θx θy ec z)
    (interp16DerivYY sx sy h θx θy ec z)
theorem ghostRobinStencil_def (D M a h : ℝ) (N : ℕ) :
    ghostRobinStencil D M a h (N := N) = fun boundaryProj normalAt ec p ↦
      let G := gridCoord a h p; let B := boundaryProj p
      let sx := upwindSign (B.1 - G.1); let sy := upwindSign (B.2 - G.2)
      let θx := upwindOffset h G.1 B.1; let θy := upwindOffset h G.2 B.2
      let z : ℤ × ℤ := (p.1.1, p.2.1)
      ghostRobinExpr D M (normalAt p)
        (interp16DerivX sx sy h θx θy ec z) (interp16DerivY sx sy h θx θy ec z)
        (interp16DerivXX sx sy h θx θy ec z) (interp16DerivXY sx sy h θx θy ec z)
        (interp16DerivYY sx sy h θx θy ec z) := by rfl
@[simp] theorem ghostRobinStencil_apply (D M a h : ℝ) {N : ℕ}
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ) (ec : ℤ × ℤ → ℝ) (p : GridIdx N) :
    ghostRobinStencil D M a h boundaryProj normalAt ec p =
      let G := gridCoord a h p; let B := boundaryProj p
      let sx := upwindSign (B.1 - G.1); let sy := upwindSign (B.2 - G.2)
      let θx := upwindOffset h G.1 B.1; let θy := upwindOffset h G.2 B.2
      let z : ℤ × ℤ := (p.1.1, p.2.1)
      ghostRobinExpr D M (normalAt p)
        (interp16DerivX sx sy h θx θy ec z) (interp16DerivY sx sy h θx θy ec z)
        (interp16DerivXX sx sy h θx θy ec z) (interp16DerivXY sx sy h θx θy ec z)
        (interp16DerivYY sx sy h θx θy ec z) := by rfl

/-- Sixteen-point upwind ghost-point homogeneous Dirichlet boundary stencil `\widehat{c}(B)`. -/
noncomputable def dirichletGhostStencil (a h : ℝ) {N : ℕ}
    (boundaryProj : GridIdx N → ℝ × ℝ) (ec : ℤ × ℤ → ℝ) (p : GridIdx N) : ℝ :=
  let G := gridCoord a h p; let B := boundaryProj p
  interp16Val (upwindSign (B.1 - G.1)) (upwindSign (B.2 - G.2))
    (upwindOffset h G.1 B.1) (upwindOffset h G.2 B.2) ec (p.1.1, p.2.1)
theorem dirichletGhostStencil_def (a h : ℝ) (N : ℕ) :
    dirichletGhostStencil a h (N := N) = fun boundaryProj ec p ↦
      let G := gridCoord a h p; let B := boundaryProj p
      interp16Val (upwindSign (B.1 - G.1)) (upwindSign (B.2 - G.2))
        (upwindOffset h G.1 B.1) (upwindOffset h G.2 B.2) ec (p.1.1, p.2.1) := by rfl
@[simp] theorem dirichletGhostStencil_apply (a h : ℝ) {N : ℕ}
    (boundaryProj : GridIdx N → ℝ × ℝ) (ec : ℤ × ℤ → ℝ) (p : GridIdx N) :
    dirichletGhostStencil a h boundaryProj ec p =
      let G := gridCoord a h p; let B := boundaryProj p
      interp16Val (upwindSign (B.1 - G.1)) (upwindSign (B.2 - G.2))
        (upwindOffset h G.1 B.1) (upwindOffset h G.2 B.2) ec (p.1.1, p.2.1) := by rfl

private theorem sum16_smul (r : ℝ) (w : Fin 4 → Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ) :
    (∑ mx : Fin 4, ∑ my : Fin 4, w mx my * (r * g mx my)) =
      r * ∑ mx : Fin 4, ∑ my : Fin 4, w mx my * g mx my := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mx _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun my _ ↦ by ring

/-- Coupled active-grid bounded linear operator `L_{i,h}^{4th}` applying the fourth-order
nine-point Laplacian stencil on `internalGridFinset` and the 16-point interpolated
Laplace-Beltrami / normal-flux boundary operator `ghostRobinStencil` on `ghostGridFinset`. -/
noncomputable def ghostLaplacianOp (D M a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ) :
    ActiveGridState a h N φ →L[ℝ] ActiveGridState a h N φ :=
  mkActiveCLM
    (fun c p ↦ if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderLaplacianStencil D h (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else ghostRobinStencil D M a h boundaryProj normalAt (activeExtendZero c) p.1)
    (fun c₁ c₂ p ↦ by
      split_ifs
      · simp only [fourthOrderLaplacianStencil_apply, activeExtendZero_add]; ring
      · simp only [ghostRobinStencil_apply, ghostRobinExpr_apply, secondTangentDerivComb_apply,
          directionalDerivComb_apply, interp16DerivX_apply, interp16DerivY_apply,
          interp16DerivXX_apply, interp16DerivXY_apply, interp16DerivYY_apply,
          activeExtendZero_add, mul_add, Finset.sum_add_distrib]; ring)
    (fun r c p ↦ by
      split_ifs
      · simp only [fourthOrderLaplacianStencil_apply, activeExtendZero_smul]; ring
      · simp only [ghostRobinStencil_apply, ghostRobinExpr_apply, secondTangentDerivComb_apply,
          directionalDerivComb_apply, interp16DerivX_apply, interp16DerivY_apply,
          interp16DerivXX_apply, interp16DerivXY_apply, interp16DerivYY_apply,
          activeExtendZero_smul, sum16_smul]; ring)

theorem ghostLaplacianOp_def (D M a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ) (c : ActiveGridState a h N φ) :
    ghostLaplacianOp D M a h N φ boundaryProj normalAt c = WithLp.toLp 2 fun p ↦
      if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderLaplacianStencil D h (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else ghostRobinStencil D M a h boundaryProj normalAt (activeExtendZero c) p.1 := by rfl

@[simp] theorem ghostLaplacianOp_apply_ofLp (D M a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ) (c : ActiveGridState a h N φ)
    (p : ActiveGridIdx a h N φ) :
    (ghostLaplacianOp D M a h N φ boundaryProj normalAt c).ofLp p =
      if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderLaplacianStencil D h (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else ghostRobinStencil D M a h boundaryProj normalAt (activeExtendZero c) p.1 := by rfl

/-- Evaluation of `ghostLaplacianOp` on an internal fluid node `p.1 ∈ internalGridFinset`. -/
theorem ghostLaplacianOp_of_internal (D M a h : ℝ) {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ) (c : ActiveGridState a h N φ)
    {p : ActiveGridIdx a h N φ} (hp : p.1 ∈ internalGridFinset a h N φ) :
    (ghostLaplacianOp D M a h N φ boundaryProj normalAt c).ofLp p =
      fourthOrderLaplacianStencil D h (activeExtendZero c) (p.1.1.1, p.1.2.1) := by
  rw [ghostLaplacianOp_apply_ofLp, ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot]

/-- Evaluation of `ghostLaplacianOp` on a ghost node `p.1 ∈ ghostGridFinset`. -/
theorem ghostLaplacianOp_of_ghost (D M a h : ℝ) {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (boundaryProj normalAt : GridIdx N → ℝ × ℝ) (c : ActiveGridState a h N φ)
    {p : ActiveGridIdx a h N φ} (hp : p.1 ∈ ghostGridFinset a h N φ) :
    (ghostLaplacianOp D M a h N φ boundaryProj normalAt c).ofLp p =
      ghostRobinStencil D M a h boundaryProj normalAt (activeExtendZero c) p.1 := by
  have hnot := Finset.disjoint_right.mp (disjoint_internalGridFinset_ghostGridFinset a h N φ) hp
  rw [ghostLaplacianOp_apply_ofLp, ite_eq_right_iff.mpr fun hin ↦ absurd hin hnot]

/-- Coupled active-grid bounded linear operator combining `fourthOrderLaplacianStencil` on
`internalGridFinset` with the 16-point boundary value-interpolation operator
`dirichletGhostStencil` on `ghostGridFinset`. -/
noncomputable def dirichletGhostLaplacianOp (D a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj : GridIdx N → ℝ × ℝ) :
    ActiveGridState a h N φ →L[ℝ] ActiveGridState a h N φ :=
  mkActiveCLM
    (fun c p ↦ if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderLaplacianStencil D h (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else dirichletGhostStencil a h boundaryProj (activeExtendZero c) p.1)
    (fun c₁ c₂ p ↦ by
      split_ifs
      · simp only [fourthOrderLaplacianStencil_apply, activeExtendZero_add]; ring
      · simp only [dirichletGhostStencil_apply, interp16Val_apply, activeExtendZero_add, mul_add,
          Finset.sum_add_distrib])
    (fun r c p ↦ by
      split_ifs
      · simp only [fourthOrderLaplacianStencil_apply, activeExtendZero_smul]; ring
      · simp only [dirichletGhostStencil_apply, interp16Val_apply, activeExtendZero_smul,
          sum16_smul])

theorem dirichletGhostLaplacianOp_def (D a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj : GridIdx N → ℝ × ℝ) (c : ActiveGridState a h N φ) :
    dirichletGhostLaplacianOp D a h N φ boundaryProj c = WithLp.toLp 2 fun p ↦
      if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderLaplacianStencil D h (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else dirichletGhostStencil a h boundaryProj (activeExtendZero c) p.1 := by rfl

@[simp] theorem dirichletGhostLaplacianOp_apply_ofLp (D a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (boundaryProj : GridIdx N → ℝ × ℝ) (c : ActiveGridState a h N φ)
    (p : ActiveGridIdx a h N φ) :
    (dirichletGhostLaplacianOp D a h N φ boundaryProj c).ofLp p =
      if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderLaplacianStencil D h (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else dirichletGhostStencil a h boundaryProj (activeExtendZero c) p.1 := by rfl

/-- Evaluation of `dirichletGhostLaplacianOp` on an internal node `p.1 ∈ internalGridFinset`. -/
theorem dirichletGhostLaplacianOp_of_internal (D a h : ℝ) {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (boundaryProj : GridIdx N → ℝ × ℝ) (c : ActiveGridState a h N φ)
    {p : ActiveGridIdx a h N φ} (hp : p.1 ∈ internalGridFinset a h N φ) :
    (dirichletGhostLaplacianOp D a h N φ boundaryProj c).ofLp p =
      fourthOrderLaplacianStencil D h (activeExtendZero c) (p.1.1.1, p.1.2.1) := by
  rw [dirichletGhostLaplacianOp_apply_ofLp, ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot]

/-- Evaluation of `dirichletGhostLaplacianOp` on a ghost node `p.1 ∈ ghostGridFinset`. -/
theorem dirichletGhostLaplacianOp_of_ghost (D a h : ℝ) {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (boundaryProj : GridIdx N → ℝ × ℝ) (c : ActiveGridState a h N φ)
    {p : ActiveGridIdx a h N φ} (hp : p.1 ∈ ghostGridFinset a h N φ) :
    (dirichletGhostLaplacianOp D a h N φ boundaryProj c).ofLp p =
      dirichletGhostStencil a h boundaryProj (activeExtendZero c) p.1 := by
  have hnot := Finset.disjoint_right.mp (disjoint_internalGridFinset_ghostGridFinset a h N φ) hp
  rw [dirichletGhostLaplacianOp_apply_ofLp, ite_eq_right_iff.mpr fun hin ↦ absurd hin hnot]

private noncomputable def ghostAdvectionForVel (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (u : ActiveGridVelocity a h N φ) : ActiveGridState a h N φ →L[ℝ] ActiveGridState a h N φ :=
  mkActiveCLM
    (fun c p ↦ if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderVarAdvectionStencil h
          (activeVelExtendZeroX u) (activeVelExtendZeroY u) (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else 0)
    (fun c₁ c₂ p ↦ by
      split_ifs; · simp only [fourthOrderVarAdvectionStencil_apply, activeExtendZero_add]; ring
      · ring)
    (fun r c p ↦ by
      split_ifs; · simp only [fourthOrderVarAdvectionStencil_apply, activeExtendZero_smul]; ring
      · ring)

/-- Coupled active-grid bounded bilinear advection operator `u_h ↦ Q_{i,h}^{4th}(u_h)`,
coinciding with `fourthOrderVarAdvectionStencil` on `internalGridFinset` and vanishing on
`ghostGridFinset`. -/
noncomputable def ghostAdvectionOp (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ) :
    ActiveGridVelocity a h N φ →L[ℝ] (ActiveGridState a h N φ →L[ℝ] ActiveGridState a h N φ) :=
  LinearMap.toContinuousLinearMap
    { toFun := ghostAdvectionForVel a h N φ
      map_add' := fun u₁ u₂ ↦ by
        ext c p
        change (ghostAdvectionForVel a h N φ (u₁ + u₂) c).ofLp p =
          (ghostAdvectionForVel a h N φ u₁ c).ofLp p + (ghostAdvectionForVel a h N φ u₂ c).ofLp p
        simp only [ghostAdvectionForVel, mkActiveCLM, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs
        · simp only [fourthOrderVarAdvectionStencil_apply, activeVelExtendZeroX_add,
            activeVelExtendZeroY_add]; ring
        · ring
      map_smul' := fun r u ↦ by
        ext c p
        change (ghostAdvectionForVel a h N φ (r • u) c).ofLp p =
          r * (ghostAdvectionForVel a h N φ u c).ofLp p
        simp only [ghostAdvectionForVel, mkActiveCLM, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs
        · simp only [fourthOrderVarAdvectionStencil_apply, activeVelExtendZeroX_smul,
            activeVelExtendZeroY_smul]; ring
        · ring }

theorem ghostAdvectionOp_def (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (u : ActiveGridVelocity a h N φ) (c : ActiveGridState a h N φ) :
    ghostAdvectionOp a h N φ u c = WithLp.toLp 2 fun p ↦
      if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderVarAdvectionStencil h
          (activeVelExtendZeroX u) (activeVelExtendZeroY u) (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else 0 := by rfl

@[simp] theorem ghostAdvectionOp_apply_ofLp (a h : ℝ) (N : ℕ) (φ : ℝ × ℝ → ℝ)
    (u : ActiveGridVelocity a h N φ) (c : ActiveGridState a h N φ)
    (p : ActiveGridIdx a h N φ) :
    ((ghostAdvectionOp a h N φ u) c).ofLp p =
      if p.1 ∈ internalGridFinset a h N φ then
        fourthOrderVarAdvectionStencil h
          (activeVelExtendZeroX u) (activeVelExtendZeroY u) (activeExtendZero c) (p.1.1.1, p.1.2.1)
      else 0 := by rfl

/-- Evaluation of `ghostAdvectionOp` on an internal fluid node `p.1 ∈ internalGridFinset`. -/
theorem ghostAdvectionOp_of_internal (a h : ℝ) {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (u : ActiveGridVelocity a h N φ) (c : ActiveGridState a h N φ)
    {p : ActiveGridIdx a h N φ} (hp : p.1 ∈ internalGridFinset a h N φ) :
    ((ghostAdvectionOp a h N φ u) c).ofLp p =
      fourthOrderVarAdvectionStencil h
        (activeVelExtendZeroX u) (activeVelExtendZeroY u) (activeExtendZero c)
        (p.1.1.1, p.1.2.1) := by
  rw [ghostAdvectionOp_apply_ofLp, ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot]

/-- Vanishing of `ghostAdvectionOp` on every ghost node `p.1 ∈ ghostGridFinset`. -/
theorem ghostAdvectionOp_of_ghost (a h : ℝ) {N : ℕ} {φ : ℝ × ℝ → ℝ}
    (u : ActiveGridVelocity a h N φ) (c : ActiveGridState a h N φ)
    {p : ActiveGridIdx a h N φ} (hp : p.1 ∈ ghostGridFinset a h N φ) :
    ((ghostAdvectionOp a h N φ u) c).ofLp p = 0 := by
  have hnot := Finset.disjoint_right.mp (disjoint_internalGridFinset_ghostGridFinset a h N φ) hp
  rw [ghostAdvectionOp_apply_ofLp, ite_eq_right_iff.mpr fun hin ↦ absurd hin hnot]

/-! ### Arbitrary-Domain Level-Set Geometries and Perforated-Square Non-Degeneracy -/

/-- Level-set function defining a rotated ellipsoidal domain in `ℝ × ℝ`. -/
noncomputable def ellipsoidalLevelSet (p : ℝ × ℝ) : ℝ :=
  let X := Real.cos (Real.pi / 6) * p.1 - Real.sin (Real.pi / 6) * p.2
  let Y := Real.cos (Real.pi / 6) * p.1 + Real.sin (Real.pi / 6) * p.2
  (X - Real.sqrt 2 / 20) ^ 2 / (0.7 : ℝ) ^ 2 + (Y - Real.sqrt 3 / 30) ^ 2 / (0.45 : ℝ) ^ 2 - 1
theorem ellipsoidalLevelSet_def :
    ellipsoidalLevelSet = fun p ↦
      let X := Real.cos (Real.pi / 6) * p.1 - Real.sin (Real.pi / 6) * p.2
      let Y := Real.cos (Real.pi / 6) * p.1 + Real.sin (Real.pi / 6) * p.2
      (X - Real.sqrt 2 / 20) ^ 2 / (0.7 : ℝ) ^ 2 +
        (Y - Real.sqrt 3 / 30) ^ 2 / (0.45 : ℝ) ^ 2 - 1 := by rfl
@[simp] theorem ellipsoidalLevelSet_apply (p : ℝ × ℝ) :
    ellipsoidalLevelSet p =
      let X := Real.cos (Real.pi / 6) * p.1 - Real.sin (Real.pi / 6) * p.2
      let Y := Real.cos (Real.pi / 6) * p.1 + Real.sin (Real.pi / 6) * p.2
      (X - Real.sqrt 2 / 20) ^ 2 / (0.7 : ℝ) ^ 2 +
        (Y - Real.sqrt 3 / 30) ^ 2 / (0.45 : ℝ) ^ 2 - 1 := by rfl

/-- Level-set function defining a five-petal flower-shaped domain in `ℝ × ℝ`. -/
noncomputable def flowerLevelSet (p : ℝ × ℝ) : ℝ :=
  let X := p.1 - (0.03 : ℝ) * Real.sqrt 3; let Y := p.2 - (0.04 : ℝ) * Real.sqrt 2
  let R := Real.sqrt (X ^ 2 + Y ^ 2)
  (R - (0.52 : ℝ) - (Y ^ 5 + 5 * X ^ 4 * Y - 10 * X ^ 2 * Y ^ 3)) / (5 * R ^ 5)
theorem flowerLevelSet_def :
    flowerLevelSet = fun p ↦
      let X := p.1 - (0.03 : ℝ) * Real.sqrt 3; let Y := p.2 - (0.04 : ℝ) * Real.sqrt 2
      let R := Real.sqrt (X ^ 2 + Y ^ 2)
      (R - (0.52 : ℝ) - (Y ^ 5 + 5 * X ^ 4 * Y - 10 * X ^ 2 * Y ^ 3)) / (5 * R ^ 5) := by rfl
@[simp] theorem flowerLevelSet_apply (p : ℝ × ℝ) :
    flowerLevelSet p =
      let X := p.1 - (0.03 : ℝ) * Real.sqrt 3; let Y := p.2 - (0.04 : ℝ) * Real.sqrt 2
      let R := Real.sqrt (X ^ 2 + Y ^ 2)
      (R - (0.52 : ℝ) - (Y ^ 5 + 5 * X ^ 4 * Y - 10 * X ^ 2 * Y ^ 3)) / (5 * R ^ 5) := by rfl

/-- Level-set function defining a cardioid-shaped domain in `ℝ × ℝ`. -/
noncomputable def cardioidLevelSet (p : ℝ × ℝ) : ℝ :=
  let X := p.1 - (0.04 : ℝ) * Real.sqrt 3 - (0.35 : ℝ); let Y := p.2 - (0.05 : ℝ) * Real.sqrt 2
  (3 * (X ^ 2 + Y ^ 2) - X) ^ 2 - X ^ 2 - Y ^ 2
theorem cardioidLevelSet_def :
    cardioidLevelSet = fun p ↦
      let X := p.1 - (0.04 : ℝ) * Real.sqrt 3 - (0.35 : ℝ); let Y := p.2 - (0.05 : ℝ) * Real.sqrt 2
      (3 * (X ^ 2 + Y ^ 2) - X) ^ 2 - X ^ 2 - Y ^ 2 := by rfl
@[simp] theorem cardioidLevelSet_apply (p : ℝ × ℝ) :
    cardioidLevelSet p =
      let X := p.1 - (0.04 : ℝ) * Real.sqrt 3 - (0.35 : ℝ); let Y := p.2 - (0.05 : ℝ) * Real.sqrt 2
      (3 * (X ^ 2 + Y ^ 2) - X) ^ 2 - X ^ 2 - Y ^ 2 := by rfl

private theorem benchmark_int_node_mem :
    ((⟨5, by omega⟩, ⟨7, by omega⟩) : GridIdx 10) ∈
      internalGridFinset (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10)) := by
  simp only [mem_internalGridFinset_iff, circularBubbleLevelSet_apply, gridCoord_apply,
    Nat.cast_ofNat]
  have hsq : ((-1 + (5 : ℝ) * (1 / 5) - 0) ^ 2 + (-1 + (7 : ℝ) * (1 / 5) - 0) ^ 2) =
      (2 / 5 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num

private theorem benchmark_ghost_node_mem :
    ((⟨5, by omega⟩, ⟨6, by omega⟩) : GridIdx 10) ∈
      ghostGridFinset (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10)) := by
  rw [mem_ghostGridFinset_iff, hasInternalNeighbor_iff]
  refine ⟨?_, ⟨(⟨5, by omega⟩, ⟨7, by omega⟩), benchmark_int_node_mem, ?_⟩⟩
  · simp only [mem_bubbleGridFinset_iff, circularBubbleLevelSet_apply, gridCoord_apply,
      Nat.cast_ofNat]
    have hsq : ((-1 + (5 : ℝ) * (1 / 5) - 0) ^ 2 + (-1 + (6 : ℝ) * (1 / 5) - 0) ^ 2) =
        (1 / 5 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [isAxialNeighbor_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))

/-- Non-emptiness of `internalGridFinset` on the perforated square
`[-1, 1]^2 \ ℬ((0, 0), 3 / 10)` discretized with `a = -1`, `h = 1 / 5`, `N = 10`. -/
theorem benchmarkInternalGridFinset_nonempty :
    (internalGridFinset (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10))).Nonempty :=
  ⟨(⟨5, by omega⟩, ⟨7, by omega⟩), benchmark_int_node_mem⟩

/-- Non-emptiness of `ghostGridFinset` on the perforated square
`[-1, 1]^2 \ ℬ((0, 0), 3 / 10)` discretized with `a = -1`, `h = 1 / 5`, `N = 10`. -/
theorem benchmarkGhostGridFinset_nonempty :
    (ghostGridFinset (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10))).Nonempty :=
  ⟨(⟨5, by omega⟩, ⟨6, by omega⟩), benchmark_ghost_node_mem⟩

/-- Non-emptiness of `inactiveGridFinset` on the perforated square
`[-1, 1]^2 \ ℬ((0, 0), 3 / 10)` discretized with `a = -1`, `h = 1 / 5`, `N = 10`. -/
theorem benchmarkInactiveGridFinset_nonempty :
    (inactiveGridFinset (-1) (1 / 5) 10 (circularBubbleLevelSet (0, 0) (3 / 10))).Nonempty := by
  refine ⟨(⟨5, by omega⟩, ⟨5, by omega⟩), ?_⟩
  rw [mem_inactiveGridFinset_iff, mem_activeGridFinset_iff]
  rintro (hint | hgh)
  · simp only [mem_internalGridFinset_iff, circularBubbleLevelSet_apply, gridCoord_apply,
      Nat.cast_ofNat] at hint
    have hsq : ((-1 + (5 : ℝ) * (1 / 5) - 0) ^ 2 + (-1 + (5 : ℝ) * (1 / 5) - 0) ^ 2) = 0 := by
      norm_num
    rw [hsq, Real.sqrt_zero] at hint; norm_num at hint
  · rw [mem_ghostGridFinset_iff, hasInternalNeighbor_iff] at hgh
    rcases hgh with ⟨_, q, hq, hax⟩
    simp only [mem_internalGridFinset_iff, circularBubbleLevelSet_apply, gridCoord_apply] at hq
    rw [isAxialNeighbor_iff] at hax; dsimp at hax
    have hcoord : (q.1.1 = 6 ∧ q.2.1 = 5) ∨ (q.1.1 = 4 ∧ q.2.1 = 5) ∨
        (q.1.1 = 5 ∧ q.2.1 = 6) ∨ (q.1.1 = 5 ∧ q.2.1 = 4) := by
      rcases hax with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, congrArg Fin.val h2⟩
      · exact Or.inr (Or.inl ⟨by omega, congrArg Fin.val h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val h1, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨congrArg Fin.val h1, by omega⟩))
    rcases hcoord with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> {
      have hsq : (-1 + (q.1.1 : ℝ) * (1 / 5) - 0) ^ 2 + (-1 + (q.2.1 : ℝ) * (1 / 5) - 0) ^ 2 =
          (1 / 5 : ℝ) ^ 2 := by rw [hx, hy]; norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)] at hq; norm_num at hq }

end Papers.arxiv_2401_12226
