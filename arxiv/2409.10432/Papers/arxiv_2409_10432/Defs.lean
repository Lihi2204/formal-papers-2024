module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Süleyman Yıldız, Pawan Goyal, Peter Benner,
   "Structure-preserving learning for multi-symplectic PDEs", arXiv:2409.10432 (v1),
   https://arxiv.org/abs/2409.10432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Multi-Symplectic PDEs and Operator Inference

This module defines the canonical mathematical objects, discrete difference and averaging
operators, Kronecker-product spatial/reduced-order matrix operators, and Operator Inference
(OpInf) residual objectives studied in Yıldız, Goyal, and Benner (`arXiv:2409.10432v1`).

## Main declarations

- `IsSkewSymm`, `symplecticForm`, `multiSymplecticOmega`, `multiSymplecticKappa`:
  skew-symmetric structure matrices and canonical multi-symplectic 2-form pairings.
- `IsMultiSymplecticSplitting`, `localMomentumDensity`, `localMomentumFlux`,
  `localEnergyDensity`, `localEnergyFlux`, `globalEnergy`, `IsMultiSymplecticPDE`:
  continuous multi-symplectic PDE formulation and local/global conservation densities.
- `deltaT`, `deltaTHalf`, `muT`, `deltaX`, `deltaXHalf`, `muX`, `IsMultiSymplecticScheme`,
  `seqDeltaT`, `seqMuT`, `seqDeltaT2`, `seqMuT2`, `periodicCentralDiffMat`:
  discrete finite-difference and averaging operators on grids and time-indexed vector sequences.
- `kronStateMat`, `kronSpaceMat`, `kronBasis`, `nodeSlice`, `componentSlice`,
  `reducedDiffOp`, `reducedKronDiffOp`, `opInfContinuousObjective`, `opInfDiscreteObjective`:
  Kronecker-product full-order and reduced-order operators and OpInf least-squares objectives.

## Source correspondence

- `fom.tex` (Eq. (2.1), Definition 1 at lines 30–32, discrete operators at lines 36–45).
- `rom.tex`.
-/

public section

namespace Papers.arxiv_2409_10432

open Matrix
open scoped Kronecker

noncomputable section

section BilinearAndPDE

/-- A square matrix `A` is skew-symmetric if `Aᵀ = -A`. -/
def IsSkewSymm {n α : Type*} [Neg α] (A : Matrix n n α) : Prop :=
  Aᵀ = -A

@[simp]
theorem isSkewSymm_iff {n α : Type*} [Neg α] (A : Matrix n n α) :
    IsSkewSymm A ↔ Aᵀ = -A :=
  Iff.rfl

/-- Canonical skew-symmetric/bilinear pairing `ξᵀ M η` associated to a square matrix `M`. -/
@[expose] def symplecticForm {n α : Type*} [Fintype n] [CommRing α]
    (M : Matrix n n α) (ξ η : n → α) : α :=
  ∑ i, ξ i * (M *ᵥ η) i

theorem symplecticForm_def {n α : Type*} [Fintype n] [CommRing α]
    (M : Matrix n n α) :
    symplecticForm M = fun ξ η ↦ ∑ i, ξ i * (M *ᵥ η) i :=
  rfl

@[simp]
theorem symplecticForm_apply {n α : Type*} [Fintype n] [CommRing α]
    (M : Matrix n n α) (ξ η : n → α) :
    symplecticForm M ξ η = ∑ i, ξ i * (M *ᵥ η) i :=
  rfl

/-- Temporal multi-symplectic 2-form `ω(ξ, η) = ξᵀ K η`. -/
@[expose] def multiSymplecticOmega {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : Fin d → ℝ) : ℝ :=
  symplecticForm K ξ η

theorem multiSymplecticOmega_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    multiSymplecticOmega K = symplecticForm K :=
  rfl

@[simp]
theorem multiSymplecticOmega_apply {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : Fin d → ℝ) :
    multiSymplecticOmega K ξ η = symplecticForm K ξ η :=
  rfl

/-- Spatial multi-symplectic 2-form `κ(ξ, η) = ξᵀ L η`. -/
@[expose] def multiSymplecticKappa {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : Fin d → ℝ) : ℝ :=
  symplecticForm L ξ η

theorem multiSymplecticKappa_def {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    multiSymplecticKappa L = symplecticForm L :=
  rfl

@[simp]
theorem multiSymplecticKappa_apply {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : Fin d → ℝ) :
    multiSymplecticKappa L ξ η = symplecticForm L ξ η :=
  rfl

/-- Splitting decomposition `K = K₊ - K₊ᵀ` of a skew-symmetric matrix `K`. -/
@[expose] def IsMultiSymplecticSplitting {n α : Type*} [Sub α] (K KPlus : Matrix n n α) : Prop :=
  K = KPlus - KPlusᵀ

@[simp]
theorem isMultiSymplecticSplitting_iff {n α : Type*} [Sub α] (K KPlus : Matrix n n α) :
    IsMultiSymplecticSplitting K KPlus ↔ K = KPlus - KPlusᵀ :=
  Iff.rfl

/-- Local momentum density `I = -zₓᵀ K₊ z` for a multi-symplectic PDE. -/
@[expose] def localMomentumDensity {d : ℕ} (KPlus : Matrix (Fin d) (Fin d) ℝ)
    (z zx : Fin d → ℝ) : ℝ :=
  -symplecticForm KPlus zx z

theorem localMomentumDensity_def {d : ℕ} (KPlus : Matrix (Fin d) (Fin d) ℝ) :
    localMomentumDensity KPlus = fun z zx ↦ -symplecticForm KPlus zx z :=
  rfl

@[simp]
theorem localMomentumDensity_apply {d : ℕ} (KPlus : Matrix (Fin d) (Fin d) ℝ)
    (z zx : Fin d → ℝ) :
    localMomentumDensity KPlus z zx = -symplecticForm KPlus zx z :=
  rfl

/-- Local momentum flux `G = S(z) + zₜᵀ K₊ z` for a multi-symplectic PDE. -/
@[expose] def localMomentumFlux {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (KPlus : Matrix (Fin d) (Fin d) ℝ) (z zt : Fin d → ℝ) : ℝ :=
  S z + symplecticForm KPlus zt z

theorem localMomentumFlux_def {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (KPlus : Matrix (Fin d) (Fin d) ℝ) :
    localMomentumFlux S KPlus = fun z zt ↦ S z + symplecticForm KPlus zt z :=
  rfl

@[simp]
theorem localMomentumFlux_apply {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (KPlus : Matrix (Fin d) (Fin d) ℝ) (z zt : Fin d → ℝ) :
    localMomentumFlux S KPlus z zt = S z + symplecticForm KPlus zt z :=
  rfl

/-- Local energy density `E = S(z) + zₓᵀ L₊ z` for a multi-symplectic PDE. -/
@[expose] def localEnergyDensity {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (LPlus : Matrix (Fin d) (Fin d) ℝ) (z zx : Fin d → ℝ) : ℝ :=
  S z + symplecticForm LPlus zx z

theorem localEnergyDensity_def {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (LPlus : Matrix (Fin d) (Fin d) ℝ) :
    localEnergyDensity S LPlus = fun z zx ↦ S z + symplecticForm LPlus zx z :=
  rfl

@[simp]
theorem localEnergyDensity_apply {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (LPlus : Matrix (Fin d) (Fin d) ℝ) (z zx : Fin d → ℝ) :
    localEnergyDensity S LPlus z zx = S z + symplecticForm LPlus zx z :=
  rfl

/-- Local energy flux `F = -zₜᵀ L₊ z` for a multi-symplectic PDE. -/
@[expose] def localEnergyFlux {d : ℕ} (LPlus : Matrix (Fin d) (Fin d) ℝ)
    (z zt : Fin d → ℝ) : ℝ :=
  -symplecticForm LPlus zt z

theorem localEnergyFlux_def {d : ℕ} (LPlus : Matrix (Fin d) (Fin d) ℝ) :
    localEnergyFlux LPlus = fun z zt ↦ -symplecticForm LPlus zt z :=
  rfl

@[simp]
theorem localEnergyFlux_apply {d : ℕ} (LPlus : Matrix (Fin d) (Fin d) ℝ)
    (z zt : Fin d → ℝ) :
    localEnergyFlux LPlus z zt = -symplecticForm LPlus zt z :=
  rfl

/-- Global energy `𝓔(t) = ∫_{a}^{b} E(z(x, t)) dx` over spatial interval `[a, b]`. -/
@[expose] def globalEnergy {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (LPlus : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ)
    (z zx : ℝ → Fin d → ℝ) : ℝ :=
  ∫ x in a..b, localEnergyDensity S LPlus (z x) (zx x)

theorem globalEnergy_def {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (LPlus : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) :
    globalEnergy S LPlus a b =
      fun z zx ↦ ∫ x in a..b, localEnergyDensity S LPlus (z x) (zx x) :=
  rfl

@[simp]
theorem globalEnergy_apply {d : ℕ} (S : (Fin d → ℝ) → ℝ)
    (LPlus : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ)
    (z zx : ℝ → Fin d → ℝ) :
    globalEnergy S LPlus a b z zx =
      ∫ x in a..b, localEnergyDensity S LPlus (z x) (zx x) :=
  rfl

/-- One-dimensional multi-symplectic PDE `K zₜ + L zₓ = ∇_z S(z)` with skew-symmetric `K, L`. -/
@[expose] def IsMultiSymplecticPDE {d : ℕ} (K L : Matrix (Fin d) (Fin d) ℝ)
    (gradS : (Fin d → ℝ) → Fin d → ℝ) (z zt zx : ℝ → ℝ → Fin d → ℝ) : Prop :=
  IsSkewSymm K ∧ IsSkewSymm L ∧ ∀ x t, K *ᵥ zt x t + L *ᵥ zx x t = gradS (z x t)

theorem isMultiSymplecticPDE_iff {d : ℕ} (K L : Matrix (Fin d) (Fin d) ℝ)
    (gradS : (Fin d → ℝ) → Fin d → ℝ) (z zt zx : ℝ → ℝ → Fin d → ℝ) :
    IsMultiSymplecticPDE K L gradS z zt zx ↔
      IsSkewSymm K ∧ IsSkewSymm L ∧ ∀ x t, K *ᵥ zt x t + L *ᵥ zx x t = gradS (z x t) :=
  Iff.rfl

end BilinearAndPDE

section DiscreteOperators

/-- Forward temporal finite-difference operator `δₜ vⱼⁿ = (vⱼ^{n+1} - vⱼⁿ) / Δt`. -/
@[expose] def deltaT (dt : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) : ℝ :=
  (v j (n + 1) - v j n) / dt

theorem deltaT_def (dt : ℝ) (v : ℤ → ℤ → ℝ) :
    deltaT dt v = fun j n ↦ (v j (n + 1) - v j n) / dt :=
  rfl

@[simp]
theorem deltaT_apply (dt : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaT dt v j n = (v j (n + 1) - v j n) / dt :=
  rfl

/-- Central temporal finite-difference operator `δₜ^{1/2} vⱼⁿ = (vⱼ^{n+1} - vⱼ^{n-1}) / (2 Δt)`. -/
@[expose] def deltaTHalf (dt : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) : ℝ :=
  (v j (n + 1) - v j (n - 1)) / (2 * dt)

theorem deltaTHalf_def (dt : ℝ) (v : ℤ → ℤ → ℝ) :
    deltaTHalf dt v = fun j n ↦ (v j (n + 1) - v j (n - 1)) / (2 * dt) :=
  rfl

@[simp]
theorem deltaTHalf_apply (dt : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaTHalf dt v j n = (v j (n + 1) - v j (n - 1)) / (2 * dt) :=
  rfl

/-- Temporal midpoint averaging operator `μₜ vⱼⁿ = (vⱼ^{n+1} + vⱼⁿ) / 2`. -/
@[expose] def muT (v : ℤ → ℤ → ℝ) (j n : ℤ) : ℝ :=
  (v j (n + 1) + v j n) / 2

theorem muT_def (v : ℤ → ℤ → ℝ) :
    muT v = fun j n ↦ (v j (n + 1) + v j n) / 2 :=
  rfl

@[simp]
theorem muT_apply (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    muT v j n = (v j (n + 1) + v j n) / 2 :=
  rfl

/-- Forward spatial finite-difference operator `δₓ vⱼⁿ = (v_{j+1}ⁿ - vⱼⁿ) / Δx`. -/
@[expose] def deltaX (dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) : ℝ :=
  (v (j + 1) n - v j n) / dx

theorem deltaX_def (dx : ℝ) (v : ℤ → ℤ → ℝ) :
    deltaX dx v = fun j n ↦ (v (j + 1) n - v j n) / dx :=
  rfl

@[simp]
theorem deltaX_apply (dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaX dx v j n = (v (j + 1) n - v j n) / dx :=
  rfl

/-- Central spatial finite-difference operator `δₓ^{1/2} vⱼⁿ = (v_{j+1}ⁿ - v_{j-1}ⁿ) / (2 Δx)`. -/
@[expose] def deltaXHalf (dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) : ℝ :=
  (v (j + 1) n - v (j - 1) n) / (2 * dx)

theorem deltaXHalf_def (dx : ℝ) (v : ℤ → ℤ → ℝ) :
    deltaXHalf dx v = fun j n ↦ (v (j + 1) n - v (j - 1) n) / (2 * dx) :=
  rfl

@[simp]
theorem deltaXHalf_apply (dx : ℝ) (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    deltaXHalf dx v j n = (v (j + 1) n - v (j - 1) n) / (2 * dx) :=
  rfl

/-- Spatial midpoint averaging operator `μₓ vⱼⁿ = (v_{j+1}ⁿ + vⱼⁿ) / 2`. -/
@[expose] def muX (v : ℤ → ℤ → ℝ) (j n : ℤ) : ℝ :=
  (v (j + 1) n + v j n) / 2

theorem muX_def (v : ℤ → ℤ → ℝ) :
    muX v = fun j n ↦ (v (j + 1) n + v j n) / 2 :=
  rfl

@[simp]
theorem muX_apply (v : ℤ → ℤ → ℝ) (j n : ℤ) :
    muX v j n = (v (j + 1) n + v j n) / 2 :=
  rfl

/-- Definition of a multi-symplectic numerical scheme: discrete conservation `δₜ ω + δₓ κ = 0`. -/
@[expose] def IsMultiSymplecticScheme (dt dx : ℝ) (omega kappa : ℤ → ℤ → ℝ) : Prop :=
  ∀ j n, deltaT dt omega j n + deltaX dx kappa j n = 0

theorem isMultiSymplecticScheme_iff (dt dx : ℝ) (omega kappa : ℤ → ℤ → ℝ) :
    IsMultiSymplecticScheme dt dx omega kappa ↔
      ∀ j n, deltaT dt omega j n + deltaX dx kappa j n = 0 :=
  Iff.rfl

/-- Forward temporal difference `(u^{n+1} - uⁿ) / Δt` on time-indexed state vectors. -/
@[expose] def seqDeltaT {m : Type*} (dt : ℝ) (u : ℕ → m → ℝ) (n : ℕ) (i : m) : ℝ :=
  (u (n + 1) i - u n i) / dt

theorem seqDeltaT_def {m : Type*} (dt : ℝ) (u : ℕ → m → ℝ) :
    seqDeltaT dt u = fun n i ↦ (u (n + 1) i - u n i) / dt :=
  rfl

@[simp]
theorem seqDeltaT_apply {m : Type*} (dt : ℝ) (u : ℕ → m → ℝ) (n : ℕ) (i : m) :
    seqDeltaT dt u n i = (u (n + 1) i - u n i) / dt :=
  rfl

/-- Temporal midpoint average `(u^{n+1} + uⁿ) / 2` on time-indexed state vectors. -/
@[expose] def seqMuT {m : Type*} (u : ℕ → m → ℝ) (n : ℕ) (i : m) : ℝ :=
  (u (n + 1) i + u n i) / 2

theorem seqMuT_def {m : Type*} (u : ℕ → m → ℝ) :
    seqMuT u = fun n i ↦ (u (n + 1) i + u n i) / 2 :=
  rfl

@[simp]
theorem seqMuT_apply {m : Type*} (u : ℕ → m → ℝ) (n : ℕ) (i : m) :
    seqMuT u n i = (u (n + 1) i + u n i) / 2 :=
  rfl

/-- Iterated forward temporal difference `δₜ² uⁿ = δₜ (δₜ u)ⁿ`. -/
@[expose] def seqDeltaT2 {m : Type*} (dt : ℝ) (u : ℕ → m → ℝ) (n : ℕ) (i : m) : ℝ :=
  seqDeltaT dt (seqDeltaT dt u) n i

theorem seqDeltaT2_def {m : Type*} (dt : ℝ) (u : ℕ → m → ℝ) :
    seqDeltaT2 dt u = seqDeltaT dt (seqDeltaT dt u) :=
  rfl

@[simp]
theorem seqDeltaT2_apply {m : Type*} (dt : ℝ) (u : ℕ → m → ℝ) (n : ℕ) (i : m) :
    seqDeltaT2 dt u n i = seqDeltaT dt (seqDeltaT dt u) n i :=
  rfl

/-- Iterated temporal midpoint average `μₜ² uⁿ = μₜ (μₜ u)ⁿ`. -/
@[expose] def seqMuT2 {m : Type*} (u : ℕ → m → ℝ) (n : ℕ) (i : m) : ℝ :=
  seqMuT (seqMuT u) n i

theorem seqMuT2_def {m : Type*} (u : ℕ → m → ℝ) :
    seqMuT2 u = seqMuT (seqMuT u) :=
  rfl

@[simp]
theorem seqMuT2_apply {m : Type*} (u : ℕ → m → ℝ) (n : ℕ) (i : m) :
    seqMuT2 u n i = seqMuT (seqMuT u) n i :=
  rfl

/-- Periodic central difference matrix `Dₓ` on `Fin N` with step size `dx`. -/
@[expose] def periodicCentralDiffMat (N : ℕ) [NeZero N] (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then (1 : ℝ) else 0)) / (2 * dx)

theorem periodicCentralDiffMat_def (N : ℕ) [NeZero N] (dx : ℝ) :
    periodicCentralDiffMat N dx =
      Matrix.of fun i j ↦
        ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then (1 : ℝ) else 0)) / (2 * dx) :=
  rfl

@[simp]
theorem periodicCentralDiffMat_apply (N : ℕ) [NeZero N] (dx : ℝ) (i j : Fin N) :
    periodicCentralDiffMat N dx i j =
      ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then (1 : ℝ) else 0)) / (2 * dx) :=
  rfl

end DiscreteOperators

section KroneckerAndOpInf

/-- Kronecker-lifted state matrix `K ⊗ₖ I_N` acting on `Fin d × Fin N`. -/
@[expose] def kronStateMat {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ :=
  K ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)

theorem kronStateMat_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    kronStateMat K N = K ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) :=
  rfl

@[simp]
theorem kronStateMat_apply {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (p q : Fin d × Fin N) :
    kronStateMat K N p q = K p.1 q.1 * (1 : Matrix (Fin N) (Fin N) ℝ) p.2 q.2 :=
  rfl

/-- Kronecker-lifted spatial operator `I_d ⊗ₖ D` acting on `Fin d × Fin N`. -/
@[expose] def kronSpaceMat (d : ℕ) {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin d × Fin N) (Fin d × Fin N) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ D

theorem kronSpaceMat_def (d : ℕ) {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) :
    kronSpaceMat d D = (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ D :=
  rfl

@[simp]
theorem kronSpaceMat_apply (d : ℕ) {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (p q : Fin d × Fin N) :
    kronSpaceMat d D p q = (1 : Matrix (Fin d) (Fin d) ℝ) p.1 q.1 * D p.2 q.2 :=
  rfl

/-- Block-diagonal POD basis matrix `V = I_d ⊗ₖ V` mapping `Fin d × Fin r` to `Fin d × Fin N`. -/
@[expose] def kronBasis (d : ℕ) {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ) :
    Matrix (Fin d × Fin N) (Fin d × Fin r) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ V

theorem kronBasis_def (d : ℕ) {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ) :
    kronBasis d V = (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ V :=
  rfl

@[simp]
theorem kronBasis_apply (d : ℕ) {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    (p : Fin d × Fin N) (q : Fin d × Fin r) :
    kronBasis d V p q = (1 : Matrix (Fin d) (Fin d) ℝ) p.1 q.1 * V p.2 q.2 :=
  rfl

/-- Spatial node slice `z_m = [z_{1,m}, ..., z_{d,m}]ᵀ` of a discretized state vector `z`. -/
@[expose] def nodeSlice {d N : ℕ} (z : Fin d × Fin N → ℝ) (m : Fin N) : Fin d → ℝ :=
  fun i ↦ z (i, m)

theorem nodeSlice_def {d N : ℕ} (z : Fin d × Fin N → ℝ) :
    nodeSlice z = fun m i ↦ z (i, m) :=
  rfl

@[simp]
theorem nodeSlice_apply {d N : ℕ} (z : Fin d × Fin N → ℝ) (m : Fin N) (i : Fin d) :
    nodeSlice z m i = z (i, m) :=
  rfl

/-- State component slice `z_i = [z_{i,1}, ..., z_{i,N}]ᵀ` of a discretized state vector `z`. -/
@[expose] def componentSlice {d N : ℕ} (z : Fin d × Fin N → ℝ) (i : Fin d) : Fin N → ℝ :=
  fun j ↦ z (i, j)

theorem componentSlice_def {d N : ℕ} (z : Fin d × Fin N → ℝ) :
    componentSlice z = fun i j ↦ z (i, j) :=
  rfl

@[simp]
theorem componentSlice_apply {d N : ℕ} (z : Fin d × Fin N → ℝ) (i : Fin d) (j : Fin N) :
    componentSlice z i j = z (i, j) :=
  rfl

/-- Galerkin-projected spatial differentiation matrix `D̃ₓ = Vᵀ D V`. -/
@[expose] def reducedDiffOp {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Vᵀ * D * V

theorem reducedDiffOp_def {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    reducedDiffOp V D = Vᵀ * D * V :=
  rfl

@[simp]
theorem reducedDiffOp_apply {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin r) :
    reducedDiffOp V D i j = (Vᵀ * D * V) i j :=
  rfl

/-- Kronecker-lifted reduced spatial operator `D̃ₓ = Vᵀ Dₓ V`. -/
@[expose] def reducedKronDiffOp (d : ℕ) {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin d × Fin r) (Fin d × Fin r) ℝ :=
  (kronBasis d V)ᵀ * kronSpaceMat d D * kronBasis d V

theorem reducedKronDiffOp_def (d : ℕ) {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    reducedKronDiffOp d V D = (kronBasis d V)ᵀ * kronSpaceMat d D * kronBasis d V :=
  rfl

@[simp]
theorem reducedKronDiffOp_apply (d : ℕ) {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (p q : Fin d × Fin r) :
    reducedKronDiffOp d V D p q = ((kronBasis d V)ᵀ * kronSpaceMat d D * kronBasis d V) p q :=
  rfl

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i,j} A_{i,j}²` of a real matrix `A`. -/
@[expose] def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, (A i j) ^ 2 :=
  rfl

@[simp]
theorem frobeniusNormSq_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, (A i j) ^ 2 :=
  rfl

/-- Continuous-time multi-symplectic OpInf squared residual objective. -/
@[expose] def opInfContinuousObjective {d r Nt : ℕ} (K L : Matrix (Fin d) (Fin d) ℝ)
    (Gtilde GtildeDot Ftilde : Matrix (Fin d × Fin r) (Fin Nt) ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  frobeniusNormSq
    (kronStateMat K r * GtildeDot + kronStateMat L r * kronSpaceMat d Dtilde * Gtilde - Ftilde)

theorem opInfContinuousObjective_def {d r Nt : ℕ} (K L : Matrix (Fin d) (Fin d) ℝ)
    (Gtilde GtildeDot Ftilde : Matrix (Fin d × Fin r) (Fin Nt) ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    opInfContinuousObjective K L Gtilde GtildeDot Ftilde Dtilde =
      frobeniusNormSq
        (kronStateMat K r * GtildeDot +
          kronStateMat L r * kronSpaceMat d Dtilde * Gtilde - Ftilde) :=
  rfl

@[simp]
theorem opInfContinuousObjective_apply {d r Nt : ℕ} (K L : Matrix (Fin d) (Fin d) ℝ)
    (Gtilde GtildeDot Ftilde : Matrix (Fin d × Fin r) (Fin Nt) ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    opInfContinuousObjective K L Gtilde GtildeDot Ftilde Dtilde =
      frobeniusNormSq
        (kronStateMat K r * GtildeDot +
          kronStateMat L r * kronSpaceMat d Dtilde * Gtilde - Ftilde) :=
  rfl

/-- Discrete-time multi-symplectic OpInf squared residual objective (implicit midpoint rule). -/
@[expose] def opInfDiscreteObjective {d r Nt : ℕ} (dt : ℝ) (K L : Matrix (Fin d) (Fin d) ℝ)
    (Gtilde0 Gtilde1 Ftilde0 Ftilde1 : Matrix (Fin d × Fin r) (Fin Nt) ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  frobeniusNormSq
    ((1 / dt) • (kronStateMat K r * (Gtilde1 - Gtilde0)) +
      (1 / 2 : ℝ) • (kronStateMat L r * kronSpaceMat d Dtilde * (Gtilde1 + Gtilde0)) -
      (1 / 2 : ℝ) • (Ftilde1 + Ftilde0))

theorem opInfDiscreteObjective_def {d r Nt : ℕ} (dt : ℝ) (K L : Matrix (Fin d) (Fin d) ℝ)
    (Gtilde0 Gtilde1 Ftilde0 Ftilde1 : Matrix (Fin d × Fin r) (Fin Nt) ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    opInfDiscreteObjective dt K L Gtilde0 Gtilde1 Ftilde0 Ftilde1 Dtilde =
      frobeniusNormSq
        ((1 / dt) • (kronStateMat K r * (Gtilde1 - Gtilde0)) +
          (1 / 2 : ℝ) • (kronStateMat L r * kronSpaceMat d Dtilde * (Gtilde1 + Gtilde0)) -
          (1 / 2 : ℝ) • (Ftilde1 + Ftilde0)) :=
  rfl

@[simp]
theorem opInfDiscreteObjective_apply {d r Nt : ℕ} (dt : ℝ) (K L : Matrix (Fin d) (Fin d) ℝ)
    (Gtilde0 Gtilde1 Ftilde0 Ftilde1 : Matrix (Fin d × Fin r) (Fin Nt) ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    opInfDiscreteObjective dt K L Gtilde0 Gtilde1 Ftilde0 Ftilde1 Dtilde =
      frobeniusNormSq
        ((1 / dt) • (kronStateMat K r * (Gtilde1 - Gtilde0)) +
          (1 / 2 : ℝ) • (kronStateMat L r * kronSpaceMat d Dtilde * (Gtilde1 + Gtilde0)) -
          (1 / 2 : ℝ) • (Ftilde1 + Ftilde0)) :=
  rfl

end KroneckerAndOpInf

end

end Papers.arxiv_2409_10432

end
