module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Boolakee, Martin Geier, Laura De
   Lorenzis, "Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet
   boundary conditions", arXiv:2408.01081, https://arxiv.org/abs/2408.01081, DOI:
   https://doi.org/10.1016/j.cma.2024.117469. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01081.D2Q4InhomogeneousStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Numerical Verification of D2Q4⁵ Vectorial LBM for Linear Elastodynamics

standard Lean axioms formalization of Section 6 (`\label{sec:verification}`) of Oliver
Boolakee, Martin Geier, and Laura De Lorenzis, *Lattice Boltzmann for linear elastodynamics:
periodic problems and Dirichlet boundary conditions* (`arXiv:2408.01081`), covering the method of
manufactured solutions, discrete `L²`/`L^∞` and spatial `L²` error norms, explicit periodic and
homogeneous Dirichlet manufactured solutions, acoustic scaling, stable and unstable CFL parameter
regimes, and grid-refinement monotonicity.

## Main declarations

- Method of manufactured solutions (`Elastodynamics`): `mmsBodyLoad`, `mmsInitDisp`, `mmsInitVel`,
  `mmsInitState`, `isElastodynamicsSol_mmsBodyLoad`, `isFirstOrderSol_mmsBodyLoad`, and
  `mmsInitState_eq_hyperbolicOfDisp_zero`.
- Discrete `L²`, `L^∞`, spatial `L²`, and relative error norms (`Elastodynamics`):
  `discreteL2Norm`, `discreteLinfNorm`, `spatialL2Norm`, `discreteL2RelNorm`,
  `discreteLinfRelNorm`, `spatialL2RelNorm`, `norm_ofLp_le_discreteLinfNorm`, and
  `spatialL2Norm_macroStateGrid_le` (with `_def`, `nonneg`, `_zero`, `_neg`, `_smul`, and `_add_le`
  APIs).
- Explicit manufactured solutions (`Elastodynamics`): `periodicMovingAnsatz`,
  `contDiff_periodicMovingAnsatz`, `isAxisPeriodic_periodicMovingAnsatz`,
  `isAxisPeriodic_hyperbolicOfDisp_periodicMovingAnsatz`, `isFirstOrderSol_periodicMovingAnsatz`,
  `homogDirichletAnsatz`, `contDiff_homogDirichletAnsatz`, and
  `homogDirichletAnsatz_eq_zero_on_frontier`.
- Acoustic scaling, CFL regimes, and refinement monotonicity (`Elastodynamics`):
  `convergenceGridPairs`, `forall_mem_convergenceGridPairs_latticeSpeed`,
  `stable_regime_cfl_and_conservation`, `unstable_regime_not_posDef`,
  `latticeGridSet_refinement_subset`, `latticeGridSet_refinement_subset_of_div`,
  `timeGridSet_refinement_subset`, `timeGridSet_refinement_subset_of_div`,
  `sSup_norm_coarse_le_fine_le_domain`, and `sSup_norm_coarse_le_fine_le_domain_of_div`.

## Source correspondence

- `main.tex`, Section `\label{sec:verification}`:
  - Section `\label{sec:num_convergence}` (method of manufactured solutions): `mmsBodyLoad`,
    `mmsInitDisp`, `mmsInitVel`, `mmsInitState`, `isElastodynamicsSol_mmsBodyLoad`,
    `isFirstOrderSol_mmsBodyLoad`, `mmsInitState_eq_hyperbolicOfDisp_zero`.
  - Section `\label{sec:num_convergence}` and Section `\label{sec:verification}` (error norms):
    `discreteL2Norm`, `discreteLinfNorm`, `spatialL2Norm`, `discreteL2RelNorm`,
    `discreteLinfRelNorm`, `spatialL2RelNorm`, `spatialL2Norm_macroStateGrid_le`.
  - `\label{eq:periodic_moving}` and Section `\label{sec:verification}` (Dirichlet ansatz):
    `periodicMovingAnsatz`, `contDiff_periodicMovingAnsatz`,
    `isAxisPeriodic_periodicMovingAnsatz`, `isAxisPeriodic_hyperbolicOfDisp_periodicMovingAnsatz`,
    `isFirstOrderSol_periodicMovingAnsatz`, `homogDirichletAnsatz`, `contDiff_homogDirichletAnsatz`,
    `homogDirichletAnsatz_eq_zero_on_frontier`.
  - Section `\label{sec:verification}` (acoustic scaling, stable/unstable CFL setups, and
    grid-refinement supremum bounds): `convergenceGridPairs`,
    `forall_mem_convergenceGridPairs_latticeSpeed`, `stable_regime_cfl_and_conservation`,
    `unstable_regime_not_posDef`, `latticeGridSet_refinement_subset`,
    `timeGridSet_refinement_subset`, `sSup_norm_coarse_le_fine_le_domain`.

## Formalization notes

- (i) The initial-condition display in Section 6.2 prints `u_0(x)` with a time shift `t`
  representing `u(x, 0)`; we formalize the full time-dependent `homogDirichletAnsatz` alongside its
  zero boundary trace and time derivative on `frontier (rectClosed 0 1 0 1)`.
- (ii) The spatial `L²` norm in Section 6.2 is formulated over `x ∈ G`, and the grid-refinement
  supremum bound for `\tilde{B}` is formulated in terms of the pointwise norm `‖B̃‖` over
  `G × T` and `Ω × (0, t_f)`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01081.Elastodynamics

open scoped BigOperators ContDiff Matrix

/-! ### 1. Method of Manufactured Solutions -/

noncomputable section ManufacturedSolutions

/-- Body load `b = ∂_t^2 û - ∇ · σ(û)` induced by a manufactured displacement ansatz `û`. -/
def mmsBodyLoad (cK cMu : ℝ) (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  partialT (partialT uHat) p - stressDiv cK cMu uHat p

theorem mmsBodyLoad_def (cK cMu : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    mmsBodyLoad cK cMu uHat p = partialT (partialT uHat) p - stressDiv cK cMu uHat p := rfl

@[simp, grind =] theorem mmsBodyLoad_apply (cK cMu : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (i : Fin 2) :
    mmsBodyLoad cK cMu uHat p i = partialT (partialT uHat) p i - stressDiv cK cMu uHat p i := rfl

/-- Initial displacement `u₀(x) = û(x, 0)` induced by a manufactured displacement `û`. -/
def mmsInitDisp (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  uHat (x, 0)

theorem mmsInitDisp_def (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : mmsInitDisp uHat x = uHat (x, 0) := rfl

@[simp, grind =] theorem mmsInitDisp_apply
    (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : mmsInitDisp uHat x i = uHat (x, 0) i := rfl

/-- Initial velocity `v₀(x) = ∂_t û(x, 0)` induced by a manufactured displacement `û`. -/
def mmsInitVel (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  partialT uHat (x, 0)

theorem mmsInitVel_def (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : mmsInitVel uHat x = partialT uHat (x, 0) := rfl

@[simp, grind =] theorem mmsInitVel_apply
    (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    mmsInitVel uHat x i = partialT uHat (x, 0) i := rfl

/-- First-order initial state `U₀(x)` induced by a manufactured displacement `û` at `t = 0`. -/
def mmsInitState (cK cMu : ℝ) (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 5) :=
  hyperbolicInit cK cMu (mmsInitDisp uHat) (mmsInitVel uHat) x

theorem mmsInitState_def (cK cMu : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    mmsInitState cK cMu uHat x = hyperbolicInit cK cMu (mmsInitDisp uHat) (mmsInitVel uHat) x := rfl

@[simp, grind =] theorem mmsInitState_apply (cK cMu : ℝ)
    (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 5) :
    mmsInitState cK cMu uHat x k =
      hyperbolicInit cK cMu (mmsInitDisp uHat) (mmsInitVel uHat) x k := rfl

/-- Every displacement field `û` solves `IsElastodynamicsSol` with manufactured body load
`mmsBodyLoad cK cMu û`. -/
theorem isElastodynamicsSol_mmsBodyLoad (cK cMu : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (tf : ℝ) (uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsElastodynamicsSol cK cMu Ω tf (mmsBodyLoad cK cMu uHat) uHat := by
  rw [isElastodynamicsSol_def]
  intro p _
  rw [mmsBodyLoad_def, add_sub_cancel]

/-- When `Ω` is open and `û` is `C²` on `Ω × (0, t_f)`, `hyperbolicOfDisp cK cMu û` solves
`IsFirstOrderSol` with manufactured forcing `forcingVec ∘ mmsBodyLoad cK cMu û`. -/
theorem isFirstOrderSol_mmsBodyLoad {cK cMu : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {tf : ℝ} {uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 2 uHat (Ω ×ˢ Set.Ioo (0 : ℝ) tf)) :
    IsFirstOrderSol cK cMu Ω tf (fun p ↦ forcingVec (mmsBodyLoad cK cMu uHat p))
      (hyperbolicOfDisp cK cMu uHat) :=
  isFirstOrderSol_hyperbolicOfDisp hΩ hu (isElastodynamicsSol_mmsBodyLoad cK cMu Ω tf uHat)

/-- If `û` is differentiable at `(x, 0)`, then `mmsInitState cK cMu û x` agrees with
`hyperbolicOfDisp cK cMu û (x, 0)`. -/
theorem mmsInitState_eq_hyperbolicOfDisp_zero (cK cMu : ℝ)
    {uHat : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ uHat (x, 0)) :
    mmsInitState cK cMu uHat x = hyperbolicOfDisp cK cMu uHat (x, 0) := by
  have hcomp : ∀ i : Fin 2, DifferentiableAt ℝ (fun q ↦ uHat q i) (x, 0) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, 0) hu
  have ht0 := (partialT_proj 0 hu).symm
  have ht1 := (partialT_proj 1 hu).symm
  have hx0 := (partialX_eq_spatialX (hcomp 0)).symm
  have hx1 := (partialX_eq_spatialX (hcomp 1)).symm
  have hy0 := (partialY_eq_spatialY (hcomp 0)).symm
  have hy1 := (partialY_eq_spatialY (hcomp 1)).symm
  ext k
  fin_cases k <;>
    simp only [mmsInitState_apply, hyperbolicInit_apply, hyperbolicOfDisp_apply,
      mmsInitDisp_apply, mmsInitVel_apply]
  · exact ht0
  · exact ht1
  · rw [hx0, hy1]
  · rw [hx0, hy1]
  · rw [hx1, hy0]

end ManufacturedSolutions

/-! ### 2. Discrete `L²`, `L^∞`, Spatial `L²`, and Relative Error Norms -/

noncomputable section ErrorNorms

private def flattenGrid {ι : Type*} {m : ℕ}
    (e : ι → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (ι × Fin m) :=
  WithLp.toLp 2 fun pk ↦ e pk.1 pk.2

private lemma norm_flattenGrid {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι → EuclideanSpace ℝ (Fin m)) :
    ‖flattenGrid e‖ = Real.sqrt (∑ p : ι, ‖e p‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [EuclideanSpace.norm_sq_eq]; rfl

private lemma sqrt_sum_norm_sq_add_le {ι : Type*} [Fintype ι] {m : ℕ}
    (e₁ e₂ : ι → EuclideanSpace ℝ (Fin m)) :
    Real.sqrt (∑ p : ι, ‖(e₁ + e₂) p‖ ^ 2) ≤
      Real.sqrt (∑ p : ι, ‖e₁ p‖ ^ 2) + Real.sqrt (∑ p : ι, ‖e₂ p‖ ^ 2) := by
  have hadd : flattenGrid (e₁ + e₂) = flattenGrid e₁ + flattenGrid e₂ := by ext ⟨p, k⟩; rfl
  rw [← norm_flattenGrid (e₁ + e₂), ← norm_flattenGrid e₁, ← norm_flattenGrid e₂, hadd]
  exact norm_add_le _ _

/-- Discrete spacetime `L²` norm `√(Δx² Δt ∑_{(x,t)} ‖e(x,t)‖²)` on an `Nx × Ny × Nt` grid. -/
def discreteL2Norm {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (dx ^ 2 * dt * ∑ p, ‖e p‖ ^ 2)

theorem discreteL2Norm_def {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm dx dt e = Real.sqrt (dx ^ 2 * dt * ∑ p, ‖e p‖ ^ 2) := rfl

theorem discreteL2Norm_nonneg {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    0 ≤ discreteL2Norm dx dt e := Real.sqrt_nonneg _

@[simp, grind =] theorem discreteL2Norm_zero {Nx Ny Nt m : ℕ} (dx dt : ℝ) :
    discreteL2Norm dx dt (0 : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [discreteL2Norm_def]

@[simp, grind =] theorem discreteL2Norm_neg {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm dx dt (-e) = discreteL2Norm dx dt e := by simp [discreteL2Norm_def]

/-- Positive homogeneity of `discreteL2Norm` for `0 ≤ dt`. -/
theorem discreteL2Norm_smul {Nx Ny Nt m : ℕ} {dx dt : ℝ} (hdt : 0 ≤ dt) (a : ℝ)
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm dx dt (a • e) = |a| * discreteL2Norm dx dt e := by
  rw [discreteL2Norm_def, discreteL2Norm_def]
  have hsum : ∑ p, ‖(a • e) p‖ ^ 2 = a ^ 2 * ∑ p, ‖e p‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnn : 0 ≤ dx ^ 2 * dt * ∑ p, ‖e p‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg dx) hdt) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsum, show dx ^ 2 * dt * (a ^ 2 * ∑ p, ‖e p‖ ^ 2) =
      a ^ 2 * (dx ^ 2 * dt * ∑ p, ‖e p‖ ^ 2) by ring,
    Real.sqrt_mul' (a ^ 2) hnn, Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `discreteL2Norm`. -/
theorem discreteL2Norm_add_le {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e₁ e₂ : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteL2Norm dx dt (e₁ + e₂) ≤ discreteL2Norm dx dt e₁ + discreteL2Norm dx dt e₂ := by
  rw [discreteL2Norm_def, discreteL2Norm_def, discreteL2Norm_def,
    Real.sqrt_mul' (dx ^ 2 * dt) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_mul' (dx ^ 2 * dt) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_mul' (dx ^ 2 * dt) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_norm_sq_add_le e₁ e₂) (Real.sqrt_nonneg _)

/-- Discrete spacetime `L^∞` norm `sup_{(x,t)} ‖e(x,t)‖_∞` on an `Nx × Ny × Nt` grid. -/
def discreteLinfNorm {Nx Ny Nt m : ℕ}
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup (Set.range fun p ↦ ‖(e p).ofLp‖)

theorem discreteLinfNorm_def {Nx Ny Nt m : ℕ}
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteLinfNorm e = sSup (Set.range fun p ↦ ‖(e p).ofLp‖) := rfl

theorem discreteLinfNorm_nonneg {Nx Ny Nt m : ℕ}
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    0 ≤ discreteLinfNorm e := by
  rw [discreteLinfNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨p, rfl⟩; exact norm_nonneg _)

/-- Pointwise `ℓ^∞` bound by `discreteLinfNorm`. -/
theorem norm_ofLp_le_discreteLinfNorm {Nx Ny Nt m : ℕ}
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m))
    (p : (Fin Nx × Fin Ny) × Fin Nt) :
    ‖(e p).ofLp‖ ≤ discreteLinfNorm e := by
  rw [discreteLinfNorm_def]
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self p)

@[simp, grind =] theorem discreteLinfNorm_zero {Nx Ny Nt m : ℕ} :
    discreteLinfNorm (0 : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) = 0 :=
  le_antisymm (by rw [discreteLinfNorm_def]; exact Real.sSup_le (by rintro _ ⟨p, rfl⟩; simp) le_rfl)
    (discreteLinfNorm_nonneg 0)

@[simp, grind =] theorem discreteLinfNorm_neg {Nx Ny Nt m : ℕ}
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteLinfNorm (-e) = discreteLinfNorm e := by simp [discreteLinfNorm_def]

@[simp, grind =] theorem discreteLinfNorm_smul {Nx Ny Nt m : ℕ} (a : ℝ)
    (e : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteLinfNorm (a • e) = |a| * discreteLinfNorm e := by
  refine le_antisymm ?_ ?_
  · rw [discreteLinfNorm_def]
    refine Real.sSup_le ?_ (mul_nonneg (abs_nonneg a) (discreteLinfNorm_nonneg e))
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [Pi.smul_apply, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_ofLp_le_discreteLinfNorm e p) (abs_nonneg a)
  · by_cases ha : a = 0
    · simp [ha]
    · rw [← le_div_iff₀' (abs_pos.mpr ha), discreteLinfNorm_def]
      refine Real.sSup_le ?_ (div_nonneg (discreteLinfNorm_nonneg (a • e)) (abs_nonneg a))
      rintro _ ⟨p, rfl⟩
      rw [le_div_iff₀' (abs_pos.mpr ha)]
      calc |a| * ‖(e p).ofLp‖ = ‖((a • e) p).ofLp‖ := by
            rw [Pi.smul_apply, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ discreteLinfNorm (a • e) := norm_ofLp_le_discreteLinfNorm (a • e) p

/-- Triangle inequality for `discreteLinfNorm`. -/
theorem discreteLinfNorm_add_le {Nx Ny Nt m : ℕ}
    (e₁ e₂ : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteLinfNorm (e₁ + e₂) ≤ discreteLinfNorm e₁ + discreteLinfNorm e₂ := by
  rw [discreteLinfNorm_def]
  refine Real.sSup_le ?_ (add_nonneg (discreteLinfNorm_nonneg e₁) (discreteLinfNorm_nonneg e₂))
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [Pi.add_apply, WithLp.ofLp_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_ofLp_le_discreteLinfNorm e₁ p) (norm_ofLp_le_discreteLinfNorm e₂ p))

/-- Discrete spatial `L²` norm `√(Δx² ∑_{x} ‖e(x)‖²)` on an `Nx × Ny` grid. -/
def spatialL2Norm {Nx Ny m : ℕ} (dx : ℝ)
    (e : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (dx ^ 2 * ∑ p, ‖e p‖ ^ 2)

theorem spatialL2Norm_def {Nx Ny m : ℕ} (dx : ℝ)
    (e : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    spatialL2Norm dx e = Real.sqrt (dx ^ 2 * ∑ p, ‖e p‖ ^ 2) := rfl

theorem spatialL2Norm_nonneg {Nx Ny m : ℕ} (dx : ℝ)
    (e : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    0 ≤ spatialL2Norm dx e := Real.sqrt_nonneg _

@[simp, grind =] theorem spatialL2Norm_zero {Nx Ny m : ℕ} (dx : ℝ) :
    spatialL2Norm dx (0 : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [spatialL2Norm_def]

@[simp, grind =] theorem spatialL2Norm_neg {Nx Ny m : ℕ} (dx : ℝ)
    (e : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    spatialL2Norm dx (-e) = spatialL2Norm dx e := by simp [spatialL2Norm_def]

@[simp, grind =] theorem spatialL2Norm_smul {Nx Ny m : ℕ} (dx a : ℝ)
    (e : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    spatialL2Norm dx (a • e) = |a| * spatialL2Norm dx e := by
  rw [spatialL2Norm_def, spatialL2Norm_def]
  have hsum : ∑ p, ‖(a • e) p‖ ^ 2 = a ^ 2 * ∑ p, ‖e p‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum, show dx ^ 2 * (a ^ 2 * ∑ p, ‖e p‖ ^ 2) =
      a ^ 2 * (dx ^ 2 * ∑ p, ‖e p‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for `spatialL2Norm`. -/
theorem spatialL2Norm_add_le {Nx Ny m : ℕ} (dx : ℝ)
    (e₁ e₂ : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    spatialL2Norm dx (e₁ + e₂) ≤ spatialL2Norm dx e₁ + spatialL2Norm dx e₂ := by
  rw [spatialL2Norm_def, spatialL2Norm_def, spatialL2Norm_def,
    Real.sqrt_mul (sq_nonneg dx), Real.sqrt_mul (sq_nonneg dx),
    Real.sqrt_mul (sq_nonneg dx), ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_norm_sq_add_le e₁ e₂) (Real.sqrt_nonneg _)

/-- Under `0 < c` and `2 √(cK² + cMu²) < c`, any weighted norm metric `Pᵀ * P = d2q4Symmetrizer`
uniformly controls `spatialL2Norm dx (macroStateGrid f)` across all grids and population fields. -/
theorem spatialL2Norm_macroStateGrid_le {cK cMu c : ℝ} (hc : 0 < c)
    (hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c) (dx : ℝ)
    {P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ}
    (hPtP : Pᵀ * P = d2q4Symmetrizer cK cMu c) :
    ∃ α > 0, ∀ (Nx Ny : ℕ) (f : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)),
      spatialL2Norm dx (macroStateGrid f) ≤ |dx| * Real.sqrt α * Matrix.weightedGridNorm P f := by
  obtain ⟨α, hα, hbound⟩ := sum_norm_sq_macroState_le_weightedGridNormSq hc hcfl hPtP
  refine ⟨α, hα, fun Nx Ny f ↦ ?_⟩
  rw [spatialL2Norm_def]
  have hsq : dx ^ 2 * ∑ p : Fin Nx × Fin Ny, ‖macroStateGrid f p‖ ^ 2 ≤
      (|dx| * Real.sqrt α * Matrix.weightedGridNorm P f) ^ 2 := by
    calc dx ^ 2 * ∑ p : Fin Nx × Fin Ny, ‖macroStateGrid f p‖ ^ 2
        ≤ dx ^ 2 * (α * Matrix.weightedGridNorm P f ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound Nx Ny f) (sq_nonneg dx)
      _ = (|dx| * Real.sqrt α * Matrix.weightedGridNorm P f) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hα.le]; ring
  have hrhs : 0 ≤ |dx| * Real.sqrt α * Matrix.weightedGridNorm P f :=
    mul_nonneg (mul_nonneg (abs_nonneg dx) (Real.sqrt_nonneg α))
      (Matrix.weightedGridNorm_nonneg P f)
  calc Real.sqrt (dx ^ 2 * ∑ p : Fin Nx × Fin Ny, ‖macroStateGrid f p‖ ^ 2)
      ≤ Real.sqrt ((|dx| * Real.sqrt α * Matrix.weightedGridNorm P f) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = |dx| * Real.sqrt α * Matrix.weightedGridNorm P f := Real.sqrt_sq hrhs

/-- Relative discrete spacetime `L²` norm `L2(e) / L2(exact)`. -/
def discreteL2RelNorm {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) : ℝ :=
  discreteL2Norm dx dt e / discreteL2Norm dx dt exact

theorem discreteL2RelNorm_def {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteL2RelNorm dx dt e exact = discreteL2Norm dx dt e / discreteL2Norm dx dt exact := rfl

theorem discreteL2RelNorm_nonneg {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    0 ≤ discreteL2RelNorm dx dt e exact :=
  div_nonneg (discreteL2Norm_nonneg dx dt e) (discreteL2Norm_nonneg dx dt exact)

@[simp, grind =] theorem discreteL2RelNorm_zero {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteL2RelNorm dx dt 0 exact = 0 := by simp [discreteL2RelNorm_def]

/-- Positive homogeneity of `discreteL2RelNorm` for `0 ≤ dt`. -/
theorem discreteL2RelNorm_smul {Nx Ny Nt m : ℕ} {dx dt : ℝ} (hdt : 0 ≤ dt) (a : ℝ)
    (e exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteL2RelNorm dx dt (a • e) exact = |a| * discreteL2RelNorm dx dt e exact := by
  rw [discreteL2RelNorm_def, discreteL2Norm_smul hdt a e, mul_div_assoc, discreteL2RelNorm_def]

/-- Triangle inequality for `discreteL2RelNorm`. -/
theorem discreteL2RelNorm_add_le {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e₁ e₂ exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteL2RelNorm dx dt (e₁ + e₂) exact ≤
      discreteL2RelNorm dx dt e₁ exact + discreteL2RelNorm dx dt e₂ exact := by
  rw [discreteL2RelNorm_def, discreteL2RelNorm_def, discreteL2RelNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (discreteL2Norm_add_le dx dt e₁ e₂)
    (discreteL2Norm_nonneg dx dt exact)

/-- Relative discrete spacetime `L^∞` norm `Linf(e) / L2(exact)`. -/
def discreteLinfRelNorm {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) : ℝ :=
  discreteLinfNorm e / discreteL2Norm dx dt exact

theorem discreteLinfRelNorm_def {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteLinfRelNorm dx dt e exact = discreteLinfNorm e / discreteL2Norm dx dt exact := rfl

theorem discreteLinfRelNorm_nonneg {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    0 ≤ discreteLinfRelNorm dx dt e exact :=
  div_nonneg (discreteLinfNorm_nonneg e) (discreteL2Norm_nonneg dx dt exact)

@[simp, grind =] theorem discreteLinfRelNorm_zero {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteLinfRelNorm dx dt 0 exact = 0 := by simp [discreteLinfRelNorm_def]

@[simp, grind =] theorem discreteLinfRelNorm_smul {Nx Ny Nt m : ℕ} (dx dt a : ℝ)
    (e exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteLinfRelNorm dx dt (a • e) exact = |a| * discreteLinfRelNorm dx dt e exact := by
  rw [discreteLinfRelNorm_def, discreteLinfNorm_smul, mul_div_assoc, discreteLinfRelNorm_def]

/-- Triangle inequality for `discreteLinfRelNorm`. -/
theorem discreteLinfRelNorm_add_le {Nx Ny Nt m : ℕ} (dx dt : ℝ)
    (e₁ e₂ exact : (Fin Nx × Fin Ny) × Fin Nt → EuclideanSpace ℝ (Fin m)) :
    discreteLinfRelNorm dx dt (e₁ + e₂) exact ≤
      discreteLinfRelNorm dx dt e₁ exact + discreteLinfRelNorm dx dt e₂ exact := by
  rw [discreteLinfRelNorm_def, discreteLinfRelNorm_def, discreteLinfRelNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (discreteLinfNorm_add_le e₁ e₂)
    (discreteL2Norm_nonneg dx dt exact)

/-- Relative discrete spatial `L²` norm `L2^Ω(e) / L2^Ω(exact)`. -/
def spatialL2RelNorm {Nx Ny m : ℕ} (dx : ℝ)
    (e exact : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) : ℝ :=
  spatialL2Norm dx e / spatialL2Norm dx exact

theorem spatialL2RelNorm_def {Nx Ny m : ℕ} (dx : ℝ)
    (e exact : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    spatialL2RelNorm dx e exact = spatialL2Norm dx e / spatialL2Norm dx exact := rfl

theorem spatialL2RelNorm_nonneg {Nx Ny m : ℕ} (dx : ℝ)
    (e exact : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    0 ≤ spatialL2RelNorm dx e exact :=
  div_nonneg (spatialL2Norm_nonneg dx e) (spatialL2Norm_nonneg dx exact)

@[simp, grind =] theorem spatialL2RelNorm_zero {Nx Ny m : ℕ} (dx : ℝ)
    (exact : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    spatialL2RelNorm dx 0 exact = 0 := by simp [spatialL2RelNorm_def]

@[simp, grind =] theorem spatialL2RelNorm_smul {Nx Ny m : ℕ} (dx a : ℝ)
    (e exact : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    spatialL2RelNorm dx (a • e) exact = |a| * spatialL2RelNorm dx e exact := by
  rw [spatialL2RelNorm_def, spatialL2Norm_smul, mul_div_assoc, spatialL2RelNorm_def]

/-- Triangle inequality for `spatialL2RelNorm`. -/
theorem spatialL2RelNorm_add_le {Nx Ny m : ℕ} (dx : ℝ)
    (e₁ e₂ exact : Fin Nx × Fin Ny → EuclideanSpace ℝ (Fin m)) :
    spatialL2RelNorm dx (e₁ + e₂) exact ≤
      spatialL2RelNorm dx e₁ exact + spatialL2RelNorm dx e₂ exact := by
  rw [spatialL2RelNorm_def, spatialL2RelNorm_def, spatialL2RelNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (spatialL2Norm_add_le dx e₁ e₂)
    (spatialL2Norm_nonneg dx exact)

end ErrorNorms

/-! ### 3. Explicit Periodic and Homogeneous Dirichlet Manufactured Solutions -/

noncomputable section ExplicitAnsatz

private lemma contDiff_euclidean2 {f₀ f₁ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) :
    ContDiff ℝ ⊤ (fun p ↦ WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => f₀ p | 1 => f₁ p) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using h₀
  · simpa using h₁

/-- Explicit `1`-periodic manufactured displacement ansatz
`((x, y), t) ↦ (sin(4π(x - 0.3t)) cos(2π(y - 0.8t)) sin(4π(t - 0.1)),`
`cos(4π(x - 0.7t)) sin(2π(y - 0.1t)) cos(4π(t + 0.4)))`. -/
def periodicMovingAnsatz (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => Real.sin (4 * Real.pi * (p.1 0 - (3 / 10 : ℝ) * p.2)) *
        Real.cos (2 * Real.pi * (p.1 1 - (4 / 5 : ℝ) * p.2)) *
        Real.sin (4 * Real.pi * (p.2 - (1 / 10 : ℝ)))
    | 1 => Real.cos (4 * Real.pi * (p.1 0 - (7 / 10 : ℝ) * p.2)) *
        Real.sin (2 * Real.pi * (p.1 1 - (1 / 10 : ℝ) * p.2)) *
        Real.cos (4 * Real.pi * (p.2 + (2 / 5 : ℝ)))

theorem periodicMovingAnsatz_def (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    periodicMovingAnsatz p = WithLp.toLp 2 fun i ↦ match i with
      | 0 => Real.sin (4 * Real.pi * (p.1 0 - (3 / 10 : ℝ) * p.2)) *
          Real.cos (2 * Real.pi * (p.1 1 - (4 / 5 : ℝ) * p.2)) *
          Real.sin (4 * Real.pi * (p.2 - (1 / 10 : ℝ)))
      | 1 => Real.cos (4 * Real.pi * (p.1 0 - (7 / 10 : ℝ) * p.2)) *
          Real.sin (2 * Real.pi * (p.1 1 - (1 / 10 : ℝ) * p.2)) *
          Real.cos (4 * Real.pi * (p.2 + (2 / 5 : ℝ))) := rfl

@[simp, grind =] theorem periodicMovingAnsatz_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (i : Fin 2) :
    periodicMovingAnsatz p i = match i with
      | 0 => Real.sin (4 * Real.pi * (p.1 0 - (3 / 10 : ℝ) * p.2)) *
          Real.cos (2 * Real.pi * (p.1 1 - (4 / 5 : ℝ) * p.2)) *
          Real.sin (4 * Real.pi * (p.2 - (1 / 10 : ℝ)))
      | 1 => Real.cos (4 * Real.pi * (p.1 0 - (7 / 10 : ℝ) * p.2)) *
          Real.sin (2 * Real.pi * (p.1 1 - (1 / 10 : ℝ) * p.2)) *
          Real.cos (4 * Real.pi * (p.2 + (2 / 5 : ℝ))) := rfl

/-- Smoothness (`C^∞`) of `periodicMovingAnsatz`. -/
theorem contDiff_periodicMovingAnsatz : ContDiff ℝ ⊤ periodicMovingAnsatz := by
  have hx : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2) := contDiff_snd
  refine contDiff_euclidean2 ?_ ?_
  · exact ((Real.contDiff_sin.comp (contDiff_const.mul (hx.sub (contDiff_const.mul ht)))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul (hy.sub (contDiff_const.mul ht))))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (ht.sub contDiff_const)))
  · exact ((Real.contDiff_cos.comp (contDiff_const.mul (hx.sub (contDiff_const.mul ht)))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (hy.sub (contDiff_const.mul ht))))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul (ht.add contDiff_const)))

/-- `periodicMovingAnsatz` is `1`-periodic along both Cartesian spatial axes. -/
theorem isAxisPeriodic_periodicMovingAnsatz (tf : ℝ) :
    IsAxisPeriodic 1 1 tf periodicMovingAnsatz := by
  rw [isAxisPeriodic_iff]
  refine ⟨fun x t _ ↦ ?_, fun x t _ ↦ ?_⟩
  · ext i
    fin_cases i
    · simp only [periodicMovingAnsatz_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        dirSpaceX_apply, one_mul, Fin.reduceEq, ↓reduceIte, add_zero]
      rw [show 4 * Real.pi * (x 0 + 1 - 3 / 10 * t) =
          4 * Real.pi * (x 0 - 3 / 10 * t) + 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi]
    · simp only [periodicMovingAnsatz_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        dirSpaceX_apply, one_mul, Fin.reduceEq, ↓reduceIte, add_zero]
      rw [show 4 * Real.pi * (x 0 + 1 - 7 / 10 * t) =
          4 * Real.pi * (x 0 - 7 / 10 * t) + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi]
  · ext i
    fin_cases i
    · simp only [periodicMovingAnsatz_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        dirSpaceY_apply, one_mul, Fin.reduceEq, ↓reduceIte, add_zero]
      rw [show 2 * Real.pi * (x 1 + 1 - 4 / 5 * t) =
          2 * Real.pi * (x 1 - 4 / 5 * t) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    · simp only [periodicMovingAnsatz_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        dirSpaceY_apply, one_mul, Fin.reduceEq, ↓reduceIte, add_zero]
      rw [show 2 * Real.pi * (x 1 + 1 - 1 / 10 * t) =
          2 * Real.pi * (x 1 - 1 / 10 * t) + 2 * Real.pi by ring,
        Real.sin_add_two_pi]

/-- The first-order state `hyperbolicOfDisp cK cMu periodicMovingAnsatz` is `1`-periodic along both
Cartesian spatial axes. -/
theorem isAxisPeriodic_hyperbolicOfDisp_periodicMovingAnsatz (cK cMu tf : ℝ) :
    IsAxisPeriodic 1 1 tf (hyperbolicOfDisp cK cMu periodicMovingAnsatz) :=
  hyperbolicOfDisp_isAxisPeriodic cK cMu 1 1 tf (isAxisPeriodic_periodicMovingAnsatz tf)

/-- `hyperbolicOfDisp cK cMu periodicMovingAnsatz` solves the first-order hyperbolic system on
`ℝ² × (0, t_f)` with manufactured forcing `forcingVec ∘ mmsBodyLoad cK cMu periodicMovingAnsatz`. -/
theorem isFirstOrderSol_periodicMovingAnsatz (cK cMu tf : ℝ) :
    IsFirstOrderSol cK cMu Set.univ tf
      (fun p ↦ forcingVec (mmsBodyLoad cK cMu periodicMovingAnsatz p))
      (hyperbolicOfDisp cK cMu periodicMovingAnsatz) :=
  isFirstOrderSol_mmsBodyLoad isOpen_univ
    (contDiff_periodicMovingAnsatz.of_le le_top).contDiffOn

/-- Manufactured displacement ansatz compatible with homogeneous Dirichlet boundary conditions on
`[0, 1]^2`: `((x, y), t) ↦ (sin(4π x) sin(2π y) sin(4π(t - 0.1)),`
`sin(4π x) sin(2π y) sin(4π(t + 0.4)))`. -/
def homogDirichletAnsatz (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => Real.sin (4 * Real.pi * p.1 0) * Real.sin (2 * Real.pi * p.1 1) *
        Real.sin (4 * Real.pi * (p.2 - (1 / 10 : ℝ)))
    | 1 => Real.sin (4 * Real.pi * p.1 0) * Real.sin (2 * Real.pi * p.1 1) *
        Real.sin (4 * Real.pi * (p.2 + (2 / 5 : ℝ)))

theorem homogDirichletAnsatz_def (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    homogDirichletAnsatz p = WithLp.toLp 2 fun i ↦ match i with
      | 0 => Real.sin (4 * Real.pi * p.1 0) * Real.sin (2 * Real.pi * p.1 1) *
          Real.sin (4 * Real.pi * (p.2 - (1 / 10 : ℝ)))
      | 1 => Real.sin (4 * Real.pi * p.1 0) * Real.sin (2 * Real.pi * p.1 1) *
          Real.sin (4 * Real.pi * (p.2 + (2 / 5 : ℝ))) := rfl

@[simp, grind =] theorem homogDirichletAnsatz_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (i : Fin 2) :
    homogDirichletAnsatz p i = match i with
      | 0 => Real.sin (4 * Real.pi * p.1 0) * Real.sin (2 * Real.pi * p.1 1) *
          Real.sin (4 * Real.pi * (p.2 - (1 / 10 : ℝ)))
      | 1 => Real.sin (4 * Real.pi * p.1 0) * Real.sin (2 * Real.pi * p.1 1) *
          Real.sin (4 * Real.pi * (p.2 + (2 / 5 : ℝ))) := rfl

/-- Smoothness (`C^∞`) of `homogDirichletAnsatz`. -/
theorem contDiff_homogDirichletAnsatz : ContDiff ℝ ⊤ homogDirichletAnsatz := by
  have hx : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2) := contDiff_snd
  have hxy : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.sin (4 * Real.pi * p.1 0) * Real.sin (2 * Real.pi * p.1 1)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul hx)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hy))
  refine contDiff_euclidean2 ?_ ?_
  · exact hxy.mul (Real.contDiff_sin.comp (contDiff_const.mul (ht.sub contDiff_const)))
  · exact hxy.mul (Real.contDiff_sin.comp (contDiff_const.mul (ht.add contDiff_const)))

/-- Both `homogDirichletAnsatz` and its time derivative vanish identically on
`frontier (rectClosed 0 1 0 1)` for all `t : ℝ`. -/
theorem homogDirichletAnsatz_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (rectClosed 0 1 0 1)) (t : ℝ) :
    homogDirichletAnsatz (x, t) = 0 ∧ partialT homogDirichletAnsatz (x, t) = 0 := by
  have hcl : IsClosed (rectClosed 0 1 0 1) := by
    rw [rectClosed_def]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  have hopen : IsOpen (rectOpen 0 1 0 1) := by
    rw [rectOpen_def]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  have hsub : rectOpen 0 1 0 1 ⊆ rectClosed 0 1 0 1 := fun y hy ↦ by
    rw [mem_rectOpen_iff] at hy; rw [mem_rectClosed_iff]
    exact ⟨Set.Ioo_subset_Icc_self hy.1, Set.Ioo_subset_Icc_self hy.2⟩
  rw [hcl.frontier_eq] at hx
  have hx_closed := hx.1
  rw [mem_rectClosed_iff] at hx_closed
  have hx_not_open : x ∉ rectOpen 0 1 0 1 := fun ho ↦ hx.2 (interior_maximal hsub hopen ho)
  rw [mem_rectOpen_iff] at hx_not_open
  have hface : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
    rcases hx_closed with ⟨⟨hx00, hx01⟩, ⟨hx10, hx11⟩⟩
    by_contra hne
    push Not at hne
    exact hx_not_open ⟨⟨lt_of_le_of_ne hx00 (Ne.symm hne.1),
      lt_of_le_of_ne hx01 hne.2.1⟩,
      ⟨lt_of_le_of_ne hx10 (Ne.symm hne.2.2.1),
      lt_of_le_of_ne hx11 hne.2.2.2⟩⟩
  have hprod0 : Real.sin (4 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) = 0 := by
    rcases hface with h | h | h | h
    · simp [h]
    · rw [h, mul_one, show 4 * Real.pi = 0 + 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_zero, zero_mul]
    · simp [h]
    · rw [h, mul_one, Real.sin_two_pi, mul_zero]
  have hzero : ∀ s : ℝ, homogDirichletAnsatz (x, s) = 0 := fun s ↦ by
    ext i; fin_cases i <;> simp [homogDirichletAnsatz_apply, hprod0]
  refine ⟨hzero t, ?_⟩
  have hdiff : DifferentiableAt ℝ homogDirichletAnsatz (x, t) :=
    contDiff_homogDirichletAnsatz.differentiable (by simp) (x, t)
  rw [partialT_eq_deriv hdiff]
  simp_rw [hzero]
  exact deriv_const t (0 : EuclideanSpace ℝ (Fin 2))

end ExplicitAnsatz

/-! ### 4. Acoustic Scaling, CFL Regimes, and Grid-Refinement Monotonicity -/

noncomputable section ScalingAndRefinement

/-- Sequence of `(Δx, Δt)` discretization pairs used in the convergence studies. -/
def convergenceGridPairs : List (ℝ × ℝ) :=
  [(1 / 80, 1 / 200), (1 / 120, 1 / 300), (1 / 160, 1 / 400),
    (1 / 240, 1 / 600), (1 / 320, 1 / 800)]

theorem convergenceGridPairs_def : convergenceGridPairs =
    [(1 / 80, 1 / 200), (1 / 120, 1 / 300), (1 / 160, 1 / 400),
      (1 / 240, 1 / 600), (1 / 320, 1 / 800)] := rfl

/-- Every discretization pair in `convergenceGridPairs` satisfies acoustic scaling with
`latticeSpeed Δx Δt = 5 / 2`. -/
theorem forall_mem_convergenceGridPairs_latticeSpeed :
    ∀ pair ∈ convergenceGridPairs, latticeSpeed pair.1 pair.2 = 5 / 2 := by
  intro pair hmem
  rw [convergenceGridPairs_def] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> rw [latticeSpeed_def] <;> norm_num

/-- **Stable CFL regime**: for `(cK², cMu²) = (11/10, 2/5)` and `c = 5/2`, the sub-characteristic
CFL inequality holds, every equilibrium block is positive definite, `d2q4CollisionMatrix` is
pre-stable at `ω = 2`, and both periodic and homogeneous Dirichlet evolutions preserve
`weightedGridNorm P` exactly. -/
theorem stable_regime_cfl_and_conservation :
    let cK : ℝ := Real.sqrt (11 / 10)
    let cMu : ℝ := Real.sqrt (2 / 5)
    let c : ℝ := 5 / 2
    2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c ∧
    (∀ d : VelDir, (d2q4EquilBlock cK cMu c d).PosDef) ∧
    (d2q4CollisionMatrix cK cMu c 2).IsPrestable ∧
    (∀ (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
      (P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ),
      Pᵀ * P = d2q4Symmetrizer cK cMu c →
      ∀ (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ),
        Matrix.weightedGridNorm P ((periodicElastoStep Nx Ny cK cMu c 2)^[m] f₀) =
          Matrix.weightedGridNorm P f₀) ∧
    (∀ (Nx Ny : ℕ) (P : Matrix (Fin 5 × VelDir) (Fin 5 × VelDir) ℝ),
      Pᵀ * P = d2q4Symmetrizer cK cMu c →
      ∀ (f₀ : (Fin Nx × Fin Ny) → EuclideanSpace ℝ (Fin 5 × VelDir)) (m : ℕ),
        Matrix.weightedGridNorm P ((dbcElastoHomogStep Nx Ny cK cMu c 2)^[m] f₀) =
          Matrix.weightedGridNorm P f₀) := by
  dsimp only
  let cK : ℝ := Real.sqrt (11 / 10)
  let cMu : ℝ := Real.sqrt (2 / 5)
  let c : ℝ := 5 / 2
  have hc : 0 < c := by norm_num [c]
  have hsum : cK ^ 2 + cMu ^ 2 = 3 / 2 := by
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hcfl : 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c := by
    have hsq : (2 * Real.sqrt (cK ^ 2 + cMu ^ 2)) ^ 2 < c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hsum]; norm_num [c]
    nlinarith [Real.sqrt_nonneg (cK ^ 2 + cMu ^ 2)]
  refine ⟨hcfl, (forall_posDef_d2q4EquilBlock_iff cK cMu hc).mpr hcfl,
    d2q4_isPrestable_of_cfl cK cMu 2 hc hcfl, ?_, ?_⟩
  · intro Nx Ny _ _ P hPtP f₀ m
    exact periodicElastoStep_weightedGridNorm_eq Nx Ny hc hcfl hPtP f₀ m
  · intro Nx Ny P hPtP f₀ m
    exact dbcElastoHomogStep_weightedGridNorm_eq Nx Ny hc hcfl hPtP f₀ m

/-- **Unstable CFL regime**: for `(cK², cMu²) = (6/5, 2/5)` and `c = 5/2`, the sub-characteristic
CFL bound fails (`c < 2 √(cK² + cMu²)`) and not all equilibrium blocks are positive definite. -/
theorem unstable_regime_not_posDef :
    let cK : ℝ := Real.sqrt (6 / 5)
    let cMu : ℝ := Real.sqrt (2 / 5)
    let c : ℝ := 5 / 2
    c < 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) ∧
      ¬ ∀ d : VelDir, (d2q4EquilBlock cK cMu c d).PosDef := by
  dsimp only
  let cK : ℝ := Real.sqrt (6 / 5)
  let cMu : ℝ := Real.sqrt (2 / 5)
  let c : ℝ := 5 / 2
  have hc : 0 < c := by norm_num [c]
  have hsum : cK ^ 2 + cMu ^ 2 = 8 / 5 := by
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hc_lt : c < 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) := by
    have hsq : c ^ 2 < (2 * Real.sqrt (cK ^ 2 + cMu ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hsum]; norm_num [c]
    nlinarith [Real.sqrt_nonneg (cK ^ 2 + cMu ^ 2)]
  refine ⟨hc_lt, ?_⟩
  rw [forall_posDef_d2q4EquilBlock_iff cK cMu hc]
  exact not_lt_of_gt hc_lt

/-- Spatial lattice inclusion under integer refinement `dx_c = k * dx_f`. -/
theorem latticeGridSet_refinement_subset (x₀ : EuclideanSpace ℝ (Fin 2))
    {dx_c dx_f : ℝ} (k : ℕ) (hdx : dx_c = (k : ℝ) * dx_f)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeGridSet x₀ dx_c Ω ⊆ latticeGridSet x₀ dx_f Ω := by
  rintro x hx
  rw [mem_latticeGridSet_iff] at hx ⊢
  rcases hx with ⟨hx_dom, i, j, rfl⟩
  refine ⟨hx_dom, i * (k : ℤ), j * (k : ℤ), ?_⟩
  ext coord
  fin_cases coord <;>
  · simp only [latticeNode_apply, Int.cast_mul, Int.cast_natCast, hdx]; ring

/-- Spatial lattice inclusion under positive integer division `dx_f = dx_c / k`. -/
theorem latticeGridSet_refinement_subset_of_div (x₀ : EuclideanSpace ℝ (Fin 2))
    {dx_c dx_f : ℝ} {k : ℕ} (hk : 0 < k) (hdx : dx_f = dx_c / (k : ℝ))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeGridSet x₀ dx_c Ω ⊆ latticeGridSet x₀ dx_f Ω :=
  latticeGridSet_refinement_subset x₀ k
    (by rw [hdx, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]) Ω

/-- Time grid inclusion under integer refinement `dt_c = k * dt_f`. -/
theorem timeGridSet_refinement_subset {dt_c dt_f tf : ℝ} (k : ℕ)
    (hdt : dt_c = (k : ℝ) * dt_f) :
    timeGridSet dt_c tf ⊆ timeGridSet dt_f tf := by
  rintro t ht
  rw [mem_timeGridSet_iff] at ht ⊢
  rcases ht with ⟨ht_dom, m, rfl⟩
  refine ⟨ht_dom, m * k, ?_⟩
  rw [Nat.cast_mul, hdt]; ring

/-- Time grid inclusion under positive integer division `dt_f = dt_c / k`. -/
theorem timeGridSet_refinement_subset_of_div {dt_c dt_f tf : ℝ} {k : ℕ} (hk : 0 < k)
    (hdt : dt_f = dt_c / (k : ℝ)) :
    timeGridSet dt_c tf ⊆ timeGridSet dt_f tf :=
  timeGridSet_refinement_subset k
    (by rw [hdt, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')])

/-- Grid-refinement supremum monotonicity: for coarse and fine grids (`dx_c = k * dx_f`,
`dt_c = k * dt_f`) with nonempty coarse grid and bounded data `B` on `Ω × (0, t_f)`,
`sup_{coarse} ‖B‖ ≤ sup_{fine} ‖B‖ ≤ sup_{Ω × (0, t_f)} ‖B‖`. -/
theorem sSup_norm_coarse_le_fine_le_domain {E : Type*} [SeminormedAddCommGroup E]
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → E) (x₀ : EuclideanSpace ℝ (Fin 2))
    {dx_c dx_f dt_c dt_f tf : ℝ} (k : ℕ) (hdx : dx_c = (k : ℝ) * dx_f)
    (hdt : dt_c = (k : ℝ) * dt_f) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hne : (latticeGridSet x₀ dx_c Ω ×ˢ timeGridSet dt_c tf).Nonempty)
    (hbdd : BddAbove ((fun p ↦ ‖B p‖) '' (Ω ×ˢ Set.Ioo (0 : ℝ) tf))) :
    sSup ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_c Ω ×ˢ timeGridSet dt_c tf)) ≤
        sSup ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_f Ω ×ˢ timeGridSet dt_f tf)) ∧
      sSup ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_f Ω ×ˢ timeGridSet dt_f tf)) ≤
        sSup ((fun p ↦ ‖B p‖) '' (Ω ×ˢ Set.Ioo (0 : ℝ) tf)) := by
  have hcf : latticeGridSet x₀ dx_c Ω ×ˢ timeGridSet dt_c tf ⊆
      latticeGridSet x₀ dx_f Ω ×ˢ timeGridSet dt_f tf :=
    Set.prod_mono (latticeGridSet_refinement_subset x₀ k hdx Ω)
      (timeGridSet_refinement_subset k hdt)
  have hfd : latticeGridSet x₀ dx_f Ω ×ˢ timeGridSet dt_f tf ⊆ Ω ×ˢ Set.Ioo (0 : ℝ) tf := by
    refine Set.prod_mono ?_ ?_
    · intro x hx; rw [mem_latticeGridSet_iff] at hx; exact hx.1
    · intro t ht; rw [mem_timeGridSet_iff] at ht; exact ht.1
  have hne_c : ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_c Ω ×ˢ timeGridSet dt_c tf)).Nonempty :=
    hne.image _
  have hne_f : ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_f Ω ×ˢ timeGridSet dt_f tf)).Nonempty :=
    (hne.mono hcf).image _
  have hbdd_f : BddAbove ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_f Ω ×ˢ timeGridSet dt_f tf)) :=
    hbdd.mono (Set.image_mono hfd)
  exact ⟨csSup_le_csSup hbdd_f hne_c (Set.image_mono hcf),
    csSup_le_csSup hbdd hne_f (Set.image_mono hfd)⟩

/-- Positive-integer division form of `sSup_norm_coarse_le_fine_le_domain` (`0 < k`,
`dx_f = dx_c / k`, `dt_f = dt_c / k`). -/
theorem sSup_norm_coarse_le_fine_le_domain_of_div {E : Type*} [SeminormedAddCommGroup E]
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → E) (x₀ : EuclideanSpace ℝ (Fin 2))
    {dx_c dx_f dt_c dt_f tf : ℝ} {k : ℕ} (hk : 0 < k) (hdx : dx_f = dx_c / (k : ℝ))
    (hdt : dt_f = dt_c / (k : ℝ)) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hne : (latticeGridSet x₀ dx_c Ω ×ˢ timeGridSet dt_c tf).Nonempty)
    (hbdd : BddAbove ((fun p ↦ ‖B p‖) '' (Ω ×ˢ Set.Ioo (0 : ℝ) tf))) :
    sSup ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_c Ω ×ˢ timeGridSet dt_c tf)) ≤
        sSup ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_f Ω ×ˢ timeGridSet dt_f tf)) ∧
      sSup ((fun p ↦ ‖B p‖) '' (latticeGridSet x₀ dx_f Ω ×ˢ timeGridSet dt_f tf)) ≤
        sSup ((fun p ↦ ‖B p‖) '' (Ω ×ˢ Set.Ioo (0 : ℝ) tf)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact sSup_norm_coarse_le_fine_le_domain B x₀ k (by rw [hdx, mul_div_cancel₀ _ hk0])
    (by rw [hdt, mul_div_cancel₀ _ hk0]) Ω hne hbdd

end ScalingAndRefinement

end Papers.arxiv_2408_01081.Elastodynamics

end
