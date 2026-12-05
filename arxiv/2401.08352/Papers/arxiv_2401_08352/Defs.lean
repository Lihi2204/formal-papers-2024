module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Eirik Keilegavlen, Einar
   Iversen, Inga Berre, "Automated solver selection for simulation of multiphysics processes in
   porous media", arXiv:2401.08352, https://arxiv.org/abs/2401.08352v1, DOI:
   https://doi.org/10.1016/j.cma.2024.117031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Automated Solver Selection: Configuration Spaces, Contexts, Rewards, and Preprocessing

Foundational definitions and structural lemmas for automated linear-solver selection in multiphysics
porous-media simulations (`arXiv:2401.08352`, *Automated solver selection for simulation of
multiphysics processes in porous media* by Yury Zabegaev, Eirik Keilegavlen, Einar Iversen, and
Inga Berre):

1. **Dependent solver configuration spaces**: dependent sum representation
   `SolverSelection.SolverSpace` of categorical algorithm choices `aCat : Acat` paired with
   category-dependent numerical parameter spaces `Anum aCat`, fiber embeddings
   `SolverSelection.solverFiber`, fiberwise union and pairwise disjointness decompositions, the
   7-branch single-physics Krylov/AMG/ILU/Direct configuration space
   (`SolverSelection.SinglePhysicsCat`, `SolverSelection.SinglePhysicsNum`), and the 19-option
   extended non-isothermal flow configuration space (`SolverSelection.ExtendedThermalCat`) together
   with its five algorithmic clusters (`SolverSelection.ThermalCluster`,
   `SolverSelection.thermalClusterOf`) and exact Schur/CPR/Direct cardinality ratios.
2. **Simulation context spaces**: Euclidean subset representation `SolverSelection.ContextSpace`
   (including void `0`-dimensional contexts) and the 6-dimensional log-transformed non-isothermal
   flow context vector `SolverSelection.thermalContextVec` with coordinate projections and strict
   injectivity on positive physical parameters.
3. **Log-runtime reward, failure penalty, and stochastic optimization**: failed-attempt penalty
   `SolverSelection.failedPenalty`, piecewise log-runtime reward `SolverSelection.solverReward`,
   order-reversing equivalence between reward maximization and positive runtime minimization, strict
   penalty dominance and exact `Real.log 2` boundary gap, Bochner expected reward
   `SolverSelection.expectedReward`, optimal solver predicate `SolverSelection.IsOptimalSolver`,
   existence of optimal solvers on finite nonempty candidate sets, and two-stage categorical/fiber
   maximization over `SolverSelection.SolverSpace`.
4. **Online dataset preprocessing and cold-start initialization**: empirical mean
   `SolverSelection.sampleMean`, empirical variance `SolverSelection.sampleVariance`, zero-mean
   unit-variance standardization `SolverSelection.standardizeVec`, evenly spaced parameter
   discretization `SolverSelection.uniformParamGrid`, affine unit-interval scaling
   `SolverSelection.unitScaleParam` / `SolverSelection.unitUnscaleParam`, per-category sample counts
   `SolverSelection.categorySampleCount`, and cold-start random-exploration thresholds
   `SolverSelection.needsRandomInit`.

## Main declarations

- **Solver Configuration Spaces**:
  - `SolverSelection.SolverSpace`, `SolverSelection.solverFiber`,
    `SolverSelection.iUnion_range_solverFiber`, `SolverSelection.disjoint_range_solverFiber`
  - `SolverSelection.SinglePhysicsCat`, `SolverSelection.card_singlePhysicsCat`,
    `SolverSelection.SinglePhysicsNum`
  - `SolverSelection.OuterSolver`, `SolverSelection.PrecondFamily`,
    `SolverSelection.SchurVariant`, `SolverSelection.SubsolverChoice`,
    `SolverSelection.ExtendedThermalCat`, `SolverSelection.ThermalCluster`,
    `SolverSelection.outerSolver`, `SolverSelection.precondFamily`,
    `SolverSelection.schurVariant`, `SolverSelection.thermalSubsolver`,
    `SolverSelection.flowSubsolver`, `SolverSelection.thermalClusterOf`,
    `SolverSelection.card_extendedThermalCat`, `SolverSelection.card_schur_extendedThermalCat`,
    `SolverSelection.card_cpr_extendedThermalCat`,
    `SolverSelection.card_direct_extendedThermalCat`,
    `SolverSelection.card_schur_eq_five_mul_card_cpr`
- **Simulation Context Space**:
  - `SolverSelection.ContextSpace`, `SolverSelection.eq_univ_of_nonempty_void_contextSpace`,
    `SolverSelection.thermalContextVec`, `SolverSelection.thermalContextVec_eq_iff`
- **Reward Function & Stochastic Objective**:
  - `SolverSelection.failedPenalty`, `SolverSelection.solverReward`,
    `SolverSelection.solverReward_true_lt_iff`, `SolverSelection.solverReward_true_le_iff`,
    `SolverSelection.isMaxOn_solverReward_true_iff_isMinOn`,
    `SolverSelection.failedPenalty_lt_solverReward_true`,
    `SolverSelection.solverReward_true_sub_failedPenalty`
  - `SolverSelection.expectedReward`, `SolverSelection.IsOptimalSolver`,
    `SolverSelection.expectedReward_const`, `SolverSelection.expectedReward_mono`,
    `SolverSelection.exists_isOptimalSolver_of_finite`,
    `SolverSelection.isOptimalSolver_univ_solverSpace_iff`,
    `SolverSelection.isOptimalSolver_univ_solverSpace_twoStage_iff`
- **Dataset Standardization, Discretization & Cold-Start Threshold**:
  - `SolverSelection.sampleMean`, `SolverSelection.sampleVariance`,
    `SolverSelection.standardizeVec`, `SolverSelection.sampleVariance_nonneg`,
    `SolverSelection.sampleVariance_pos_iff`, `SolverSelection.sampleMean_standardizeVec`,
    `SolverSelection.sampleVariance_standardizeVec`
  - `SolverSelection.uniformParamGrid`, `SolverSelection.uniformParamGrid_zero`,
    `SolverSelection.uniformParamGrid_last`, `SolverSelection.strictMono_uniformParamGrid`,
    `SolverSelection.uniformParamGrid_mem_Icc`, `SolverSelection.uniformParamGrid_succ_sub`
  - `SolverSelection.unitScaleParam`, `SolverSelection.unitUnscaleParam`,
    `SolverSelection.unitUnscaleParam_unitScaleParam`,
    `SolverSelection.unitScaleParam_unitUnscaleParam`, `SolverSelection.unitScaleParam_left`,
    `SolverSelection.unitScaleParam_right`, `SolverSelection.strictMono_unitScaleParam`,
    `SolverSelection.mem_Icc_unitScaleParam_iff`
  - `SolverSelection.categorySampleCount`, `SolverSelection.needsRandomInit`,
    `SolverSelection.sum_categorySampleCount_eq_length`, `SolverSelection.needsRandomInit_nil`,
    `SolverSelection.not_needsRandomInit_of_le`

## Source correspondence

- `2.1_problem.tex`:
  -  (`lines 5–50`), ,
    : `SolverSpace`, `solverFiber`, `iUnion_range_solverFiber`,
    `disjoint_range_solverFiber`, `SinglePhysicsCat`, `SinglePhysicsNum`.
  -  (`lines 60–75`): `ContextSpace`,
    `eq_univ_of_nonempty_void_contextSpace`.
  -  (`lines 76–123`), ,
    : `failedPenalty`, `solverReward`, `expectedReward`,
    `IsOptimalSolver`, `exists_isOptimalSolver_of_finite`.
- `2.2_algorithm.tex`:
  -  (`lines 51–79`) and  (`line 124`):
    `isOptimalSolver_univ_solverSpace_iff`, `isOptimalSolver_univ_solverSpace_twoStage_iff`,
    `sampleMean`, `sampleVariance`, `standardizeVec`, `uniformParamGrid`, `categorySampleCount`,
    `needsRandomInit`.
- `4.2_experiments.tex`:
  -  (`line 57`): `unitScaleParam`, `unitUnscaleParam`.
  -  (`lines 130–148`): `thermalContextVec`.
  -  (`lines 275–372`),
    , : `OuterSolver`,
    `PrecondFamily`, `SchurVariant`, `SubsolverChoice`, `ExtendedThermalCat`, `ThermalCluster`,
    `thermalClusterOf`, `card_extendedThermalCat`, `card_schur_eq_five_mul_card_cpr`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SolverSelection

/-! ### 1. Dependent Solver Configuration Space -/

section DependentSolverSpace

/-- Dependent solver configuration space $\mathcal{A} = \bigsqcup_{a_{\mathrm{cat}} \in
\mathcal{A}_{\mathrm{cat}}} \mathcal{A}_{\mathrm{num}}(a_{\mathrm{cat}})$ pairing each categorical
solver choice `aCat : Acat` with a configuration in its numerical parameter space `Anum aCat`. -/
abbrev SolverSpace (Acat : Type*) (Anum : Acat → Type*) : Type _ :=
  Σ aCat : Acat, Anum aCat

/-- Canonical embedding of the numerical parameter fiber `Anum aCat` into the total solver
configuration space `SolverSpace Acat Anum` at a fixed categorical choice `aCat`. -/
def solverFiber {Acat : Type*} (Anum : Acat → Type*) (aCat : Acat) :
    Anum aCat ↪ SolverSpace Acat Anum where
  toFun aNum := ⟨aCat, aNum⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- Definitional expansion of `solverFiber`. -/
theorem solverFiber_def {Acat : Type*} (Anum : Acat → Type*) (aCat : Acat) :
    solverFiber Anum aCat =
      ⟨fun aNum ↦ ⟨aCat, aNum⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ :=
  rfl

@[simp, grind =]
theorem solverFiber_apply {Acat : Type*} (Anum : Acat → Type*) (aCat : Acat) (aNum : Anum aCat) :
    solverFiber Anum aCat aNum = ⟨aCat, aNum⟩ :=
  rfl

@[simp, grind =]
theorem fst_solverFiber {Acat : Type*} (Anum : Acat → Type*) (aCat : Acat) (aNum : Anum aCat) :
    (solverFiber Anum aCat aNum).1 = aCat :=
  rfl

/-- Membership in the numerical fiber `Set.range (solverFiber Anum aCat)` is equivalent to having
categorical component `aCat`. -/
@[grind =]
theorem mem_range_solverFiber_iff {Acat : Type*} {Anum : Acat → Type*} {aCat : Acat}
    {a : SolverSpace Acat Anum} :
    a ∈ Set.range (solverFiber Anum aCat) ↔ a.1 = aCat := by
  constructor
  · rintro ⟨aNum, rfl⟩
    rfl
  · rcases a with ⟨aCat', aNum⟩
    rintro rfl
    exact ⟨aNum, rfl⟩

/-- The total solver configuration space `SolverSpace Acat Anum` is covered by the union of its
categorical numerical-parameter fibers. -/
theorem iUnion_range_solverFiber {Acat : Type*} (Anum : Acat → Type*) :
    (⋃ aCat : Acat, Set.range (solverFiber Anum aCat)) = Set.univ := by
  ext ⟨aCat, aNum⟩
  simp only [Set.mem_iUnion, mem_range_solverFiber_iff, Set.mem_univ, iff_true]
  exact ⟨aCat, rfl⟩

/-- Distinct categorical solver choices have disjoint numerical-parameter fibers inside
`SolverSpace Acat Anum`. -/
theorem disjoint_range_solverFiber {Acat : Type*} (Anum : Acat → Type*) {a₁ a₂ : Acat}
    (h : a₁ ≠ a₂) :
    Disjoint (Set.range (solverFiber Anum a₁)) (Set.range (solverFiber Anum a₂)) := by
  rw [Set.disjoint_left]
  intro a ha₁ ha₂
  rw [mem_range_solverFiber_iff] at ha₁ ha₂
  exact h (ha₁.symm.trans ha₂)

/-- The family of categorical numerical-parameter fibers in `SolverSpace Acat Anum` is pairwise
disjoint. -/
theorem pairwise_disjoint_range_solverFiber {Acat : Type*} (Anum : Acat → Type*) :
    Pairwise (fun a₁ a₂ ↦
      Disjoint (Set.range (solverFiber Anum a₁)) (Set.range (solverFiber Anum a₂))) :=
  fun _ _ h ↦ disjoint_range_solverFiber Anum h

end DependentSolverSpace

section SinglePhysicsSpace

/-- The seven categorical solver branches for a linear single-physics problem combining a direct
solver or a Krylov solver (GMRES or CG) with ILU or V/W-cycle AMG preconditioning. -/
inductive SinglePhysicsCat : Type
  /-- Direct linear solver without Krylov iteration or preconditioning. -/
  | direct
  /-- GMRES outer solver preconditioned by incomplete LU factorization. -/
  | gmresIlu
  /-- GMRES outer solver preconditioned by V-cycle algebraic multigrid. -/
  | gmresAmgV
  /-- GMRES outer solver preconditioned by W-cycle algebraic multigrid. -/
  | gmresAmgW
  /-- Conjugate gradient outer solver preconditioned by incomplete LU factorization. -/
  | cgIlu
  /-- Conjugate gradient outer solver preconditioned by V-cycle algebraic multigrid. -/
  | cgAmgV
  /-- Conjugate gradient outer solver preconditioned by W-cycle algebraic multigrid. -/
  | cgAmgW
  deriving DecidableEq, Repr

/-- Finite enumeration of the seven single-physics categorical solver branches. -/
instance instFintypeSinglePhysicsCat : Fintype SinglePhysicsCat where
  elems :=
    [.direct, .gmresIlu, .gmresAmgV, .gmresAmgW, .cgIlu, .cgAmgV, .cgAmgW].toFinset
  complete x := by cases x <;> simp

/-- There are exactly `7` categorical single-physics solver branches. -/
@[simp]
theorem card_singlePhysicsCat : Fintype.card SinglePhysicsCat = 7 := by
  decide

/-- Category-dependent numerical parameter space for each single-physics categorical solver choice:
parameter-free branches carry the `0`-dimensional Euclidean space `EuclideanSpace ℝ (Fin 0)`,
`gmresIlu` carries `(restart, dropTol) : ℕ × ℝ`, `gmresAmgV` and `gmresAmgW` carry `restart : ℕ`,
and `cgIlu` carries `dropTol : ℝ`. -/
def SinglePhysicsNum : SinglePhysicsCat → Type
  | .direct | .cgAmgV | .cgAmgW => EuclideanSpace ℝ (Fin 0)
  | .gmresIlu => ℕ × ℝ
  | .gmresAmgV | .gmresAmgW => ℕ
  | .cgIlu => ℝ

@[simp]
theorem singlePhysicsNum_direct : SinglePhysicsNum .direct = EuclideanSpace ℝ (Fin 0) := rfl

@[simp]
theorem singlePhysicsNum_gmresIlu : SinglePhysicsNum .gmresIlu = (ℕ × ℝ) := rfl

@[simp]
theorem singlePhysicsNum_gmresAmgV : SinglePhysicsNum .gmresAmgV = ℕ := rfl

@[simp]
theorem singlePhysicsNum_gmresAmgW : SinglePhysicsNum .gmresAmgW = ℕ := rfl

@[simp]
theorem singlePhysicsNum_cgIlu : SinglePhysicsNum .cgIlu = ℝ := rfl

@[simp]
theorem singlePhysicsNum_cgAmgV : SinglePhysicsNum .cgAmgV = EuclideanSpace ℝ (Fin 0) := rfl

@[simp]
theorem singlePhysicsNum_cgAmgW : SinglePhysicsNum .cgAmgW = EuclideanSpace ℝ (Fin 0) := rfl

/-- The `direct` single-physics branch has a unique (`0`-dimensional) numerical configuration. -/
noncomputable instance instUniqueSinglePhysicsNumDirect : Unique (SinglePhysicsNum .direct) :=
  inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))

/-- The `cgAmgV` single-physics branch has a unique (`0`-dimensional) numerical configuration. -/
noncomputable instance instUniqueSinglePhysicsNumCgAmgV : Unique (SinglePhysicsNum .cgAmgV) :=
  inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))

/-- The `cgAmgW` single-physics branch has a unique (`0`-dimensional) numerical configuration. -/
noncomputable instance instUniqueSinglePhysicsNumCgAmgW : Unique (SinglePhysicsNum .cgAmgW) :=
  inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))

/-- The `gmresIlu` numerical parameter fiber `ℕ × ℝ` is nontrivial. -/
instance instNontrivialSinglePhysicsNumGmresIlu : Nontrivial (SinglePhysicsNum .gmresIlu) :=
  inferInstanceAs (Nontrivial (ℕ × ℝ))

/-- The `gmresAmgV` numerical parameter fiber `ℕ` is nontrivial. -/
instance instNontrivialSinglePhysicsNumGmresAmgV : Nontrivial (SinglePhysicsNum .gmresAmgV) :=
  inferInstanceAs (Nontrivial ℕ)

/-- The `gmresAmgW` numerical parameter fiber `ℕ` is nontrivial. -/
instance instNontrivialSinglePhysicsNumGmresAmgW : Nontrivial (SinglePhysicsNum .gmresAmgW) :=
  inferInstanceAs (Nontrivial ℕ)

/-- The `cgIlu` numerical parameter fiber `ℝ` is nontrivial. -/
instance instNontrivialSinglePhysicsNumCgIlu : Nontrivial (SinglePhysicsNum .cgIlu) :=
  inferInstanceAs (Nontrivial ℝ)

/-- The single-physics dependent solver configuration space is nontrivial. -/
instance instNontrivialSinglePhysicsSolverSpace :
    Nontrivial (SolverSpace SinglePhysicsCat SinglePhysicsNum) :=
  ⟨⟨.gmresAmgV, (0 : ℕ)⟩, ⟨.gmresAmgV, (1 : ℕ)⟩, fun h ↦ by
    have hEq := (solverFiber SinglePhysicsNum .gmresAmgV).injective h
    exact Nat.zero_ne_one hEq⟩

end SinglePhysicsSpace

section ExtendedThermalSpace

/-- Outer linear solver architecture in the extended non-isothermal flow solver space. -/
inductive OuterSolver : Type
  /-- Standard Generalized Minimal Residual method. -/
  | gmres
  /-- Flexible Generalized Minimal Residual method permitting variable inner Krylov subsolvers. -/
  | fgmres
  /-- Direct sparse factorization of the full coupled Jacobian system. -/
  | direct
  deriving DecidableEq, Repr

/-- Finite enumeration of `OuterSolver`. -/
instance instFintypeOuterSolver : Fintype OuterSolver where
  elems := [.gmres, .fgmres, .direct].toFinset
  complete x := by cases x <;> simp

/-- Block preconditioner family for the coupled pressure-temperature Jacobian system. -/
inductive PrecondFamily : Type
  /-- Block $LDU$ Schur-complement approximation preconditioner. -/
  | schur
  /-- Two-stage multiplicative Constrained Pressure Residual (CPR) preconditioner. -/
  | cpr
  deriving DecidableEq, Repr

/-- Finite enumeration of `PrecondFamily`. -/
instance instFintypePrecondFamily : Fintype PrecondFamily where
  elems := [.schur, .cpr].toFinset
  complete x := by cases x <;> simp

/-- Block inverse factorization variant retained in the Schur-complement preconditioner. -/
inductive SchurVariant : Type
  /-- Lower block-triangular two-factor approximation. -/
  | lower
  /-- Upper block-triangular two-factor approximation. -/
  | upper
  /-- Full three-factor block $LDU$ inverse approximation. -/
  | full
  deriving DecidableEq, Repr

/-- Finite enumeration of `SchurVariant`. -/
instance instFintypeSchurVariant : Fintype SchurVariant where
  elems := [.lower, .upper, .full].toFinset
  complete x := by cases x <;> simp

/-- Diffusive block subsolver option for the thermal or pressure subproblem. -/
inductive SubsolverChoice : Type
  /-- Single algebraic multigrid V-cycle sweep. -/
  | amg
  /-- Inner GMRES Krylov solver preconditioned by algebraic multigrid. -/
  | gmresAmg
  deriving DecidableEq, Repr

/-- Finite enumeration of `SubsolverChoice`. -/
instance instFintypeSubsolverChoice : Fintype SubsolverChoice where
  elems := [.amg, .gmresAmg].toFinset
  complete x := by cases x <;> simp

/-- The `19` candidate categorical solver configurations for the extended non-isothermal flow
benchmark, combining GMRES, FGMRES, or Direct outer solvers with Schur (`Lower`/`Upper`/`Full`) or
CPR preconditioners and `AMG` or `GMRES + AMG` diffusive block subsolvers. -/
inductive ExtendedThermalCat : Type
  /-- Option 1: GMRES + Schur (Lower) + Thermal AMG + Flow AMG. -/
  | id1
  /-- Option 2: GMRES + Schur (Upper) + Thermal AMG + Flow AMG. -/
  | id2
  /-- Option 3: GMRES + Schur (Full) + Thermal AMG + Flow AMG. -/
  | id3
  /-- Option 4: GMRES + CPR + Flow AMG. -/
  | id4
  /-- Option 5: FGMRES + Schur (Lower) + Thermal (GMRES + AMG) + Flow (GMRES + AMG). -/
  | id5
  /-- Option 6: FGMRES + Schur (Lower) + Thermal AMG + Flow (GMRES + AMG). -/
  | id6
  /-- Option 7: FGMRES + Schur (Lower) + Thermal (GMRES + AMG) + Flow AMG. -/
  | id7
  /-- Option 8: FGMRES + Schur (Lower) + Thermal AMG + Flow AMG. -/
  | id8
  /-- Option 9: FGMRES + Schur (Upper) + Thermal (GMRES + AMG) + Flow (GMRES + AMG). -/
  | id9
  /-- Option 10: FGMRES + Schur (Upper) + Thermal AMG + Flow (GMRES + AMG). -/
  | id10
  /-- Option 11: FGMRES + Schur (Upper) + Thermal (GMRES + AMG) + Flow AMG. -/
  | id11
  /-- Option 12: FGMRES + Schur (Upper) + Thermal AMG + Flow AMG. -/
  | id12
  /-- Option 13: FGMRES + Schur (Full) + Thermal (GMRES + AMG) + Flow (GMRES + AMG). -/
  | id13
  /-- Option 14: FGMRES + Schur (Full) + Thermal AMG + Flow (GMRES + AMG). -/
  | id14
  /-- Option 15: FGMRES + Schur (Full) + Thermal (GMRES + AMG) + Flow AMG. -/
  | id15
  /-- Option 16: FGMRES + Schur (Full) + Thermal AMG + Flow AMG. -/
  | id16
  /-- Option 17: FGMRES + CPR + Flow AMG. -/
  | id17
  /-- Option 18: FGMRES + CPR + Flow (GMRES + AMG). -/
  | id18
  /-- Option 19: Direct full-system solver. -/
  | id19
  deriving DecidableEq, Repr

/-- Finite enumeration of the `19` extended thermal categorical solver configurations. -/
instance instFintypeExtendedThermalCat : Fintype ExtendedThermalCat where
  elems :=
    [.id1, .id2, .id3, .id4, .id5, .id6, .id7, .id8, .id9, .id10,
      .id11, .id12, .id13, .id14, .id15, .id16, .id17, .id18, .id19].toFinset
  complete x := by cases x <;> simp

/-- Five main algorithmic clusters grouping the extended non-isothermal flow solver options by
preconditioner family and presence of inner GMRES subsolvers. -/
inductive ThermalCluster : Type
  /-- Schur-complement preconditioner using pure AMG block subsolvers. -/
  | schurAmg
  /-- Schur-complement preconditioner using inner GMRES + AMG on at least one block. -/
  | schurInnerGmres
  /-- CPR preconditioner using pure AMG on the pressure block. -/
  | cprAmg
  /-- CPR preconditioner using inner GMRES + AMG on the pressure block. -/
  | cprInnerGmres
  /-- Direct sparse solver without iterative preconditioning. -/
  | direct
  deriving DecidableEq, Repr

/-- Finite enumeration of `ThermalCluster`. -/
instance instFintypeThermalCluster : Fintype ThermalCluster where
  elems := [.schurAmg, .schurInnerGmres, .cprAmg, .cprInnerGmres, .direct].toFinset
  complete x := by cases x <;> simp

/-- Outer solver component of an extended non-isothermal solver configuration. -/
def outerSolver : ExtendedThermalCat → OuterSolver
  | .id1 | .id2 | .id3 | .id4 => .gmres
  | .id5 | .id6 | .id7 | .id8 | .id9 | .id10 | .id11 | .id12
  | .id13 | .id14 | .id15 | .id16 | .id17 | .id18 => .fgmres
  | .id19 => .direct

/-- Block preconditioner family of an extended non-isothermal solver configuration (`none` for the
direct solver). -/
def precondFamily : ExtendedThermalCat → Option PrecondFamily
  | .id1 | .id2 | .id3 | .id5 | .id6 | .id7 | .id8 | .id9
  | .id10 | .id11 | .id12 | .id13 | .id14 | .id15 | .id16 => some .schur
  | .id4 | .id17 | .id18 => some .cpr
  | .id19 => none

/-- Schur block factorization variant of an extended non-isothermal solver configuration (`none`
for CPR and Direct configurations). -/
def schurVariant : ExtendedThermalCat → Option SchurVariant
  | .id1 | .id5 | .id6 | .id7 | .id8 => some .lower
  | .id2 | .id9 | .id10 | .id11 | .id12 => some .upper
  | .id3 | .id13 | .id14 | .id15 | .id16 => some .full
  | .id4 | .id17 | .id18 | .id19 => none

/-- Thermal Schur-block subsolver choice of an extended non-isothermal solver configuration (`none`
for CPR and Direct configurations). -/
def thermalSubsolver : ExtendedThermalCat → Option SubsolverChoice
  | .id1 | .id2 | .id3 | .id6 | .id8 | .id10 | .id12 | .id14 | .id16 => some .amg
  | .id5 | .id7 | .id9 | .id11 | .id13 | .id15 => some .gmresAmg
  | .id4 | .id17 | .id18 | .id19 => none

/-- Flow/pressure block subsolver choice of an extended non-isothermal solver configuration (`none`
for the Direct configuration). -/
def flowSubsolver : ExtendedThermalCat → Option SubsolverChoice
  | .id1 | .id2 | .id3 | .id4 | .id7 | .id8 | .id11 | .id12 | .id15 | .id16 | .id17 => some .amg
  | .id5 | .id6 | .id9 | .id10 | .id13 | .id14 | .id18 => some .gmresAmg
  | .id19 => none

/-- Assignment of each of the `19` extended non-isothermal solver configurations to one of the five
main algorithmic clusters. -/
def thermalClusterOf : ExtendedThermalCat → ThermalCluster
  | .id1 | .id2 | .id3 | .id8 | .id12 | .id16 => .schurAmg
  | .id5 | .id6 | .id7 | .id9 | .id10 | .id11 | .id13 | .id14 | .id15 => .schurInnerGmres
  | .id4 | .id17 => .cprAmg
  | .id18 => .cprInnerGmres
  | .id19 => .direct

/-- Each of the `19` extended thermal configurations is uniquely determined by its 5-tuple of
component choices `(outerSolver, precondFamily, schurVariant, thermalSubsolver, flowSubsolver)`. -/
theorem extendedThermalCat_components_injective :
    Function.Injective (fun c : ExtendedThermalCat ↦
      (outerSolver c, precondFamily c, schurVariant c, thermalSubsolver c, flowSubsolver c)) := by
  decide

/-- Every extended thermal configuration using an inner `GMRES + AMG` block subsolver employs
flexible GMRES (`fgmres`) as its outer Krylov solver. -/
theorem outerSolver_eq_fgmres_of_inner_gmres {c : ExtendedThermalCat}
    (h : thermalSubsolver c = some .gmresAmg ∨ flowSubsolver c = some .gmresAmg) :
    outerSolver c = .fgmres := by
  cases c <;> simp_all [thermalSubsolver, flowSubsolver, outerSolver]

/-- Characterization of the `schurAmg` cluster by component projections. -/
@[simp, grind =]
theorem thermalClusterOf_eq_schurAmg_iff (c : ExtendedThermalCat) :
    thermalClusterOf c = .schurAmg ↔
      precondFamily c = some .schur ∧
        thermalSubsolver c = some .amg ∧ flowSubsolver c = some .amg := by
  cases c <;> decide

/-- Characterization of the `schurInnerGmres` cluster by component projections. -/
@[simp, grind =]
theorem thermalClusterOf_eq_schurInnerGmres_iff (c : ExtendedThermalCat) :
    thermalClusterOf c = .schurInnerGmres ↔
      precondFamily c = some .schur ∧
        (thermalSubsolver c = some .gmresAmg ∨ flowSubsolver c = some .gmresAmg) := by
  cases c <;> decide

/-- Characterization of the `cprAmg` cluster by component projections. -/
@[simp, grind =]
theorem thermalClusterOf_eq_cprAmg_iff (c : ExtendedThermalCat) :
    thermalClusterOf c = .cprAmg ↔
      precondFamily c = some .cpr ∧ flowSubsolver c = some .amg := by
  cases c <;> decide

/-- Characterization of the `cprInnerGmres` cluster by component projections. -/
@[simp, grind =]
theorem thermalClusterOf_eq_cprInnerGmres_iff (c : ExtendedThermalCat) :
    thermalClusterOf c = .cprInnerGmres ↔
      precondFamily c = some .cpr ∧ flowSubsolver c = some .gmresAmg := by
  cases c <;> decide

/-- Characterization of the `direct` cluster by component projections. -/
@[simp, grind =]
theorem thermalClusterOf_eq_direct_iff (c : ExtendedThermalCat) :
    thermalClusterOf c = .direct ↔ outerSolver c = .direct := by
  cases c <;> decide

/-- The extended non-isothermal solver configuration space contains `19` categorical options. -/
@[simp]
theorem card_extendedThermalCat : Fintype.card ExtendedThermalCat = 19 := by
  decide

/-- There are `5` algorithmic solver clusters in `ThermalCluster`. -/
@[simp]
theorem card_thermalCluster : Fintype.card ThermalCluster = 5 := by
  decide

/-- Exactly `15` of the `19` extended thermal solver options use the Schur-complement
preconditioner. -/
@[simp]
theorem card_schur_extendedThermalCat :
    (Finset.univ.filter
      (fun c : ExtendedThermalCat ↦ precondFamily c = some .schur)).card = 15 := by
  decide

/-- Exactly `3` of the `19` extended thermal solver options use the CPR preconditioner. -/
@[simp]
theorem card_cpr_extendedThermalCat :
    (Finset.univ.filter
      (fun c : ExtendedThermalCat ↦ precondFamily c = some .cpr)).card = 3 := by
  decide

/-- Exactly `1` of the `19` extended thermal solver options uses the direct outer solver. -/
@[simp]
theorem card_direct_extendedThermalCat :
    (Finset.univ.filter (fun c : ExtendedThermalCat ↦ outerSolver c = .direct)).card = 1 := by
  decide

/-- In the extended thermal solver space, there are exactly five times as many Schur-complement
configurations (`15`) as CPR configurations (`3`). -/
theorem card_schur_eq_five_mul_card_cpr :
    (Finset.univ.filter (fun c : ExtendedThermalCat ↦ precondFamily c = some .schur)).card =
      5 * (Finset.univ.filter
        (fun c : ExtendedThermalCat ↦ precondFamily c = some .cpr)).card := by
  decide

/-- There are `6` extended thermal solver configurations in the AMG-only Schur cluster. -/
theorem card_thermalClusterOf_schurAmg :
    (Finset.univ.filter (fun c : ExtendedThermalCat ↦ thermalClusterOf c = .schurAmg)).card = 6 :=
  by decide

/-- There are `9` extended thermal solver configurations in the inner-GMRES Schur cluster. -/
theorem card_thermalClusterOf_schurInnerGmres :
    (Finset.univ.filter
      (fun c : ExtendedThermalCat ↦ thermalClusterOf c = .schurInnerGmres)).card = 9 := by
  decide

/-- There are `2` extended thermal solver configurations in the AMG-only CPR cluster. -/
theorem card_thermalClusterOf_cprAmg :
    (Finset.univ.filter (fun c : ExtendedThermalCat ↦ thermalClusterOf c = .cprAmg)).card = 2 := by
  decide

/-- There is `1` extended thermal solver configuration in the inner-GMRES CPR cluster. -/
theorem card_thermalClusterOf_cprInnerGmres :
    (Finset.univ.filter
      (fun c : ExtendedThermalCat ↦ thermalClusterOf c = .cprInnerGmres)).card = 1 := by
  decide

/-- There is `1` extended thermal solver configuration in the direct-solver cluster. -/
theorem card_thermalClusterOf_direct :
    (Finset.univ.filter (fun c : ExtendedThermalCat ↦ thermalClusterOf c = .direct)).card = 1 := by
  decide

end ExtendedThermalSpace

/-! ### 2. Simulation Context Space -/

section SimulationContext

/-- An $m$-dimensional simulation context space $\mathcal{C} \subseteq \mathbb{R}^m$ modeled as a
subset of `EuclideanSpace ℝ (Fin m)`. -/
abbrev ContextSpace (m : ℕ) : Type :=
  Set (EuclideanSpace ℝ (Fin m))

/-- Every nonempty void (`0`-dimensional) simulation context space equals the singleton ambient
space `Set.univ`. -/
theorem eq_univ_of_nonempty_void_contextSpace {C : ContextSpace 0} (hC : C.Nonempty) :
    C = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  rcases hC with ⟨v₀, hv₀⟩
  exact Subsingleton.elim v v₀ ▸ hv₀

/-- Six-dimensional transformed context vector for the non-isothermal porous-media flow problem:
`![log dt, log pecletMax, log pecletMean, log qInj, log qProd, if wellActive then 1 else 0]`. -/
noncomputable def thermalContextVec (dt pecletMax pecletMean qInj qProd : ℝ)
    (wellActive : Bool) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![Real.log dt, Real.log pecletMax, Real.log pecletMean,
      Real.log qInj, Real.log qProd, if wellActive then 1 else 0]

/-- Definitional expansion of `thermalContextVec`. -/
theorem thermalContextVec_def (dt pecletMax pecletMean qInj qProd : ℝ) (wellActive : Bool) :
    thermalContextVec dt pecletMax pecletMean qInj qProd wellActive =
      WithLp.toLp 2
        ![Real.log dt, Real.log pecletMax, Real.log pecletMean,
          Real.log qInj, Real.log qProd, if wellActive then 1 else 0] :=
  rfl

@[simp, grind =]
theorem thermalContextVec_zero (dt pecletMax pecletMean qInj qProd : ℝ) (wellActive : Bool) :
    (thermalContextVec dt pecletMax pecletMean qInj qProd wellActive).ofLp 0 = Real.log dt :=
  rfl

@[simp, grind =]
theorem thermalContextVec_one (dt pecletMax pecletMean qInj qProd : ℝ) (wellActive : Bool) :
    (thermalContextVec dt pecletMax pecletMean qInj qProd wellActive).ofLp 1 =
      Real.log pecletMax :=
  rfl

@[simp, grind =]
theorem thermalContextVec_two (dt pecletMax pecletMean qInj qProd : ℝ) (wellActive : Bool) :
    (thermalContextVec dt pecletMax pecletMean qInj qProd wellActive).ofLp 2 =
      Real.log pecletMean :=
  rfl

@[simp, grind =]
theorem thermalContextVec_three (dt pecletMax pecletMean qInj qProd : ℝ) (wellActive : Bool) :
    (thermalContextVec dt pecletMax pecletMean qInj qProd wellActive).ofLp 3 = Real.log qInj :=
  rfl

@[simp, grind =]
theorem thermalContextVec_four (dt pecletMax pecletMean qInj qProd : ℝ) (wellActive : Bool) :
    (thermalContextVec dt pecletMax pecletMean qInj qProd wellActive).ofLp 4 = Real.log qProd :=
  rfl

@[simp, grind =]
theorem thermalContextVec_five (dt pecletMax pecletMean qInj qProd : ℝ) (wellActive : Bool) :
    (thermalContextVec dt pecletMax pecletMean qInj qProd wellActive).ofLp 5 =
      if wellActive then 1 else 0 :=
  rfl

/-- On strictly positive physical parameters `(dt, pecletMax, pecletMean, qInj, qProd)` and boolean
well-activity indicator `wellActive`, `thermalContextVec` is strictly injective. -/
theorem thermalContextVec_eq_iff
    {dt₁ pecletMax₁ pecletMean₁ qInj₁ qProd₁ : ℝ} {wellActive₁ : Bool}
    {dt₂ pecletMax₂ pecletMean₂ qInj₂ qProd₂ : ℝ} {wellActive₂ : Bool}
    (hdt₁ : 0 < dt₁) (hpm₁ : 0 < pecletMax₁) (hpmean₁ : 0 < pecletMean₁)
    (hqInj₁ : 0 < qInj₁) (hqProd₁ : 0 < qProd₁)
    (hdt₂ : 0 < dt₂) (hpm₂ : 0 < pecletMax₂) (hpmean₂ : 0 < pecletMean₂)
    (hqInj₂ : 0 < qInj₂) (hqProd₂ : 0 < qProd₂) :
    thermalContextVec dt₁ pecletMax₁ pecletMean₁ qInj₁ qProd₁ wellActive₁ =
      thermalContextVec dt₂ pecletMax₂ pecletMean₂ qInj₂ qProd₂ wellActive₂ ↔
      dt₁ = dt₂ ∧ pecletMax₁ = pecletMax₂ ∧ pecletMean₁ = pecletMean₂ ∧
        qInj₁ = qInj₂ ∧ qProd₁ = qProd₂ ∧ wellActive₁ = wellActive₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 2) h
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 3) h
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 4) h
    have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 5) h
    simp only [thermalContextVec_zero, thermalContextVec_one, thermalContextVec_two,
      thermalContextVec_three, thermalContextVec_four, thermalContextVec_five] at h0 h1 h2 h3 h4 h5
    refine ⟨Real.log_injOn_pos hdt₁ hdt₂ h0,
      Real.log_injOn_pos hpm₁ hpm₂ h1,
      Real.log_injOn_pos hpmean₁ hpmean₂ h2,
      Real.log_injOn_pos hqInj₁ hqInj₂ h3,
      Real.log_injOn_pos hqProd₁ hqProd₂ h4, ?_⟩
    cases wellActive₁ <;> cases wellActive₂ <;> norm_num at h5 <;> rfl
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

end SimulationContext

/-! ### 3. Reward Function, Failed-Attempt Penalty, and Stochastic Objective -/

section RewardAndOptimization

/-- Penalty $-\log(2 \cdot t_{\max})$ assigned to a failed linear-solver attempt given the largest
admissible solver runtime $t_{\max}$. -/
noncomputable def failedPenalty (tMax : ℝ) : ℝ :=
  -Real.log (2 * tMax)

/-- Definitional expansion of `failedPenalty`. -/
theorem failedPenalty_def (tMax : ℝ) : failedPenalty tMax = -Real.log (2 * tMax) :=
  rfl

/-- Piecewise efficiency reward returning $-\log t_{\mathrm{sol}}$ when the linear system is solved
successfully (`solved = true`) and `penalty` otherwise (`solved = false`). -/
noncomputable def solverReward (solved : Bool) (tSol penalty : ℝ) : ℝ :=
  if solved then -Real.log tSol else penalty

/-- Definitional expansion of `solverReward`. -/
theorem solverReward_def (solved : Bool) (tSol penalty : ℝ) :
    solverReward solved tSol penalty = if solved then -Real.log tSol else penalty :=
  rfl

@[simp, grind =]
theorem solverReward_true (tSol penalty : ℝ) :
    solverReward true tSol penalty = -Real.log tSol :=
  rfl

@[simp, grind =]
theorem solverReward_false (tSol penalty : ℝ) :
    solverReward false tSol penalty = penalty :=
  rfl

/-- On strictly positive solution runtimes, higher reward strictly corresponds to smaller
runtime. -/
theorem solverReward_true_lt_iff {t₁ t₂ P : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    solverReward true t₂ P < solverReward true t₁ P ↔ t₁ < t₂ := by
  simp only [solverReward_true, neg_lt_neg_iff]
  exact Real.log_lt_log_iff ht₁ ht₂

/-- On strictly positive solution runtimes, non-strict reward comparison reverses non-strict runtime
comparison. -/
theorem solverReward_true_le_iff {t₁ t₂ P : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    solverReward true t₂ P ≤ solverReward true t₁ P ↔ t₁ ≤ t₂ := by
  simp only [solverReward_true, neg_le_neg_iff]
  exact Real.log_le_log_iff ht₁ ht₂

/-- Maximizing `solverReward true (t a) P` over a set `s` on which runtimes are strictly positive is
equivalent to minimizing runtime `t` over `s`. -/
theorem isMaxOn_solverReward_true_iff_isMinOn {α : Type*} {s : Set α} {t : α → ℝ} {aStar : α}
    (P : ℝ) (ht : ∀ a ∈ s, 0 < t a) (haStar : aStar ∈ s) :
    IsMaxOn (fun a ↦ solverReward true (t a) P) s aStar ↔ IsMinOn t s aStar := by
  constructor
  · intro hMax a ha
    exact (solverReward_true_le_iff (ht aStar haStar) (ht a ha)).mp (hMax ha)
  · intro hMin a ha
    exact (solverReward_true_le_iff (ht aStar haStar) (ht a ha)).mpr (hMin ha)

/-- Any successful linear solve with positive runtime $0 < t_{\mathrm{sol}} \le t_{\max}$ achieves a
strictly greater reward than the failed-attempt penalty `failedPenalty tMax`. -/
theorem failedPenalty_lt_solverReward_true {tSol tMax : ℝ} (htSol : 0 < tSol)
    (hle : tSol ≤ tMax) :
    failedPenalty tMax < solverReward true tSol (failedPenalty tMax) := by
  rw [failedPenalty_def, solverReward_true, neg_lt_neg_iff]
  exact Real.log_lt_log htSol (by linarith)

/-- At the worst successful runtime $t_{\mathrm{sol}} = t_{\max} > 0$, the successful solver reward
exceeds `failedPenalty tMax` by the exact margin $\log 2$. -/
theorem solverReward_true_sub_failedPenalty {tMax : ℝ} (htMax : 0 < tMax) :
    solverReward true tMax (failedPenalty tMax) - failedPenalty tMax = Real.log 2 := by
  rw [solverReward_true, failedPenalty_def, sub_neg_eq_add,
    Real.log_mul two_ne_zero htMax.ne']
  ring

/-- Expected efficiency reward $\mathbb{E}_\mu[R(\omega, a, c)] = \int_\Omega R(\omega, a, c)\,
\mathrm{d}\mu(\omega)$ of solver configuration `a` in simulation context `c`. -/
noncomputable def expectedReward {Ω A C : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (R : Ω → A → C → ℝ) (a : A) (c : C) : ℝ :=
  ∫ ω, R ω a c ∂μ

/-- Definitional expansion of `expectedReward`. -/
theorem expectedReward_def {Ω A C : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (R : Ω → A → C → ℝ) (a : A) (c : C) :
    expectedReward μ R a c = ∫ ω, R ω a c ∂μ :=
  rfl

/-- A solver configuration `aStar` is optimal within candidate set `S` for simulation context `c`
under measure `μ` if `aStar ∈ S` and `aStar` maximizes `expectedReward μ R · c` over `S`. -/
def IsOptimalSolver {Ω A C : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R : Ω → A → C → ℝ) (S : Set A) (c : C) (aStar : A) : Prop :=
  aStar ∈ S ∧ IsMaxOn (fun a ↦ expectedReward μ R a c) S aStar

/-- Definitional expansion of `IsOptimalSolver`. -/
theorem isOptimalSolver_def {Ω A C : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R : Ω → A → C → ℝ) (S : Set A) (c : C) (aStar : A) :
    IsOptimalSolver μ R S c aStar =
      (aStar ∈ S ∧ IsMaxOn (fun a ↦ expectedReward μ R a c) S aStar) :=
  rfl

@[simp, grind =]
theorem isOptimalSolver_iff {Ω A C : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R : Ω → A → C → ℝ) (S : Set A) (c : C) (aStar : A) :
    IsOptimalSolver μ R S c aStar ↔
      aStar ∈ S ∧ IsMaxOn (fun a ↦ expectedReward μ R a c) S aStar :=
  Iff.rfl

/-- Pointwise inequality characterization of `IsOptimalSolver`. -/
theorem isOptimalSolver_iff_forall {Ω A C : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (R : Ω → A → C → ℝ) (S : Set A) (c : C) (aStar : A) :
    IsOptimalSolver μ R S c aStar ↔
      aStar ∈ S ∧ ∀ a ∈ S, expectedReward μ R a c ≤ expectedReward μ R aStar c :=
  Iff.rfl

/-- Under a probability measure `μ`, the expected reward of a deterministic reward function equals
its deterministic value. -/
@[simp]
theorem expectedReward_const {Ω A C : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (r : A → C → ℝ) (a : A) (c : C) :
    expectedReward μ (fun _ ↦ r) a c = r a c := by
  simp [expectedReward_def]

/-- Monotonicity of `expectedReward` with respect to $\mu$-almost-everywhere inequality of
$\mu$-integrable reward evaluations. -/
theorem expectedReward_mono {Ω A C : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {R₁ R₂ : Ω → A → C → ℝ} {a₁ a₂ : A} {c₁ c₂ : C}
    (hInt₁ : MeasureTheory.Integrable (fun ω ↦ R₁ ω a₁ c₁) μ)
    (hInt₂ : MeasureTheory.Integrable (fun ω ↦ R₂ ω a₂ c₂) μ)
    (hle : ∀ᵐ ω ∂μ, R₁ ω a₁ c₁ ≤ R₂ ω a₂ c₂) :
    expectedReward μ R₁ a₁ c₁ ≤ expectedReward μ R₂ a₂ c₂ :=
  MeasureTheory.integral_mono_ae hInt₁ hInt₂ hle

/-- Every finite nonempty set `S` of candidate solver configurations admits an optimal solver
configuration `aStar` maximizing `expectedReward μ R · c` over `S`. -/
theorem exists_isOptimalSolver_of_finite {Ω A C : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (R : Ω → A → C → ℝ) {S : Set A} (hFin : S.Finite)
    (hNe : S.Nonempty) (c : C) :
    ∃ aStar, IsOptimalSolver μ R S c aStar := by
  obtain ⟨aStar, haMem, haMax⟩ :=
    hFin.toFinset.exists_max_image (fun a ↦ expectedReward μ R a c)
      (hFin.toFinset_nonempty.mpr hNe)
  refine ⟨aStar, hFin.mem_toFinset.mp haMem, fun a ha ↦ haMax a (hFin.mem_toFinset.mpr ha)⟩

/-- Global optimality over the full dependent solver space `SolverSpace Acat Anum` holds if and only
if `aStar` dominates every fiber configuration `solverFiber Anum aCat aNum`. -/
theorem isOptimalSolver_univ_solverSpace_iff {Ω Acat C : Type*} {Anum : Acat → Type*}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R : Ω → SolverSpace Acat Anum → C → ℝ) (c : C) (aStar : SolverSpace Acat Anum) :
    IsOptimalSolver μ R Set.univ c aStar ↔
      ∀ (aCat : Acat) (aNum : Anum aCat),
        expectedReward μ R (solverFiber Anum aCat aNum) c ≤ expectedReward μ R aStar c := by
  rw [isOptimalSolver_iff_forall]
  constructor
  · intro h aCat aNum
    exact h.2 (solverFiber Anum aCat aNum) (Set.mem_univ _)
  · intro h
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨aCat, aNum⟩ -
    exact h aCat aNum

/-- Two-stage categorical/numerical maximization over `SolverSpace Acat Anum`: given a family
`aNumStar` of within-fiber optimal numerical configurations for each category `aCat : Acat`, the
pair `solverFiber Anum aCatStar (aNumStar aCatStar)` is globally optimal over
`SolverSpace Acat Anum` if and only if `aCatStar` maximizes the per-category optimal expected reward
across `Acat`. -/
theorem isOptimalSolver_univ_solverSpace_twoStage_iff {Ω Acat C : Type*} {Anum : Acat → Type*}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R : Ω → SolverSpace Acat Anum → C → ℝ) (c : C) {aNumStar : ∀ aCat : Acat, Anum aCat}
    (hFiber : ∀ aCat : Acat,
      IsOptimalSolver μ (fun ω aNum c' ↦ R ω (solverFiber Anum aCat aNum) c') Set.univ c
        (aNumStar aCat))
    (aCatStar : Acat) :
    IsOptimalSolver μ R Set.univ c (solverFiber Anum aCatStar (aNumStar aCatStar)) ↔
      IsOptimalSolver μ (fun ω aCat c' ↦ R ω (solverFiber Anum aCat (aNumStar aCat)) c')
        Set.univ c aCatStar := by
  rw [isOptimalSolver_univ_solverSpace_iff, isOptimalSolver_iff_forall]
  constructor
  · intro h
    refine ⟨Set.mem_univ _, fun aCat _ ↦ ?_⟩
    simpa [expectedReward_def] using h aCat (aNumStar aCat)
  · intro h aCat aNum
    have h1 :
        expectedReward μ R (solverFiber Anum aCat aNum) c ≤
          expectedReward μ R (solverFiber Anum aCat (aNumStar aCat)) c := by
      simpa [expectedReward_def] using (hFiber aCat).2 (Set.mem_univ aNum)
    have h2 :
        expectedReward μ R (solverFiber Anum aCat (aNumStar aCat)) c ≤
          expectedReward μ R (solverFiber Anum aCatStar (aNumStar aCatStar)) c := by
      simpa [expectedReward_def] using h.2 aCat (Set.mem_univ aCat)
    exact h1.trans h2

end RewardAndOptimization

/-! ### 4. Online Dataset Standardization, Parameter Discretization, and Cold-Start Threshold -/

section Standardization

/-- Empirical mean $\frac{1}{n} \sum_{i=0}^{n-1} r_i$ of a finite sample vector `r : Fin n → ℝ`. -/
noncomputable def sampleMean {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  (∑ i, r i) / (n : ℝ)

/-- Definitional expansion of `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (r : Fin n → ℝ) :
    sampleMean r = (∑ i, r i) / (n : ℝ) :=
  rfl

/-- Empirical variance $\frac{1}{n} \sum_{i=0}^{n-1} (r_i - \bar{r})^2$ of a finite sample vector
`r : Fin n → ℝ`. -/
noncomputable def sampleVariance {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  (∑ i, (r i - sampleMean r) ^ 2) / (n : ℝ)

/-- Definitional expansion of `sampleVariance`. -/
theorem sampleVariance_def {n : ℕ} (r : Fin n → ℝ) :
    sampleVariance r = (∑ i, (r i - sampleMean r) ^ 2) / (n : ℝ) :=
  rfl

/-- Zero-mean unit-variance standardization $(r_i - \bar{r}) / \sqrt{\mathrm{Var}(r)}$ of a finite
sample vector `r : Fin n → ℝ`. -/
noncomputable def standardizeVec {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  (r i - sampleMean r) / Real.sqrt (sampleVariance r)

/-- Definitional expansion of `standardizeVec`. -/
theorem standardizeVec_def {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    standardizeVec r i = (r i - sampleMean r) / Real.sqrt (sampleVariance r) :=
  rfl

/-- The empirical variance `sampleVariance r` is nonnegative for every `n : ℕ` and `r : Fin n → ℝ`.
-/
theorem sampleVariance_nonneg {n : ℕ} (r : Fin n → ℝ) : 0 ≤ sampleVariance r :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

private lemma sum_sub_sampleMean {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) :
    ∑ i, (r i - sampleMean r) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sampleMean_def, mul_div_cancel₀ _ hnR, sub_self]

/-- For a nonempty sample (`0 < n`), the empirical variance is strictly positive if and only if the
sample vector takes at least two distinct values. -/
theorem sampleVariance_pos_iff {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) :
    0 < sampleVariance r ↔ ∃ i j : Fin n, r i ≠ r j := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro hPos
    by_contra! hConst
    let i₀ : Fin n := ⟨0, hn⟩
    have hMean : sampleMean r = r i₀ := by
      rw [sampleMean_def]
      have hSum : (∑ i, r i) = (n : ℝ) * r i₀ := by
        calc
          ∑ i, r i = ∑ _i : Fin n, r i₀ := Finset.sum_congr rfl fun i _ ↦ hConst i i₀
          _ = (n : ℝ) * r i₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hSum, mul_div_cancel_left₀ _ hnPos.ne']
    have hZero : sampleVariance r = 0 := by
      rw [sampleVariance_def]
      have hSumSq : (∑ i, (r i - sampleMean r) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hMean, hConst i i₀, sub_self, sq, mul_zero]
      rw [hSumSq, zero_div]
    exact hPos.ne' hZero
  · rintro ⟨i, j, hij⟩
    refine lt_of_le_of_ne (sampleVariance_nonneg r) (Ne.symm ?_)
    intro hZero
    rw [sampleVariance_def, div_eq_zero_iff] at hZero
    have hSumZero : (∑ k, (r k - sampleMean r) ^ 2) = 0 := hZero.resolve_right hnPos.ne'
    have hAllZero : ∀ k ∈ Finset.univ, (r k - sampleMean r) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hSumZero
    have hi : r i = sampleMean r :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hAllZero i (Finset.mem_univ i)))
    have hj : r j = sampleMean r :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hAllZero j (Finset.mem_univ j)))
    exact hij (hi.trans hj.symm)

/-- For any nonempty sample (`0 < n`), the standardized vector `standardizeVec r` has zero empirical
mean. -/
@[simp]
theorem sampleMean_standardizeVec {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) :
    sampleMean (standardizeVec r) = 0 := by
  rw [sampleMean_def]
  simp only [standardizeVec_def, ← Finset.sum_div, sum_sub_sampleMean hn, zero_div]

/-- For any nonempty sample (`0 < n`) with strictly positive empirical variance, the standardized
vector `standardizeVec r` has unit empirical variance (`= 1`). -/
@[simp]
theorem sampleVariance_standardizeVec {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ}
    (hVar : 0 < sampleVariance r) :
    sampleVariance (standardizeVec r) = 1 := by
  rw [sampleVariance_def, sampleMean_standardizeVec hn]
  have hSq :
      (∑ i, (standardizeVec r i - 0) ^ 2) =
        (∑ i, (r i - sampleMean r) ^ 2) / sampleVariance r := by
    calc
      (∑ i, (standardizeVec r i - 0) ^ 2)
          = ∑ i, ((r i - sampleMean r) ^ 2 / (Real.sqrt (sampleVariance r)) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sub_zero, standardizeVec_def, div_pow]
      _ = ∑ i, ((r i - sampleMean r) ^ 2 / sampleVariance r) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.sq_sqrt hVar.le]
      _ = (∑ i, (r i - sampleMean r) ^ 2) / sampleVariance r :=
            (Finset.sum_div _ _ _).symm
  rw [hSq, div_right_comm, ← sampleVariance_def, div_self hVar.ne']

end Standardization

section ParameterDiscretization

/-- Evenly distributed grid of `N` numerical parameter values across `[aMin, aMax]`, mapping index
`k : Fin N` to $a_{\min} + \frac{k}{N - 1}(a_{\max} - a_{\min})$. -/
noncomputable def uniformParamGrid (aMin aMax : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  aMin + ((k : ℝ) / ((N : ℝ) - 1)) * (aMax - aMin)

/-- Definitional expansion of `uniformParamGrid`. -/
theorem uniformParamGrid_def (aMin aMax : ℝ) (N : ℕ) (k : Fin N) :
    uniformParamGrid aMin aMax N k = aMin + ((k : ℝ) / ((N : ℝ) - 1)) * (aMax - aMin) :=
  rfl

/-- Affine scaling map $(x - a_{\min}) / (a_{\max} - a_{\min})$ sending `[aMin, aMax]` onto
`[0, 1]`. -/
noncomputable def unitScaleParam (aMin aMax x : ℝ) : ℝ :=
  (x - aMin) / (aMax - aMin)

/-- Definitional expansion of `unitScaleParam`. -/
theorem unitScaleParam_def (aMin aMax x : ℝ) :
    unitScaleParam aMin aMax x = (x - aMin) / (aMax - aMin) :=
  rfl

/-- Inverse affine scaling map $a_{\min} + u (a_{\max} - a_{\min})$ sending `[0, 1]` onto
`[aMin, aMax]`. -/
noncomputable def unitUnscaleParam (aMin aMax u : ℝ) : ℝ :=
  aMin + u * (aMax - aMin)

/-- Definitional expansion of `unitUnscaleParam`. -/
theorem unitUnscaleParam_def (aMin aMax u : ℝ) :
    unitUnscaleParam aMin aMax u = aMin + u * (aMax - aMin) :=
  rfl

/-- `uniformParamGrid` evaluates `unitUnscaleParam` at the normalized index `k / (N - 1)`. -/
theorem uniformParamGrid_eq_unitUnscaleParam (aMin aMax : ℝ) (N : ℕ) (k : Fin N) :
    uniformParamGrid aMin aMax N k = unitUnscaleParam aMin aMax ((k : ℝ) / ((N : ℝ) - 1)) :=
  rfl

/-- For `2 ≤ N`, the initial grid point `k = 0` of `uniformParamGrid` equals `aMin`. -/
@[simp]
theorem uniformParamGrid_zero (aMin aMax : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    uniformParamGrid aMin aMax N ⟨0, by omega⟩ = aMin := by
  simp [uniformParamGrid_def]

/-- For `2 ≤ N`, the final grid point `k = N - 1` of `uniformParamGrid` equals `aMax`. -/
@[simp]
theorem uniformParamGrid_last (aMin aMax : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    uniformParamGrid aMin aMax N ⟨N - 1, by omega⟩ = aMax := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have hCast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hSub : (((N - 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [uniformParamGrid_def, hSub, div_self hN1, one_mul, add_sub_cancel]

/-- For `aMin < aMax` and `2 ≤ N`, `uniformParamGrid aMin aMax N` is strictly increasing on
`Fin N`. -/
theorem strictMono_uniformParamGrid {aMin aMax : ℝ} {N : ℕ} (hab : aMin < aMax) (hN : 2 ≤ N) :
    StrictMono (uniformParamGrid aMin aMax N) := by
  have hDen : 0 < (N : ℝ) - 1 := by
    have hCast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hSpan : 0 < aMax - aMin := sub_pos.mpr hab
  intro i j hij
  rw [uniformParamGrid_def, uniformParamGrid_def]
  have hNat : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
  linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hNat hDen) hSpan]

/-- For `aMin ≤ aMax` and `2 ≤ N`, every grid point of `uniformParamGrid aMin aMax N` belongs to
`Set.Icc aMin aMax`. -/
theorem uniformParamGrid_mem_Icc {aMin aMax : ℝ} {N : ℕ} (hab : aMin ≤ aMax) (hN : 2 ≤ N)
    (k : Fin N) :
    uniformParamGrid aMin aMax N k ∈ Set.Icc aMin aMax := by
  have hDen : 0 < (N : ℝ) - 1 := by
    have hCast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hSpan : 0 ≤ aMax - aMin := sub_nonneg.mpr hab
  have hkLe : ((k : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
    have hkNat : (k : ℕ) + 1 ≤ N := k.isLt
    have hkCast : ((k : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkNat
    linarith
  have hRatioNonneg : 0 ≤ ((k : ℕ) : ℝ) / ((N : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) hDen.le
  have hRatioLeOne : ((k : ℕ) : ℝ) / ((N : ℝ) - 1) ≤ 1 :=
    (div_le_one hDen).mpr hkLe
  rw [Set.mem_Icc, uniformParamGrid_def]
  constructor
  · linarith [mul_nonneg hRatioNonneg hSpan]
  · have hMul : (((k : ℕ) : ℝ) / ((N : ℝ) - 1)) * (aMax - aMin) ≤ 1 * (aMax - aMin) :=
      mul_le_mul_of_nonneg_right hRatioLeOne hSpan
    linarith

/-- Consecutive points of `uniformParamGrid aMin aMax N` have constant spacing
`(aMax - aMin) / (N - 1)`. -/
theorem uniformParamGrid_succ_sub (aMin aMax : ℝ) {N : ℕ} (k : ℕ) (hk : k + 1 < N) :
    uniformParamGrid aMin aMax N ⟨k + 1, hk⟩ -
      uniformParamGrid aMin aMax N ⟨k, Nat.lt_of_succ_lt hk⟩ =
      (aMax - aMin) / ((N : ℝ) - 1) := by
  rw [uniformParamGrid_def, uniformParamGrid_def]
  push_cast
  ring

/-- `unitUnscaleParam` is a left inverse to `unitScaleParam` whenever `aMin ≠ aMax`. -/
@[simp, grind =]
theorem unitUnscaleParam_unitScaleParam {aMin aMax : ℝ} (h : aMin ≠ aMax) (x : ℝ) :
    unitUnscaleParam aMin aMax (unitScaleParam aMin aMax x) = x := by
  have hSub : aMax - aMin ≠ 0 := sub_ne_zero.mpr h.symm
  rw [unitUnscaleParam_def, unitScaleParam_def, div_mul_cancel₀ _ hSub, add_sub_cancel]

/-- `unitUnscaleParam` is a right inverse to `unitScaleParam` whenever `aMin ≠ aMax`. -/
@[simp, grind =]
theorem unitScaleParam_unitUnscaleParam {aMin aMax : ℝ} (h : aMin ≠ aMax) (u : ℝ) :
    unitScaleParam aMin aMax (unitUnscaleParam aMin aMax u) = u := by
  have hSub : aMax - aMin ≠ 0 := sub_ne_zero.mpr h.symm
  rw [unitScaleParam_def, unitUnscaleParam_def, add_sub_cancel_left, mul_div_cancel_right₀ _ hSub]

/-- `unitScaleParam` maps the left endpoint `aMin` to `0`. -/
@[simp, grind =]
theorem unitScaleParam_left (aMin aMax : ℝ) : unitScaleParam aMin aMax aMin = 0 := by
  simp [unitScaleParam_def]

/-- `unitScaleParam` maps the right endpoint `aMax` to `1` whenever `aMin ≠ aMax`. -/
@[simp, grind =]
theorem unitScaleParam_right {aMin aMax : ℝ} (h : aMin ≠ aMax) :
    unitScaleParam aMin aMax aMax = 1 :=
  div_self (sub_ne_zero.mpr h.symm)

@[simp, grind =]
theorem unitUnscaleParam_zero (aMin aMax : ℝ) : unitUnscaleParam aMin aMax 0 = aMin := by
  simp [unitUnscaleParam_def]

@[simp, grind =]
theorem unitUnscaleParam_one (aMin aMax : ℝ) : unitUnscaleParam aMin aMax 1 = aMax := by
  simp [unitUnscaleParam_def]

/-- For `aMin < aMax`, `unitScaleParam aMin aMax` is strictly increasing on `ℝ`. -/
theorem strictMono_unitScaleParam {aMin aMax : ℝ} (h : aMin < aMax) :
    StrictMono (unitScaleParam aMin aMax) := by
  have hSub : 0 < aMax - aMin := sub_pos.mpr h
  intro x y hxy
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy aMin) hSub

/-- For `aMin < aMax`, `unitScaleParam aMin aMax x` lies in `[0, 1]` if and only if `x` lies in
`[aMin, aMax]`. -/
theorem mem_Icc_unitScaleParam_iff {aMin aMax x : ℝ} (h : aMin < aMax) :
    unitScaleParam aMin aMax x ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ Set.Icc aMin aMax := by
  have hSub : 0 < aMax - aMin := sub_pos.mpr h
  rw [Set.mem_Icc, Set.mem_Icc, unitScaleParam_def, le_div_iff₀ hSub, div_le_iff₀ hSub, zero_mul,
    one_mul, sub_nonneg, sub_le_sub_iff_right]

end ParameterDiscretization

section ColdStartThreshold

variable {Acat : Type*} [DecidableEq Acat] {Anum : Acat → Type*} {C : Type*}

/-- Number of performance samples `(a, c, r)` in an online dataset `D` belonging to categorical
solver branch `aCat`. -/
def categorySampleCount (D : List (SolverSpace Acat Anum × C × ℝ)) (aCat : Acat) : ℕ :=
  (D.filter (fun p ↦ p.1.1 = aCat)).length

/-- Definitional expansion of `categorySampleCount`. -/
theorem categorySampleCount_def (D : List (SolverSpace Acat Anum × C × ℝ)) (aCat : Acat) :
    categorySampleCount D aCat = (D.filter (fun p ↦ p.1.1 = aCat)).length :=
  rfl

@[simp, grind =]
theorem categorySampleCount_nil (aCat : Acat) :
    categorySampleCount ([] : List (SolverSpace Acat Anum × C × ℝ)) aCat = 0 :=
  rfl

@[simp, grind =]
theorem categorySampleCount_cons (p : SolverSpace Acat Anum × C × ℝ)
    (D : List (SolverSpace Acat Anum × C × ℝ)) (aCat : Acat) :
    categorySampleCount (p :: D) aCat =
      (if p.1.1 = aCat then 1 else 0) + categorySampleCount D aCat := by
  by_cases h : p.1.1 = aCat <;> simp [categorySampleCount_def, h, Nat.add_comm]

@[simp, grind =]
theorem categorySampleCount_append (D₁ D₂ : List (SolverSpace Acat Anum × C × ℝ)) (aCat : Acat) :
    categorySampleCount (D₁ ++ D₂) aCat =
      categorySampleCount D₁ aCat + categorySampleCount D₂ aCat := by
  simp [categorySampleCount_def]

/-- Predicate indicating that categorical solver branch `aCat` has fewer than `nInit` collected
samples in dataset `D` and therefore requires cold-start random exploration. -/
def needsRandomInit (D : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ) (aCat : Acat) : Prop :=
  categorySampleCount D aCat < nInit

/-- Definitional expansion of `needsRandomInit`. -/
theorem needsRandomInit_def (D : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ) (aCat : Acat) :
    needsRandomInit D nInit aCat = (categorySampleCount D aCat < nInit) :=
  rfl

@[simp, grind =]
theorem needsRandomInit_iff (D : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ) (aCat : Acat) :
    needsRandomInit D nInit aCat ↔ categorySampleCount D aCat < nInit :=
  Iff.rfl

/-- Decidability of the cold-start threshold predicate `needsRandomInit`. -/
instance instDecidableNeedsRandomInit (D : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ)
    (aCat : Acat) : Decidable (needsRandomInit D nInit aCat) :=
  inferInstanceAs (Decidable (categorySampleCount D aCat < nInit))

/-- Across a finite categorical space `Acat`, the per-category sample counts partition the total
dataset length `D.length`. -/
theorem sum_categorySampleCount_eq_length [Fintype Acat]
    (D : List (SolverSpace Acat Anum × C × ℝ)) :
    ∑ aCat : Acat, categorySampleCount D aCat = D.length := by
  induction D with
  | nil => simp
  | cons p D ih =>
    simp only [categorySampleCount_cons, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ih, List.length_cons]
    omega

/-- At the start of a cold-start simulation (`D = []`) with positive threshold `0 < nInit`, every
categorical solver branch requires random exploration. -/
theorem needsRandomInit_nil {nInit : ℕ} (hn : 0 < nInit) (aCat : Acat) :
    needsRandomInit ([] : List (SolverSpace Acat Anum × C × ℝ)) nInit aCat := by
  simpa [needsRandomInit_iff] using hn

/-- Once at least `nInit` samples have been collected for categorical solver branch `aCat`, random
cold-start initialization is no longer needed. -/
theorem not_needsRandomInit_of_le {D : List (SolverSpace Acat Anum × C × ℝ)} {nInit : ℕ}
    {aCat : Acat} (h : nInit ≤ categorySampleCount D aCat) :
    ¬ needsRandomInit D nInit aCat :=
  Nat.not_lt.mpr h

/-- Once a categorical solver branch has completed cold-start initialization on dataset `D₁`,
appending new online samples `D₂` preserves completion. -/
theorem not_needsRandomInit_append_of_not_needsRandomInit
    {D₁ : List (SolverSpace Acat Anum × C × ℝ)} (D₂ : List (SolverSpace Acat Anum × C × ℝ))
    {nInit : ℕ} {aCat : Acat} (h : ¬ needsRandomInit D₁ nInit aCat) :
    ¬ needsRandomInit (D₁ ++ D₂) nInit aCat := by
  rw [needsRandomInit_iff, categorySampleCount_append]
  have hle : nInit ≤ categorySampleCount D₁ aCat := Nat.le_of_not_lt h
  omega

end ColdStartThreshold

end SolverSelection
