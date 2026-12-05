module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Seyyed Shaho Alaviani,
   Olugbenga Moses Anubi, "Distributed Model-Predictive Energy Management Strategy for Shipboard
   Power Systems Considering Battery Degradation", arXiv:2407.14917,
   https://arxiv.org/abs/2407.14917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2407_14917.PowerSystemModel

/-!
# Centralized Shipboard MPC, Polyhedral Constraint Sets, and Nodal Primal Solvers

Formalization under standard Lean axioms of the centralized model-predictive control (MPC)
formulation, Lagrangian separability, polyhedral generator (PGM) and battery (PCM) inclusion
constraint sets, existence and uniqueness of the centralized quadratic MPC optimizer, and
closed-form Hilbert-projection nodal primal solvers.

## Main declarations

- **General centralized MPC and Lagrangian duality**: `mpcObjective`, `mpcFeasibleSet`,
  `convex_mpcFeasibleSet`, `isClosed_mpcFeasibleSet`, `isCompact_mpcFeasibleSet`,
  `mpcFirstStepRef`, `mpcLagrangian`, `setIndicatorEReal`, `mpcExtendedLagrangian`,
  `mpcLagrangian_eq_separable`, `mpcExtendedLagrangian_eq_separable`,
  `mpcExtendedLagrangian_eq_coe_of_mem`, `mpcLagrangian_eq_mpcObjective_of_mem_mpcFeasibleSet`,
  `pgmLocalDualFun`, `pcmLocalDualFun`, `mpcDualFun`, `mpcDualFun_eq_sum_localDualFun_sub`,
  `mpcDualFun_le_mpcObjective_of_mem_mpcFeasibleSet`, `concaveOn_mpcDualFun`,
  `mpcDualFun_eq_of_forall_isMinOn`, `isSupergradient_mpcDualFun_of_isMinOn`.
- **Rolled-out SoC and polyhedral PGM/PCM constraints**: `socRollout`, `socRollout_zero`,
  `socRollout_succ`, `socRollout_succ_eq_socPowerStep`, `soc_eq_socRollout_iff`,
  `socRollout_convex_comb`, `pgmConstraintSet`, `isConvexPolyhedron_pgmConstraintSet`,
  `convex_pgmConstraintSet`, `isClosed_pgmConstraintSet`, `isCompact_pgmConstraintSet`,
  `const_mem_pgmConstraintSet`, `pcmConstraintSet`, `pcmUnitConstraintSet`,
  `mem_pcmConstraintSet_iff_exists_soc`, `isConvexPolyhedron_pcmConstraintSet`,
  `isConvexPolyhedron_pcmUnitConstraintSet`, `convex_pcmConstraintSet`, `isClosed_pcmConstraintSet`,
  `isCompact_pcmConstraintSet`, `zero_mem_pcmConstraintSet`.
- **Quadratic centralized MPC and nodal Hilbert-projection solvers**: `pgmQuadCost`,
  `pcmQuadCost`, `quadMPCObjective`, `sum_norm_sub_sq_le_quadMPCObjective_sub`,
  `existsUnique_isMinOn_quadMPCObjective`, `pgmQuadCost_add_inner_eq`,
  `pcmQuadCost_add_inner_eq`, `pgmNodeMinimizer`, `pcmNodeMinimizer`,
  `pgmNodeMinimizer_mem`, `pcmNodeMinimizer_mem`, `isMinOn_pgmNodeMinimizer`,
  `eq_pgmNodeMinimizer_iff`, `existsUnique_pgmNodeMinimizer`, `isMinOn_pcmNodeMinimizer`,
  `eq_pcmNodeMinimizer_iff`, `existsUnique_pcmNodeMinimizer`, `inner_pgmNodeMinimizer_nonneg`,
  `inner_pcmNodeMinimizer_nonneg`, `pgmNodeMinimizer_cocoercive`,
  `pcmNodeMinimizer_cocoercive`, `norm_pgmNodeMinimizer_sub_le`, `norm_pcmNodeMinimizer_sub_le`.

## Source correspondence

In `main.tex` (`arXiv:2407.14917v1`, Section 4,
`\label{Sec: Control_Development}`, lines 131–218):
- Eq. (7) (`\label{MPC_main}`, lines 133–140): `mpcObjective`, `mpcFeasibleSet`,
  `mpcFirstStepRef`, `convex_mpcFeasibleSet`, `isClosed_mpcFeasibleSet`,
  `isCompact_mpcFeasibleSet`.
- Eq. (8) (`\label{Full_MPC}`, lines 141–152): `socRollout`, `pgmConstraintSet`,
  `pcmConstraintSet`, `quadMPCObjective`, `sum_norm_sub_sq_le_quadMPCObjective_sub`,
  `existsUnique_isMinOn_quadMPCObjective`.
- Eq. (9) (`\label{Lagrangian_MPC}`, lines 155–162): `mpcLagrangian`, `setIndicatorEReal`,
  `mpcExtendedLagrangian`, `mpcLagrangian_eq_separable`,
  `mpcExtendedLagrangian_eq_separable`, `mpcExtendedLagrangian_eq_coe_of_mem`.
- Eqs. (10a)–(10b) (`\label{Iteration_Updates_1}`, lines 163–176): `pgmLocalDualFun`,
  `pcmLocalDualFun`, `mpcDualFun`, `mpcDualFun_eq_sum_localDualFun_sub`,
  `mpcDualFun_le_mpcObjective_of_mem_mpcFeasibleSet`, `concaveOn_mpcDualFun`,
  `mpcDualFun_eq_of_forall_isMinOn`, `isSupergradient_mpcDualFun_of_isMinOn` (with each $j$-th
  battery subproblem pairing the dual multiplier `lam` with its own decision variable `pB`,
  yielding exact nodewise separability).
- Eq. (13) (`\label{PGM_Node}`, lines 187–197): `pgmConstraintSet`, `pgmQuadCost`,
  `pgmNodeMinimizer` and its optimality, strong-convexity, cocoercivity, and Lipschitz properties.
- Eq. (14) (`\label{PCM_Node}`, lines 207–218): `pcmUnitConstraintSet`, `pcmQuadCost`,
  `pcmNodeMinimizer` and its optimality, strong-convexity, cocoercivity, and Lipschitz properties.
-/

@[expose] public section

namespace Papers.arxiv_2407_14917

/-! ### General centralized MPC and separable Lagrangian duality -/

/-- Total centralized MPC objective summing generator and battery stage costs over horizon `h`. -/
def mpcObjective {nG nB h : ℕ} (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ)
    (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h)) : ℝ :=
  (∑ i, cG i (pG i)) + (∑ j, cB j (pB j))
theorem mpcObjective_def {nG nB h : ℕ} (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ)
    (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h)) :
    mpcObjective cG cB pG pB = (∑ i, cG i (pG i)) + (∑ j, cB j (pB j)) := rfl
@[simp, grind =] theorem mpcObjective_apply {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h)) :
    mpcObjective cG cB pG pB = (∑ i, cG i (pG i)) + (∑ j, cB j (pB j)) := rfl

/-- Primal feasible set of the centralized MPC problem: local generator and battery inclusion
constraints together with horizon-wide DC-bus power balance at constant demand `pF • oneVec h`. -/
def mpcFeasibleSet {nG nB h : ℕ} (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h)))
    (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))) (pF : ℝ) :
    Set ((Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h))) :=
  {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j) ∧ IsSPSPowerBalanced z.1 z.2 (pF • oneVec h)}
theorem mpcFeasibleSet_def {nG nB h : ℕ} (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h)))
    (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))) (pF : ℝ) :
    mpcFeasibleSet xG xB pF = {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j) ∧
      IsSPSPowerBalanced z.1 z.2 (pF • oneVec h)} := rfl
@[simp, grind =] theorem mem_mpcFeasibleSet_iff {nG nB h : ℕ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    {pF : ℝ} {z : (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h))} :
    z ∈ mpcFeasibleSet xG xB pF ↔ (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j) ∧
      IsSPSPowerBalanced z.1 z.2 (pF • oneVec h) := Iff.rfl

/-- Convexity of `mpcFeasibleSet` whenever every local constraint set `xG i` and `xB j` is
convex. -/
theorem convex_mpcFeasibleSet {nG nB h : ℕ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    (hxG : ∀ i, Convex ℝ (xG i)) (hxB : ∀ j, Convex ℝ (xB j)) (pF : ℝ) :
    Convex ℝ (mpcFeasibleSet xG xB pF) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_mpcFeasibleSet_iff] at hz₁ hz₂ ⊢
  refine ⟨fun i ↦ hxG i (hz₁.1 i) (hz₂.1 i) ha hb hab,
    fun j ↦ hxB j (hz₁.2.1 j) (hz₂.2.1 j) ha hb hab, ?_⟩
  rw [isSPSPowerBalanced_iff_sum_eq]
  have hbal₁ := isSPSPowerBalanced_iff_sum_eq.mp hz₁.2.2
  have hbal₂ := isSPSPowerBalanced_iff_sum_eq.mp hz₂.2.2
  simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, Prod.smul_snd,
    Prod.snd_add, Finset.sum_add_distrib, ← Finset.smul_sum]
  calc (a • ∑ i, z₁.1 i + b • ∑ i, z₂.1 i) + (a • ∑ j, z₁.2 j + b • ∑ j, z₂.2 j)
      = a • ((∑ i, z₁.1 i) + (∑ j, z₁.2 j)) + b • ((∑ i, z₂.1 i) + (∑ j, z₂.2 j)) := by
        simp only [smul_add]; abel
    _ = a • (pF • oneVec h) + b • (pF • oneVec h) := by rw [hbal₁, hbal₂]
    _ = (a + b) • (pF • oneVec h) := (add_smul a b _).symm
    _ = pF • oneVec h := by rw [hab, one_smul]

/-- Topological closedness of `mpcFeasibleSet` when all local constraint sets are closed. -/
theorem isClosed_mpcFeasibleSet {nG nB h : ℕ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    (hxG : ∀ i, IsClosed (xG i)) (hxB : ∀ j, IsClosed (xB j)) (pF : ℝ) :
    IsClosed (mpcFeasibleSet xG xB pF) := by
  have hEq : mpcFeasibleSet xG xB pF =
      ((Set.pi Set.univ xG) ×ˢ (Set.pi Set.univ xB)) ∩
        {z | (∑ i, z.1 i) + (∑ j, z.2 j) = pF • oneVec h} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_ofPred_eq, mem_mpcFeasibleSet_iff, isSPSPowerBalanced_iff_sum_eq, and_assoc]
  have hCont : Continuous
      (fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h)) ↦
        (∑ i, z.1 i) + (∑ j, z.2 j)) := by fun_prop
  rw [hEq]
  exact ((isClosed_set_pi fun i _ ↦ hxG i).prod (isClosed_set_pi fun j _ ↦ hxB j)).inter
    (isClosed_eq hCont continuous_const)

/-- Compactness of `mpcFeasibleSet` when all local constraint sets are compact. -/
theorem isCompact_mpcFeasibleSet {nG nB h : ℕ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    (hxG : ∀ i, IsCompact (xG i)) (hxB : ∀ j, IsCompact (xB j)) (pF : ℝ) :
    IsCompact (mpcFeasibleSet xG xB pF) := by
  have hEq : mpcFeasibleSet xG xB pF =
      ((Set.pi Set.univ xG) ×ˢ (Set.pi Set.univ xB)) ∩
        {z | (∑ i, z.1 i) + (∑ j, z.2 j) = pF • oneVec h} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_ofPred_eq, mem_mpcFeasibleSet_iff, isSPSPowerBalanced_iff_sum_eq, and_assoc]
  have hCont : Continuous
      (fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h)) ↦
        (∑ i, z.1 i) + (∑ j, z.2 j)) := by fun_prop
  rw [hEq]
  exact ((isCompact_univ_pi hxG).prod (isCompact_univ_pi hxB)).inter_right
    (isClosed_eq hCont continuous_const)

/-- Receding-horizon first-step reference value applied to the device-level controller. -/
def mpcFirstStepRef {h : ℕ} (hPos : 0 < h) (p : EuclideanSpace ℝ (Fin h)) : ℝ :=
  p.ofLp ⟨0, hPos⟩
theorem mpcFirstStepRef_def {h : ℕ} (hPos : 0 < h) (p : EuclideanSpace ℝ (Fin h)) :
    mpcFirstStepRef hPos p = p.ofLp ⟨0, hPos⟩ := rfl
@[simp, grind =] theorem mpcFirstStepRef_apply {h : ℕ} (hPos : 0 < h)
    (p : EuclideanSpace ℝ (Fin h)) : mpcFirstStepRef hPos p = p.ofLp ⟨0, hPos⟩ := rfl

/-- Real-valued Lagrangian relaxing the horizon-wide DC-bus power balance constraint with
multiplier `lam`. -/
noncomputable def mpcLagrangian {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (pF : ℝ) (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) : ℝ :=
  mpcObjective cG cB pG pB + inner ℝ lam ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h)
theorem mpcLagrangian_def {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (pF : ℝ) (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcLagrangian cG cB pF pG pB lam =
      mpcObjective cG cB pG pB + inner ℝ lam ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h) := rfl
@[simp, grind =] theorem mpcLagrangian_apply {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (pF : ℝ) (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcLagrangian cG cB pF pG pB lam =
      mpcObjective cG cB pG pB + inner ℝ lam ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h) := rfl

/-- Exact algebraic separability of `mpcLagrangian` across generator and battery nodes. -/
theorem mpcLagrangian_eq_separable {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (pF : ℝ) (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcLagrangian cG cB pF pG pB lam =
      (∑ i, (cG i (pG i) + inner ℝ lam (pG i))) +
        (∑ j, (cB j (pB j) + inner ℝ lam (pB j))) - pF * inner ℝ lam (oneVec h) := by
  rw [mpcLagrangian_apply, mpcObjective_apply, inner_sub_right, inner_add_right,
    inner_sum, inner_sum, inner_smul_right, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- At any primal-feasible profile in `mpcFeasibleSet`, the relaxed coupling term vanishes so
`mpcLagrangian` equals `mpcObjective`. -/
theorem mpcLagrangian_eq_mpcObjective_of_mem_mpcFeasibleSet {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    {pF : ℝ} {pG : Fin nG → EuclideanSpace ℝ (Fin h)} {pB : Fin nB → EuclideanSpace ℝ (Fin h)}
    (hmem : (pG, pB) ∈ mpcFeasibleSet xG xB pF) (lam : EuclideanSpace ℝ (Fin h)) :
    mpcLagrangian cG cB pF pG pB lam = mpcObjective cG cB pG pB := by
  have hbal : (∑ i, pG i) + (∑ j, pB j) - pF • oneVec h = 0 :=
    isSPSPowerBalanced_iff.mp (mem_mpcFeasibleSet_iff.mp hmem).2.2
  rw [mpcLagrangian_apply, hbal, inner_zero_right, add_zero]

/-- Extended-real indicator function of a set `s`, taking value `0` on `s` and `⊤` off `s`. -/
noncomputable def setIndicatorEReal {α : Type*} (s : Set α) (x : α) : EReal :=
  by classical exact if x ∈ s then 0 else ⊤
theorem setIndicatorEReal_def {α : Type*} (s : Set α) (x : α) :
    setIndicatorEReal s x = by classical exact if x ∈ s then 0 else ⊤ := rfl
@[simp, grind =] theorem setIndicatorEReal_of_mem {α : Type*} {s : Set α} {x : α}
    (hx : x ∈ s) : setIndicatorEReal s x = 0 := by classical simp [setIndicatorEReal, hx]
@[simp, grind =] theorem setIndicatorEReal_of_notMem {α : Type*} {s : Set α} {x : α}
    (hx : x ∉ s) : setIndicatorEReal s x = ⊤ := by classical simp [setIndicatorEReal, hx]

/-- Extended-real Lagrangian incorporating the local constraint set indicators. -/
noncomputable def mpcExtendedLagrangian {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h)))
    (pF : ℝ) (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) : EReal :=
  ((mpcObjective cG cB pG pB : ℝ) : EReal) + (∑ i, setIndicatorEReal (xG i) (pG i)) +
    (∑ j, setIndicatorEReal (xB j) (pB j)) +
    ((inner ℝ lam ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h) : ℝ) : EReal)
theorem mpcExtendedLagrangian_def {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h)))
    (pF : ℝ) (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcExtendedLagrangian cG cB xG xB pF pG pB lam =
      ((mpcObjective cG cB pG pB : ℝ) : EReal) + (∑ i, setIndicatorEReal (xG i) (pG i)) +
        (∑ j, setIndicatorEReal (xB j) (pB j)) +
        ((inner ℝ lam ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h) : ℝ) : EReal) := rfl

private theorem setIndicatorEReal_ne_bot {α : Type*} (s : Set α) (x : α) :
    setIndicatorEReal s x ≠ ⊥ := by
  classical by_cases hx : x ∈ s <;> simp [hx]
private theorem sum_setIndicatorEReal_ne_bot {ι α : Type*} [Fintype ι]
    (s : ι → Set α) (x : ι → α) : (∑ i, setIndicatorEReal (s i) (x i)) ≠ ⊥ :=
  Finset.sum_induction (fun i ↦ setIndicatorEReal (s i) (x i)) (· ≠ ⊥)
    (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (by simp)
    fun i _ ↦ setIndicatorEReal_ne_bot (s i) (x i)
private theorem sum_setIndicatorEReal_eq_zero_of_forall {ι α : Type*} [Fintype ι]
    {s : ι → Set α} {x : ι → α} (hx : ∀ i, x i ∈ s i) :
    (∑ i, setIndicatorEReal (s i) (x i)) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ setIndicatorEReal_of_mem (hx i)
private theorem sum_setIndicatorEReal_eq_top_of_exists {ι α : Type*} [Fintype ι]
    {s : ι → Set α} {x : ι → α} (hx : ∃ i, x i ∉ s i) :
    (∑ i, setIndicatorEReal (s i) (x i)) = ⊤ := by
  classical
  obtain ⟨i, hi⟩ := hx
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), setIndicatorEReal_of_notMem hi]
  refine EReal.top_add_of_ne_bot ?_
  exact Finset.sum_induction (fun j ↦ setIndicatorEReal (s j) (x j)) (· ≠ ⊥)
    (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (by simp)
    fun j _ ↦ setIndicatorEReal_ne_bot (s j) (x j)
private theorem sum_coe_ereal {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, (f i : EReal)) = ((∑ i, f i : ℝ) : EReal) := by
  classical
  let s : Finset ι := Finset.univ
  change (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

/-- When all local constraints hold, `mpcExtendedLagrangian` agrees with the coerced real
Lagrangian `mpcLagrangian`. -/
theorem mpcExtendedLagrangian_eq_coe_of_mem {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    (pF : ℝ) {pG : Fin nG → EuclideanSpace ℝ (Fin h)} {pB : Fin nB → EuclideanSpace ℝ (Fin h)}
    (hpG : ∀ i, pG i ∈ xG i) (hpB : ∀ j, pB j ∈ xB j) (lam : EuclideanSpace ℝ (Fin h)) :
    mpcExtendedLagrangian cG cB xG xB pF pG pB lam =
      (mpcLagrangian cG cB pF pG pB lam : EReal) := by
  rw [mpcExtendedLagrangian_def, sum_setIndicatorEReal_eq_zero_of_forall hpG,
    sum_setIndicatorEReal_eq_zero_of_forall hpB, add_zero, add_zero, ← EReal.coe_add,
    mpcLagrangian_def]

/-- Exact nodewise separability of the extended-real Lagrangian `mpcExtendedLagrangian`. -/
theorem mpcExtendedLagrangian_eq_separable {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h)))
    (pF : ℝ) (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h))
    (lam : EuclideanSpace ℝ (Fin h)) :
    mpcExtendedLagrangian cG cB xG xB pF pG pB lam =
      (∑ i, setIndicatorEReal (xG i) (pG i)) +
        (∑ j, setIndicatorEReal (xB j) (pB j)) +
        (∑ i, ((cG i (pG i) + inner ℝ lam (pG i) : ℝ) : EReal)) +
        (∑ j, ((cB j (pB j) + inner ℝ lam (pB j) : ℝ) : EReal)) -
        ((pF * inner ℝ lam (oneVec h) : ℝ) : EReal) := by
  classical
  have hG_ne : (∑ i, setIndicatorEReal (xG i) (pG i)) ≠ ⊥ := sum_setIndicatorEReal_ne_bot xG pG
  have hB_ne : (∑ j, setIndicatorEReal (xB j) (pB j)) ≠ ⊥ := sum_setIndicatorEReal_ne_bot xB pB
  by_cases hmem : (∀ i, pG i ∈ xG i) ∧ (∀ j, pB j ∈ xB j)
  · rw [mpcExtendedLagrangian_eq_coe_of_mem cG cB pF hmem.1 hmem.2,
      sum_setIndicatorEReal_eq_zero_of_forall hmem.1,
      sum_setIndicatorEReal_eq_zero_of_forall hmem.2, zero_add, zero_add,
      mpcLagrangian_eq_separable, sum_coe_ereal, sum_coe_ereal]
    simp only [← EReal.coe_add, ← EReal.coe_sub]
  · have htop : (∑ i, setIndicatorEReal (xG i) (pG i)) +
        (∑ j, setIndicatorEReal (xB j) (pB j)) = ⊤ := by
      rw [not_and_or, not_forall, not_forall] at hmem
      rcases hmem with hmiss | hmiss
      · rw [sum_setIndicatorEReal_eq_top_of_exists hmiss]
        exact EReal.top_add_of_ne_bot hB_ne
      · rw [sum_setIndicatorEReal_eq_top_of_exists hmiss]
        exact EReal.add_top_of_ne_bot hG_ne
    have hlhs : mpcExtendedLagrangian cG cB xG xB pF pG pB lam = ⊤ := by
      rw [mpcExtendedLagrangian_def]
      have hmid : ((mpcObjective cG cB pG pB : ℝ) : EReal) +
          (∑ i, setIndicatorEReal (xG i) (pG i)) +
          (∑ j, setIndicatorEReal (xB j) (pB j)) = ⊤ := by
        rw [add_assoc, htop]
        exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
      rw [hmid]
      exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    have hrhs : (∑ i, setIndicatorEReal (xG i) (pG i)) +
        (∑ j, setIndicatorEReal (xB j) (pB j)) +
        (∑ i, ((cG i (pG i) + inner ℝ lam (pG i) : ℝ) : EReal)) +
        (∑ j, ((cB j (pB j) + inner ℝ lam (pB j) : ℝ) : EReal)) -
        ((pF * inner ℝ lam (oneVec h) : ℝ) : EReal) = ⊤ := by
      rw [htop, sum_coe_ereal, sum_coe_ereal,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe]
    rw [hlhs, hrhs]

/-- Local dual function for a single PGM generator node at dual multiplier `lam`. -/
noncomputable def pgmLocalDualFun {h : ℕ} (c : EuclideanSpace ℝ (Fin h) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin h))) (lam : EuclideanSpace ℝ (Fin h)) : ℝ :=
  sInf ((fun p ↦ c p + inner ℝ lam p) '' X)
theorem pgmLocalDualFun_def {h : ℕ} (c : EuclideanSpace ℝ (Fin h) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin h))) (lam : EuclideanSpace ℝ (Fin h)) :
    pgmLocalDualFun c X lam = sInf ((fun p ↦ c p + inner ℝ lam p) '' X) := rfl
@[simp, grind =] theorem pgmLocalDualFun_apply {h : ℕ} (c : EuclideanSpace ℝ (Fin h) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin h))) (lam : EuclideanSpace ℝ (Fin h)) :
    pgmLocalDualFun c X lam = sInf ((fun p ↦ c p + inner ℝ lam p) '' X) := rfl

/-- Local dual function for a single PCM battery node at dual multiplier `lam`. -/
noncomputable def pcmLocalDualFun {h : ℕ} (c : EuclideanSpace ℝ (Fin h) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin h))) (lam : EuclideanSpace ℝ (Fin h)) : ℝ :=
  sInf ((fun p ↦ c p + inner ℝ lam p) '' X)
theorem pcmLocalDualFun_def {h : ℕ} (c : EuclideanSpace ℝ (Fin h) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin h))) (lam : EuclideanSpace ℝ (Fin h)) :
    pcmLocalDualFun c X lam = sInf ((fun p ↦ c p + inner ℝ lam p) '' X) := rfl
@[simp, grind =] theorem pcmLocalDualFun_apply {h : ℕ} (c : EuclideanSpace ℝ (Fin h) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin h))) (lam : EuclideanSpace ℝ (Fin h)) :
    pcmLocalDualFun c X lam = sInf ((fun p ↦ c p + inner ℝ lam p) '' X) := rfl

/-- Global Lagrange dual function of the centralized MPC problem over the product of local
generator and battery constraint sets. -/
noncomputable def mpcDualFun {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h)))
    (pF : ℝ) (lam : EuclideanSpace ℝ (Fin h)) : ℝ :=
  sInf ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h)) ↦
    mpcLagrangian cG cB pF z.1 z.2 lam) '' {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)})
theorem mpcDualFun_def {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h)))
    (pF : ℝ) (lam : EuclideanSpace ℝ (Fin h)) :
    mpcDualFun cG cB xG xB pF lam =
      sInf ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h)) ↦
        mpcLagrangian cG cB pF z.1 z.2 lam) ''
          {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)}) := rfl
@[simp, grind =] theorem mpcDualFun_apply {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h)))
    (pF : ℝ) (lam : EuclideanSpace ℝ (Fin h)) :
    mpcDualFun cG cB xG xB pF lam =
      sInf ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h)) ↦
        mpcLagrangian cG cB pF z.1 z.2 lam) ''
          {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)}) := rfl

private theorem exists_lt_of_sInf_add_pos {s : Set ℝ} (hs : s.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ s, x < sInf s + δ := by
  by_contra h
  have hle : sInf s + δ ≤ sInf s := le_csInf hs fun x hx ↦ not_lt.mp fun hlt ↦ h ⟨x, hx, hlt⟩
  linarith

/-- Blockwise separability of `mpcDualFun` into `pgmLocalDualFun` and `pcmLocalDualFun` sums. -/
theorem mpcDualFun_eq_sum_localDualFun_sub {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h)))
    (pF : ℝ) (lam : EuclideanSpace ℝ (Fin h))
    (hxG : ∀ i, (xG i).Nonempty) (hxB : ∀ j, (xB j).Nonempty)
    (hBddG : ∀ i, BddBelow ((fun p ↦ cG i p + inner ℝ lam p) '' xG i))
    (hBddB : ∀ j, BddBelow ((fun p ↦ cB j p + inner ℝ lam p) '' xB j)) :
    mpcDualFun cG cB xG xB pF lam =
      (∑ i, pgmLocalDualFun (cG i) (xG i) lam) +
        (∑ j, pcmLocalDualFun (cB j) (xB j) lam) - pF * inner ℝ lam (oneVec h) := by
  let S : Set ℝ :=
    (fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h)) ↦
      mpcLagrangian cG cB pF z.1 z.2 lam) '' {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)}
  let L : ℝ := (∑ i, pgmLocalDualFun (cG i) (xG i) lam) +
    (∑ j, pcmLocalDualFun (cB j) (xB j) lam) - pF * inner ℝ lam (oneVec h)
  let pG₀ : Fin nG → EuclideanSpace ℝ (Fin h) := fun i ↦ Classical.choose (hxG i)
  have hpG₀ : ∀ i, pG₀ i ∈ xG i := fun i ↦ Classical.choose_spec (hxG i)
  let pB₀ : Fin nB → EuclideanSpace ℝ (Fin h) := fun j ↦ Classical.choose (hxB j)
  have hpB₀ : ∀ j, pB₀ j ∈ xB j := fun j ↦ Classical.choose_spec (hxB j)
  have hS_ne : S.Nonempty := ⟨mpcLagrangian cG cB pF pG₀ pB₀ lam, (pG₀, pB₀), ⟨hpG₀, hpB₀⟩, rfl⟩
  have hS_lb : ∀ y ∈ S, L ≤ y := by
    rintro _ ⟨⟨pG, pB⟩, ⟨hpG, hpB⟩, rfl⟩
    dsimp only [L]
    rw [mpcLagrangian_eq_separable]
    have hG : (∑ i, pgmLocalDualFun (cG i) (xG i) lam) ≤
        ∑ i, (cG i (pG i) + inner ℝ lam (pG i)) :=
      Finset.sum_le_sum fun i _ ↦ csInf_le (hBddG i) ⟨pG i, hpG i, rfl⟩
    have hB : (∑ j, pcmLocalDualFun (cB j) (xB j) lam) ≤
        ∑ j, (cB j (pB j) + inner ℝ lam (pB j)) :=
      Finset.sum_le_sum fun j _ ↦ csInf_le (hBddB j) ⟨pB j, hpB j, rfl⟩
    linarith
  have hS_bdd : BddBelow S := ⟨L, hS_lb⟩
  have hge : L ≤ sInf S := le_csInf hS_ne hS_lb
  have hle : sInf S ≤ L := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let N : ℝ := (nG : ℝ) + (nB : ℝ) + 1
    have hN : 0 < N := by
      dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) nG, Nat.cast_nonneg (α := ℝ) nB]
    let δ : ℝ := ε / N
    have hδ : 0 < δ := div_pos hε hN
    have hexG : ∀ i, ∃ p ∈ xG i,
        cG i p + inner ℝ lam p < pgmLocalDualFun (cG i) (xG i) lam + δ := by
      intro i
      have hne : ((fun p ↦ cG i p + inner ℝ lam p) '' xG i).Nonempty :=
        ⟨cG i (pG₀ i) + inner ℝ lam (pG₀ i), pG₀ i, hpG₀ i, rfl⟩
      obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_sInf_add_pos hne hδ
      exact ⟨p, hp, hlt⟩
    have hexB : ∀ j, ∃ p ∈ xB j,
        cB j p + inner ℝ lam p < pcmLocalDualFun (cB j) (xB j) lam + δ := by
      intro j
      have hne : ((fun p ↦ cB j p + inner ℝ lam p) '' xB j).Nonempty :=
        ⟨cB j (pB₀ j) + inner ℝ lam (pB₀ j), pB₀ j, hpB₀ j, rfl⟩
      obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_sInf_add_pos hne hδ
      exact ⟨p, hp, hlt⟩
    let pG : Fin nG → EuclideanSpace ℝ (Fin h) := fun i ↦ Classical.choose (hexG i)
    have hpG : ∀ i, pG i ∈ xG i := fun i ↦ (Classical.choose_spec (hexG i)).1
    have hpG_lt : ∀ i, cG i (pG i) + inner ℝ lam (pG i) <
        pgmLocalDualFun (cG i) (xG i) lam + δ := fun i ↦ (Classical.choose_spec (hexG i)).2
    let pB : Fin nB → EuclideanSpace ℝ (Fin h) := fun j ↦ Classical.choose (hexB j)
    have hpB : ∀ j, pB j ∈ xB j := fun j ↦ (Classical.choose_spec (hexB j)).1
    have hpB_lt : ∀ j, cB j (pB j) + inner ℝ lam (pB j) <
        pcmLocalDualFun (cB j) (xB j) lam + δ := fun j ↦ (Classical.choose_spec (hexB j)).2
    have hinf_le : sInf S ≤ mpcLagrangian cG cB pF pG pB lam :=
      csInf_le hS_bdd ⟨(pG, pB), ⟨hpG, hpB⟩, rfl⟩
    rw [mpcLagrangian_eq_separable] at hinf_le
    have hsumG : ∑ i, (cG i (pG i) + inner ℝ lam (pG i)) ≤
        (∑ i, pgmLocalDualFun (cG i) (xG i) lam) + (nG : ℝ) * δ := by
      calc ∑ i, (cG i (pG i) + inner ℝ lam (pG i))
          ≤ ∑ i, (pgmLocalDualFun (cG i) (xG i) lam + δ) :=
            Finset.sum_le_sum fun i _ ↦ (hpG_lt i).le
        _ = (∑ i, pgmLocalDualFun (cG i) (xG i) lam) + (nG : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hsumB : ∑ j, (cB j (pB j) + inner ℝ lam (pB j)) ≤
        (∑ j, pcmLocalDualFun (cB j) (xB j) lam) + (nB : ℝ) * δ := by
      calc ∑ j, (cB j (pB j) + inner ℝ lam (pB j))
          ≤ ∑ j, (pcmLocalDualFun (cB j) (xB j) lam + δ) :=
            Finset.sum_le_sum fun j _ ↦ (hpB_lt j).le
        _ = (∑ j, pcmLocalDualFun (cB j) (xB j) lam) + (nB : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hδ_le : ((nG : ℝ) + (nB : ℝ)) * δ ≤ ε := by
      have hmul : δ * N = ε := div_mul_cancel₀ ε hN.ne'
      have hltN : (nG : ℝ) + (nB : ℝ) ≤ N := by dsimp only [N]; linarith
      nlinarith
    dsimp only [L]
    linarith
  exact le_antisymm hle hge

/-- Weak duality: `mpcDualFun` lower-bounds `mpcObjective` at every primal-feasible point. -/
theorem mpcDualFun_le_mpcObjective_of_mem_mpcFeasibleSet {nG nB h : ℕ}
    {cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ} {cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    {pF : ℝ} {lam : EuclideanSpace ℝ (Fin h)}
    (hBdd : BddBelow ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) ×
      (Fin nB → EuclideanSpace ℝ (Fin h)) ↦ mpcLagrangian cG cB pF z.1 z.2 lam) ''
        {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)}))
    {pG : Fin nG → EuclideanSpace ℝ (Fin h)} {pB : Fin nB → EuclideanSpace ℝ (Fin h)}
    (hmem : (pG, pB) ∈ mpcFeasibleSet xG xB pF) :
    mpcDualFun cG cB xG xB pF lam ≤ mpcObjective cG cB pG pB := by
  rw [mpcDualFun_apply, ← mpcLagrangian_eq_mpcObjective_of_mem_mpcFeasibleSet cG cB hmem lam]
  exact csInf_le hBdd ⟨(pG, pB), ⟨(mem_mpcFeasibleSet_iff.mp hmem).1,
    (mem_mpcFeasibleSet_iff.mp hmem).2.1⟩, rfl⟩

/-- Concavity of the global MPC dual function `mpcDualFun` over `EuclideanSpace ℝ (Fin h)`. -/
theorem concaveOn_mpcDualFun {nG nB h : ℕ}
    (cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ) (cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ)
    (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h)))
    (pF : ℝ) (hxG : ∀ i, (xG i).Nonempty) (hxB : ∀ j, (xB j).Nonempty)
    (hBdd : ∀ lam : EuclideanSpace ℝ (Fin h),
      BddBelow ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) ×
        (Fin nB → EuclideanSpace ℝ (Fin h)) ↦ mpcLagrangian cG cB pF z.1 z.2 lam) ''
          {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)})) :
    ConcaveOn ℝ Set.univ (mpcDualFun cG cB xG xB pF) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  let pG₀ : Fin nG → EuclideanSpace ℝ (Fin h) := fun i ↦ Classical.choose (hxG i)
  have hpG₀ : ∀ i, pG₀ i ∈ xG i := fun i ↦ Classical.choose_spec (hxG i)
  let pB₀ : Fin nB → EuclideanSpace ℝ (Fin h) := fun j ↦ Classical.choose (hxB j)
  have hpB₀ : ∀ j, pB₀ j ∈ xB j := fun j ↦ Classical.choose_spec (hxB j)
  rw [mpcDualFun_apply cG cB xG xB pF (a • lam₁ + b • lam₂)]
  refine le_csInf ⟨mpcLagrangian cG cB pF pG₀ pB₀ (a • lam₁ + b • lam₂), (pG₀, pB₀),
    ⟨hpG₀, hpB₀⟩, rfl⟩ ?_
  rintro _ ⟨⟨pG, pB⟩, ⟨hpG, hpB⟩, rfl⟩
  dsimp only
  have h1 : mpcDualFun cG cB xG xB pF lam₁ ≤ mpcLagrangian cG cB pF pG pB lam₁ :=
    csInf_le (hBdd lam₁) ⟨(pG, pB), ⟨hpG, hpB⟩, rfl⟩
  have h2 : mpcDualFun cG cB xG xB pF lam₂ ≤ mpcLagrangian cG cB pF pG pB lam₂ :=
    csInf_le (hBdd lam₂) ⟨(pG, pB), ⟨hpG, hpB⟩, rfl⟩
  have haff : mpcLagrangian cG cB pF pG pB (a • lam₁ + b • lam₂) =
      a * mpcLagrangian cG cB pF pG pB lam₁ + b * mpcLagrangian cG cB pF pG pB lam₂ := by
    simp only [mpcLagrangian_apply, inner_add_left, real_inner_smul_left]
    calc mpcObjective cG cB pG pB +
            (a * inner ℝ lam₁ ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h) +
            b * inner ℝ lam₂ ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h))
        = (a + b) * mpcObjective cG cB pG pB +
            (a * inner ℝ lam₁ ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h) +
            b * inner ℝ lam₂ ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h)) := by
          rw [hab, one_mul]
      _ = a * (mpcObjective cG cB pG pB +
            inner ℝ lam₁ ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h)) +
          b * (mpcObjective cG cB pG pB +
            inner ℝ lam₂ ((∑ i, pG i) + (∑ j, pB j) - pF • oneVec h)) := by ring
  rw [smul_eq_mul, smul_eq_mul, haff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Exact evaluation of `mpcDualFun` at `lam` from local node minimizers `pGStar` and `pBStar`. -/
theorem mpcDualFun_eq_of_forall_isMinOn {nG nB h : ℕ}
    {cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ} {cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    (pF : ℝ) {lam : EuclideanSpace ℝ (Fin h)}
    {pGStar : Fin nG → EuclideanSpace ℝ (Fin h)} {pBStar : Fin nB → EuclideanSpace ℝ (Fin h)}
    (hpGMem : ∀ i, pGStar i ∈ xG i) (hpBMem : ∀ j, pBStar j ∈ xB j)
    (hpGMin : ∀ i, IsMinOn (fun p ↦ cG i p + inner ℝ lam p) (xG i) (pGStar i))
    (hpBMin : ∀ j, IsMinOn (fun p ↦ cB j p + inner ℝ lam p) (xB j) (pBStar j)) :
    mpcDualFun cG cB xG xB pF lam = mpcLagrangian cG cB pF pGStar pBStar lam := by
  have hlb : ∀ y ∈ ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) ×
      (Fin nB → EuclideanSpace ℝ (Fin h)) ↦ mpcLagrangian cG cB pF z.1 z.2 lam) ''
        {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)}),
      mpcLagrangian cG cB pF pGStar pBStar lam ≤ y := by
    rintro _ ⟨⟨pG, pB⟩, ⟨hpG, hpB⟩, rfl⟩
    dsimp only
    rw [mpcLagrangian_eq_separable, mpcLagrangian_eq_separable]
    have hG : (∑ i, (cG i (pGStar i) + inner ℝ lam (pGStar i))) ≤
        ∑ i, (cG i (pG i) + inner ℝ lam (pG i)) :=
      Finset.sum_le_sum fun i _ ↦ hpGMin i (hpG i)
    have hB : (∑ j, (cB j (pBStar j) + inner ℝ lam (pBStar j))) ≤
        ∑ j, (cB j (pB j) + inner ℝ lam (pB j)) :=
      Finset.sum_le_sum fun j _ ↦ hpBMin j (hpB j)
    linarith
  have hmem : mpcLagrangian cG cB pF pGStar pBStar lam ∈
      ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) ×
        (Fin nB → EuclideanSpace ℝ (Fin h)) ↦ mpcLagrangian cG cB pF z.1 z.2 lam) ''
          {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)}) :=
    ⟨(pGStar, pBStar), ⟨hpGMem, hpBMem⟩, rfl⟩
  rw [mpcDualFun_apply]
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- Distributed dual supergradient: if `pGStar` and `pBStar` minimize the local node subproblems
at `lam`, then the power-balance residual `(∑ i, pGStar i) + (∑ j, pBStar j) - pF • oneVec h` is
a supergradient of `mpcDualFun` at `lam`. -/
theorem isSupergradient_mpcDualFun_of_isMinOn {nG nB h : ℕ}
    {cG : Fin nG → EuclideanSpace ℝ (Fin h) → ℝ} {cB : Fin nB → EuclideanSpace ℝ (Fin h) → ℝ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    (pF : ℝ) {lam : EuclideanSpace ℝ (Fin h)}
    {pGStar : Fin nG → EuclideanSpace ℝ (Fin h)} {pBStar : Fin nB → EuclideanSpace ℝ (Fin h)}
    (hpGMem : ∀ i, pGStar i ∈ xG i) (hpBMem : ∀ j, pBStar j ∈ xB j)
    (hpGMin : ∀ i, IsMinOn (fun p ↦ cG i p + inner ℝ lam p) (xG i) (pGStar i))
    (hpBMin : ∀ j, IsMinOn (fun p ↦ cB j p + inner ℝ lam p) (xB j) (pBStar j))
    (hBdd : ∀ μ : EuclideanSpace ℝ (Fin h),
      BddBelow ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) ×
        (Fin nB → EuclideanSpace ℝ (Fin h)) ↦ mpcLagrangian cG cB pF z.1 z.2 μ) ''
          {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)})) :
    ∀ μ : EuclideanSpace ℝ (Fin h),
      mpcDualFun cG cB xG xB pF μ ≤
        mpcDualFun cG cB xG xB pF lam +
          inner ℝ ((∑ i, pGStar i) + (∑ j, pBStar j) - pF • oneVec h) (μ - lam) := by
  intro μ
  have hle : mpcDualFun cG cB xG xB pF μ ≤ mpcLagrangian cG cB pF pGStar pBStar μ :=
    csInf_le (hBdd μ) ⟨(pGStar, pBStar), ⟨hpGMem, hpBMem⟩, rfl⟩
  rw [mpcDualFun_eq_of_forall_isMinOn pF hpGMem hpBMem hpGMin hpBMin]
  have heq : mpcLagrangian cG cB pF pGStar pBStar μ =
      mpcLagrangian cG cB pF pGStar pBStar lam +
        inner ℝ ((∑ i, pGStar i) + (∑ j, pBStar j) - pF • oneVec h) (μ - lam) := by
    let r : EuclideanSpace ℝ (Fin h) := (∑ i, pGStar i) + (∑ j, pBStar j) - pF • oneVec h
    have hsub : inner ℝ r (μ - lam) = inner ℝ μ r - inner ℝ lam r :=
      (real_inner_comm (μ - lam) r).trans (inner_sub_left μ lam r)
    change mpcObjective cG cB pGStar pBStar + inner ℝ μ r =
      mpcObjective cG cB pGStar pBStar + inner ℝ lam r + inner ℝ r (μ - lam)
    linarith
  linarith

/-! ### Rolled-out discrete SoC dynamics and polyhedral PGM/PCM constraint sets -/

/-- Exact discrete state-of-charge rollout over horizon steps `m : Fin (h + 1)` driven by the
battery power vector `pB` with initial SoC `socInit` and coupling gain `κ = T_d / (Q v_bus)`. -/
def socRollout {h : ℕ} (socInit κ : ℝ) (pB : EuclideanSpace ℝ (Fin h))
    (m : Fin (h + 1)) : ℝ :=
  socInit - κ * ∑ s ∈ Finset.univ.filter (fun s : Fin h ↦ (s : ℕ) < (m : ℕ)), pB.ofLp s
theorem socRollout_def {h : ℕ} (socInit κ : ℝ) (pB : EuclideanSpace ℝ (Fin h))
    (m : Fin (h + 1)) :
    socRollout socInit κ pB m =
      socInit - κ * ∑ s ∈ Finset.univ.filter (fun s : Fin h ↦ (s : ℕ) < (m : ℕ)), pB.ofLp s :=
  rfl
@[simp, grind =] theorem socRollout_zero {h : ℕ} (socInit κ : ℝ)
    (pB : EuclideanSpace ℝ (Fin h)) : socRollout socInit κ pB 0 = socInit := by
  simp [socRollout]

/-- One-step discrete SoC recurrence for `socRollout`. -/
theorem socRollout_succ {h : ℕ} (socInit κ : ℝ) (pB : EuclideanSpace ℝ (Fin h)) (k : Fin h) :
    socRollout socInit κ pB k.succ =
      socRollout socInit κ pB k.castSucc - κ * pB.ofLp k := by
  let s0 : Finset (Fin h) := Finset.univ.filter fun s : Fin h ↦ (s : ℕ) < (k.castSucc : ℕ)
  let s1 : Finset (Fin h) := Finset.univ.filter fun s : Fin h ↦ (s : ℕ) < (k.succ : ℕ)
  have hk : k ∉ s0 := by simp [s0]
  have hs1 : s1 = insert k s0 := by
    ext s
    simp only [s1, s0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [socRollout_def, socRollout_def]
  change socInit - κ * ∑ s ∈ s1, pB.ofLp s = socInit - κ * (∑ s ∈ s0, pB.ofLp s) - κ * pB.ofLp k
  rw [hs1, Finset.sum_insert hk]
  ring

/-- Bridge from `socRollout` with `κ = tD / (capQ * vBus)` to `socPowerStep`. -/
theorem socRollout_succ_eq_socPowerStep {h : ℕ} (capQ vBus tD socInit : ℝ)
    (pB : EuclideanSpace ℝ (Fin h)) (k : Fin h) :
    socRollout socInit (tD / (capQ * vBus)) pB k.succ =
      socPowerStep capQ vBus tD (socRollout socInit (tD / (capQ * vBus)) pB k.castSucc)
        (pB.ofLp k) := by
  rw [socRollout_succ, socPowerStep_def]

/-- Uniqueness characterization of `socRollout` as the unique solution to the discrete SoC
recurrence starting from `socInit`. -/
theorem soc_eq_socRollout_iff {h : ℕ} {socInit κ : ℝ} {pB : EuclideanSpace ℝ (Fin h)}
    {soc : Fin (h + 1) → ℝ} :
    (soc 0 = socInit ∧ ∀ k : Fin h, soc k.succ = soc k.castSucc - κ * pB.ofLp k) ↔
      soc = socRollout socInit κ pB := by
  refine ⟨fun ⟨h0, hstep⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · ext ⟨m, hm⟩
    induction m with
    | zero => exact h0.trans (socRollout_zero socInit κ pB).symm
    | succ m ih =>
      have hm' : m < h := Nat.lt_of_succ_lt_succ hm
      let k : Fin h := ⟨m, hm'⟩
      have hk1 : (⟨m + 1, hm⟩ : Fin (h + 1)) = k.succ := Fin.ext rfl
      have hk0 : k.castSucc = ⟨m, Nat.lt_succ_of_lt hm'⟩ := Fin.ext rfl
      rw [hk1, hstep k, socRollout_succ, hk0, ih (Nat.lt_succ_of_lt hm')]
  · rw [hEq]
    exact ⟨socRollout_zero socInit κ pB, fun k ↦ socRollout_succ socInit κ pB k⟩

private noncomputable def socRolloutAffine {h : ℕ} (socInit κ : ℝ) (m : Fin (h + 1)) :
    EuclideanSpace ℝ (Fin h) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin h)) socInit -
    (innerSL ℝ (WithLp.toLp 2 fun s : Fin h ↦
      if (s : ℕ) < (m : ℕ) then κ else 0)).toContinuousAffineMap

private theorem socRolloutAffine_apply {h : ℕ} (socInit κ : ℝ) (m : Fin (h + 1))
    (pB : EuclideanSpace ℝ (Fin h)) :
    socRolloutAffine socInit κ m pB = socRollout socInit κ pB m := by
  rw [socRolloutAffine, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
    Function.const_apply]
  change socInit - inner ℝ (WithLp.toLp 2 fun s : Fin h ↦
      if (s : ℕ) < (m : ℕ) then κ else 0) pB = socRollout socInit κ pB m
  rw [PiLp.inner_apply, socRollout_def]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- Affine preservation of `socRollout`: convex/affine combinations in `pB` commute with
`socRollout`. -/
theorem socRollout_convex_comb {h : ℕ} (socInit κ : ℝ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin h)} {a b : ℝ} (hab : a + b = 1) (m : Fin (h + 1)) :
    socRollout socInit κ (a • p₁ + b • p₂) m =
      a * socRollout socInit κ p₁ m + b * socRollout socInit κ p₂ m := by
  simp only [socRollout_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  let idx : Finset (Fin h) := Finset.univ.filter fun s : Fin h ↦ (s : ℕ) < (m : ℕ)
  calc socInit - κ * (a * ∑ s ∈ idx, p₁.ofLp s + b * ∑ s ∈ idx, p₂.ofLp s)
      = (a + b) * socInit -
          (a * (κ * ∑ s ∈ idx, p₁.ofLp s) + b * (κ * ∑ s ∈ idx, p₂.ofLp s)) := by
        rw [hab, one_mul]; ring
    _ = a * (socInit - κ * ∑ s ∈ idx, p₁.ofLp s) +
          b * (socInit - κ * ∑ s ∈ idx, p₂.ofLp s) := by ring

/-- Continuity of `pB ↦ socRollout socInit κ pB m` for every step `m`. -/
theorem continuous_socRollout {h : ℕ} (socInit κ : ℝ) (m : Fin (h + 1)) :
    Continuous (fun pB : EuclideanSpace ℝ (Fin h) ↦ socRollout socInit κ pB m) := by
  have heq : (fun pB : EuclideanSpace ℝ (Fin h) ↦ socRollout socInit κ pB m) =
      socRolloutAffine socInit κ m := funext fun pB ↦ (socRolloutAffine_apply socInit κ m pB).symm
  rw [heq]
  exact (socRolloutAffine socInit κ m).continuous

/-- Polyhedral PGM inclusion constraint set encoding box limits `[pMin, pMax]` and ramp-rate
limits `rampG` anchored at previous power `pPrev`. -/
def pgmConstraintSet (h : ℕ) (pMin pMax rampG pPrev : ℝ) : Set (EuclideanSpace ℝ (Fin h)) :=
  {p | (∀ k : Fin h, pMin ≤ p.ofLp k ∧ p.ofLp k ≤ pMax) ∧
    (∀ h0 : 0 < h, |p.ofLp ⟨0, h0⟩ - pPrev| ≤ rampG) ∧
    (∀ k kPrev : Fin h, (kPrev : ℕ) + 1 = (k : ℕ) → |p.ofLp k - p.ofLp kPrev| ≤ rampG)}
theorem pgmConstraintSet_def (h : ℕ) (pMin pMax rampG pPrev : ℝ) :
    pgmConstraintSet h pMin pMax rampG pPrev =
      {p | (∀ k : Fin h, pMin ≤ p.ofLp k ∧ p.ofLp k ≤ pMax) ∧
        (∀ h0 : 0 < h, |p.ofLp ⟨0, h0⟩ - pPrev| ≤ rampG) ∧
        (∀ k kPrev : Fin h, (kPrev : ℕ) + 1 = (k : ℕ) → |p.ofLp k - p.ofLp kPrev| ≤ rampG)} := rfl
@[simp, grind =] theorem mem_pgmConstraintSet_iff {h : ℕ} {pMin pMax rampG pPrev : ℝ}
    {p : EuclideanSpace ℝ (Fin h)} :
    p ∈ pgmConstraintSet h pMin pMax rampG pPrev ↔
      (∀ k : Fin h, pMin ≤ p.ofLp k ∧ p.ofLp k ≤ pMax) ∧
      (∀ h0 : 0 < h, |p.ofLp ⟨0, h0⟩ - pPrev| ≤ rampG) ∧
      (∀ k kPrev : Fin h, (kPrev : ℕ) + 1 = (k : ℕ) → |p.ofLp k - p.ofLp kPrev| ≤ rampG) :=
  Iff.rfl

/-- Equivalence between `pgmConstraintSet` and the vector box-inequality form using `VecLe`. -/
theorem mem_pgmConstraintSet_iff_vecLe {h : ℕ} {pMin pMax rampG pPrev : ℝ}
    {p : EuclideanSpace ℝ (Fin h)} :
    p ∈ pgmConstraintSet h pMin pMax rampG pPrev ↔
      VecLe (pMin • oneVec h) p ∧ VecLe p (pMax • oneVec h) ∧
      (∀ h0 : 0 < h, |p.ofLp ⟨0, h0⟩ - pPrev| ≤ rampG) ∧
      (∀ k kPrev : Fin h, (kPrev : ℕ) + 1 = (k : ℕ) → |p.ofLp k - p.ofLp kPrev| ≤ rampG) := by
  simp only [mem_pgmConstraintSet_iff, vecLe_iff, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    oneVec_ofLp, mul_one, forall_and]
  tauto

private noncomputable def coordAffine {h : ℕ} (k : Fin h) :
    EuclideanSpace ℝ (Fin h) →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 (Pi.single k (1 : ℝ)))).toContinuousAffineMap

private theorem coordAffine_apply {h : ℕ} (k : Fin h) (p : EuclideanSpace ℝ (Fin h)) :
    coordAffine k p = p.ofLp k := by
  change inner ℝ (WithLp.toLp 2 (Pi.single k (1 : ℝ))) p = p.ofLp k
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every `pgmConstraintSet` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_pgmConstraintSet (h : ℕ) (pMin pMax rampG pPrev : ℝ) :
    TauCeti.IsConvexPolyhedron (pgmConstraintSet h pMin pMax rampG pPrev) := by
  let g : Fin h ⊕ Fin h ⊕ Unit ⊕ Unit ⊕ (Fin h × Fin h) ⊕ (Fin h × Fin h) →
      (EuclideanSpace ℝ (Fin h) →ᴬ[ℝ] ℝ)
    | Sum.inl k => ContinuousAffineMap.const ℝ _ pMin - coordAffine k
    | Sum.inr (Sum.inl k) => coordAffine k - ContinuousAffineMap.const ℝ _ pMax
    | Sum.inr (Sum.inr (Sum.inl ())) =>
        if h0 : 0 < h then coordAffine ⟨0, h0⟩ - ContinuousAffineMap.const ℝ _ (pPrev + rampG)
        else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) =>
        if h0 : 0 < h then ContinuousAffineMap.const ℝ _ (pPrev - rampG) - coordAffine ⟨0, h0⟩
        else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, kPrev))))) =>
        if (kPrev : ℕ) + 1 = (k : ℕ) then
          coordAffine k - coordAffine kPrev - ContinuousAffineMap.const ℝ _ rampG
        else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, kPrev))))) =>
        if (kPrev : ℕ) + 1 = (k : ℕ) then
          coordAffine kPrev - coordAffine k - ContinuousAffineMap.const ℝ _ rampG
        else 0
  have hEq : pgmConstraintSet h pMin pMax rampG pPrev = {p | ∀ idx, g idx p ≤ 0} := by
    ext p
    rw [mem_pgmConstraintSet_iff, Set.mem_ofPred_eq]
    simp only [Sum.forall, Prod.forall, g, ContinuousAffineMap.sub_apply,
      ContinuousAffineMap.coe_const, Function.const_apply, coordAffine_apply]
    constructor
    · rintro ⟨hbox, h0, hstep⟩
      refine ⟨fun k ↦ sub_nonpos.mpr (hbox k).1, fun k ↦ sub_nonpos.mpr (hbox k).2,
        fun _ ↦ ?_, fun _ ↦ ?_, fun k kPrev ↦ ?_, fun k kPrev ↦ ?_⟩
      · split_ifs with hpos
        · simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
            Function.const_apply, coordAffine_apply]
          linarith [(abs_sub_le_iff.mp (h0 hpos)).1]
        · simp
      · split_ifs with hpos
        · simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
            Function.const_apply, coordAffine_apply]
          linarith [(abs_sub_le_iff.mp (h0 hpos)).2]
        · simp
      · split_ifs with hadj
        · simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
            Function.const_apply, coordAffine_apply]
          linarith [(abs_sub_le_iff.mp (hstep k kPrev hadj)).1]
        · simp
      · split_ifs with hadj
        · simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
            Function.const_apply, coordAffine_apply]
          linarith [(abs_sub_le_iff.mp (hstep k kPrev hadj)).2]
        · simp
    · rintro ⟨hlo, hhi, hr0a, hr0b, hrsa, hrsb⟩
      refine ⟨fun k ↦ ⟨sub_nonpos.mp (hlo k), sub_nonpos.mp (hhi k)⟩, fun hpos ↦ ?_,
        fun k kPrev hadj ↦ ?_⟩
      · have ha := hr0a (); have hb := hr0b ()
        split_ifs at ha hb
        simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
          Function.const_apply, coordAffine_apply] at ha hb
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · have ha := hrsa k kPrev; have hb := hrsb k kPrev
        split_ifs at ha hb
        simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
          Function.const_apply, coordAffine_apply] at ha hb
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Convexity of `pgmConstraintSet`. -/
theorem convex_pgmConstraintSet (h : ℕ) (pMin pMax rampG pPrev : ℝ) :
    Convex ℝ (pgmConstraintSet h pMin pMax rampG pPrev) :=
  (isConvexPolyhedron_pgmConstraintSet h pMin pMax rampG pPrev).convex
/-- Topological closedness of `pgmConstraintSet`. -/
theorem isClosed_pgmConstraintSet (h : ℕ) (pMin pMax rampG pPrev : ℝ) :
    IsClosed (pgmConstraintSet h pMin pMax rampG pPrev) :=
  (isConvexPolyhedron_pgmConstraintSet h pMin pMax rampG pPrev).isClosed

/-- Compactness of `pgmConstraintSet`. -/
theorem isCompact_pgmConstraintSet (h : ℕ) (pMin pMax rampG pPrev : ℝ) :
    IsCompact (pgmConstraintSet h pMin pMax rampG pPrev) := by
  let bound : ℝ := (h : ℝ) * max |pMin| |pMax|
  have hSub : pgmConstraintSet h pMin pMax rampG pPrev ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin h)) bound := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ k : Fin h, |p.ofLp k| ≤ max |pMin| |pMax| := by
      intro k
      have hbox := (mem_pgmConstraintSet_iff.mp hp).1 k
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le pMin, le_max_left |pMin| |pMax|],
        by linarith [le_abs_self pMax, le_max_right |pMin| |pMax|]⟩
    have hl1 : vecL1Norm p ≤ bound := by
      calc vecL1Norm p = ∑ k : Fin h, |p.ofLp k| := vecL1Norm_def p
        _ ≤ ∑ _ : Fin h, max |pMin| |pMax| := Finset.sum_le_sum fun k _ ↦ hcoord k
        _ = bound := by simp [bound]
    exact (norm_le_vecL1Norm p).trans hl1
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin h)) bound).of_isClosed_subset
    (isClosed_pgmConstraintSet h pMin pMax rampG pPrev) hSub

/-- Constant-vector inhabitation witness for `pgmConstraintSet`. -/
theorem const_mem_pgmConstraintSet {h : ℕ} {pMin pMax rampG pPrev c : ℝ}
    (hlo : pMin ≤ c) (hhi : c ≤ pMax) (hinit : |c - pPrev| ≤ rampG) (hramp : 0 ≤ rampG) :
    c • oneVec h ∈ pgmConstraintSet h pMin pMax rampG pPrev := by
  rw [mem_pgmConstraintSet_iff]
  refine ⟨fun _ ↦ by simpa using ⟨hlo, hhi⟩, fun _ ↦ by simpa using hinit,
    fun _ _ _ ↦ by simpa using hramp⟩

/-- Polyhedral PCM battery inclusion constraint set combining power-box, ramp-rate, and
rolled-out SoC bounds `[socMin, socMax]` over horizon `h`. -/
def pcmConstraintSet (h : ℕ) (pMin pMax rampB pPrev socInit socMin socMax κ : ℝ) :
    Set (EuclideanSpace ℝ (Fin h)) :=
  {p | p ∈ pgmConstraintSet h pMin pMax rampB pPrev ∧
    ∀ m : Fin (h + 1), socMin ≤ socRollout socInit κ p m ∧ socRollout socInit κ p m ≤ socMax}
theorem pcmConstraintSet_def (h : ℕ) (pMin pMax rampB pPrev socInit socMin socMax κ : ℝ) :
    pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ =
      {p | p ∈ pgmConstraintSet h pMin pMax rampB pPrev ∧
        ∀ m : Fin (h + 1), socMin ≤ socRollout socInit κ p m ∧
          socRollout socInit κ p m ≤ socMax} := rfl
@[simp, grind =] theorem mem_pcmConstraintSet_iff {h : ℕ}
    {pMin pMax rampB pPrev socInit socMin socMax κ : ℝ} {p : EuclideanSpace ℝ (Fin h)} :
    p ∈ pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ ↔
      p ∈ pgmConstraintSet h pMin pMax rampB pPrev ∧
        ∀ m : Fin (h + 1), socMin ≤ socRollout socInit κ p m ∧
          socRollout socInit κ p m ≤ socMax := Iff.rfl

/-- Normalized unit-interval `[0, 1]` SoC battery inclusion constraint set. -/
def pcmUnitConstraintSet (h : ℕ) (pMin pMax rampB pPrev socInit κ : ℝ) :
    Set (EuclideanSpace ℝ (Fin h)) :=
  pcmConstraintSet h pMin pMax rampB pPrev socInit 0 1 κ
theorem pcmUnitConstraintSet_def (h : ℕ) (pMin pMax rampB pPrev socInit κ : ℝ) :
    pcmUnitConstraintSet h pMin pMax rampB pPrev socInit κ =
      pcmConstraintSet h pMin pMax rampB pPrev socInit 0 1 κ := rfl
@[simp, grind =] theorem mem_pcmUnitConstraintSet_iff {h : ℕ}
    {pMin pMax rampB pPrev socInit κ : ℝ} {p : EuclideanSpace ℝ (Fin h)} :
    p ∈ pcmUnitConstraintSet h pMin pMax rampB pPrev socInit κ ↔
      p ∈ pgmConstraintSet h pMin pMax rampB pPrev ∧
        ∀ m : Fin (h + 1), 0 ≤ socRollout socInit κ p m ∧
          socRollout socInit κ p m ≤ 1 := Iff.rfl

/-- Joint `(pB, soc)` elimination equivalence showing that eliminating the equality-constrained
state-of-charge sequence `soc` yields exact membership in `pcmConstraintSet`. -/
theorem mem_pcmConstraintSet_iff_exists_soc {h : ℕ}
    {pMin pMax rampB pPrev socInit socMin socMax κ : ℝ} {pB : EuclideanSpace ℝ (Fin h)} :
    (∃ soc : Fin (h + 1) → ℝ,
      soc 0 = socInit ∧ (∀ k : Fin h, soc k.succ = soc k.castSucc - κ * pB.ofLp k) ∧
      pB ∈ pgmConstraintSet h pMin pMax rampB pPrev ∧
      ∀ m : Fin (h + 1), socMin ≤ soc m ∧ soc m ≤ socMax) ↔
      pB ∈ pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ := by
  refine ⟨?_, fun hpB ↦ ?_⟩
  · rintro ⟨soc, h0, hstep, hpgm, hbounds⟩
    have hEq := soc_eq_socRollout_iff.mp ⟨h0, hstep⟩
    rw [hEq] at hbounds
    exact ⟨hpgm, hbounds⟩
  · exact ⟨socRollout socInit κ pB, socRollout_zero socInit κ pB,
      fun k ↦ socRollout_succ socInit κ pB k, hpB.1, hpB.2⟩

/-- Every `pcmConstraintSet` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_pcmConstraintSet (h : ℕ)
    (pMin pMax rampB pPrev socInit socMin socMax κ : ℝ) :
    TauCeti.IsConvexPolyhedron
      (pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ) := by
  let g : Fin (h + 1) ⊕ Fin (h + 1) → (EuclideanSpace ℝ (Fin h) →ᴬ[ℝ] ℝ)
    | Sum.inl m => ContinuousAffineMap.const ℝ _ socMin - socRolloutAffine socInit κ m
    | Sum.inr m => socRolloutAffine socInit κ m - ContinuousAffineMap.const ℝ _ socMax
  have hEq : pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ =
      pgmConstraintSet h pMin pMax rampB pPrev ∩ {p | ∀ idx, g idx p ≤ 0} := by
    ext p
    rw [mem_pcmConstraintSet_iff, Set.mem_inter_iff]
    refine and_congr_right fun _ ↦ ?_
    simp only [Set.mem_ofPred_eq, Sum.forall, g, ContinuousAffineMap.sub_apply,
      ContinuousAffineMap.coe_const, Function.const_apply, socRolloutAffine_apply, sub_nonpos,
      forall_and]
  rw [hEq]
  exact (isConvexPolyhedron_pgmConstraintSet h pMin pMax rampB pPrev).inter
    (TauCeti.isConvexPolyhedron_setOf_forall g)

/-- Every `pcmUnitConstraintSet` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_pcmUnitConstraintSet (h : ℕ)
    (pMin pMax rampB pPrev socInit κ : ℝ) :
    TauCeti.IsConvexPolyhedron (pcmUnitConstraintSet h pMin pMax rampB pPrev socInit κ) :=
  isConvexPolyhedron_pcmConstraintSet h pMin pMax rampB pPrev socInit 0 1 κ
/-- Convexity of `pcmConstraintSet`. -/
theorem convex_pcmConstraintSet (h : ℕ) (pMin pMax rampB pPrev socInit socMin socMax κ : ℝ) :
    Convex ℝ (pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ) :=
  (isConvexPolyhedron_pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ).convex
/-- Topological closedness of `pcmConstraintSet`. -/
theorem isClosed_pcmConstraintSet (h : ℕ) (pMin pMax rampB pPrev socInit socMin socMax κ : ℝ) :
    IsClosed (pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ) :=
  (isConvexPolyhedron_pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ).isClosed
/-- Compactness of `pcmConstraintSet`. -/
theorem isCompact_pcmConstraintSet (h : ℕ) (pMin pMax rampB pPrev socInit socMin socMax κ : ℝ) :
    IsCompact (pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ) :=
  (isCompact_pgmConstraintSet h pMin pMax rampB pPrev).of_isClosed_subset
    (isClosed_pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ)
    fun _ hp ↦ hp.1

/-- Zero-power inhabitation witness for `pcmConstraintSet`. -/
theorem zero_mem_pcmConstraintSet {h : ℕ}
    {pMin pMax rampB pPrev socInit socMin socMax κ : ℝ}
    (hlo : pMin ≤ 0) (hhi : 0 ≤ pMax) (hinit : |pPrev| ≤ rampB) (hramp : 0 ≤ rampB)
    (hsocLo : socMin ≤ socInit) (hsocHi : socInit ≤ socMax) :
    (0 : EuclideanSpace ℝ (Fin h)) ∈
      pcmConstraintSet h pMin pMax rampB pPrev socInit socMin socMax κ := by
  rw [mem_pcmConstraintSet_iff]
  have h0 : (0 : EuclideanSpace ℝ (Fin h)) = (0 : ℝ) • oneVec h := (zero_smul ℝ (oneVec h)).symm
  refine ⟨?_, fun m ↦ ?_⟩
  · rw [h0]
    exact const_mem_pgmConstraintSet hlo hhi (by simpa using hinit) hramp
  · simp [socRollout_def, hsocLo, hsocHi]

/-! ### Quadratic centralized MPC and nodal Hilbert-projection primal solvers -/

/-- Quadratic PGM generator stage cost `(β / 2) * ‖p - pRated‖ ^ 2`. -/
noncomputable def pgmQuadCost {h : ℕ} (β : ℝ) (pRated p : EuclideanSpace ℝ (Fin h)) : ℝ :=
  (β / 2) * ‖p - pRated‖ ^ 2
theorem pgmQuadCost_def {h : ℕ} (β : ℝ) (pRated p : EuclideanSpace ℝ (Fin h)) :
    pgmQuadCost β pRated p = (β / 2) * ‖p - pRated‖ ^ 2 := rfl
@[simp, grind =] theorem pgmQuadCost_apply {h : ℕ} (β : ℝ)
    (pRated p : EuclideanSpace ℝ (Fin h)) :
    pgmQuadCost β pRated p = (β / 2) * ‖p - pRated‖ ^ 2 := rfl

/-- Quadratic PCM battery degradation-heuristic cost `(γ / 2) * ‖p‖ ^ 2`. -/
noncomputable def pcmQuadCost {h : ℕ} (γ : ℝ) (p : EuclideanSpace ℝ (Fin h)) : ℝ :=
  (γ / 2) * ‖p‖ ^ 2
theorem pcmQuadCost_def {h : ℕ} (γ : ℝ) (p : EuclideanSpace ℝ (Fin h)) :
    pcmQuadCost γ p = (γ / 2) * ‖p‖ ^ 2 := rfl
@[simp, grind =] theorem pcmQuadCost_apply {h : ℕ} (γ : ℝ) (p : EuclideanSpace ℝ (Fin h)) :
    pcmQuadCost γ p = (γ / 2) * ‖p‖ ^ 2 := rfl

/-- Total quadratic centralized MPC objective combining generator tracking and battery usage
penalties. -/
noncomputable def quadMPCObjective {nG nB h : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h))
    (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h)) : ℝ :=
  mpcObjective (fun i ↦ pgmQuadCost (β i) (pRated i)) (fun j ↦ pcmQuadCost (γ j)) pG pB
theorem quadMPCObjective_def {nG nB h : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h))
    (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h)) :
    quadMPCObjective β γ pRated pG pB =
      mpcObjective (fun i ↦ pgmQuadCost (β i) (pRated i)) (fun j ↦ pcmQuadCost (γ j)) pG pB := rfl
@[simp, grind =] theorem quadMPCObjective_apply {nG nB h : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h))
    (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h)) :
    quadMPCObjective β γ pRated pG pB =
      (∑ i, (β i / 2) * ‖pG i - pRated i‖ ^ 2) + (∑ j, (γ j / 2) * ‖pB j‖ ^ 2) := rfl

/-- Strong-convexity quadratic gap lower bound at any minimizer `zOpt` of `quadMPCObjective` on
a convex feasible set `mpcFeasibleSet xG xB pF`. -/
theorem sum_norm_sub_sq_le_quadMPCObjective_sub {nG nB h : ℕ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))}
    {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    (hxG : ∀ i, Convex ℝ (xG i)) (hxB : ∀ j, Convex ℝ (xB j))
    (pF : ℝ) {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hγ : ∀ j, 0 ≤ γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h))
    {zOpt z : (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h))}
    (hzOptMem : zOpt ∈ mpcFeasibleSet xG xB pF)
    (hzOptMin : IsMinOn (fun w ↦ quadMPCObjective β γ pRated w.1 w.2)
      (mpcFeasibleSet xG xB pF) zOpt)
    (hzMem : z ∈ mpcFeasibleSet xG xB pF) :
    (∑ i, (β i / 2) * ‖z.1 i - zOpt.1 i‖ ^ 2) +
        (∑ j, (γ j / 2) * ‖z.2 j - zOpt.2 j‖ ^ 2) ≤
      quadMPCObjective β γ pRated z.1 z.2 - quadMPCObjective β γ pRated zOpt.1 zOpt.2 := by
  let D : ℝ := (∑ i, β i * inner ℝ (zOpt.1 i - pRated i) (z.1 i - zOpt.1 i)) +
    (∑ j, γ j * inner ℝ (zOpt.2 j) (z.2 j - zOpt.2 j))
  let Q : ℝ := (∑ i, (β i / 2) * ‖z.1 i - zOpt.1 i‖ ^ 2) +
    (∑ j, (γ j / 2) * ‖z.2 j - zOpt.2 j‖ ^ 2)
  have hQ0 : 0 ≤ Q := add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hβ i) zero_le_two) (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hγ j) zero_le_two) (sq_nonneg _))
  let w : ℝ → (Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h)) :=
    fun t ↦ (1 - t) • zOpt + t • z
  have hquad : ∀ t : ℝ,
      quadMPCObjective β γ pRated (w t).1 (w t).2 =
        quadMPCObjective β γ pRated zOpt.1 zOpt.2 + t * D + t ^ 2 * Q := by
    intro t
    have hG : ∀ i : Fin nG, (β i / 2) * ‖(w t).1 i - pRated i‖ ^ 2 =
        (β i / 2) * ‖zOpt.1 i - pRated i‖ ^ 2 +
          t * (β i * inner ℝ (zOpt.1 i - pRated i) (z.1 i - zOpt.1 i)) +
          t ^ 2 * ((β i / 2) * ‖z.1 i - zOpt.1 i‖ ^ 2) := by
      intro i
      have hdiff : (w t).1 i - pRated i = (zOpt.1 i - pRated i) + t • (z.1 i - zOpt.1 i) := by
        simp only [w, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      ring
    have hB : ∀ j : Fin nB, (γ j / 2) * ‖(w t).2 j‖ ^ 2 =
        (γ j / 2) * ‖zOpt.2 j‖ ^ 2 +
          t * (γ j * inner ℝ (zOpt.2 j) (z.2 j - zOpt.2 j)) +
          t ^ 2 * ((γ j / 2) * ‖z.2 j - zOpt.2 j‖ ^ 2) := by
      intro j
      have hdiff : (w t).2 j = zOpt.2 j + t • (z.2 j - zOpt.2 j) := by
        simp only [w, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      ring
    simp only [quadMPCObjective_apply, hG, hB, Finset.sum_add_distrib, ← Finset.mul_sum, D, Q]
    ring
  have hw1 : w 1 = z := by simp [w]
  have hAt1 : quadMPCObjective β γ pRated z.1 z.2 =
      quadMPCObjective β γ pRated zOpt.1 zOpt.2 + D + Q := by
    have h := hquad 1
    rw [hw1] at h
    linarith
  have hD0 : 0 ≤ D := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t : ℝ := min 1 (ε / (Q + 1))
    have ht0 : 0 < t := lt_min one_pos (div_pos hε (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hwMem : w t ∈ mpcFeasibleSet xG xB pF :=
      (convex_mpcFeasibleSet hxG hxB pF) hzOptMem hzMem (sub_nonneg.mpr ht1) ht0.le
        (sub_add_cancel 1 t)
    have hmin : quadMPCObjective β γ pRated zOpt.1 zOpt.2 ≤
        quadMPCObjective β γ pRated (w t).1 (w t).2 := hzOptMin hwMem
    rw [hquad t] at hmin
    have hDtQ : 0 ≤ D + t * Q := by nlinarith
    have htQ : t * Q ≤ ε := by
      calc t * Q ≤ (ε / (Q + 1)) * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ0
        _ ≤ (ε / (Q + 1)) * (Q + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)
    linarith
  linarith

/-- Existence and uniqueness of the centralized quadratic MPC optimizer on any nonempty closed
convex feasible set with positive weights `β i > 0` and `γ j > 0`. -/
theorem existsUnique_isMinOn_quadMPCObjective {nG nB h : ℕ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    (pF : ℝ) (hFeas : (mpcFeasibleSet xG xB pF).Nonempty)
    (hxGcl : ∀ i, IsClosed (xG i)) (hxGcvx : ∀ i, Convex ℝ (xG i))
    (hxBcl : ∀ j, IsClosed (xB j)) (hxBcvx : ∀ j, Convex ℝ (xB j))
    {β : Fin nG → ℝ} {γ : Fin nB → ℝ} (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) :
    ∃! zOpt, zOpt ∈ mpcFeasibleSet xG xB pF ∧
      IsMinOn (fun w ↦ quadMPCObjective β γ pRated w.1 w.2) (mpcFeasibleSet xG xB pF) zOpt := by
  obtain ⟨z₀, hz₀⟩ := hFeas
  let M : ℝ := quadMPCObjective β γ pRated z₀.1 z₀.2
  let B : Set ((Fin nG → EuclideanSpace ℝ (Fin h)) × (Fin nB → EuclideanSpace ℝ (Fin h))) :=
    (Set.pi Set.univ fun i ↦ Metric.closedBall (pRated i) (Real.sqrt (2 * M / β i))) ×ˢ
      (Set.pi Set.univ fun j ↦ Metric.closedBall 0 (Real.sqrt (2 * M / γ j)))
  have hMemB : ∀ z, quadMPCObjective β γ pRated z.1 z.2 ≤ M → z ∈ B := by
    intro z hz
    refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hGsum := Finset.single_le_sum (f := fun i' ↦ (β i' / 2) * ‖z.1 i' - pRated i'‖ ^ 2)
        (fun i' _ ↦ mul_nonneg (div_nonneg (hβ i').le zero_le_two) (sq_nonneg _))
        (Finset.mem_univ i)
      have hBnonneg : 0 ≤ ∑ j', (γ j' / 2) * ‖z.2 j'‖ ^ 2 :=
        Finset.sum_nonneg fun j' _ ↦ mul_nonneg (div_nonneg (hγ j').le zero_le_two) (sq_nonneg _)
      have hle : (β i / 2) * ‖z.1 i - pRated i‖ ^ 2 ≤ M := by
        rw [quadMPCObjective_apply] at hz; linarith
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (hβ i)).mpr (by linarith))
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hBsum := Finset.single_le_sum (f := fun j' ↦ (γ j' / 2) * ‖z.2 j'‖ ^ 2)
        (fun j' _ ↦ mul_nonneg (div_nonneg (hγ j').le zero_le_two) (sq_nonneg _))
        (Finset.mem_univ j)
      have hGnonneg : 0 ≤ ∑ i', (β i' / 2) * ‖z.1 i' - pRated i'‖ ^ 2 :=
        Finset.sum_nonneg fun i' _ ↦ mul_nonneg (div_nonneg (hβ i').le zero_le_two) (sq_nonneg _)
      have hle : (γ j / 2) * ‖z.2 j‖ ^ 2 ≤ M := by
        rw [quadMPCObjective_apply] at hz; linarith
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (hγ j)).mpr (by linarith))
  let K := B ∩ mpcFeasibleSet xG xB pF
  have hKcompact : IsCompact K :=
    ((isCompact_univ_pi fun i ↦ isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun j ↦ isCompact_closedBall _ _)).inter_right
      (isClosed_mpcFeasibleSet hxGcl hxBcl pF)
  have hCont : Continuous (fun w : (Fin nG → EuclideanSpace ℝ (Fin h)) ×
      (Fin nB → EuclideanSpace ℝ (Fin h)) ↦ quadMPCObjective β γ pRated w.1 w.2) := by
    have heq : (fun w : (Fin nG → EuclideanSpace ℝ (Fin h)) ×
          (Fin nB → EuclideanSpace ℝ (Fin h)) ↦ quadMPCObjective β γ pRated w.1 w.2) =
        fun w ↦ (∑ i, (β i / 2) * ‖w.1 i - pRated i‖ ^ 2) + (∑ j, (γ j / 2) * ‖w.2 j‖ ^ 2) :=
      funext fun w ↦ quadMPCObjective_apply _ _ _ _ _
    rw [heq]; fun_prop
  obtain ⟨zOpt, hzOptK, hzOptKMin⟩ :=
    hKcompact.exists_isMinOn ⟨z₀, hMemB z₀ le_rfl, hz₀⟩ hCont.continuousOn
  have hzOptMin : IsMinOn (fun w ↦ quadMPCObjective β γ pRated w.1 w.2)
      (mpcFeasibleSet xG xB pF) zOpt := by
    intro z hz
    by_cases hzM : quadMPCObjective β γ pRated z.1 z.2 ≤ M
    · exact hzOptKMin ⟨hMemB z hzM, hz⟩
    · exact le_trans (hzOptKMin ⟨hMemB z₀ le_rfl, hz₀⟩) (lt_of_not_ge hzM).le
  refine ⟨zOpt, ⟨hzOptK.2, hzOptMin⟩, fun z ⟨hzMem, hzMin⟩ ↦ ?_⟩
  have hgap := sum_norm_sub_sq_le_quadMPCObjective_sub hxGcvx hxBcvx pF (fun i ↦ (hβ i).le)
    (fun j ↦ (hγ j).le) pRated hzOptK.2 hzOptMin hzMem
  have hle0 : quadMPCObjective β γ pRated z.1 z.2 - quadMPCObjective β γ pRated zOpt.1 zOpt.2 ≤ 0 :=
    sub_nonpos.mpr (hzMin hzOptK.2)
  have hG0 : (∑ i, (β i / 2) * ‖z.1 i - zOpt.1 i‖ ^ 2) = 0 := by
    have h2 : 0 ≤ ∑ j, (γ j / 2) * ‖z.2 j - zOpt.2 j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hγ j).le zero_le_two) (sq_nonneg _)
    have h1 : 0 ≤ ∑ i, (β i / 2) * ‖z.1 i - zOpt.1 i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hβ i).le zero_le_two) (sq_nonneg _)
    linarith
  have hB0 : (∑ j, (γ j / 2) * ‖z.2 j - zOpt.2 j‖ ^ 2) = 0 := by
    have h2 : 0 ≤ ∑ j, (γ j / 2) * ‖z.2 j - zOpt.2 j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hγ j).le zero_le_two) (sq_nonneg _)
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (hβ i).le zero_le_two) (sq_nonneg _)] at hG0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (div_nonneg (hγ j).le zero_le_two) (sq_nonneg _)] at hB0
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · have hi := mul_eq_zero.mp (hG0 i (Finset.mem_univ i))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (hi.resolve_left (div_ne_zero (hβ i).ne' two_ne_zero))))
  · have hj := mul_eq_zero.mp (hB0 j (Finset.mem_univ j))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (hj.resolve_left (div_ne_zero (hγ j).ne' two_ne_zero))))

/-- Completion-of-squares identity for the nodal PGM subproblem objective. -/
theorem pgmQuadCost_add_inner_eq {h : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (pRated p lam : EuclideanSpace ℝ (Fin h)) :
    pgmQuadCost β pRated p + inner ℝ lam p =
      (β / 2) * ‖p - (pRated - β⁻¹ • lam)‖ ^ 2 +
        inner ℝ lam pRated - (1 / (2 * β)) * ‖lam‖ ^ 2 := by
  have hsub : p - (pRated - β⁻¹ • lam) = (p - pRated) + β⁻¹ • lam := by abel
  rw [pgmQuadCost_apply, hsub, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : inner ℝ (p - pRated) lam = inner ℝ lam p - inner ℝ lam pRated := by
    rw [real_inner_comm, inner_sub_right]
  rw [hinner]; field_simp; ring

/-- Completion-of-squares identity for the nodal PCM subproblem objective. -/
theorem pcmQuadCost_add_inner_eq {h : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (p lam : EuclideanSpace ℝ (Fin h)) :
    pcmQuadCost γ p + inner ℝ lam p =
      (γ / 2) * ‖p - (-γ⁻¹ • lam)‖ ^ 2 - (1 / (2 * γ)) * ‖lam‖ ^ 2 := by
  simpa [pgmQuadCost_apply, pcmQuadCost_apply, zero_sub, inner_zero_right] using
    pgmQuadCost_add_inner_eq hγ 0 p lam

/-- Closed-form Hilbert metric projection minimizer for the PGM node subproblem at dual
multiplier `lam`. -/
noncomputable def pgmNodeMinimizer {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    (β : ℝ) (pRated lam : EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  GameTheory.hilbertProjection X hXne hXcl.isComplete hXcvx (pRated - β⁻¹ • lam)
theorem pgmNodeMinimizer_def {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    (β : ℝ) (pRated lam : EuclideanSpace ℝ (Fin h)) :
    pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam =
      GameTheory.hilbertProjection X hXne hXcl.isComplete hXcvx (pRated - β⁻¹ • lam) := rfl
/-- Closed-form Hilbert metric projection minimizer for the PCM node subproblem at dual
multiplier `lam`. -/
noncomputable def pcmNodeMinimizer {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    (γ : ℝ) (lam : EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  GameTheory.hilbertProjection X hXne hXcl.isComplete hXcvx (-γ⁻¹ • lam)
theorem pcmNodeMinimizer_def {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    (γ : ℝ) (lam : EuclideanSpace ℝ (Fin h)) :
    pcmNodeMinimizer X hXne hXcl hXcvx γ lam =
      GameTheory.hilbertProjection X hXne hXcl.isComplete hXcvx (-γ⁻¹ • lam) := rfl
/-- `pcmNodeMinimizer` equals `pgmNodeMinimizer` with zero rated setpoint `pRated = 0`. -/
theorem pcmNodeMinimizer_eq_pgmNodeMinimizer_zero {h : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin h))) (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXcvx : Convex ℝ X) (γ : ℝ) (lam : EuclideanSpace ℝ (Fin h)) :
    pcmNodeMinimizer X hXne hXcl hXcvx γ lam = pgmNodeMinimizer X hXne hXcl hXcvx γ 0 lam := by
  simp [pcmNodeMinimizer_def, pgmNodeMinimizer_def]
/-- Feasibility of `pgmNodeMinimizer` in `X`. -/
theorem pgmNodeMinimizer_mem {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    (β : ℝ) (pRated lam : EuclideanSpace ℝ (Fin h)) :
    pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam ∈ X :=
  GameTheory.hilbertProjection_mem X hXne hXcl.isComplete hXcvx _
/-- Feasibility of `pcmNodeMinimizer` in `X`. -/
theorem pcmNodeMinimizer_mem {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    (γ : ℝ) (lam : EuclideanSpace ℝ (Fin h)) :
    pcmNodeMinimizer X hXne hXcl hXcvx γ lam ∈ X :=
  GameTheory.hilbertProjection_mem X hXne hXcl.isComplete hXcvx _

/-- Strong-convexity quadratic gap for `pgmNodeMinimizer` on `X`. -/
theorem pgmQuadCost_add_inner_strongConvex_gap {h : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin h))} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXcvx : Convex ℝ X) {β : ℝ} (hβ : 0 < β) (pRated lam : EuclideanSpace ℝ (Fin h))
    {p : EuclideanSpace ℝ (Fin h)} (hp : p ∈ X) :
    (β / 2) * ‖p - pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam‖ ^ 2 ≤
      (pgmQuadCost β pRated p + inner ℝ lam p) -
        (pgmQuadCost β pRated (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam) +
          inner ℝ lam (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam)) := by
  let z : EuclideanSpace ℝ (Fin h) := pRated - β⁻¹ • lam
  let pStar := pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam
  have hvi := GameTheory.inner_hilbertProjection_le_zero hXne hXcl.isComplete hXcvx z hp
  change inner ℝ (z - pStar) (p - pStar) ≤ 0 at hvi
  have hinner : 0 ≤ inner ℝ (pStar - z) (p - pStar) := by
    have hneg : pStar - z = -(z - pStar) := by abel
    rw [hneg, inner_neg_left]; linarith
  have hsq : ‖p - z‖ ^ 2 = ‖pStar - z‖ ^ 2 + 2 * inner ℝ (pStar - z) (p - pStar) +
      ‖p - pStar‖ ^ 2 := by
    have hsplit : p - z = (pStar - z) + (p - pStar) := by abel
    rw [hsplit, norm_add_sq_real]
  have hp_eq := pgmQuadCost_add_inner_eq hβ.ne' pRated p lam
  have hstar_eq := pgmQuadCost_add_inner_eq hβ.ne' pRated pStar lam
  dsimp only [pStar, z] at hinner hsq hp_eq hstar_eq ⊢
  rw [hp_eq, hstar_eq, hsq]
  have hmul : 0 ≤ β * inner ℝ (pStar - z) (p - pStar) := mul_nonneg hβ.le hinner
  dsimp only [pStar, z] at hmul
  linarith

/-- Strong-convexity quadratic gap for `pcmNodeMinimizer` on `X`. -/
theorem pcmQuadCost_add_inner_strongConvex_gap {h : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin h))} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXcvx : Convex ℝ X) {γ : ℝ} (hγ : 0 < γ) (lam : EuclideanSpace ℝ (Fin h))
    {p : EuclideanSpace ℝ (Fin h)} (hp : p ∈ X) :
    (γ / 2) * ‖p - pcmNodeMinimizer X hXne hXcl hXcvx γ lam‖ ^ 2 ≤
      (pcmQuadCost γ p + inner ℝ lam p) -
        (pcmQuadCost γ (pcmNodeMinimizer X hXne hXcl hXcvx γ lam) +
          inner ℝ lam (pcmNodeMinimizer X hXne hXcl hXcvx γ lam)) := by
  simpa [pcmNodeMinimizer_eq_pgmNodeMinimizer_zero, pgmQuadCost_apply, pcmQuadCost_apply] using
    pgmQuadCost_add_inner_strongConvex_gap hXne hXcl hXcvx hγ 0 lam hp

/-- Optimality of `pgmNodeMinimizer` for the PGM local Lagrangian subproblem. -/
theorem isMinOn_pgmNodeMinimizer {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {β : ℝ} (hβ : 0 < β) (pRated lam : EuclideanSpace ℝ (Fin h)) :
    IsMinOn (fun p ↦ pgmQuadCost β pRated p + inner ℝ lam p) X
      (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam) := by
  intro p hp
  have hgap := pgmQuadCost_add_inner_strongConvex_gap hXne hXcl hXcvx hβ pRated lam hp
  have hnonneg : 0 ≤ (β / 2) * ‖p - pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam‖ ^ 2 :=
    mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _)
  change pgmQuadCost β pRated (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam) +
      inner ℝ lam (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam) ≤
    pgmQuadCost β pRated p + inner ℝ lam p
  linarith

/-- Uniqueness of `pgmNodeMinimizer` among constrained minimizers of the PGM subproblem. -/
theorem eq_pgmNodeMinimizer_of_isMinOn {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {β : ℝ} (hβ : 0 < β) {pRated lam pStar : EuclideanSpace ℝ (Fin h)} (hpMem : pStar ∈ X)
    (hpMin : IsMinOn (fun p ↦ pgmQuadCost β pRated p + inner ℝ lam p) X pStar) :
    pStar = pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam := by
  have hgap := pgmQuadCost_add_inner_strongConvex_gap hXne hXcl hXcvx hβ pRated lam hpMem
  have hle : pgmQuadCost β pRated pStar + inner ℝ lam pStar ≤
      pgmQuadCost β pRated (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam) +
        inner ℝ lam (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam) :=
    hpMin (pgmNodeMinimizer_mem X hXne hXcl hXcvx β pRated lam)
  have hnonneg :
      0 ≤ (β / 2) * ‖pStar - pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam‖ ^ 2 :=
    mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _)
  have hzero : (β / 2) * ‖pStar - pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam‖ ^ 2 = 0 := by
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hzero).resolve_left (div_ne_zero hβ.ne' two_ne_zero))))

/-- Exact characterization of PGM subproblem minimizers as `pgmNodeMinimizer`. -/
theorem eq_pgmNodeMinimizer_iff {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {β : ℝ} (hβ : 0 < β) {pRated lam pStar : EuclideanSpace ℝ (Fin h)} :
    (pStar ∈ X ∧ IsMinOn (fun p ↦ pgmQuadCost β pRated p + inner ℝ lam p) X pStar) ↔
      pStar = pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam := by
  refine ⟨fun ⟨hm, hmin⟩ ↦ eq_pgmNodeMinimizer_of_isMinOn hXne hXcl hXcvx hβ hm hmin, ?_⟩
  rintro rfl
  exact ⟨pgmNodeMinimizer_mem X hXne hXcl hXcvx β pRated lam,
    isMinOn_pgmNodeMinimizer hXne hXcl hXcvx hβ pRated lam⟩

/-- Unique existence of the PGM node subproblem minimizer. -/
theorem existsUnique_pgmNodeMinimizer {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {β : ℝ} (hβ : 0 < β) (pRated lam : EuclideanSpace ℝ (Fin h)) :
    ∃! pStar, pStar ∈ X ∧ IsMinOn (fun p ↦ pgmQuadCost β pRated p + inner ℝ lam p) X pStar :=
  ⟨pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam,
    ⟨pgmNodeMinimizer_mem X hXne hXcl hXcvx β pRated lam,
      isMinOn_pgmNodeMinimizer hXne hXcl hXcvx hβ pRated lam⟩,
    fun _ h ↦ (eq_pgmNodeMinimizer_iff hXne hXcl hXcvx hβ).mp h⟩
/-- Optimality of `pcmNodeMinimizer` for the PCM local Lagrangian subproblem. -/
theorem isMinOn_pcmNodeMinimizer {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {γ : ℝ} (hγ : 0 < γ) (lam : EuclideanSpace ℝ (Fin h)) :
    IsMinOn (fun p ↦ pcmQuadCost γ p + inner ℝ lam p) X
      (pcmNodeMinimizer X hXne hXcl hXcvx γ lam) := by
  simpa [pcmNodeMinimizer_eq_pgmNodeMinimizer_zero, pgmQuadCost_apply, pcmQuadCost_apply] using
    isMinOn_pgmNodeMinimizer hXne hXcl hXcvx hγ 0 lam
/-- Uniqueness of `pcmNodeMinimizer` among constrained minimizers of the PCM subproblem. -/
theorem eq_pcmNodeMinimizer_of_isMinOn {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {γ : ℝ} (hγ : 0 < γ) {lam pStar : EuclideanSpace ℝ (Fin h)} (hpMem : pStar ∈ X)
    (hpMin : IsMinOn (fun p ↦ pcmQuadCost γ p + inner ℝ lam p) X pStar) :
    pStar = pcmNodeMinimizer X hXne hXcl hXcvx γ lam := by
  rw [pcmNodeMinimizer_eq_pgmNodeMinimizer_zero]
  exact eq_pgmNodeMinimizer_of_isMinOn hXne hXcl hXcvx hγ hpMem
    (by simpa [pgmQuadCost_apply, pcmQuadCost_apply] using hpMin)
/-- Exact characterization of PCM subproblem minimizers as `pcmNodeMinimizer`. -/
theorem eq_pcmNodeMinimizer_iff {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {γ : ℝ} (hγ : 0 < γ) {lam pStar : EuclideanSpace ℝ (Fin h)} :
    (pStar ∈ X ∧ IsMinOn (fun p ↦ pcmQuadCost γ p + inner ℝ lam p) X pStar) ↔
      pStar = pcmNodeMinimizer X hXne hXcl hXcvx γ lam := by
  refine ⟨fun ⟨hm, hmin⟩ ↦ eq_pcmNodeMinimizer_of_isMinOn hXne hXcl hXcvx hγ hm hmin, ?_⟩
  rintro rfl
  exact ⟨pcmNodeMinimizer_mem X hXne hXcl hXcvx γ lam,
    isMinOn_pcmNodeMinimizer hXne hXcl hXcvx hγ lam⟩
/-- Unique existence of the PCM node subproblem minimizer. -/
theorem existsUnique_pcmNodeMinimizer {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {γ : ℝ} (hγ : 0 < γ) (lam : EuclideanSpace ℝ (Fin h)) :
    ∃! pStar, pStar ∈ X ∧ IsMinOn (fun p ↦ pcmQuadCost γ p + inner ℝ lam p) X pStar :=
  ⟨pcmNodeMinimizer X hXne hXcl hXcvx γ lam,
    ⟨pcmNodeMinimizer_mem X hXne hXcl hXcvx γ lam,
      isMinOn_pcmNodeMinimizer hXne hXcl hXcvx hγ lam⟩,
    fun _ h ↦ (eq_pcmNodeMinimizer_iff hXne hXcl hXcvx hγ).mp h⟩

/-- Variational inequality optimality condition for `pgmNodeMinimizer`. -/
theorem inner_pgmNodeMinimizer_nonneg {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {β : ℝ} (hβ : 0 < β) (pRated lam : EuclideanSpace ℝ (Fin h))
    {p : EuclideanSpace ℝ (Fin h)} (hp : p ∈ X) :
    0 ≤ inner ℝ (β • (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam - pRated) + lam)
      (p - pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam) := by
  let pStar := pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam
  have hvi := GameTheory.inner_hilbertProjection_le_zero hXne hXcl.isComplete hXcvx
    (pRated - β⁻¹ • lam) hp
  change inner ℝ ((pRated - β⁻¹ • lam) - pStar) (p - pStar) ≤ 0 at hvi
  have hscaled : β • ((pRated - β⁻¹ • lam) - pStar) = -(β • (pStar - pRated) + lam) := by
    rw [smul_sub, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]; abel
  have hmul : inner ℝ (β • ((pRated - β⁻¹ • lam) - pStar)) (p - pStar) ≤ 0 := by
    rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hβ.le hvi
  rw [hscaled, inner_neg_left, neg_nonpos] at hmul
  exact hmul
/-- Variational inequality optimality condition for `pcmNodeMinimizer`. -/
theorem inner_pcmNodeMinimizer_nonneg {h : ℕ} {X : Set (EuclideanSpace ℝ (Fin h))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {γ : ℝ} (hγ : 0 < γ) (lam : EuclideanSpace ℝ (Fin h))
    {p : EuclideanSpace ℝ (Fin h)} (hp : p ∈ X) :
    0 ≤ inner ℝ (γ • pcmNodeMinimizer X hXne hXcl hXcvx γ lam + lam)
      (p - pcmNodeMinimizer X hXne hXcl hXcvx γ lam) := by
  simpa [pcmNodeMinimizer_eq_pgmNodeMinimizer_zero] using
    inner_pgmNodeMinimizer_nonneg hXne hXcl hXcvx hγ 0 lam hp

/-- Cocoercivity (inverse strong monotonicity) of `pgmNodeMinimizer` with respect to the dual
multiplier `lam`. -/
theorem pgmNodeMinimizer_cocoercive {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {β : ℝ} (hβ : 0 < β) (pRated lam₁ lam₂ : EuclideanSpace ℝ (Fin h)) :
    β * ‖pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₁ -
        pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₂‖ ^ 2 ≤
      inner ℝ (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₁ -
        pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₂) (lam₂ - lam₁) := by
  have hfirm := GameTheory.norm_hilbertProjection_sub_sq_le_inner hXne hXcl.isComplete hXcvx
    (pRated - β⁻¹ • lam₁) (pRated - β⁻¹ • lam₂)
  change ‖pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₁ -
      pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₂‖ ^ 2 ≤
    inner ℝ ((pRated - β⁻¹ • lam₁) - (pRated - β⁻¹ • lam₂))
      (pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₁ -
        pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₂) at hfirm
  have hdiff : (pRated - β⁻¹ • lam₁) - (pRated - β⁻¹ • lam₂) = β⁻¹ • (lam₂ - lam₁) := by
    rw [smul_sub]; abel
  rw [hdiff, real_inner_smul_left] at hfirm
  rw [real_inner_comm] at hfirm
  have hmul := mul_le_mul_of_nonneg_left hfirm hβ.le
  rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at hmul
  exact hmul
/-- Cocoercivity (inverse strong monotonicity) of `pcmNodeMinimizer` with respect to the dual
multiplier `lam`. -/
theorem pcmNodeMinimizer_cocoercive {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {γ : ℝ} (hγ : 0 < γ) (lam₁ lam₂ : EuclideanSpace ℝ (Fin h)) :
    γ * ‖pcmNodeMinimizer X hXne hXcl hXcvx γ lam₁ -
        pcmNodeMinimizer X hXne hXcl hXcvx γ lam₂‖ ^ 2 ≤
      inner ℝ (pcmNodeMinimizer X hXne hXcl hXcvx γ lam₁ -
        pcmNodeMinimizer X hXne hXcl hXcvx γ lam₂) (lam₂ - lam₁) := by
  simpa [pcmNodeMinimizer_eq_pgmNodeMinimizer_zero] using
    pgmNodeMinimizer_cocoercive X hXne hXcl hXcvx hγ 0 lam₁ lam₂

/-- Global Lipschitz continuity of `pgmNodeMinimizer` in `lam` with constant `β⁻¹`. -/
theorem norm_pgmNodeMinimizer_sub_le {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {β : ℝ} (hβ : 0 < β) (pRated lam₁ lam₂ : EuclideanSpace ℝ (Fin h)) :
    ‖pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₁ -
        pgmNodeMinimizer X hXne hXcl hXcvx β pRated lam₂‖ ≤ β⁻¹ * ‖lam₁ - lam₂‖ := by
  have hlip := (GameTheory.lipschitzWith_one_hilbertProjection X hXne hXcl.isComplete
    hXcvx).dist_le_mul (pRated - β⁻¹ • lam₁) (pRated - β⁻¹ • lam₂)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  have hdiff : (pRated - β⁻¹ • lam₁) - (pRated - β⁻¹ • lam₂) = β⁻¹ • (lam₂ - lam₁) := by
    rw [smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), norm_sub_rev lam₂ lam₁] at hlip
  exact hlip
/-- Global Lipschitz continuity of `pcmNodeMinimizer` in `lam` with constant `γ⁻¹`. -/
theorem norm_pcmNodeMinimizer_sub_le {h : ℕ} (X : Set (EuclideanSpace ℝ (Fin h)))
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X)
    {γ : ℝ} (hγ : 0 < γ) (lam₁ lam₂ : EuclideanSpace ℝ (Fin h)) :
    ‖pcmNodeMinimizer X hXne hXcl hXcvx γ lam₁ -
        pcmNodeMinimizer X hXne hXcl hXcvx γ lam₂‖ ≤ γ⁻¹ * ‖lam₁ - lam₂‖ := by
  simpa [pcmNodeMinimizer_eq_pgmNodeMinimizer_zero] using
    norm_pgmNodeMinimizer_sub_le X hXne hXcl hXcvx hγ 0 lam₁ lam₂

end Papers.arxiv_2407_14917
