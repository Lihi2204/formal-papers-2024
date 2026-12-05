module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "ECCBO: An
   Inherently Safe Bayesian Optimization with Embedded Constraint Control for Real-Time
   Optimization", arXiv:2402.18415 (v1), https://arxiv.org/abs/2402.18415v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# ECCBO: Real-Time Optimization with Embedded Constraint Control

This module formalizes the mathematical optimization formulation, constraint-setpoint
reformulation, steady-state constraint violation calculus, and main zero-violation safety
theorem of Dinesh Krishnamoorthy, *ECCBO: An Inherently Safe Bayesian Optimization with
Embedded Constraint Control for Real-Time Optimization* (`arXiv:2402.18415v1`).

## Main declarations

- `Papers.arxiv_2402_18415.rtoFeasibleSet`,
  `Papers.arxiv_2402_18415.activeConstraints`,
  `Papers.arxiv_2402_18415.rtoOptimalValue`: steady-state real-time optimization (RTO)
  feasible region, active constraint index set, and optimal objective value (`\eqref{Eq:RTO}`).
- `Papers.arxiv_2402_18415.setpointBox`, `Papers.arxiv_2402_18415.setpointVector`,
  `Papers.arxiv_2402_18415.assembleDecisionVector`,
  `Papers.arxiv_2402_18415.eccboDecisionBox`,
  `Papers.arxiv_2402_18415.eccboEqualityFeasibleSet`: setpoint box constraints and reduced
  box-constrained Bayesian optimization search space (`\eqref{Eq:RTO2}`, `\eqref{Eq:RTO:BO}`).
- `Papers.arxiv_2402_18415.eccboEqualityFeasibleSet_subset_rtoFeasibleSet`,
  `Papers.arxiv_2402_18415.eccboEqualityFeasibleSet_eq_rtoFeasibleSet_of_le_zBar`,
  `Papers.arxiv_2402_18415.rtoOptimalValue_eq_eccboEqualityOptimalValue_of_le_zBar`,
  `Papers.arxiv_2402_18415.eccboReducedOptimalValue_eq_rtoOptimalValue`: feasibility
  preservation and exact reformulation equivalence when setpoint upper bounds cover the
  feasible constraint range.
- `Papers.arxiv_2402_18415.constraintViolation`,
  `Papers.arxiv_2402_18415.cumulativeViolation`: steady-state constraint violation
  $v_{i,t} = -[g_i(\mathbf{u}_t, \mathbf{d}_t)]^-$ and cumulative violation
  $\mathcal{V}_T = \sum_{i=1}^n \sum_{t=1}^T v_{i,t}$.
- `Papers.arxiv_2402_18415.PerfectConstraintControl`,
  `Papers.arxiv_2402_18415.AsymptoticSetpointTracking`,
  `Papers.arxiv_2402_18415.perfectConstraintControl_of_asymptotic`,
  `Papers.arxiv_2402_18415.IsAcquisitionMinimizer`: asymptotic and steady-state setpoint
  tracking (`Assumption 2`) and acquisition optimization
  (`\eqref{Eq:CGP}`).
- `Papers.arxiv_2402_18415.eccbo_zero_cumulative_violation`,
  `Papers.arxiv_2402_18415.eccbo_zero_cumulative_violation_of_minimizers`: main safety
  theorem (`Theorem 1`), establishing $\mathcal{V}_T = 0$ for any acquisition function.

## Source correspondence

- `ECCBO.tex:113-125` (`\eqref{Eq:RTO}`): `rtoFeasibleSet`, `activeConstraints`,
  `rtoOptimalValue`.
- `ECCBO.tex:134-145` (`\eqref{Eq:GPacq}`, `\eqref{Eq:CGP}`): `IsAcquisitionMinimizer`.
- `ECCBO.tex:171-199` (`\eqref{Eq:RTO2}`, `\eqref{Eq:RTO:BO}`): `setpointBox`,
  `setpointVector`, `assembleDecisionVector`, `eccboDecisionBox`,
  `eccboEqualityFeasibleSet`,
  `eccboEqualityFeasibleSet_eq_rtoFeasibleSet_of_le_zBar`,
  `eccboReducedOptimalValue_eq_rtoOptimalValue`.
- `ECCBO.tex:187-189`: `PerfectConstraintControl`,
  `AsymptoticSetpointTracking`, `perfectConstraintControl_of_asymptotic`.
- `ECCBO.tex:207`: `constraintViolation`, `cumulativeViolation`.
- `ECCBO.tex:218-223` (`Theorem 1`): `eccbo_step_violation_eq_zero`,
  `eccbo_zero_cumulative_violation`, `eccbo_zero_cumulative_violation_of_minimizers`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_18415

/-! ### Steady-State Real-Time Optimization Problem (`\eqref{Eq:RTO}`) -/

/-- The feasible set $\{u \in \mathcal{U} \mid \forall i, g_i(u, d) \ge 0\}$ of the
steady-state real-time optimization problem at disturbance $d$. -/
def rtoFeasibleSet {m n : ℕ} {D : Type*} (U : Set (Fin m → ℝ))
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (d : D) : Set (Fin m → ℝ) :=
  {u ∈ U | ∀ i : Fin n, 0 ≤ g i u d}

lemma rtoFeasibleSet_def {m n : ℕ} {D : Type*} (U : Set (Fin m → ℝ))
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (d : D) :
    rtoFeasibleSet U g d = {u ∈ U | ∀ i : Fin n, 0 ≤ g i u d} :=
  rfl

@[simp]
lemma mem_rtoFeasibleSet_iff {m n : ℕ} {D : Type*} {U : Set (Fin m → ℝ)}
    {g : Fin n → (Fin m → ℝ) → D → ℝ} {d : D} {u : Fin m → ℝ} :
    u ∈ rtoFeasibleSet U g d ↔ u ∈ U ∧ ∀ i : Fin n, 0 ≤ g i u d :=
  Iff.rfl

/-- The set of active constraints $\{i \in \{1, \dots, n\} \mid g_i(u, d) = 0\}$ at input $u$
and disturbance $d$ (`ECCBO.tex:123-125`). -/
def activeConstraints {m n : ℕ} {D : Type*}
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (u : Fin m → ℝ) (d : D) : Set (Fin n) :=
  {i : Fin n | g i u d = 0}

@[simp]
lemma mem_activeConstraints_iff {m n : ℕ} {D : Type*}
    {g : Fin n → (Fin m → ℝ) → D → ℝ} {u : Fin m → ℝ} {d : D} {i : Fin n} :
    i ∈ activeConstraints g u d ↔ g i u d = 0 :=
  Iff.rfl

/-- For a feasible point $u$, every non-active constraint $j \notin \mathbf{g}_{\mathbb{A}}$
is strictly positive: $g_j(u, d) > 0$ (`ECCBO.tex:125`). -/
lemma constraint_pos_of_not_mem_activeConstraints {m n : ℕ} {D : Type*}
    {U : Set (Fin m → ℝ)} {g : Fin n → (Fin m → ℝ) → D → ℝ} {d : D} {u : Fin m → ℝ}
    (hu : u ∈ rtoFeasibleSet U g d) {j : Fin n} (hj : j ∉ activeConstraints g u d) :
    0 < g j u d :=
  lt_of_le_of_ne ((mem_rtoFeasibleSet_iff.mp hu).2 j) (Ne.symm hj)

/-- The optimal objective value $\inf \{J(u, d) \mid u \in \mathcal{U},\, g(u, d) \ge 0\}$
of the steady-state real-time optimization problem at disturbance $d$. -/
noncomputable def rtoOptimalValue {m n : ℕ} {D : Type*} (U : Set (Fin m → ℝ))
    (J : (Fin m → ℝ) → D → ℝ) (g : Fin n → (Fin m → ℝ) → D → ℝ) (d : D) : ℝ :=
  sInf ((fun u ↦ J u d) '' rtoFeasibleSet U g d)

lemma rtoOptimalValue_def {m n : ℕ} {D : Type*} (U : Set (Fin m → ℝ))
    (J : (Fin m → ℝ) → D → ℝ) (g : Fin n → (Fin m → ℝ) → D → ℝ) (d : D) :
    rtoOptimalValue U J g d = sInf ((fun u ↦ J u d) '' rtoFeasibleSet U g d) :=
  rfl

/-! ### Equality-Constrained and Reduced Box-Constrained Reformulations (`\eqref{Eq:RTO2}`,
`\eqref{Eq:RTO:BO}`) -/

/-- The setpoint box $\mathcal{Z} = \prod_{i=1}^n [0, \bar{z}_i]$ for the $n$ embedded
constraint controllers. -/
def setpointBox {n : ℕ} (zBar : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i : Fin n ↦ Set.Icc (0 : ℝ) (zBar i))

lemma setpointBox_def {n : ℕ} (zBar : Fin n → ℝ) :
    setpointBox zBar = Set.pi Set.univ (fun i : Fin n ↦ Set.Icc (0 : ℝ) (zBar i)) :=
  rfl

@[simp]
lemma mem_setpointBox_iff {n : ℕ} {zBar z : Fin n → ℝ} :
    z ∈ setpointBox zBar ↔ ∀ i : Fin n, 0 ≤ z i ∧ z i ≤ zBar i := by
  simp [setpointBox, Pi.le_def, forall_and]

/-- Projection extracting the first $n$ coordinates $[z_1, \dots, z_n]^{\mathsf{T}}$ of a
reduced-space Bayesian optimization decision vector
$\mathbf{x} = [z_1, \dots, z_n, u_{n+1}, \dots, u_m]^{\mathsf{T}}$ when $n \le m$. -/
def setpointVector {m n : ℕ} (hn : n ≤ m) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩

@[simp]
lemma setpointVector_apply {m n : ℕ} (hn : n ≤ m) (x : Fin m → ℝ) (i : Fin n) :
    setpointVector hn x i = x ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ :=
  rfl

/-- Assemble a reduced-space Bayesian optimization decision vector
$\mathbf{x} = [z_1, \dots, z_n, u_{n+1}, \dots, u_m]^{\mathsf{T}} \in \mathbb{R}^m$ from
$n$ constraint setpoints $z \in \mathbb{R}^n$ and $m - n$ unconstrained degrees of freedom
$u_{\mathrm{free}} \in \mathbb{R}^{m - n}$ (`\eqref{Eq:RTO:BO}`). -/
def assembleDecisionVector {m n : ℕ} (z : Fin n → ℝ) (uFree : Fin (m - n) → ℝ) : Fin m → ℝ :=
  fun k ↦
    if hk : k.1 < n then z ⟨k.1, hk⟩
    else uFree ⟨k.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) (by omega)⟩

@[simp]
lemma assembleDecisionVector_lt {m n : ℕ} (z : Fin n → ℝ) (uFree : Fin (m - n) → ℝ)
    {k : Fin m} (hk : k.1 < n) :
    assembleDecisionVector z uFree k = z ⟨k.1, hk⟩ := by
  simp [assembleDecisionVector, hk]

@[simp]
lemma assembleDecisionVector_ge {m n : ℕ} (z : Fin n → ℝ) (uFree : Fin (m - n) → ℝ)
    {k : Fin m} (hk : n ≤ k.1) :
    assembleDecisionVector z uFree k =
      uFree ⟨k.1 - n, Nat.sub_lt_left_of_lt_add hk (by omega)⟩ := by
  simp [assembleDecisionVector, Nat.not_lt_of_le hk]

@[simp]
lemma setpointVector_assembleDecisionVector {m n : ℕ} (hn : n ≤ m)
    (z : Fin n → ℝ) (uFree : Fin (m - n) → ℝ) :
    setpointVector hn (assembleDecisionVector z uFree) = z := by
  ext i
  simp [setpointVector_apply, assembleDecisionVector_lt]

/-- The box-constrained search space
$\mathcal{X} = \mathcal{Z}_1 \times \dots \times \mathcal{Z}_n \times
\mathcal{U}_{n+1} \times \dots \times \mathcal{U}_m$
for the unconstrained Bayesian optimization layer in ECCBO. -/
def eccboDecisionBox {m n : ℕ} (U_box : Fin m → Set ℝ) (zBar : Fin n → ℝ) :
    Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun k : Fin m ↦
    if hk : k.1 < n then Set.Icc (0 : ℝ) (zBar ⟨k.1, hk⟩) else U_box k)

lemma eccboDecisionBox_def {m n : ℕ} (U_box : Fin m → Set ℝ) (zBar : Fin n → ℝ) :
    eccboDecisionBox U_box zBar = Set.pi Set.univ (fun k : Fin m ↦
      if hk : k.1 < n then Set.Icc (0 : ℝ) (zBar ⟨k.1, hk⟩) else U_box k) :=
  rfl

lemma mem_eccboDecisionBox_iff {m n : ℕ} {U_box : Fin m → Set ℝ}
    {zBar : Fin n → ℝ} {x : Fin m → ℝ} :
    x ∈ eccboDecisionBox U_box zBar ↔
      (∀ (k : Fin m) (hk : k.1 < n), 0 ≤ x k ∧ x k ≤ zBar ⟨k.1, hk⟩) ∧
      (∀ (k : Fin m), n ≤ k.1 → x k ∈ U_box k) := by
  simp only [eccboDecisionBox, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hk' := h k
      simpa [hk] using hk'
    · have hk' := h k
      simpa [Nat.not_lt_of_le hk] using hk'
  · rintro ⟨h1, h2⟩ k
    by_cases hk : k.1 < n
    · simpa [hk] using h1 k hk
    · simpa [hk] using h2 k (Nat.le_of_not_lt hk)

/-- Any action $\mathbf{x} \in \mathcal{X}$ has its setpoint subvector
$\mathbf{z} = [z_1, \dots, z_n]^{\mathsf{T}}$ inside $\mathcal{Z} = \prod_{i=1}^n [0, \bar{z}_i]$.
-/
lemma mem_setpointBox_setpointVector_of_mem_eccboDecisionBox {m n : ℕ} (hn : n ≤ m)
    {U_box : Fin m → Set ℝ} {zBar : Fin n → ℝ} {x : Fin m → ℝ}
    (hx : x ∈ eccboDecisionBox U_box zBar) :
    setpointVector hn x ∈ setpointBox zBar := by
  rw [mem_setpointBox_iff]
  intro i
  have hi : (⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ : Fin m).1 < n := i.2
  exact (mem_eccboDecisionBox_iff.mp hx).1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ hi

/-- The set of plant inputs $u \in \mathcal{U}$ realizable by some setpoint vector
$z \in \prod_{i=1}^n [0, \bar{z}_i]$ via $g_i(u, d) = z_i$ (`\eqref{Eq:RTO2}`). -/
def eccboEqualityFeasibleSet {m n : ℕ} {D : Type*} (U : Set (Fin m → ℝ))
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (zBar : Fin n → ℝ) (d : D) : Set (Fin m → ℝ) :=
  {u ∈ U | ∃ z ∈ setpointBox zBar, ∀ i : Fin n, g i u d = z i}

@[simp]
lemma mem_eccboEqualityFeasibleSet_iff {m n : ℕ} {D : Type*} {U : Set (Fin m → ℝ)}
    {g : Fin n → (Fin m → ℝ) → D → ℝ} {zBar : Fin n → ℝ} {d : D} {u : Fin m → ℝ} :
    u ∈ eccboEqualityFeasibleSet U g zBar d ↔
      u ∈ U ∧ ∃ z ∈ setpointBox zBar, ∀ i : Fin n, g i u d = z i :=
  Iff.rfl

/-- Every setpoint-realizable input $u \in \mathcal{U}$ with $g_i(u, d) = z_i \in [0, \bar{z}_i]$
satisfies $g_i(u, d) \ge 0$ and is therefore feasible for `\eqref{Eq:RTO}`. -/
theorem eccboEqualityFeasibleSet_subset_rtoFeasibleSet {m n : ℕ} {D : Type*}
    (U : Set (Fin m → ℝ)) (g : Fin n → (Fin m → ℝ) → D → ℝ) (zBar : Fin n → ℝ) (d : D) :
    eccboEqualityFeasibleSet U g zBar d ⊆ rtoFeasibleSet U g d := by
  intro u hu
  rcases mem_eccboEqualityFeasibleSet_iff.mp hu with ⟨huU, z, hzBox, hgz⟩
  refine mem_rtoFeasibleSet_iff.mpr ⟨huU, fun i ↦ ?_⟩
  rw [hgz i]
  exact ((mem_setpointBox_iff.mp hzBox) i).1

/-- When the setpoint upper bounds $\bar{z}_i$ dominate all feasible constraint values
$g_i(u, d)$ on `rtoFeasibleSet U g d`, the equality-constrained reformulation `\eqref{Eq:RTO2}`
has the exact same feasible set in $\mathcal{U}$ as `\eqref{Eq:RTO}`. -/
theorem eccboEqualityFeasibleSet_eq_rtoFeasibleSet_of_le_zBar {m n : ℕ} {D : Type*}
    (U : Set (Fin m → ℝ)) (g : Fin n → (Fin m → ℝ) → D → ℝ) (zBar : Fin n → ℝ) (d : D)
    (hBound : ∀ u ∈ rtoFeasibleSet U g d, ∀ i : Fin n, g i u d ≤ zBar i) :
    eccboEqualityFeasibleSet U g zBar d = rtoFeasibleSet U g d := by
  apply Set.Subset.antisymm (eccboEqualityFeasibleSet_subset_rtoFeasibleSet U g zBar d)
  intro u hu
  rcases mem_rtoFeasibleSet_iff.mp hu with ⟨huU, hnonneg⟩
  refine mem_eccboEqualityFeasibleSet_iff.mpr ⟨huU, fun i ↦ g i u d, ?_, fun _ ↦ rfl⟩
  rw [mem_setpointBox_iff]
  exact fun i ↦ ⟨hnonneg i, hBound u hu i⟩

/-- Weak duality / upper bound: the infimum of $J(\cdot, d)$ over setpoint-realizable inputs
is always at least the optimal value of `\eqref{Eq:RTO}`. -/
theorem rtoOptimalValue_le_eccboEqualityOptimalValue {m n : ℕ} {D : Type*}
    (U : Set (Fin m → ℝ)) (J : (Fin m → ℝ) → D → ℝ) (g : Fin n → (Fin m → ℝ) → D → ℝ)
    (zBar : Fin n → ℝ) (d : D)
    (hne : (eccboEqualityFeasibleSet U g zBar d).Nonempty)
    (hbdd : BddBelow ((fun u ↦ J u d) '' rtoFeasibleSet U g d)) :
    rtoOptimalValue U J g d ≤ sInf ((fun u ↦ J u d) '' eccboEqualityFeasibleSet U g zBar d) := by
  rw [rtoOptimalValue_def]
  exact csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono (eccboEqualityFeasibleSet_subset_rtoFeasibleSet U g zBar d))

/-- Exact optimal-value equivalence between `\eqref{Eq:RTO}` and `\eqref{Eq:RTO2}` when
$\bar{z}_i$ covers the feasible range of every constraint $g_i(\cdot, d)$. -/
theorem rtoOptimalValue_eq_eccboEqualityOptimalValue_of_le_zBar {m n : ℕ} {D : Type*}
    (U : Set (Fin m → ℝ)) (J : (Fin m → ℝ) → D → ℝ) (g : Fin n → (Fin m → ℝ) → D → ℝ)
    (zBar : Fin n → ℝ) (d : D)
    (hBound : ∀ u ∈ rtoFeasibleSet U g d, ∀ i : Fin n, g i u d ≤ zBar i) :
    rtoOptimalValue U J g d = sInf ((fun u ↦ J u d) '' eccboEqualityFeasibleSet U g zBar d) := by
  rw [rtoOptimalValue_def, eccboEqualityFeasibleSet_eq_rtoFeasibleSet_of_le_zBar U g zBar d hBound]

/-- Optimal-value equivalence between the reduced box-constrained Bayesian optimization
problem `\eqref{Eq:RTO:BO}` and the original RTO problem `\eqref{Eq:RTO}` when the closed-loop
steady-state map `plantInput` maps $\mathcal{X}$ onto the setpoint-feasible region and $\bar{z}_i$
covers all feasible constraint values. -/
theorem eccboReducedOptimalValue_eq_rtoOptimalValue {m n : ℕ} {D : Type*}
    (U_box : Fin m → Set ℝ) (J : (Fin m → ℝ) → D → ℝ) (g : Fin n → (Fin m → ℝ) → D → ℝ)
    (zBar : Fin n → ℝ) (plantInput : (Fin m → ℝ) → D → (Fin m → ℝ)) (d : D)
    (hImage : Set.image (fun x ↦ plantInput x d) (eccboDecisionBox U_box zBar) =
      eccboEqualityFeasibleSet (Set.pi Set.univ U_box) g zBar d)
    (hBound : ∀ u ∈ rtoFeasibleSet (Set.pi Set.univ U_box) g d, ∀ i : Fin n, g i u d ≤ zBar i) :
    sInf ((fun x ↦ J (plantInput x d) d) '' eccboDecisionBox U_box zBar) =
      rtoOptimalValue (Set.pi Set.univ U_box) J g d := by
  have hComp : ((fun x ↦ J (plantInput x d) d) '' eccboDecisionBox U_box zBar) =
      ((fun u ↦ J u d) '' eccboEqualityFeasibleSet (Set.pi Set.univ U_box) g zBar d) := by
    rw [← hImage, Set.image_image]
  rw [hComp, rtoOptimalValue_eq_eccboEqualityOptimalValue_of_le_zBar _ J g zBar d hBound]

/-! ### Steady-State Constraint Violation (`ECCBO.tex:207`) -/

/-- Instantaneous steady-state constraint violation $v = -[y]^- = \max(-y, 0)$ for a
constraint value $y$ in positive null form $y \ge 0$. -/
def constraintViolation (y : ℝ) : ℝ :=
  max (-y) 0

lemma constraintViolation_def (y : ℝ) : constraintViolation y = max (-y) 0 :=
  rfl

/-- Equivalence with the negative-part notation $-[y]^- = -\min(y, 0)$ in `ECCBO.tex:207`. -/
lemma constraintViolation_eq_neg_min (y : ℝ) : constraintViolation y = -min y 0 := by
  rw [constraintViolation_def]
  rcases le_total y 0 with hy | hy
  · rw [min_eq_left hy, max_eq_left (neg_nonneg.mpr hy)]
  · rw [min_eq_right hy, max_eq_right (neg_nonpos.mpr hy), neg_zero]

lemma constraintViolation_nonneg (y : ℝ) : 0 ≤ constraintViolation y :=
  le_max_right (-y) 0

@[simp]
lemma constraintViolation_of_nonneg {y : ℝ} (hy : 0 ≤ y) : constraintViolation y = 0 :=
  max_eq_right (neg_nonpos.mpr hy)

lemma constraintViolation_of_neg {y : ℝ} (hy : y < 0) : constraintViolation y = -y :=
  max_eq_left (neg_nonneg.mpr (le_of_lt hy))

@[simp]
lemma constraintViolation_eq_zero_iff (y : ℝ) : constraintViolation y = 0 ↔ 0 ≤ y := by
  rw [constraintViolation_def, max_eq_right_iff, neg_nonpos]

/-- Cumulative steady-state constraint violation
$\mathcal{V}_T = \sum_{i=1}^n \sum_{t=1}^T v_{i,t}$ over $T$ RTO iterations (`ECCBO.tex:207`). -/
def cumulativeViolation {m n : ℕ} {D : Type*} (g : Fin n → (Fin m → ℝ) → D → ℝ)
    (u : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, constraintViolation (g i (u t) (d t))

lemma cumulativeViolation_def {m n : ℕ} {D : Type*} (g : Fin n → (Fin m → ℝ) → D → ℝ)
    (u : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ) :
    cumulativeViolation g u d T =
      ∑ i : Fin n, ∑ t ∈ Finset.Icc 1 T, constraintViolation (g i (u t) (d t)) :=
  rfl

@[simp]
lemma cumulativeViolation_zero {m n : ℕ} {D : Type*} (g : Fin n → (Fin m → ℝ) → D → ℝ)
    (u : ℕ → Fin m → ℝ) (d : ℕ → D) :
    cumulativeViolation g u d 0 = 0 := by
  simp [cumulativeViolation]

lemma cumulativeViolation_succ {m n : ℕ} {D : Type*} (g : Fin n → (Fin m → ℝ) → D → ℝ)
    (u : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ) :
    cumulativeViolation g u d (T + 1) =
      cumulativeViolation g u d T +
        ∑ i : Fin n, constraintViolation (g i (u (T + 1)) (d (T + 1))) := by
  simp only [cumulativeViolation]
  have hIcc : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hNotMem : T + 1 ∉ Finset.Icc 1 T := by simp
  simp_rw [hIcc, Finset.sum_insert hNotMem]
  rw [Finset.sum_add_distrib, add_comm]

lemma cumulativeViolation_nonneg {m n : ℕ} {D : Type*} (g : Fin n → (Fin m → ℝ) → D → ℝ)
    (u : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ) :
    0 ≤ cumulativeViolation g u d T := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro t _
  exact constraintViolation_nonneg _

theorem cumulativeViolation_eq_zero_iff {m n : ℕ} {D : Type*}
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (u : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ) :
    cumulativeViolation g u d T = 0 ↔ ∀ i : Fin n, ∀ t ∈ Finset.Icc 1 T, 0 ≤ g i (u t) (d t) := by
  rw [cumulativeViolation_def, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left]
    refine ⟨fun h i t ht ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ constraintViolation_nonneg _)] at hi
      exact (constraintViolation_eq_zero_iff _).mp (hi t ht)
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ constraintViolation_nonneg _)]
      exact fun t ht ↦ (constraintViolation_eq_zero_iff _).mpr (h i t ht)
  · intro i _
    exact Finset.sum_nonneg (fun t _ ↦ constraintViolation_nonneg _)

/-! ### Perfect Constraint Control (`Assumption 2`) and Main Safety Theorem (`Theorem 1`) -/

/-- Assumption 2 (`\label{asm:perfectControl}`, `ECCBO.tex:187-189`): the embedded constraint
controllers asymptotically achieve every desired setpoint $z_i \in [0, \bar{z}_i]$ for
$i = 1, \dots, n$ at steady state. -/
def PerfectConstraintControl {m n : ℕ} {D : Type*} (hn : n ≤ m)
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (zBar : Fin n → ℝ)
    (controller : (Fin m → ℝ) → D → (Fin m → ℝ)) : Prop :=
  ∀ (x : Fin m → ℝ) (d : D), setpointVector hn x ∈ setpointBox zBar →
    ∀ i : Fin n, g i (controller x d) d = setpointVector hn x i

lemma perfectConstraintControl_def {m n : ℕ} {D : Type*} (hn : n ≤ m)
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (zBar : Fin n → ℝ)
    (controller : (Fin m → ℝ) → D → (Fin m → ℝ)) :
    PerfectConstraintControl hn g zBar controller ↔
      ∀ (x : Fin m → ℝ) (d : D), setpointVector hn x ∈ setpointBox zBar →
        ∀ i : Fin n, g i (controller x d) d = setpointVector hn x i :=
  Iff.rfl

/-- Asymptotic setpoint tracking (`Assumption 2`,
`ECCBO.tex:187-189`): for every action $\mathbf{x}$ whose setpoint coordinates lie in
$\prod_{i=1}^n [0, \bar{z}_i]$, the closed-loop transient trajectory
$\tau \mapsto g_i(\mathbf{u}_{\mathrm{traj}}(\tau, \mathbf{x}, \mathbf{d}), \mathbf{d})$
converges as $\tau \to \infty$ to both the steady-state constraint value
$g_i(\mathbf{u}_{\mathrm{ss}}(\mathbf{x}, \mathbf{d}), \mathbf{d})$ and the desired
setpoint $z_i$. -/
def AsymptoticSetpointTracking {m n : ℕ} {D : Type*} (hn : n ≤ m)
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (zBar : Fin n → ℝ)
    (traj : ℝ → (Fin m → ℝ) → D → (Fin m → ℝ))
    (steadyState : (Fin m → ℝ) → D → (Fin m → ℝ)) : Prop :=
  ∀ (x : Fin m → ℝ) (d : D), setpointVector hn x ∈ setpointBox zBar →
    ∀ i : Fin n,
      Filter.Tendsto (fun τ ↦ g i (traj τ x d) d) Filter.atTop
        (nhds (g i (steadyState x d) d)) ∧
      Filter.Tendsto (fun τ ↦ g i (traj τ x d) d) Filter.atTop
        (nhds (setpointVector hn x i))

/-- By uniqueness of limits in $\mathbb{R}$, asymptotic setpoint tracking implies exact
steady-state setpoint satisfaction (`PerfectConstraintControl`). -/
theorem perfectConstraintControl_of_asymptotic {m n : ℕ} {D : Type*} (hn : n ≤ m)
    {g : Fin n → (Fin m → ℝ) → D → ℝ} {zBar : Fin n → ℝ}
    {traj : ℝ → (Fin m → ℝ) → D → (Fin m → ℝ)}
    {steadyState : (Fin m → ℝ) → D → (Fin m → ℝ)}
    (hasymp : AsymptoticSetpointTracking hn g zBar traj steadyState) :
    PerfectConstraintControl hn g zBar steadyState := by
  intro x d hzBox i
  obtain ⟨h1, h2⟩ := hasymp x d hzBox i
  exact tendsto_nhds_unique h1 h2

/-- An action $\mathbf{x} \in \mathcal{X}$ minimizes an acquisition function
$\alpha(\cdot, \mathbf{d})$ over $\mathcal{X}$ (`\eqref{Eq:CGP}`, `ECCBO.tex:144`). -/
def IsAcquisitionMinimizer {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (α : (Fin m → ℝ) → D → ℝ) (d : D) (x : Fin m → ℝ) : Prop :=
  x ∈ X ∧ IsMinOn (fun x' ↦ α x' d) X x

lemma isAcquisitionMinimizer_mem {m : ℕ} {D : Type*} {X : Set (Fin m → ℝ)}
    {α : (Fin m → ℝ) → D → ℝ} {d : D} {x : Fin m → ℝ}
    (hx : IsAcquisitionMinimizer X α d x) : x ∈ X :=
  hx.1

/-- Single-step zero constraint violation: under `PerfectConstraintControl` (`Assumption 2`),
any action $\mathbf{x} \in \mathcal{X}$ produces steady-state constraint violation
$v_i = 0$ for every $i = 1, \dots, n$. -/
theorem eccbo_step_violation_eq_zero {m n : ℕ} {D : Type*} (hn : n ≤ m)
    {U_box : Fin m → Set ℝ} {g : Fin n → (Fin m → ℝ) → D → ℝ} {zBar : Fin n → ℝ}
    {controller : (Fin m → ℝ) → D → (Fin m → ℝ)}
    (hctrl : PerfectConstraintControl hn g zBar controller)
    {x : Fin m → ℝ} (hx : x ∈ eccboDecisionBox U_box zBar) (d : D) (i : Fin n) :
    constraintViolation (g i (controller x d) d) = 0 := by
  have hzBox : setpointVector hn x ∈ setpointBox zBar :=
    mem_setpointBox_setpointVector_of_mem_eccboDecisionBox hn hx
  rw [hctrl x d hzBox i, constraintViolation_eq_zero_iff]
  exact ((mem_setpointBox_iff.mp hzBox) i).1

/-- **Theorem 1** (`ECCBO.tex:218-223`): Under Assumption 2 (`PerfectConstraintControl`),
for any sequence of Bayesian optimization actions $\mathbf{x}_t \in \mathcal{X}$ (induced by
any sequence of acquisition functions), the ECCBO framework achieves zero cumulative
constraint violation $\mathcal{V}_T = 0$ for every horizon $T \in \mathbb{N}$. -/
theorem eccbo_zero_cumulative_violation {m n : ℕ} {D : Type*} (hn : n ≤ m)
    {U_box : Fin m → Set ℝ} {g : Fin n → (Fin m → ℝ) → D → ℝ} {zBar : Fin n → ℝ}
    {controller : (Fin m → ℝ) → D → (Fin m → ℝ)}
    (hctrl : PerfectConstraintControl hn g zBar controller)
    (x : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ)
    (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ eccboDecisionBox U_box zBar) :
    cumulativeViolation g (fun t ↦ controller (x t) (d t)) d T = 0 := by
  rw [cumulativeViolation_eq_zero_iff]
  intro i t ht
  have hzBox : setpointVector hn (x t) ∈ setpointBox zBar :=
    mem_setpointBox_setpointVector_of_mem_eccboDecisionBox hn (hx t ht)
  rw [hctrl (x t) (d t) hzBox i]
  exact ((mem_setpointBox_iff.mp hzBox) i).1

/-- **Theorem 1** (`ECCBO.tex:218-223`) stated directly for any sequence of acquisition
functions $\alpha_t$ (`\eqref{Eq:CGP}`) and any sequence of acquisition minimizers
$\mathbf{x}_t \in \arg\min_{\mathbf{x} \in \mathcal{X}} \alpha_{t-1}(\mathbf{x}, \mathbf{d}_t)$:
under `PerfectConstraintControl`, $\mathcal{V}_T = 0$ regardless of Gaussian process
calibration or acquisition choice. -/
theorem eccbo_zero_cumulative_violation_of_minimizers {m n : ℕ} {D : Type*} (hn : n ≤ m)
    {U_box : Fin m → Set ℝ} {g : Fin n → (Fin m → ℝ) → D → ℝ} {zBar : Fin n → ℝ}
    {controller : (Fin m → ℝ) → D → (Fin m → ℝ)}
    (hctrl : PerfectConstraintControl hn g zBar controller)
    (α : ℕ → (Fin m → ℝ) → D → ℝ) (x : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ)
    (hmin : ∀ t ∈ Finset.Icc 1 T,
      IsAcquisitionMinimizer (eccboDecisionBox U_box zBar) (α (t - 1)) (d t) (x t)) :
    cumulativeViolation g (fun t ↦ controller (x t) (d t)) d T = 0 :=
  eccbo_zero_cumulative_violation hn hctrl x d T (fun t ht ↦ (hmin t ht).1)

/-- Sharpness of the non-negative setpoint lower bound $z_i \ge 0$: if at some iteration
$t_0 \in \{1, \dots, T\}$ the controller tracks a strictly negative setpoint $z_{i_0} < 0$,
then the cumulative violation $\mathcal{V}_T$ is strictly positive. -/
theorem positive_violation_of_negative_setpoint {m n : ℕ} {D : Type*}
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (u : ℕ → Fin m → ℝ) (d : ℕ → D)
    {T t₀ : ℕ} (ht₀ : t₀ ∈ Finset.Icc 1 T) {i₀ : Fin n} {z₀ : ℝ}
    (hz₀ : z₀ < 0) (hg₀ : g i₀ (u t₀) (d t₀) = z₀) :
    0 < cumulativeViolation g u d T := by
  have hStepPos : 0 < constraintViolation (g i₀ (u t₀) (d t₀)) := by
    rw [hg₀, constraintViolation_of_neg hz₀]
    exact neg_pos.mpr hz₀
  have hInnerLe : constraintViolation (g i₀ (u t₀) (d t₀)) ≤
      ∑ t ∈ Finset.Icc 1 T, constraintViolation (g i₀ (u t) (d t)) :=
    Finset.single_le_sum
      (f := fun t ↦ constraintViolation (g i₀ (u t) (d t)))
      (fun t _ ↦ constraintViolation_nonneg _) ht₀
  have hOuterLe : (∑ t ∈ Finset.Icc 1 T, constraintViolation (g i₀ (u t) (d t))) ≤
      cumulativeViolation g u d T := by
    rw [cumulativeViolation_def]
    exact Finset.single_le_sum
      (f := fun i ↦ ∑ t ∈ Finset.Icc 1 T, constraintViolation (g i (u t) (d t)))
      (fun i _ ↦ Finset.sum_nonneg (fun t _ ↦ constraintViolation_nonneg _))
      (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hStepPos (le_trans hInnerLe hOuterLe)

end Papers.arxiv_2402_18415
