module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "When are
   Lossy Energy Storage Optimization Models Convex?", arXiv:2403.14010 (v2),
   https://arxiv.org/abs/2403.14010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Lossy Energy Storage Optimization Definitions

Definitions for discrete-time lossy energy storage dynamics, piecewise-affine power-to-energy
mappings, feasible power and energy profile sets, coordinate-wise monotonicity, and benchmark
objective functions.

## Main declarations

* `Papers.«arxiv-2403.14010».vecPosPart`, `Papers.«arxiv-2403.14010».vecNegPart`: element-wise
  positive and negative parts $x^+ = \max\{0, x\}$ and $x^- = \min\{0, x\}$.
* `Papers.«arxiv-2403.14010».stateTrajectory`: recursive state-of-charge trajectory.
* `Papers.«arxiv-2403.14010».storageMatrix`, `Papers.«arxiv-2403.14010».lowerShiftMatrix`,
  `Papers.«arxiv-2403.14010».storageMatrixInv`, `Papers.«arxiv-2403.14010».storageOffset`:
  lower-triangular accumulation matrix $A$, subdiagonal shift $L$, inverse $A^{-1}$, and
  initial-state offset $b$.
* `Papers.«arxiv-2403.14010».powerToEnergy`, `Papers.«arxiv-2403.14010».energyToPower`:
  power-to-energy mapping $\phi$ and its inverse $\phi^{-1}$.
* `Papers.«arxiv-2403.14010».feasiblePowerSet`, `Papers.«arxiv-2403.14010».feasibleEnergySet`,
  `Papers.«arxiv-2403.14010».halfspaceEnergySet`: feasible power profile set $\mathbb{U}$,
  feasible energy profile set $\mathbb{X}$, and half-space representation of $\mathbb{X}$.
* `Papers.«arxiv-2403.14010».CoordinateWiseMonotoneOn`: coordinate-wise monotonicity on a subset.
* `Papers.«arxiv-2403.14010».peakShavingCost`, `Papers.«arxiv-2403.14010».loadBalancingCost`,
  `Papers.«arxiv-2403.14010».powerRegulationCost`, `Papers.«arxiv-2403.14010».energyArbitrageCost`,
  `Papers.«arxiv-2403.14010».powerSmoothingCost`: benchmark storage optimization cost functions.

## Source correspondence

* Source: Feras Al Taha and Eilyan Bitar, *When are Lossy Energy Storage Optimization Models
  Convex?*, `arXiv:2403.14010v2`, Sections II–III (`Formulation.tex`, `Reformulation.tex`).
* Equations `(1)`–`(8)` (`eq:dyn`, `eq:phi_map`, `eq:opt`, `eq:uset`, `eq:phi_inv`, `eq:xset`,
  `eq:xset_cvx`), Definition 1, and Table I (`tab:examples`).
-/

public section

namespace Papers.arxiv_2403_14010

open scoped Matrix

noncomputable section

/-! ### Element-wise positive and negative parts -/

/-- Element-wise positive part $x^+ := \max\{0, x\}$ of a real vector. -/
def vecPosPart {ι : Type*} (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ max 0 (x i)

theorem vecPosPart_def {ι : Type*} (x : ι → ℝ) :
    vecPosPart x = fun i ↦ max 0 (x i) := by
  unfold vecPosPart; rfl

@[simp, grind =]
theorem vecPosPart_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    vecPosPart x i = max 0 (x i) := by
  unfold vecPosPart; rfl

/-- Element-wise negative part $x^- := \min\{0, x\}$ of a real vector. -/
def vecNegPart {ι : Type*} (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ min 0 (x i)

theorem vecNegPart_def {ι : Type*} (x : ι → ℝ) :
    vecNegPart x = fun i ↦ min 0 (x i) := by
  unfold vecNegPart; rfl

@[simp, grind =]
theorem vecNegPart_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    vecNegPart x i = min 0 (x i) := by
  unfold vecNegPart; rfl

@[simp]
theorem vecPosPart_add_vecNegPart {ι : Type*} (x : ι → ℝ) :
    vecPosPart x + vecNegPart x = x := by
  ext i
  simp [max_add_min]

theorem vecPosPart_nonneg {ι : Type*} (x : ι → ℝ) :
    0 ≤ vecPosPart x :=
  fun _ ↦ le_max_left 0 _

theorem vecNegPart_nonpos {ι : Type*} (x : ι → ℝ) :
    vecNegPart x ≤ 0 :=
  fun _ ↦ min_le_left 0 _

theorem vecPosPart_of_nonneg {ι : Type*} {x : ι → ℝ} (hx : 0 ≤ x) :
    vecPosPart x = x := by
  ext i
  exact max_eq_right (hx i)

theorem vecNegPart_of_nonneg {ι : Type*} {x : ι → ℝ} (hx : 0 ≤ x) :
    vecNegPart x = 0 := by
  ext i
  exact min_eq_left (hx i)

theorem vecPosPart_of_nonpos {ι : Type*} {x : ι → ℝ} (hx : x ≤ 0) :
    vecPosPart x = 0 := by
  ext i
  exact max_eq_left (hx i)

theorem vecNegPart_of_nonpos {ι : Type*} {x : ι → ℝ} (hx : x ≤ 0) :
    vecNegPart x = x := by
  ext i
  exact min_eq_right (hx i)

/-! ### Storage dynamics matrices and piecewise-affine mappings -/

private def stateAt {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ) :
    (k : ℕ) → k ≤ T → ℝ
  | 0, _ => x0
  | k + 1, hk =>
    lam * stateAt Δ ηc ηd lam x0 u k (Nat.le_of_succ_le hk) +
      Δ * (ηc * max 0 (u ⟨k, hk⟩) + (1 / ηd) * min 0 (u ⟨k, hk⟩))

/-- Recursive state-of-charge trajectory $x_0, x_1, \dots, x_T$ generated by
$x_{t+1} = \lambda x_t + \Delta (\eta^c u_t^+ + (1 / \eta^d) u_t^-)$. -/
def stateTrajectory {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ)
    (k : Fin (T + 1)) : ℝ :=
  stateAt Δ ηc ηd lam x0 u k.1 (Nat.lt_succ_iff.mp k.2)

@[simp]
theorem stateTrajectory_zero {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ) :
    stateTrajectory Δ ηc ηd lam x0 u 0 = x0 := by
  unfold stateTrajectory stateAt; rfl

@[simp]
theorem stateTrajectory_succ {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    stateTrajectory Δ ηc ηd lam x0 u t.succ =
      lam * stateTrajectory Δ ηc ηd lam x0 u t.castSucc +
        Δ * (ηc * max 0 (u t) + (1 / ηd) * min 0 (u t)) := by
  simp [stateTrajectory, stateAt]

/-- Lower-triangular accumulation matrix $A \in \mathbb{R}^{T \times T}$ with entries
$A_{ij} = \Delta \lambda^{i - j}$ for $j \le i$ and $0$ otherwise. -/
def storageMatrix (T : ℕ) (Δ lam : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun (i j : Fin T) ↦ if j ≤ i then Δ * lam ^ ((i : ℕ) - (j : ℕ)) else 0

theorem storageMatrix_def (T : ℕ) (Δ lam : ℝ) :
    storageMatrix T Δ lam =
      Matrix.of fun (i j : Fin T) ↦ if j ≤ i then Δ * lam ^ ((i : ℕ) - (j : ℕ)) else 0 := by
  unfold storageMatrix; rfl

@[simp, grind =]
theorem storageMatrix_apply (T : ℕ) (Δ lam : ℝ) (i j : Fin T) :
    storageMatrix T Δ lam i j = if j ≤ i then Δ * lam ^ ((i : ℕ) - (j : ℕ)) else 0 := by
  unfold storageMatrix; rfl

/-- Subdiagonal lower-shift matrix $L \in \mathbb{R}^{T \times T}$ with ones on $i = j + 1$
and zeros elsewhere. -/
def lowerShiftMatrix (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun (i j : Fin T) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

theorem lowerShiftMatrix_def (T : ℕ) :
    lowerShiftMatrix T =
      Matrix.of fun (i j : Fin T) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  unfold lowerShiftMatrix; rfl

@[simp, grind =]
theorem lowerShiftMatrix_apply (T : ℕ) (i j : Fin T) :
    lowerShiftMatrix T i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  unfold lowerShiftMatrix; rfl

/-- Explicit inverse matrix $A^{-1} = \frac{1}{\Delta}(I - \lambda L) \in \mathbb{R}^{T \times T}$.
-/
def storageMatrixInv (T : ℕ) (Δ lam : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (1 / Δ) • ((1 : Matrix (Fin T) (Fin T) ℝ) - lam • lowerShiftMatrix T)

theorem storageMatrixInv_def (T : ℕ) (Δ lam : ℝ) :
    storageMatrixInv T Δ lam =
      (1 / Δ) • ((1 : Matrix (Fin T) (Fin T) ℝ) - lam • lowerShiftMatrix T) := by
  unfold storageMatrixInv; rfl

@[simp, grind =]
theorem storageMatrixInv_apply (T : ℕ) (Δ lam : ℝ) (i j : Fin T) :
    storageMatrixInv T Δ lam i j =
      (1 / Δ) * ((if i = j then 1 else 0) - lam * (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0)) := by
  simp [storageMatrixInv_def, Matrix.one_apply]

/-- Initial-state offset vector $b = (\lambda x_0, \lambda^2 x_0, \dots, \lambda^T x_0) \in
\mathbb{R}^T$. -/
def storageOffset (T : ℕ) (lam x0 : ℝ) : Fin T → ℝ :=
  fun (i : Fin T) ↦ lam ^ ((i : ℕ) + 1) * x0

theorem storageOffset_def (T : ℕ) (lam x0 : ℝ) :
    storageOffset T lam x0 = fun (i : Fin T) ↦ lam ^ ((i : ℕ) + 1) * x0 := by
  unfold storageOffset; rfl

@[simp, grind =]
theorem storageOffset_apply (T : ℕ) (lam x0 : ℝ) (i : Fin T) :
    storageOffset T lam x0 i = lam ^ ((i : ℕ) + 1) * x0 := by
  unfold storageOffset; rfl

/-- Nonlinear power-to-energy efficiency map $f(u) := \eta^c u^+ + (1 / \eta^d) u^-$. -/
def powerEfficiencyMap {ι : Type*} (ηc ηd : ℝ) (u : ι → ℝ) : ι → ℝ :=
  ηc • vecPosPart u + (1 / ηd) • vecNegPart u

theorem powerEfficiencyMap_def {ι : Type*} (ηc ηd : ℝ) (u : ι → ℝ) :
    powerEfficiencyMap ηc ηd u = ηc • vecPosPart u + (1 / ηd) • vecNegPart u := by
  unfold powerEfficiencyMap; rfl

@[simp, grind =]
theorem powerEfficiencyMap_apply {ι : Type*} (ηc ηd : ℝ) (u : ι → ℝ) (i : ι) :
    powerEfficiencyMap ηc ηd u i = ηc * max 0 (u i) + (1 / ηd) * min 0 (u i) := by
  unfold powerEfficiencyMap; simp

/-- Inverse efficiency map $g(v) := (1 / \eta^c) v^+ + \eta^d v^-$. -/
def powerEfficiencyInv {ι : Type*} (ηc ηd : ℝ) (v : ι → ℝ) : ι → ℝ :=
  (1 / ηc) • vecPosPart v + ηd • vecNegPart v

theorem powerEfficiencyInv_def {ι : Type*} (ηc ηd : ℝ) (v : ι → ℝ) :
    powerEfficiencyInv ηc ηd v = (1 / ηc) • vecPosPart v + ηd • vecNegPart v := by
  unfold powerEfficiencyInv; rfl

@[simp, grind =]
theorem powerEfficiencyInv_apply {ι : Type*} (ηc ηd : ℝ) (v : ι → ℝ) (i : ι) :
    powerEfficiencyInv ηc ηd v i = (1 / ηc) * max 0 (v i) + ηd * min 0 (v i) := by
  unfold powerEfficiencyInv; simp

/-- Power-to-energy profile mapping $\phi(u) := A(\eta^c u^+ + (1/\eta^d) u^-) + b$. -/
def powerToEnergy {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ) : Fin T → ℝ :=
  storageMatrix T Δ lam *ᵥ powerEfficiencyMap ηc ηd u + storageOffset T lam x0

theorem powerToEnergy_def {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ) :
    powerToEnergy Δ ηc ηd lam x0 u =
      storageMatrix T Δ lam *ᵥ powerEfficiencyMap ηc ηd u + storageOffset T lam x0 := by
  unfold powerToEnergy; rfl

@[simp]
theorem powerToEnergy_apply {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ) (i : Fin T) :
    powerToEnergy Δ ηc ηd lam x0 u i =
      (storageMatrix T Δ lam *ᵥ powerEfficiencyMap ηc ηd u) i + lam ^ ((i : ℕ) + 1) * x0 := by
  unfold powerToEnergy; simp

/-- Energy-to-power profile mapping
$\phi^{-1}(x) := \frac{1}{\eta^c} (A^{-1}(x - b))^+ + \eta^d (A^{-1}(x - b))^-$. -/
def energyToPower {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (x : Fin T → ℝ) : Fin T → ℝ :=
  powerEfficiencyInv ηc ηd (storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0))

theorem energyToPower_def {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (x : Fin T → ℝ) :
    energyToPower Δ ηc ηd lam x0 x =
      powerEfficiencyInv ηc ηd (storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0)) := by
  unfold energyToPower; rfl

@[simp]
theorem energyToPower_apply {T : ℕ} (Δ ηc ηd lam x0 : ℝ) (x : Fin T → ℝ) (i : Fin T) :
    energyToPower Δ ηc ηd lam x0 x i =
      (1 / ηc) * max 0 ((storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0)) i) +
        ηd * min 0 ((storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0)) i) := by
  unfold energyToPower; simp

/-! ### Feasible power and energy profile sets -/

/-- Set of feasible power profiles
$\mathbb{U} := \{u \in \mathbb{R}^T \mid -\underline{u} \le u \le \overline{u},\
\underline{x} \le \phi(u) \le \overline{x}\}$. -/
def feasiblePowerSet {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) : Set (Fin T → ℝ) :=
  {u | -uMin ≤ u ∧ u ≤ uMax ∧
    xMin ≤ powerToEnergy Δ ηc ηd lam x0 u ∧ powerToEnergy Δ ηc ηd lam x0 u ≤ xMax}

theorem feasiblePowerSet_def {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) :
    feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax =
      {u | -uMin ≤ u ∧ u ≤ uMax ∧
        xMin ≤ powerToEnergy Δ ηc ηd lam x0 u ∧ powerToEnergy Δ ηc ηd lam x0 u ≤ xMax} := by
  unfold feasiblePowerSet; rfl

@[simp, grind =]
theorem mem_feasiblePowerSet_iff {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    {xMin xMax uMin uMax u : Fin T → ℝ} :
    u ∈ feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax ↔
      -uMin ≤ u ∧ u ≤ uMax ∧
        xMin ≤ powerToEnergy Δ ηc ηd lam x0 u ∧ powerToEnergy Δ ηc ηd lam x0 u ≤ xMax := by
  unfold feasiblePowerSet; rfl

/-- Set of feasible energy profiles
$\mathbb{X} := \{x \in \mathbb{R}^T \mid -\underline{u} \le \phi^{-1}(x) \le \overline{u},\
\underline{x} \le x \le \overline{x}\}$. -/
def feasibleEnergySet {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) : Set (Fin T → ℝ) :=
  {x | -uMin ≤ energyToPower Δ ηc ηd lam x0 x ∧ energyToPower Δ ηc ηd lam x0 x ≤ uMax ∧
    xMin ≤ x ∧ x ≤ xMax}

theorem feasibleEnergySet_def {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) :
    feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax =
      {x | -uMin ≤ energyToPower Δ ηc ηd lam x0 x ∧ energyToPower Δ ηc ηd lam x0 x ≤ uMax ∧
        xMin ≤ x ∧ x ≤ xMax} := by
  unfold feasibleEnergySet; rfl

@[simp, grind =]
theorem mem_feasibleEnergySet_iff {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    {xMin xMax uMin uMax x : Fin T → ℝ} :
    x ∈ feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax ↔
      -uMin ≤ energyToPower Δ ηc ηd lam x0 x ∧ energyToPower Δ ηc ηd lam x0 x ≤ uMax ∧
        xMin ≤ x ∧ x ≤ xMax := by
  unfold feasibleEnergySet; rfl

/-- Half-space representation of the feasible energy profile set
$\{x \in \mathbb{R}^T \mid -(1/\eta^d)\underline{u} \le A^{-1}(x - b) \le \eta^c \overline{u},\
\underline{x} \le x \le \overline{x}\}$. -/
def halfspaceEnergySet {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) : Set (Fin T → ℝ) :=
  {x | -(1 / ηd) • uMin ≤ storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0) ∧
    storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0) ≤ ηc • uMax ∧
    xMin ≤ x ∧ x ≤ xMax}

theorem halfspaceEnergySet_def {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) :
    halfspaceEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax =
      {x | -(1 / ηd) • uMin ≤ storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0) ∧
        storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0) ≤ ηc • uMax ∧
        xMin ≤ x ∧ x ≤ xMax} := by
  unfold halfspaceEnergySet; rfl

@[simp, grind =]
theorem mem_halfspaceEnergySet_iff {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    {xMin xMax uMin uMax x : Fin T → ℝ} :
    x ∈ halfspaceEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax ↔
      -(1 / ηd) • uMin ≤ storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0) ∧
        storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0) ≤ ηc • uMax ∧
        xMin ≤ x ∧ x ≤ xMax := by
  unfold halfspaceEnergySet; rfl

/-! ### Coordinate-wise monotonicity (Definition 1) -/

/-- A multivariate function $f : (\iota \to \alpha) \to \beta$ is coordinate-wise nondecreasing
on a set $S \subseteq \alpha$ if whenever $x, y$ agree off coordinate $i$ and
$x_i \le y_i$ with $x_i, y_i \in S$, we have $f(x) \le f(y)$. -/
def CoordinateWiseMonotoneOn {ι α β : Type*} [Preorder α] [Preorder β]
    (f : (ι → α) → β) (S : Set α) : Prop :=
  ∀ (i : ι) (x y : ι → α),
    x i ∈ S → y i ∈ S → x i ≤ y i → (∀ j, j ≠ i → x j = y j) → f x ≤ f y

theorem coordinateWiseMonotoneOn_def {ι α β : Type*} [Preorder α] [Preorder β]
    (f : (ι → α) → β) (S : Set α) :
    CoordinateWiseMonotoneOn f S =
      ∀ (i : ι) (x y : ι → α),
        x i ∈ S → y i ∈ S → x i ≤ y i → (∀ j, j ≠ i → x j = y j) → f x ≤ f y := by
  unfold CoordinateWiseMonotoneOn; rfl

theorem coordinateWiseMonotoneOn_iff_update {ι α β : Type*} [DecidableEq ι]
    [Preorder α] [Preorder β] {f : (ι → α) → β} {S : Set α} :
    CoordinateWiseMonotoneOn f S ↔
      ∀ (i : ι) (x : ι → α), MonotoneOn (fun t ↦ f (Function.update x i t)) S := by
  refine ⟨fun hf i x s hs t ht hst ↦ ?_, fun hf i x y hxi hyi hxy hagree ↦ ?_⟩
  · refine hf i (Function.update x i s) (Function.update x i t) ?_ ?_ ?_ ?_
    · simpa using hs
    · simpa using ht
    · simpa using hst
    · intro j hj
      simp [hj]
  · have hy_eq : Function.update x i (y i) = y := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hagree j hj]
    have hx_eq : Function.update x i (x i) = x := Function.update_eq_self i x
    rw [← hx_eq, ← hy_eq]
    exact hf i x hxi hyi hxy

/-! ### Benchmark storage optimization cost functions (Table I) -/

/-- Peak shaving objective $c(u) = \max_{t \in \{0, \dots, T-1\}} |u_t + \ell_t|$ (or $0$ for
$T = 0$). -/
def peakShavingCost {T : ℕ} (ℓ u : Fin T → ℝ) : ℝ :=
  if hT : 0 < T then
    Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t ↦ |u t + ℓ t|)
  else
    0

theorem peakShavingCost_def {T : ℕ} (ℓ u : Fin T → ℝ) :
    peakShavingCost ℓ u =
      if hT : 0 < T then
        Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t ↦ |u t + ℓ t|)
      else
        0 := by
  unfold peakShavingCost; rfl

/-- Load balancing objective $c(u) = \sum_{t=0}^{T-1} (u_t + \ell_t)^2$. -/
def loadBalancingCost {T : ℕ} (ℓ u : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, (u t + ℓ t) ^ 2

theorem loadBalancingCost_def {T : ℕ} (ℓ u : Fin T → ℝ) :
    loadBalancingCost ℓ u = ∑ t : Fin T, (u t + ℓ t) ^ 2 := by
  unfold loadBalancingCost; rfl

@[simp, grind =]
theorem loadBalancingCost_apply {T : ℕ} (ℓ u : Fin T → ℝ) :
    loadBalancingCost ℓ u = ∑ t : Fin T, (u t + ℓ t) ^ 2 := by
  unfold loadBalancingCost; rfl

/-- Power regulation objective $c(u) = \sum_{t=0}^{T-1} |u_t - r_t|$. -/
def powerRegulationCost {T : ℕ} (r u : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, |u t - r t|

theorem powerRegulationCost_def {T : ℕ} (r u : Fin T → ℝ) :
    powerRegulationCost r u = ∑ t : Fin T, |u t - r t| := by
  unfold powerRegulationCost; rfl

@[simp, grind =]
theorem powerRegulationCost_apply {T : ℕ} (r u : Fin T → ℝ) :
    powerRegulationCost r u = ∑ t : Fin T, |u t - r t| := by
  unfold powerRegulationCost; rfl

/-- Energy arbitrage objective
$c(u) = \sum_{t=0}^{T-1} (p_t^{\mathrm{buy}} u_t^+ + p_t^{\mathrm{sell}} u_t^-)$. -/
def energyArbitrageCost {T : ℕ} (pBuy pSell u : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, (pBuy t * max 0 (u t) + pSell t * min 0 (u t))

theorem energyArbitrageCost_def {T : ℕ} (pBuy pSell u : Fin T → ℝ) :
    energyArbitrageCost pBuy pSell u =
      ∑ t : Fin T, (pBuy t * max 0 (u t) + pSell t * min 0 (u t)) := by
  unfold energyArbitrageCost; rfl

@[simp, grind =]
theorem energyArbitrageCost_apply {T : ℕ} (pBuy pSell u : Fin T → ℝ) :
    energyArbitrageCost pBuy pSell u =
      ∑ t : Fin T, (pBuy t * max 0 (u t) + pSell t * min 0 (u t)) := by
  unfold energyArbitrageCost; rfl

/-- Power smoothing objective
$c(u) = \sum_{t=1}^{T-1} |(s_t - u_t) - (s_{t-1} - u_{t-1})|$. -/
def powerSmoothingCost {T : ℕ} (s u : Fin T → ℝ) : ℝ :=
  ∑ t : Fin (T - 1),
    let i0 : Fin T := ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le T 1)⟩
    let i1 : Fin T := ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.2⟩
    |(s i1 - u i1) - (s i0 - u i0)|

theorem powerSmoothingCost_def {T : ℕ} (s u : Fin T → ℝ) :
    powerSmoothingCost s u =
      ∑ t : Fin (T - 1),
        let i0 : Fin T := ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le T 1)⟩
        let i1 : Fin T := ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.2⟩
        |(s i1 - u i1) - (s i0 - u i0)| := by
  unfold powerSmoothingCost; rfl

end

end Papers.arxiv_2403_14010
