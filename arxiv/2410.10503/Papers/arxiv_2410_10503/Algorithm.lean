module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Delplancke, Kris Thielemans,
   Matthias J. Ehrhardt, "Accelerated Convergent Motion Compensated Image Reconstruction",
   arXiv:2410.10503 (v1), https://arxiv.org/abs/2410.10503. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2410_10503.Model

/-!
# Stochastic and Deterministic PDHG Algorithms for MCIR

Formalizes Algorithm 1 (`\label{alg:AlgoScheme}`, `summary.tex:378-393`) of Delplancke,
Thielemans, and Ehrhardt (`arXiv:2410.10503v1`): the Stochastic Primal–Dual Hybrid Gradient
(SPDHG) iteration with arbitrary gate subsets $\mathbb{S} \subseteq \mathrm{Fin}\,N$, the
dual-adjoint accumulation invariant $z^k = \sum_{i=1}^N A_i^* y_i^k$, the single-gate
specialization ($|\mathbb{S}| = 1$, $p_i = N^{-1}$), the deterministic PDHG specialization
($\mathbb{S} = \mathrm{Finset.univ}$, $p_i = 1$), the fixed-point characterization of
primal–dual saddle points, and stochastic serial sampling over a probability space.

## Main declarations

- State & initialization: `SPDHGState`, `spdhgInit`.
- General SPDHG step, iterates & dual invariant: `spdhgStep`, `spdhgIter`,
  `spdhgStep_z_eq_sum_adjoint`, `spdhgIter_z_eq_sum_adjoint`.
- Single-gate & deterministic PDHG specializations: `spdhgSingleGateStep`,
  `spdhgSingleGateStep_y_ofLp_self`, `spdhgSingleGateStep_y_ofLp_of_ne`,
  `spdhgSingleGateStep_z`, `spdhgSingleGateStep_zBar`, `pdhgStep`, `pdhgIter`,
  `pdhgStep_eq_spdhgStep`, `pdhgIter_eq_spdhgIter`.
- Saddle-point fixed-point theorem: `isMCIRSaddlePoint_iff_spdhgStep_fixed`.
- Stochastic serial sampling & epoch complexity: `randomSingleGateSubset`,
  `prob_mem_randomSingleGateSubset`, `randomSpdhgIter`, `epoch_gate_eval_count`,
  `sum_card_randomSingleGateSubset_epoch`.

## Source correspondence

- `summary.tex:378-393` (Section 2.1, Algorithm 1): `SPDHGState`, `spdhgInit`, `spdhgStep`,
  `spdhgIter`, `spdhgSingleGateStep`, `pdhgStep`, `pdhgIter`, `randomSingleGateSubset`,
  `epoch_gate_eval_count`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_10503

/-! ### 1. Algorithm State and Zero Initialization -/

section StateDefs

/-- Algorithm state $(x^k, y^k, z^k, \bar{z}^k)$ of SPDHG / PDHG (`Algorithm 1`,
`summary.tex:383-391`). -/
@[ext]
structure SPDHGState (X Y : Type*) (N : ℕ) where
  /-- Current primal image iterate $x^k \in X$. -/
  x : X
  /-- Current dual sinogram iterate $y^k = (y_1^k, \dots, y_N^k)$. -/
  y : PiLp 2 (fun _ : Fin N ↦ Y)
  /-- Accumulated dual-adjoint variable $z^k = \sum_{i=1}^N A_i^* y_i^k \in X$. -/
  z : X
  /-- Extrapolated dual-adjoint variable $\bar{z}^k \in X$. -/
  zBar : X

/-- Zero initialization $(x^0, y^0, z^0, \bar{z}^0) = (0, 0, 0, 0)$ of Algorithm 1
(`summary.tex:383`). -/
@[expose] def spdhgInit {X Y : Type*} [Zero X] [Zero Y] {N : ℕ} : SPDHGState X Y N where
  x := 0
  y := WithLp.toLp 2 (fun _ : Fin N ↦ (0 : Y))
  z := 0
  zBar := 0

/-- Definitional formula for `spdhgInit`. -/
theorem spdhgInit_def {X Y : Type*} [Zero X] [Zero Y] {N : ℕ} :
    (spdhgInit : SPDHGState X Y N) = ⟨0, WithLp.toLp 2 (fun _ : Fin N ↦ (0 : Y)), 0, 0⟩ := rfl

/-- Primal component of `spdhgInit`. -/
@[simp, grind =] theorem spdhgInit_x {X Y : Type*} [Zero X] [Zero Y] {N : ℕ} :
    (spdhgInit : SPDHGState X Y N).x = 0 := rfl

/-- Dual coordinate component of `spdhgInit`. -/
@[simp, grind =] theorem spdhgInit_y_ofLp {X Y : Type*} [Zero X] [Zero Y] {N : ℕ} (i : Fin N) :
    (spdhgInit : SPDHGState X Y N).y.ofLp i = 0 := rfl

/-- Dual-adjoint accumulator component of `spdhgInit`. -/
@[simp, grind =] theorem spdhgInit_z {X Y : Type*} [Zero X] [Zero Y] {N : ℕ} :
    (spdhgInit : SPDHGState X Y N).z = 0 := rfl

/-- Extrapolated dual-adjoint component of `spdhgInit`. -/
@[simp, grind =] theorem spdhgInit_zBar {X Y : Type*} [Zero X] [Zero Y] {N : ℕ} :
    (spdhgInit : SPDHGState X Y N).zBar = 0 := rfl

end StateDefs

/-! ### 2. General SPDHG Step, Iterates & Dual-Adjoint Invariant -/

section SPDHGGeneral

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One step of Algorithm 1 (SPDHG, `summary.tex:384-391`) given active gate subset
$\mathbb{S} \subseteq \mathrm{Fin}\,N$:
1. $x^{k+1} = \mathrm{prox}_{\tau g}(x^k - \tau \bar{z}^k)$,
2. $y_i^{k+1} = \mathrm{prox}_{\sigma_i f_i^*}(y_i^k + \sigma_i A_i x^{k+1})$ for $i \in \mathbb{S}$
   and $y_i^{k+1} = y_i^k$ otherwise,
3. $z^{k+1} = z^k + \sum_{i \in \mathbb{S}} A_i^*(y_i^{k+1} - y_i^k)$,
4. $\bar{z}^{k+1} = z^{k+1} + \sum_{i \in \mathbb{S}} (\theta / p_i) A_i^*(y_i^{k+1} - y_i^k)$. -/
@[expose] noncomputable def spdhgStep (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (p : Fin N → ℝ) (S : Finset (Fin N)) (s : SPDHGState X Y N) : SPDHGState X Y N :=
  let x' := TauCeti.proximalMap (tikhonovRegEReal α) τ (s.x - (τ : ℝ) • s.zBar)
  let y' : PiLp 2 (fun _ : Fin N ↦ Y) :=
    WithLp.toLp 2 fun i ↦
      if i ∈ S then
        TauCeti.proximalMap (gateDataFidelityConjEReal N d i) (σ i)
          (s.y.ofLp i + (σ i : ℝ) • gateOp A D i x')
      else
        s.y.ofLp i
  let z' := s.z +
    ∑ i ∈ S, ContinuousLinearMap.adjoint (gateOp A D i) (y'.ofLp i - s.y.ofLp i)
  let zBar' := z' +
    ∑ i ∈ S, (θ / p i) • ContinuousLinearMap.adjoint (gateOp A D i) (y'.ofLp i - s.y.ofLp i)
  ⟨x', y', z', zBar'⟩

/-- Definitional formula for `spdhgStep`. -/
theorem spdhgStep_def (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (p : Fin N → ℝ)
    (S : Finset (Fin N)) (s : SPDHGState X Y N) :
    spdhgStep α A D d σ τ θ p S s =
      ⟨(spdhgStep α A D d σ τ θ p S s).x, (spdhgStep α A D d σ τ θ p S s).y,
        (spdhgStep α A D d σ τ θ p S s).z, (spdhgStep α A D d σ τ θ p S s).zBar⟩ := rfl

/-- Primal update formula of `spdhgStep`. -/
@[simp, grind =] theorem spdhgStep_x (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (p : Fin N → ℝ)
    (S : Finset (Fin N)) (s : SPDHGState X Y N) :
    (spdhgStep α A D d σ τ θ p S s).x =
      TauCeti.proximalMap (tikhonovRegEReal α) τ (s.x - (τ : ℝ) • s.zBar) := rfl

/-- Coordinatewise dual update formula of `spdhgStep`. -/
@[simp, grind =] theorem spdhgStep_y_ofLp (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (p : Fin N → ℝ) (S : Finset (Fin N)) (s : SPDHGState X Y N) (i : Fin N) :
    (spdhgStep α A D d σ τ θ p S s).y.ofLp i =
      if i ∈ S then
        TauCeti.proximalMap (gateDataFidelityConjEReal N d i) (σ i)
          (s.y.ofLp i + (σ i : ℝ) • gateOp A D i (spdhgStep α A D d σ τ θ p S s).x)
      else
        s.y.ofLp i := rfl

/-- Dual-adjoint accumulator update formula of `spdhgStep`. -/
@[simp, grind =] theorem spdhgStep_z (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (p : Fin N → ℝ)
    (S : Finset (Fin N)) (s : SPDHGState X Y N) :
    (spdhgStep α A D d σ τ θ p S s).z =
      s.z + ∑ i ∈ S, ContinuousLinearMap.adjoint (gateOp A D i)
        ((spdhgStep α A D d σ τ θ p S s).y.ofLp i - s.y.ofLp i) := rfl

/-- Extrapolated dual-adjoint update formula of `spdhgStep`. -/
@[simp, grind =] theorem spdhgStep_zBar (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (p : Fin N → ℝ) (S : Finset (Fin N)) (s : SPDHGState X Y N) :
    (spdhgStep α A D d σ τ θ p S s).zBar =
      (spdhgStep α A D d σ τ θ p S s).z +
        ∑ i ∈ S, (θ / p i) • ContinuousLinearMap.adjoint (gateOp A D i)
          ((spdhgStep α A D d σ τ θ p S s).y.ofLp i - s.y.ofLp i) := rfl

/-- Iterate sequence $(x^k, y^k, z^k, \bar{z}^k)_{k \ge 0}$ of Algorithm 1 (`summary.tex:384-391`)
starting from `spdhgInit` under gate subset schedule `S : ℕ → Finset (Fin N)`. -/
@[expose] noncomputable def spdhgIter (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (p : Fin N → ℝ) (S : ℕ → Finset (Fin N)) : ℕ → SPDHGState X Y N
  | 0 => spdhgInit
  | k + 1 => spdhgStep α A D d σ τ θ p (S k) (spdhgIter α A D d σ τ θ p S k)

/-- Base case $k = 0$ of `spdhgIter`. -/
@[simp, grind =] theorem spdhgIter_zero (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (p : Fin N → ℝ) (S : ℕ → Finset (Fin N)) :
    spdhgIter α A D d σ τ θ p S 0 = spdhgInit := rfl

/-- Inductive step $k \mapsto k + 1$ of `spdhgIter`. -/
@[simp, grind =] theorem spdhgIter_succ (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (p : Fin N → ℝ) (S : ℕ → Finset (Fin N)) (k : ℕ) :
    spdhgIter α A D d σ τ θ p S (k + 1) =
      spdhgStep α A D d σ τ θ p (S k) (spdhgIter α A D d σ τ θ p S k) := rfl

/-- One-step preservation of the dual-adjoint invariant $z = \sum_{i=1}^N A_i^* y_i$. -/
theorem spdhgStep_z_eq_sum_adjoint (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (p : Fin N → ℝ) (S : Finset (Fin N)) (s : SPDHGState X Y N)
    (hz : s.z = ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (s.y.ofLp i)) :
    (spdhgStep α A D d σ τ θ p S s).z =
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        ((spdhgStep α A D d σ τ θ p S s).y.ofLp i) := by
  rw [spdhgStep_z, hz]
  have hsum_univ :
      ∑ i ∈ S, ContinuousLinearMap.adjoint (gateOp A D i)
        ((spdhgStep α A D d σ τ θ p S s).y.ofLp i - s.y.ofLp i) =
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        ((spdhgStep α A D d σ τ θ p S s).y.ofLp i - s.y.ofLp i) := by
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    simp [spdhgStep_y_ofLp, hiS]
  rw [hsum_univ]
  simp only [map_sub, Finset.sum_sub_distrib]
  abel

/-- Invariant of Algorithm 1: at every iteration $k \ge 0$,
$z^k = \sum_{i=1}^N A_i^* y_i^k$. -/
theorem spdhgIter_z_eq_sum_adjoint (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (p : Fin N → ℝ) (S : ℕ → Finset (Fin N)) (k : ℕ) :
    (spdhgIter α A D d σ τ θ p S k).z =
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        ((spdhgIter α A D d σ τ θ p S k).y.ofLp i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spdhgIter_succ]
    exact spdhgStep_z_eq_sum_adjoint α A D d σ τ θ p (S k) _ ih

end SPDHGGeneral

/-! ### 3. Single-Gate SPDHG and Deterministic PDHG Specializations -/

section Specializations

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single-gate SPDHG step (`summary.tex:378, 386-391`) selecting gate $j \in \mathrm{Fin}\,N$
with uniform probability $p_i = N^{-1}$. -/
@[expose] noncomputable def spdhgSingleGateStep (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (j : Fin N) (s : SPDHGState X Y N) : SPDHGState X Y N :=
  spdhgStep α A D d σ τ θ (fun _ ↦ (N : ℝ)⁻¹) {j} s

/-- Definitional formula for `spdhgSingleGateStep`. -/
theorem spdhgSingleGateStep_def (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (j : Fin N) (s : SPDHGState X Y N) :
    spdhgSingleGateStep α A D d σ τ θ j s =
      spdhgStep α A D d σ τ θ (fun _ ↦ (N : ℝ)⁻¹) {j} s := rfl

/-- Primal update formula of `spdhgSingleGateStep`. -/
@[simp, grind =] theorem spdhgSingleGateStep_x (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (j : Fin N) (s : SPDHGState X Y N) :
    (spdhgSingleGateStep α A D d σ τ θ j s).x =
      TauCeti.proximalMap (tikhonovRegEReal α) τ (s.x - (τ : ℝ) • s.zBar) := rfl

/-- Active-gate dual update formula of `spdhgSingleGateStep` at index $j$. -/
@[simp, grind =] theorem spdhgSingleGateStep_y_ofLp_self (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (j : Fin N) (s : SPDHGState X Y N) :
    (spdhgSingleGateStep α A D d σ τ θ j s).y.ofLp j =
      TauCeti.proximalMap (gateDataFidelityConjEReal N d j) (σ j)
        (s.y.ofLp j + (σ j : ℝ) • gateOp A D j (spdhgSingleGateStep α A D d σ τ θ j s).x) := by
  simp [spdhgSingleGateStep]

/-- Inactive-gate dual preservation of `spdhgSingleGateStep` for $i \neq j$. -/
@[simp, grind =] theorem spdhgSingleGateStep_y_ofLp_of_ne (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    {i j : Fin N} (hij : i ≠ j) (s : SPDHGState X Y N) :
    (spdhgSingleGateStep α A D d σ τ θ j s).y.ofLp i = s.y.ofLp i := by
  simp [spdhgSingleGateStep, hij]

/-- Single-gate dual-adjoint accumulator update $z^{k+1} = z^k + A_j^*(y_j^{k+1} - y_j^k)$. -/
@[simp, grind =] theorem spdhgSingleGateStep_z (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (j : Fin N) (s : SPDHGState X Y N) :
    (spdhgSingleGateStep α A D d σ τ θ j s).z =
      s.z + ContinuousLinearMap.adjoint (gateOp A D j)
        ((spdhgSingleGateStep α A D d σ τ θ j s).y.ofLp j - s.y.ofLp j) := by
  simp [spdhgSingleGateStep]

/-- Single-gate extrapolated dual-adjoint update
$\bar{z}^{k+1} = z^{k+1} + (\theta N) A_j^*(y_j^{k+1} - y_j^k)$. -/
@[simp, grind =] theorem spdhgSingleGateStep_zBar (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (j : Fin N) (s : SPDHGState X Y N) :
    (spdhgSingleGateStep α A D d σ τ θ j s).zBar =
      (spdhgSingleGateStep α A D d σ τ θ j s).z +
        (θ * (N : ℝ)) • ContinuousLinearMap.adjoint (gateOp A D j)
          ((spdhgSingleGateStep α A D d σ τ θ j s).y.ofLp j - s.y.ofLp j) := by
  simp [spdhgSingleGateStep, div_inv_eq_mul]

/-- Deterministic PDHG step (`summary.tex:378, 384-391`) updating all dual coordinates
$i \in \mathrm{Fin}\,N$ simultaneously with extrapolation factor $\theta$:
1. $x^{k+1} = \mathrm{prox}_{\tau g}(x^k - \tau \bar{z}^k)$,
2. $y_i^{k+1} = \mathrm{prox}_{\sigma_i f_i^*}(y_i^k + \sigma_i A_i x^{k+1})$ for all $i$,
3. $z^{k+1} = z^k + \sum_{i=1}^N A_i^*(y_i^{k+1} - y_i^k)$,
4. $\bar{z}^{k+1} = z^{k+1} + \theta \sum_{i=1}^N A_i^*(y_i^{k+1} - y_i^k)$. -/
@[expose] noncomputable def pdhgStep (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (s : SPDHGState X Y N) : SPDHGState X Y N :=
  let x' := TauCeti.proximalMap (tikhonovRegEReal α) τ (s.x - (τ : ℝ) • s.zBar)
  let y' : PiLp 2 (fun _ : Fin N ↦ Y) :=
    WithLp.toLp 2 fun i ↦
      TauCeti.proximalMap (gateDataFidelityConjEReal N d i) (σ i)
        (s.y.ofLp i + (σ i : ℝ) • gateOp A D i x')
  let z' := s.z +
    ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (y'.ofLp i - s.y.ofLp i)
  let zBar' := z' +
    θ • ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (y'.ofLp i - s.y.ofLp i)
  ⟨x', y', z', zBar'⟩

/-- Definitional formula for `pdhgStep`. -/
theorem pdhgStep_def (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (s : SPDHGState X Y N) :
    pdhgStep α A D d σ τ θ s =
      ⟨(pdhgStep α A D d σ τ θ s).x, (pdhgStep α A D d σ τ θ s).y,
        (pdhgStep α A D d σ τ θ s).z, (pdhgStep α A D d σ τ θ s).zBar⟩ := rfl

/-- Primal update formula of `pdhgStep`. -/
@[simp, grind =] theorem pdhgStep_x (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (s : SPDHGState X Y N) :
    (pdhgStep α A D d σ τ θ s).x =
      TauCeti.proximalMap (tikhonovRegEReal α) τ (s.x - (τ : ℝ) • s.zBar) := rfl

/-- Coordinatewise dual update formula of `pdhgStep`. -/
@[simp, grind =] theorem pdhgStep_y_ofLp (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (s : SPDHGState X Y N) (i : Fin N) :
    (pdhgStep α A D d σ τ θ s).y.ofLp i =
      TauCeti.proximalMap (gateDataFidelityConjEReal N d i) (σ i)
        (s.y.ofLp i + (σ i : ℝ) • gateOp A D i (pdhgStep α A D d σ τ θ s).x) := rfl

/-- Dual-adjoint accumulator update formula of `pdhgStep`. -/
@[simp, grind =] theorem pdhgStep_z (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (s : SPDHGState X Y N) :
    (pdhgStep α A D d σ τ θ s).z =
      s.z + ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        ((pdhgStep α A D d σ τ θ s).y.ofLp i - s.y.ofLp i) := rfl

/-- Extrapolated dual-adjoint update formula of `pdhgStep`. -/
@[simp, grind =] theorem pdhgStep_zBar (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ)
    (s : SPDHGState X Y N) :
    (pdhgStep α A D d σ τ θ s).zBar =
      (pdhgStep α A D d σ τ θ s).z +
        θ • ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
          ((pdhgStep α A D d σ τ θ s).y.ofLp i - s.y.ofLp i) := rfl

/-- Deterministic PDHG coincides with SPDHG when $p_i = 1$ for all $i$ and
$\mathbb{S} = \mathrm{Finset.univ}$ (`summary.tex:378`). -/
theorem pdhgStep_eq_spdhgStep (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (s : SPDHGState X Y N) :
    pdhgStep α A D d σ τ θ s =
      spdhgStep α A D d σ τ θ (fun _ ↦ 1) Finset.univ s := by
  ext i <;> simp [pdhgStep, spdhgStep, -Finset.sum_sub_distrib, Finset.smul_sum]

/-- Deterministic PDHG iterate sequence $(x_{\mathrm{PDHG}}^k, y_{\mathrm{PDHG}}^k, z^k,
\bar{z}^k)_{k \ge 0}$ starting from `spdhgInit`. -/
@[expose] noncomputable def pdhgIter (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) :
    ℕ → SPDHGState X Y N
  | 0 => spdhgInit
  | k + 1 => pdhgStep α A D d σ τ θ (pdhgIter α A D d σ τ θ k)

/-- Base case $k = 0$ of `pdhgIter`. -/
@[simp, grind =] theorem pdhgIter_zero (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) :
    pdhgIter α A D d σ τ θ 0 = spdhgInit := rfl

/-- Inductive step $k \mapsto k + 1$ of `pdhgIter`. -/
@[simp, grind =] theorem pdhgIter_succ (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (k : ℕ) :
    pdhgIter α A D d σ τ θ (k + 1) =
      pdhgStep α A D d σ τ θ (pdhgIter α A D d σ τ θ k) := rfl

/-- Deterministic PDHG iterates coincide with SPDHG iterates under constant full-set sampling
$S_k = \mathrm{Finset.univ}$ and $p_i = 1$. -/
theorem pdhgIter_eq_spdhgIter (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (k : ℕ) :
    pdhgIter α A D d σ τ θ k =
      spdhgIter α A D d σ τ θ (fun _ ↦ 1) (fun _ ↦ Finset.univ) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pdhgIter_succ, spdhgIter_succ, ih, pdhgStep_eq_spdhgStep]

end Specializations

/-! ### 4. Saddle-Point Fixed-Point Characterization -/

section FixedPoint

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal–dual saddle-point fixed-point theorem (`summary.tex:378, 396`): for $\alpha > 0$,
$N > 0$, $\tau > 0$, and $\sigma_i > 0$, a pair $(x^*, y^*)$ is a primal–dual saddle point if and
only if $(x^*, y^*, z^*, z^*)$ with $z^* = \sum_{i=1}^N A_i^* y_i^*$ is a fixed point of
`spdhgStep` for every active gate subset $\mathbb{S} \subseteq \mathrm{Fin}\,N$. -/
theorem isMCIRSaddlePoint_iff_spdhgStep_fixed {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    {σ : Fin N → ℝ≥0} (hσ : ∀ i : Fin N, 0 < σ i) {τ : ℝ≥0} (hτ : 0 < τ)
    (θ : ℝ) (p : Fin N → ℝ)
    (xStar : X) (yStar : PiLp 2 (fun _ : Fin N ↦ Y)) :
    IsMCIRSaddlePoint α A D d xStar yStar ↔
      ∀ S : Finset (Fin N),
        let zStar := ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i)
        spdhgStep α A D d σ τ θ p S ⟨xStar, yStar, zStar, zStar⟩ =
          ⟨xStar, yStar, zStar, zStar⟩ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hden_x_pos : 0 < 1 + 2 * (τ : ℝ) * α := by positivity
  set zStar : X := ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i)
  constructor
  · intro hs S
    rw [isMCIRSaddlePoint_iff hα.le] at hs
    obtain ⟨hz_kkt, hy_kkt⟩ := hs
    have hx_eq : (spdhgStep α A D d σ τ θ p S ⟨xStar, yStar, zStar, zStar⟩).x = xStar := by
      rw [spdhgStep_x, proximalMap_tikhonovRegEReal hα.le hτ]
      have hz_neg : zStar = -((2 * α) • xStar) := eq_neg_of_add_eq_zero_left hz_kkt
      have harg : xStar - (τ : ℝ) • zStar = (1 + 2 * (τ : ℝ) * α) • xStar := by
        rw [hz_neg]; module
      rw [harg, smul_smul, inv_mul_cancel₀ hden_x_pos.ne', one_smul]
    have hy_eq : (spdhgStep α A D d σ τ θ p S ⟨xStar, yStar, zStar, zStar⟩).y = yStar := by
      ext i
      rw [spdhgStep_y_ofLp, hx_eq]
      split_ifs with hiS
      · rw [proximalMap_gateDataFidelityConjEReal N d i (hσ i)]
        have hden_y_pos : 0 < 1 + (σ i : ℝ) * (N : ℝ) / 2 := by
          have hσi : (0 : ℝ) < (σ i : ℝ) := NNReal.coe_pos.mpr (hσ i)
          positivity
        have harg_y : yStar.ofLp i + (σ i : ℝ) • gateOp A D i xStar - (σ i : ℝ) • d i =
            (1 + (σ i : ℝ) * (N : ℝ) / 2) • yStar.ofLp i := by
          rw [hy_kkt i]; module
        rw [harg_y, smul_smul, inv_mul_cancel₀ hden_y_pos.ne', one_smul]
      · rfl
    have hz_eq : (spdhgStep α A D d σ τ θ p S ⟨xStar, yStar, zStar, zStar⟩).z = zStar := by
      rw [spdhgStep_z, hy_eq]; simp
    have hzBar_eq :
        (spdhgStep α A D d σ τ θ p S ⟨xStar, yStar, zStar, zStar⟩).zBar = zStar := by
      rw [spdhgStep_zBar, hz_eq, hy_eq]; simp
    exact SPDHGState.ext hx_eq hy_eq hz_eq hzBar_eq
  · intro hfixed
    have huniv := hfixed Finset.univ
    rw [isMCIRSaddlePoint_iff hα.le]
    refine ⟨?_, ?_⟩
    · have hx_fix := congrArg SPDHGState.x huniv
      rw [spdhgStep_x, proximalMap_tikhonovRegEReal hα.le hτ] at hx_fix
      have hmul := congrArg (fun u : X ↦ (1 + 2 * (τ : ℝ) * α) • u) hx_fix
      rw [smul_smul, mul_inv_cancel₀ hden_x_pos.ne', one_smul] at hmul
      have hscaled : (τ : ℝ) • (zStar + (2 * α) • xStar) = 0 := by
        have hsub := sub_eq_zero.mpr hmul
        calc (τ : ℝ) • (zStar + (2 * α) • xStar)
            = -((xStar - (τ : ℝ) • zStar) - (1 + 2 * (τ : ℝ) * α) • xStar) := by module
          _ = 0 := by rw [hsub, neg_zero]
      exact (smul_eq_zero.mp hscaled).resolve_left hτ_pos.ne'
    · intro i
      have hx_fix : (spdhgStep α A D d σ τ θ p Finset.univ
          ⟨xStar, yStar, zStar, zStar⟩).x = xStar :=
        congrArg SPDHGState.x huniv
      have hy_fix := congrArg (fun st ↦ st.y.ofLp i) huniv
      rw [spdhgStep_y_ofLp, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h),
        hx_fix, proximalMap_gateDataFidelityConjEReal N d i (hσ i)] at hy_fix
      have hσi_pos : (0 : ℝ) < (σ i : ℝ) := NNReal.coe_pos.mpr (hσ i)
      have hden_y_pos : 0 < 1 + (σ i : ℝ) * (N : ℝ) / 2 := by positivity
      have hmul := congrArg (fun u : Y ↦ (1 + (σ i : ℝ) * (N : ℝ) / 2) • u) hy_fix
      rw [smul_smul, mul_inv_cancel₀ hden_y_pos.ne', one_smul] at hmul
      have hscaled :
          (σ i : ℝ) • (gateOp A D i xStar - (d i + ((N : ℝ) / 2) • yStar.ofLp i)) = 0 := by
        have hsub := sub_eq_zero.mpr hmul
        calc (σ i : ℝ) • (gateOp A D i xStar - (d i + ((N : ℝ) / 2) • yStar.ofLp i))
            = (yStar.ofLp i + (σ i : ℝ) • gateOp A D i xStar - (σ i : ℝ) • d i) -
                (1 + (σ i : ℝ) * (N : ℝ) / 2) • yStar.ofLp i := by module
          _ = 0 := hsub
      exact sub_eq_zero.mp ((smul_eq_zero.mp hscaled).resolve_left hσi_pos.ne')

end FixedPoint

/-! ### 5. Stochastic Serial Sampling and Per-Epoch Gate Evaluation Count -/

section StochasticSampling

/-- Random singleton gate subset $\mathbb{S}_k(\omega) = \{\xi_k(\omega)\} \subseteq
\mathrm{Fin}\,N$ for serial SPDHG (`summary.tex:378, 386`). -/
@[expose] def randomSingleGateSubset {Ω : Type*} {N : ℕ} (ξ : ℕ → Ω → Fin N)
    (k : ℕ) (ω : Ω) : Finset (Fin N) :=
  {ξ k ω}

/-- Definitional formula for `randomSingleGateSubset`. -/
theorem randomSingleGateSubset_def {Ω : Type*} {N : ℕ} (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    randomSingleGateSubset ξ k ω = {ξ k ω} := rfl

/-- Membership characterization for `randomSingleGateSubset`. -/
@[simp, grind =] theorem mem_randomSingleGateSubset_iff {Ω : Type*} {N : ℕ}
    (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) (i : Fin N) :
    i ∈ randomSingleGateSubset ξ k ω ↔ i = ξ k ω :=
  Finset.mem_singleton

/-- Each random serial subset has cardinality $1$. -/
@[simp, grind =] theorem card_randomSingleGateSubset {Ω : Type*} {N : ℕ}
    (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    (randomSingleGateSubset ξ k ω).card = 1 :=
  Finset.card_singleton _

/-- Under uniform single-gate sampling $\mathbb{P}(\xi_k = i) = N^{-1}$, each gate $i$ enters
the active subset $\mathbb{S}_k$ with probability $p_i = N^{-1}$ (`summary.tex:378, 386`). -/
theorem prob_mem_randomSingleGateSubset {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {N : ℕ} (ξ : ℕ → Ω → Fin N)
    (hunif : ∀ (k : ℕ) (i : Fin N), μ {ω | ξ k ω = i} = ENNReal.ofReal ((N : ℝ)⁻¹))
    (k : ℕ) (i : Fin N) :
    μ {ω | i ∈ randomSingleGateSubset ξ k ω} = ENNReal.ofReal ((N : ℝ)⁻¹) := by
  have hset : {ω | i ∈ randomSingleGateSubset ξ k ω} = {ω | ξ k ω = i} := by
    ext ω; simp [randomSingleGateSubset, eq_comm]
  rw [hset, hunif k i]

/-- Sample-path SPDHG iterate sequence $\omega \mapsto (x_{\mathrm{SPDHG}}^k(\omega),
y_{\mathrm{SPDHG}}^k(\omega), z^k(\omega), \bar{z}^k(\omega))$ under serial gate sampling
$\mathbb{S}_k(\omega) = \{\xi_k(\omega)\}$ with $p_i = N^{-1}$. -/
@[expose] noncomputable def randomSpdhgIter {Ω : Type*} {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    SPDHGState X Y N :=
  spdhgIter α A D d σ τ θ (fun _ ↦ (N : ℝ)⁻¹) (fun m ↦ randomSingleGateSubset ξ m ω) k

/-- Base case $k = 0$ of `randomSpdhgIter`. -/
@[simp, grind =] theorem randomSpdhgIter_zero {Ω : Type*} {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (ω : Ω) :
    randomSpdhgIter α A D d σ τ θ ξ 0 ω = spdhgInit := rfl

/-- Inductive step $k \mapsto k + 1$ of `randomSpdhgIter`. -/
@[simp, grind =] theorem randomSpdhgIter_succ {Ω : Type*} {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    randomSpdhgIter α A D d σ τ θ ξ (k + 1) ω =
      spdhgSingleGateStep α A D d σ τ θ (ξ k ω) (randomSpdhgIter α A D d σ τ θ ξ k ω) := rfl

/-- Sample-path dual-adjoint invariant $z^k(\omega) = \sum_{i=1}^N A_i^* y_i^k(\omega)$. -/
theorem randomSpdhgIter_z_eq_sum_adjoint {Ω : Type*} {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    (randomSpdhgIter α A D d σ τ θ ξ k ω).z =
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i)
        ((randomSpdhgIter α A D d σ τ θ ξ k ω).y.ofLp i) :=
  spdhgIter_z_eq_sum_adjoint α A D d σ τ θ (fun _ ↦ (N : ℝ)⁻¹)
    (fun m ↦ randomSingleGateSubset ξ m ω) k

/-- Per-epoch gate evaluation equivalence (`summary.tex:378`): $N$ iterations of single-gate
SPDHG evaluate $N \cdot 1 = |\mathrm{Fin}\,N|$ gate forward/adjoint pairs, matching a single
iteration of full-batch PDHG. -/
theorem epoch_gate_eval_count (N : ℕ) : N * 1 = (Finset.univ : Finset (Fin N)).card := by simp

/-- Over $N$ serial SPDHG iterations with singleton subsets $\mathbb{S}_k(\omega) =
\{\xi_k(\omega)\}$, the total number of gate evaluations equals $|\mathrm{Fin}\,N|$. -/
theorem sum_card_randomSingleGateSubset_epoch {Ω : Type*} {N : ℕ}
    (ξ : ℕ → Ω → Fin N) (ω : Ω) :
    ∑ k ∈ Finset.range N, (randomSingleGateSubset ξ k ω).card =
      (Finset.univ : Finset (Fin N)).card := by simp

end StochasticSampling

end Papers.arxiv_2410_10503
