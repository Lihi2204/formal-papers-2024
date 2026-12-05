module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks A. Butler, Philip E. Paré,
   "Resilience to Non-Compliance in Coupled Cooperating Systems", arXiv:2410.16280,
   https://arxiv.org/abs/2410.16280v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Collaborative Safety Foundations for Coupled Control-Affine Networks

This module formalizes the networked dynamic system model, coupled first- and second-order Lie
derivative operators, high-order control barrier functions, collaborative control barrier functions
(CCBFs), node safety capability, and forward safety invariance under standard Lean axioms for
coupled cooperating multi-agent systems.

## Mathematical overview

1. **Extended class-$\mathcal{K}$ comparison functions (`IsExtendedClassK`)**: continuous,
   strictly increasing maps $\alpha : \mathbb{R} \to \mathbb{R}$ vanishing at $0$, with bridges to
   `ODE.IsClassK`, sign preservation on $(-\infty, 0)$ and $[0, \infty)$, algebraic closure laws,
   and positive linear gains $z \mapsto c z$ ($c > 0$).
2. **Directed graph neighborhoods and Euclidean $L^2$ network carriers**: incoming, outgoing, and
   combined neighbor sets (`inNeighbors`, `outNeighbors`, `allNeighbors`) on `Fin n`; genuine
   Euclidean $L^2$ node, network, 1-hop, and 2-hop state and control spaces (`NodeState`,
   `NetState`, `InNeighborState`, `OneHopState`, `TwoHopState`, `ControlVec`, `NetControl`,
   `InNeighborControl`); neighborhood projections (`inNeighborProj`, `oneHopProj`, `twoHopProj`,
   `inNeighborControlProj`, `neighborOneHopOfTwoHop`); and pure-data coupled control-affine
   networks (`ControlAffineNetwork`, `IsLocallyLipschitzNetwork`,
   `ControlAffineNetwork.nodeDynamics`, `ControlAffineNetwork.networkDynamics`), using the
   Frobenius matrix norm scope `Matrix.Norms.Frobenius` on actuation matrix fields.
3. **Safety sets, coupled Lie derivatives, and second-order trajectory calculus**: node-level
   superlevel safe sets (`nodeSafeSet`), local 1-hop and 2-hop Lie derivative operators
   (`lieDriftH`, `lieActuationH`, `ControlAffineNetwork.hDot`, `lieDriftSqH`, `lieActuationSqH`,
   `lieDriftActuationH`, `lieActuationDriftH`, `crossLinearTerm`, `neighborLieDriftH`,
   `neighborControlEffect`, `ControlAffineNetwork.hDDot`), agreement bridges with
   `Dynamics.lieDeriv` and `Dynamics.iteratedLieDeriv` along lifted vector fields on `NetState n N`,
   and exact first- and second-order trajectory chain rules (`hasDerivAt_barrier_comp`,
   `hasDerivAt_hDot_eq_hDDot`).
4. **High-order barrier functions, node capability, CCBFs, and forward safety invariance**:
   high-order barrier cascade (`psi0`, `psi1`, `psi1Dot`, `psi2`), node safety capability
   (`nodeCapability`, `maxNodeCapability`, `isGreatest_nodeCapability_of_isCompact`), constraint
   sets (`constraintSet1`, `constraintSet2`), collaborative control barrier functions
   (`IsCollaborativeCBF`), scalar differential-inequality comparison
   (`nonneg_of_hasDerivAt_add_nonneg`), high-order forward safety invariance along coupled network
   trajectories (`psi1_and_barrier_nonneg_of_psi2_nonneg`), and a concrete coupled 2-node
   benchmark witness instantiating the framework.

## Main declarations

* `Papers.arxiv_2410_16280.IsExtendedClassK`,
  `Papers.arxiv_2410_16280.IsExtendedClassK.isClassK`,
  `Papers.arxiv_2410_16280.isExtendedClassK_mul_left`
* `Papers.arxiv_2410_16280.inNeighbors`, `Papers.arxiv_2410_16280.outNeighbors`,
  `Papers.arxiv_2410_16280.allNeighbors`
* `Papers.arxiv_2410_16280.NodeState`, `Papers.arxiv_2410_16280.NetState`,
  `Papers.arxiv_2410_16280.InNeighborState`, `Papers.arxiv_2410_16280.OneHopState`,
  `Papers.arxiv_2410_16280.TwoHopState`, `Papers.arxiv_2410_16280.ControlVec`,
  `Papers.arxiv_2410_16280.NetControl`, `Papers.arxiv_2410_16280.InNeighborControl`
* `Papers.arxiv_2410_16280.oneHopProj`, `Papers.arxiv_2410_16280.twoHopProj`,
  `Papers.arxiv_2410_16280.neighborOneHopOfTwoHop`,
  `Papers.arxiv_2410_16280.ControlAffineNetwork`,
  `Papers.arxiv_2410_16280.IsLocallyLipschitzNetwork`
* `Papers.arxiv_2410_16280.nodeSafeSet`, `Papers.arxiv_2410_16280.lieDriftH`,
  `Papers.arxiv_2410_16280.lieActuationH`, `Papers.arxiv_2410_16280.ControlAffineNetwork.hDot`,
  `Papers.arxiv_2410_16280.lieDriftSqH`, `Papers.arxiv_2410_16280.lieActuationSqH`,
  `Papers.arxiv_2410_16280.crossLinearTerm`, `Papers.arxiv_2410_16280.neighborLieDriftH`,
  `Papers.arxiv_2410_16280.neighborControlEffect`,
  `Papers.arxiv_2410_16280.ControlAffineNetwork.hDDot`
* `Papers.arxiv_2410_16280.hasDerivAt_barrier_comp`,
  `Papers.arxiv_2410_16280.hasDerivAt_hDot_eq_hDDot`
* `Papers.arxiv_2410_16280.psi0`, `Papers.arxiv_2410_16280.psi1`,
  `Papers.arxiv_2410_16280.psi2`, `Papers.arxiv_2410_16280.nodeCapability`,
  `Papers.arxiv_2410_16280.maxNodeCapability`,
  `Papers.arxiv_2410_16280.isGreatest_nodeCapability_of_isCompact`,
  `Papers.arxiv_2410_16280.constraintSet1`, `Papers.arxiv_2410_16280.constraintSet2`,
  `Papers.arxiv_2410_16280.IsCollaborativeCBF`,
  `Papers.arxiv_2410_16280.psi1_and_barrier_nonneg_of_psi2_nonneg`

## Source correspondence

* `main.tex`, `\label{sec:preliminaries}`:
  - Section II-A (Eqs. 1–2): `IsExtendedClassK`, `IsExtendedClassK.isClassK`,
    `lieDeriv_liftNodeDriftField_eq`, `lieDeriv_liftNodeActuationColField_eq`,
    `iteratedLieDeriv_two_liftNodeDriftField_eq`.
  - `\label{sec:sub:networked_model}` (Eqs. 3–5): `inNeighbors`, `outNeighbors`, `allNeighbors`,
    `mem_inNeighbors_iff_mem_outNeighbors`.
  - `\label{eq:sys_dyn_net}` (Eq. 6): `NodeState`, `NetState`, `OneHopState`, `TwoHopState`,
    `ControlAffineNetwork`, `IsLocallyLipschitzNetwork`, `ControlAffineNetwork.nodeDynamics`,
    `ControlAffineNetwork.networkDynamics`.
  - `\label{sec:sub:safety_def}`, `\label{eq:safe_set_i_fullstate}` (Eq. 7): `nodeSafeSet`.
* `main.tex`, `\label{sec:safe_in_net_sys}`:
  - First-order barrier derivative: `lieDriftH`, `lieActuationH`, `inner_lieActuationH_eq`,
    `ControlAffineNetwork.hDot`, `hasDerivAt_barrier_comp`.
  - `\label{eq:sec_der_h_i_control_aff}` (Eq. 8): `lieDriftSqH`, `lieActuationSqH`,
    `lieDriftActuationH`, `lieActuationDriftH`, `crossLinearTerm`, `neighborLieDriftH`,
    `neighborControlEffect`, `quadFormEval`, `ControlAffineNetwork.hDDot`,
    `hasDerivAt_hDot_eq_hDDot`.
  - `\label{assume:u_dot_func_u}`, `\label{eq:MO_funcs}` (Eq. 9),
    `\label{eq:psi2_terms_h}` (Eq. 10), `\label{eq:psi2_grouped_terms}` (Eq. 11),
    `\label{eq:a_ij}` (Eq. 12), `\label{eq:capability_node_i}` (Eq. 13): `psi0`, `psi1`,
    `psi1Dot`, `psi2`, `nodeCapability`, `psi2_eq_hDDot_add`,
    `psi2_eq_sum_neighborControlEffect_add_nodeCapability`, `hasDerivAt_psi1_add_kappa_eq_psi2`.
  - `\label{eq:MO_sets}` (Eq. 14), `\label{eq:CCBF_cond}` (Eq. 15),
    `\label{eq:max_cap}` (Eq. 16): `constraintSet1`, `constraintSet2`, `IsCollaborativeCBF`,
    `maxNodeCapability`, `isGreatest_nodeCapability_of_isCompact`,
    `psi1_and_barrier_nonneg_of_psi2_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_16280

open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Extended Class-$\mathcal{K}$ Comparison Functions -/

section ExtendedClassK

/-- An extended class-$\mathcal{K}$ comparison function $\alpha : \mathbb{R} \to \mathbb{R}$ is
continuous on all of $\mathbb{R}$, vanishes at $0$, and is strictly increasing on $\mathbb{R}$. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α

/-- Definitional unfolding of `IsExtendedClassK`. -/
theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α = (Continuous α ∧ α 0 = 0 ∧ StrictMono α) := rfl

@[simp, grind =]
theorem isExtendedClassK_iff {α : ℝ → ℝ} :
    IsExtendedClassK α ↔ Continuous α ∧ α 0 = 0 ∧ StrictMono α := Iff.rfl

namespace IsExtendedClassK

variable {α β : ℝ → ℝ}

/-- Continuity of an extended class-$\mathcal{K}$ function. -/
theorem continuous (h : IsExtendedClassK α) : Continuous α := h.1

/-- Zero-preservation of an extended class-$\mathcal{K}$ function. -/
theorem map_zero (h : IsExtendedClassK α) : α 0 = 0 := h.2.1

/-- Strict monotonicity of an extended class-$\mathcal{K}$ function. -/
theorem strictMono (h : IsExtendedClassK α) : StrictMono α := h.2.2

/-- Monotonicity of an extended class-$\mathcal{K}$ function. -/
theorem monotone (h : IsExtendedClassK α) : Monotone α := h.strictMono.monotone

/-- Every extended class-$\mathcal{K}$ function restricts to a class-$\mathcal{K}$ function on
$[0, \infty)$. -/
theorem isClassK (h : IsExtendedClassK α) : ODE.IsClassK α := by
  rw [ODE.isClassK_iff]
  exact ⟨h.continuous.continuousOn, h.map_zero, h.strictMono.strictMonoOn _⟩

/-- An extended class-$\mathcal{K}$ function is strictly negative on $(-\infty, 0)$. -/
theorem neg_of_neg (h : IsExtendedClassK α) {z : ℝ} (hz : z < 0) : α z < 0 :=
  h.map_zero ▸ h.strictMono hz
/-- An extended class-$\mathcal{K}$ function is nonpositive on $(-\infty, 0)$. -/
theorem nonpos_of_neg (h : IsExtendedClassK α) {z : ℝ} (hz : z < 0) : α z ≤ 0 :=
  (h.neg_of_neg hz).le
/-- An extended class-$\mathcal{K}$ function is nonpositive on $(-\infty, 0]$. -/
theorem nonpos_of_nonpos (h : IsExtendedClassK α) {z : ℝ} (hz : z ≤ 0) : α z ≤ 0 :=
  h.map_zero ▸ h.monotone hz
/-- An extended class-$\mathcal{K}$ function is nonnegative on $[0, \infty)$. -/
theorem nonneg_of_nonneg (h : IsExtendedClassK α) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ α z :=
  h.map_zero ▸ h.monotone hz
/-- An extended class-$\mathcal{K}$ function is strictly positive on $(0, \infty)$. -/
theorem pos_of_pos (h : IsExtendedClassK α) {z : ℝ} (hz : 0 < z) : 0 < α z :=
  h.map_zero ▸ h.strictMono hz
/-- Extended class-$\mathcal{K}$ functions are closed under composition. -/
theorem comp (hα : IsExtendedClassK α) (hβ : IsExtendedClassK β) : IsExtendedClassK (α ∘ β) :=
  ⟨hα.continuous.comp hβ.continuous, by simp [hβ.map_zero, hα.map_zero],
    hα.strictMono.comp hβ.strictMono⟩
/-- Extended class-$\mathcal{K}$ functions are closed under positive scalar multiplication. -/
theorem const_mul (hα : IsExtendedClassK α) {c : ℝ} (hc : 0 < c) :
    IsExtendedClassK (fun z ↦ c * α z) :=
  ⟨continuous_const.mul hα.continuous, by simp [hα.map_zero],
    fun _ _ hab ↦ mul_lt_mul_of_pos_left (hα.strictMono hab) hc⟩
/-- Extended class-$\mathcal{K}$ functions are closed under pointwise addition. -/
theorem add (hα : IsExtendedClassK α) (hβ : IsExtendedClassK β) :
    IsExtendedClassK (fun z ↦ α z + β z) :=
  ⟨hα.continuous.add hβ.continuous, by simp [hα.map_zero, hβ.map_zero],
    hα.strictMono.add hβ.strictMono⟩
end IsExtendedClassK
/-- The identity map on $\mathbb{R}$ belongs to extended class $\mathcal{K}$. -/
theorem isExtendedClassK_id : IsExtendedClassK (id : ℝ → ℝ) := ⟨continuous_id, rfl, strictMono_id⟩
/-- Positive linear gains $z \mapsto c z$ ($0 < c$) belong to extended class $\mathcal{K}$. -/
theorem isExtendedClassK_mul_left {c : ℝ} (hc : 0 < c) : IsExtendedClassK (fun z ↦ c * z) :=
  isExtendedClassK_id.const_mul hc
end ExtendedClassK

/-! ### 2. Directed Graph Neighborhoods and Coupled Euclidean Carriers -/

section GraphAndCarriers

/-- Incoming neighbors $\mathcal{N}_i^+ = \{j \in \{0, \dots, n - 1\} \setminus \{i\} :
(i, j) \in \mathcal{E}\}$ whose states dynamically influence node `i`. -/
def inNeighbors {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ (i, j) ∈ edges

/-- Outgoing neighbors $\mathcal{N}_i^- = \{j \in \{0, \dots, n - 1\} \setminus \{i\} :
(j, i) \in \mathcal{E}\}$ whose dynamics are influenced by node `i`. -/
def outNeighbors {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ (j, i) ∈ edges

/-- Complete neighbor set $\mathcal{N}_i = \mathcal{N}_i^+ \cup \mathcal{N}_i^-$ of node `i`. -/
def allNeighbors {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  inNeighbors edges i ∪ outNeighbors edges i

/-- Definitional unfolding of `inNeighbors`. -/
theorem inNeighbors_def {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) :
    inNeighbors edges i = Finset.univ.filter fun j ↦ j ≠ i ∧ (i, j) ∈ edges := rfl
/-- Definitional unfolding of `outNeighbors`. -/
theorem outNeighbors_def {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) :
    outNeighbors edges i = Finset.univ.filter fun j ↦ j ≠ i ∧ (j, i) ∈ edges := rfl
/-- Definitional unfolding of `allNeighbors`. -/
theorem allNeighbors_def {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) :
    allNeighbors edges i = inNeighbors edges i ∪ outNeighbors edges i := rfl
@[simp, grind =]
theorem mem_inNeighbors_iff {n : ℕ} {edges : Finset (Fin n × Fin n)} {i j : Fin n} :
    j ∈ inNeighbors edges i ↔ j ≠ i ∧ (i, j) ∈ edges := by simp [inNeighbors]
@[simp, grind =]
theorem mem_outNeighbors_iff {n : ℕ} {edges : Finset (Fin n × Fin n)} {i j : Fin n} :
    j ∈ outNeighbors edges i ↔ j ≠ i ∧ (j, i) ∈ edges := by simp [outNeighbors]
@[simp, grind =]
theorem mem_allNeighbors_iff {n : ℕ} {edges : Finset (Fin n × Fin n)} {i j : Fin n} :
    j ∈ allNeighbors edges i ↔ j ∈ inNeighbors edges i ∨ j ∈ outNeighbors edges i := by
  simp [allNeighbors]
/-- Irreflexivity of incoming neighborhoods: $i \notin \mathcal{N}_i^+$. -/
theorem notMem_inNeighbors_self {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) :
    i ∉ inNeighbors edges i := by simp
/-- Irreflexivity of outgoing neighborhoods: $i \notin \mathcal{N}_i^-$. -/
theorem notMem_outNeighbors_self {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) :
    i ∉ outNeighbors edges i := by simp
/-- Irreflexivity of combined neighborhoods: $i \notin \mathcal{N}_i$. -/
theorem notMem_allNeighbors_self {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) :
    i ∉ allNeighbors edges i := by simp
/-- Incoming/outgoing neighbor duality: $j \in \mathcal{N}_i^+$ iff $i \in \mathcal{N}_j^-$. -/
theorem mem_inNeighbors_iff_mem_outNeighbors {n : ℕ} {edges : Finset (Fin n × Fin n)}
    {i j : Fin n} : j ∈ inNeighbors edges i ↔ i ∈ outNeighbors edges j := by simp [ne_comm]

/-- Euclidean state space $\mathbb{R}^{N_i}$ of node `i`. -/
abbrev NodeState {n : ℕ} (N : Fin n → ℕ) (i : Fin n) : Type := EuclideanSpace ℝ (Fin (N i))
/-- Joint network Euclidean state space $\prod_{i} \mathbb{R}^{N_i}$ with the $L^2$ norm. -/
abbrev NetState (n : ℕ) (N : Fin n → ℕ) : Type := PiLp 2 (fun i : Fin n ↦ NodeState N i)
/-- Combined Euclidean state space $\mathbb{R}^{N_i^+}$ of incoming neighbors
$j \in \mathcal{N}_i^+$. -/
abbrev InNeighborState {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    Type := PiLp 2 (fun j : inNeighbors edges i ↦ NodeState N j.1)
/-- Local 1-hop neighborhood state space $\mathbb{R}^{N_i} \times \mathbb{R}^{N_i^+}$ equipped
with the $L^2$ product norm, storing $\mathbf{x}_i = (x_i, x_{\mathcal{N}_i^+})$. -/
abbrev OneHopState {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Fin n → ℕ) (i : Fin n) : Type :=
  WithLp 2 (NodeState N i × InNeighborState edges N i)
/-- Local 2-hop neighborhood state space storing
$\mathbf{x}_i^+ = (\mathbf{x}_i, (x_{\mathcal{N}_j^+})_{j \in \mathcal{N}_i^+})$ with the $L^2$
product norm. -/
abbrev TwoHopState {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Fin n → ℕ) (i : Fin n) : Type :=
  WithLp 2
    (OneHopState edges N i × PiLp 2 (fun j : inNeighbors edges i ↦ InNeighborState edges N j.1))
/-- Euclidean control input space $\mathbb{R}^{M_i}$ of node `i`. -/
abbrev ControlVec {n : ℕ} (M : Fin n → ℕ) (i : Fin n) : Type := EuclideanSpace ℝ (Fin (M i))
/-- Joint network Euclidean control space $\prod_i \mathbb{R}^{M_i}$ with the $L^2$ norm. -/
abbrev NetControl (n : ℕ) (M : Fin n → ℕ) : Type := PiLp 2 (fun i : Fin n ↦ ControlVec M i)
/-- Combined incoming-neighbor control space $\prod_{j \in \mathcal{N}_i^+} \mathbb{R}^{M_j}$
with the $L^2$ norm. -/
abbrev InNeighborControl {n : ℕ} (edges : Finset (Fin n × Fin n)) (M : Fin n → ℕ) (i : Fin n) :
    Type := PiLp 2 (fun j : inNeighbors edges i ↦ ControlVec M j.1)

/-- Projection of a full network state `x` onto the incoming-neighbor state vector
$x_{\mathcal{N}_i^+}$. -/
def inNeighborProj {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) : InNeighborState edges N i :=
  WithLp.toLp 2 (fun j : inNeighbors edges i ↦ x j.1)
/-- Projection of a full network state `x` onto the 1-hop neighborhood state
$\mathbf{x}_i = (x_i, x_{\mathcal{N}_i^+})$. -/
def oneHopProj {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) : OneHopState edges N i :=
  WithLp.toLp 2 (x i, inNeighborProj edges x i)
/-- Projection of a full network state `x` onto the 2-hop neighborhood state $\mathbf{x}_i^+$. -/
def twoHopProj {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) : TwoHopState edges N i :=
  WithLp.toLp 2 (oneHopProj edges x i,
    WithLp.toLp 2 (fun j : inNeighbors edges i ↦ inNeighborProj edges x j.1))
/-- Projection of a full network control vector `u` onto the incoming-neighbor control tuple
$u_{\mathcal{N}_i^+}$. -/
def inNeighborControlProj {n : ℕ} {M : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (u : NetControl n M) (i : Fin n) : InNeighborControl edges M i :=
  WithLp.toLp 2 (fun j : inNeighbors edges i ↦ u j.1)
/-- Extracts the 1-hop neighborhood state $\mathbf{x}_j = (x_j, x_{\mathcal{N}_j^+})$ of an
incoming neighbor $j \in \mathcal{N}_i^+$ directly from a 2-hop state `x2` of node `i`. -/
def neighborOneHopOfTwoHop {n : ℕ} {edges : Finset (Fin n × Fin n)} {N : Fin n → ℕ} {i : Fin n}
    (x2 : TwoHopState edges N i) (j : inNeighbors edges i) : OneHopState edges N j.1 :=
  WithLp.toLp 2 (x2.ofLp.1.ofLp.2 j, x2.ofLp.2 j)

@[simp, grind =]
theorem inNeighborProj_apply {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) (j : inNeighbors edges i) :
    inNeighborProj edges x i j = x j.1 := rfl
/-- First component of `oneHopProj` on `WithLp`. -/
@[simp]
theorem withLp_fst_oneHopProj {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) : WithLp.fst (oneHopProj edges x i) = x i := rfl
/-- Second component of `oneHopProj` on `WithLp`. -/
@[simp]
theorem withLp_snd_oneHopProj {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) :
    WithLp.snd (oneHopProj edges x i) = inNeighborProj edges x i := rfl
/-- First component of `twoHopProj` on `WithLp`. -/
@[simp]
theorem withLp_fst_twoHopProj {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) :
    WithLp.fst (twoHopProj edges x i) = oneHopProj edges x i := rfl
/-- First component of `(oneHopProj edges x i).ofLp`. -/
@[grind =]
theorem oneHopProj_fst {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) : (oneHopProj edges x i).ofLp.1 = x i := rfl
/-- Second component of `(oneHopProj edges x i).ofLp`. -/
@[grind =]
theorem oneHopProj_snd {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) : (oneHopProj edges x i).ofLp.2 = inNeighborProj edges x i := rfl
/-- First component of `(twoHopProj edges x i).ofLp`. -/
@[grind =]
theorem twoHopProj_fst {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) : (twoHopProj edges x i).ofLp.1 = oneHopProj edges x i := rfl
/-- Second-component neighbor evaluation of `(twoHopProj edges x i).ofLp`. -/
@[grind =]
theorem twoHopProj_snd_apply {n : ℕ} {N : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (x : NetState n N) (i : Fin n) (j : inNeighbors edges i) :
    (twoHopProj edges x i).ofLp.2 j = inNeighborProj edges x j.1 := rfl
@[simp, grind =]
theorem inNeighborControlProj_apply {n : ℕ} {M : Fin n → ℕ} (edges : Finset (Fin n × Fin n))
    (u : NetControl n M) (i : Fin n) (j : inNeighbors edges i) :
    inNeighborControlProj edges u i j = u j.1 := rfl
/-- Compatibility of `neighborOneHopOfTwoHop` with `twoHopProj` and `oneHopProj`. -/
@[simp, grind =]
theorem neighborOneHopOfTwoHop_twoHopProj {n : ℕ} {N : Fin n → ℕ}
    (edges : Finset (Fin n × Fin n)) (x : NetState n N) (i : Fin n) (j : inNeighbors edges i) :
    neighborOneHopOfTwoHop (twoHopProj edges x i) j = oneHopProj edges x j.1 := rfl

/-- Pure-data specification of a time-invariant coupled control-affine network on `n` nodes with
state dimensions `N` and control dimensions `M`:
$\dot{x}_i = f_i(x_i, x_{\mathcal{N}_i^+}) + g_i(x_i) u_i$. -/
@[ext]
structure ControlAffineNetwork (n : ℕ) (N M : Fin n → ℕ) where
  /-- Directed interaction edges $\mathcal{E} \subseteq \{0, \dots, n - 1\}^2$. -/
  edges : Finset (Fin n × Fin n)
  /-- Coupled control-free drift dynamics $f_i : \mathbb{R}^{N_i + N_i^+} \to \mathbb{R}^{N_i}$. -/
  drift : (i : Fin n) → OneHopState edges N i → NodeState N i
  /-- Node-local actuation matrix map
  $g_i : \mathbb{R}^{N_i} \to \mathbb{R}^{N_i \times M_i}$. -/
  actuation : (i : Fin n) → NodeState N i → Matrix (Fin (N i)) (Fin (M i)) ℝ

/-- Local Lipschitz regularity of all node drift maps $f_i$ and actuation matrix maps $g_i$. -/
def IsLocallyLipschitzNetwork {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) : Prop :=
  ∀ i : Fin n, LocallyLipschitz (net.drift i) ∧ LocallyLipschitz (net.actuation i)

/-- Definitional unfolding of `IsLocallyLipschitzNetwork`. -/
theorem isLocallyLipschitzNetwork_def {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) :
    IsLocallyLipschitzNetwork net =
      (∀ i : Fin n, LocallyLipschitz (net.drift i) ∧ LocallyLipschitz (net.actuation i)) := rfl

@[simp, grind =]
theorem isLocallyLipschitzNetwork_iff {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} :
    IsLocallyLipschitzNetwork net ↔
      ∀ i : Fin n, LocallyLipschitz (net.drift i) ∧ LocallyLipschitz (net.actuation i) := Iff.rfl

namespace ControlAffineNetwork

variable {n : ℕ} {N M : Fin n → ℕ}

/-- The $m$-th column $g_{i,m}(x_i) \in \mathbb{R}^{N_i}$ of the actuation matrix $g_i(x_i)$. -/
def actuationCol (net : ControlAffineNetwork n N M) (i : Fin n) (m : Fin (M i))
    (x_i : NodeState N i) : NodeState N i :=
  WithLp.toLp 2 (fun r : Fin (N i) ↦ net.actuation i x_i r m)

/-- Control actuation vector $g_i(x_i) u_i \in \mathbb{R}^{N_i}$. -/
def actuationVec (net : ControlAffineNetwork n N M) (i : Fin n)
    (x_i : NodeState N i) (u_i : ControlVec M i) : NodeState N i :=
  WithLp.toLp 2 (net.actuation i x_i *ᵥ u_i.ofLp)

/-- Coupled control-affine state dynamics $\dot{x}_i = f_i(\mathbf{x}_i) + g_i(x_i) u_i$ of
node `i`. -/
def nodeDynamics (net : ControlAffineNetwork n N M) (i : Fin n)
    (x1 : OneHopState net.edges N i) (u_i : ControlVec M i) : NodeState N i :=
  net.drift i x1 + net.actuationVec i x1.ofLp.1 u_i

/-- Full coupled network dynamics $x \mapsto (f_i(\mathbf{x}_i) + g_i(x_i) u_i)_{i \in [n]}$ on
`NetState n N`. -/
def networkDynamics (net : ControlAffineNetwork n N M)
    (x : NetState n N) (u : NetControl n M) : NetState n N :=
  WithLp.toLp 2 (fun i : Fin n ↦ net.nodeDynamics i (oneHopProj net.edges x i) (u i))

@[simp, grind =]
theorem actuationCol_apply (net : ControlAffineNetwork n N M) (i : Fin n) (m : Fin (M i))
    (x_i : NodeState N i) (r : Fin (N i)) :
    net.actuationCol i m x_i r = net.actuation i x_i r m := rfl

@[simp, grind =]
theorem networkDynamics_apply (net : ControlAffineNetwork n N M)
    (x : NetState n N) (u : NetControl n M) (i : Fin n) :
    net.networkDynamics x u i = net.nodeDynamics i (oneHopProj net.edges x i) (u i) := rfl

/-- Column expansion $g_i(x_i) u_i = \sum_{m} u_{i,m} g_{i,m}(x_i)$ in `NodeState N i`. -/
theorem actuationVec_eq_sum_smul_actuationCol (net : ControlAffineNetwork n N M) (i : Fin n)
    (x_i : NodeState N i) (u_i : ControlVec M i) :
    net.actuationVec i x_i u_i = ∑ m : Fin (M i), u_i m • net.actuationCol i m x_i := by
  ext r
  change (net.actuation i x_i *ᵥ u_i.ofLp) r =
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin (N i) ↦ ℝ) r)
      (∑ m : Fin (M i), u_i m • net.actuationCol i m x_i)
  rw [map_sum]
  unfold Matrix.mulVec dotProduct
  simp only [PiLp.proj_apply, PiLp.smul_apply, actuationCol_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

end ControlAffineNetwork

end GraphAndCarriers

/-! ### 3. Safety Sets, Coupled Lie Derivatives, and Second-Order Trajectory Calculus -/

section LieDerivativesAndTrajectoryCalculus

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Node-level safe set $\mathcal{C}_i = \{x_i \in \mathbb{R}^{N_i} : h_i(x_i) \ge 0\}$. -/
def nodeSafeSet {i : Fin n} (h_i : NodeState N i → ℝ) : Set (NodeState N i) :=
  {x_i | 0 ≤ h_i x_i}

/-- Definitional unfolding of `nodeSafeSet`. -/
theorem nodeSafeSet_def {i : Fin n} (h_i : NodeState N i → ℝ) :
    nodeSafeSet h_i = {x_i | 0 ≤ h_i x_i} := rfl

@[simp, grind =]
theorem mem_nodeSafeSet_iff {i : Fin n} {h_i : NodeState N i → ℝ} {x_i : NodeState N i} :
    x_i ∈ nodeSafeSet h_i ↔ 0 ≤ h_i x_i := Iff.rfl

/-- Coupled drift Lie derivative
$\mathcal{L}_{f_i} h_i(\mathbf{x}_i) = Dh_i(x_i)[f_i(\mathbf{x}_i)]$ on a 1-hop state `x1`. -/
noncomputable def lieDriftH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i) : ℝ :=
  fderiv ℝ h_i x1.ofLp.1 (net.drift i x1)

/-- Actuation Lie derivative vector $\mathcal{L}_{g_i} h_i(x_i) \in \mathbb{R}^{M_i}$ whose $m$-th
component is $Dh_i(x_i)[g_{i,m}(x_i)]$. -/
noncomputable def lieActuationH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) : ControlVec M i :=
  WithLp.toLp 2 (fun m : Fin (M i) ↦ fderiv ℝ h_i x_i (net.actuationCol i m x_i))

@[simp, grind =]
theorem lieActuationH_apply (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) (m : Fin (M i)) :
    lieActuationH net i h_i x_i m = fderiv ℝ h_i x_i (net.actuationCol i m x_i) := rfl

private lemma euclidean_inner_eq_sum_mul {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪v, w⟫_ℝ = ∑ m : Fin d, v m * w m := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Unconditional linearity identity
$\langle \mathcal{L}_{g_i} h_i(x_i), u_i \rangle_{\mathbb{R}} = Dh_i(x_i)[g_i(x_i) u_i]$. -/
theorem inner_lieActuationH_eq (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) (u_i : ControlVec M i) :
    ⟪lieActuationH net i h_i x_i, u_i⟫_ℝ = fderiv ℝ h_i x_i (net.actuationVec i x_i u_i) := by
  rw [euclidean_inner_eq_sum_mul, net.actuationVec_eq_sum_smul_actuationCol, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [lieActuationH_apply, map_smul, smul_eq_mul]
  ring

/-- First-order barrier derivative
$\dot{h}_i(\mathbf{x}_i, u_i) = \mathcal{L}_{f_i} h_i(\mathbf{x}_i) +
\langle \mathcal{L}_{g_i} h_i(x_i), u_i \rangle_{\mathbb{R}}$. -/
noncomputable def ControlAffineNetwork.hDot (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i) (u_i : ControlVec M i) : ℝ :=
  lieDriftH net i h_i x1 + ⟪lieActuationH net i h_i x1.ofLp.1, u_i⟫_ℝ

/-- Second-order self-drift Lie derivative $\mathcal{L}_{f_i}^2 h_i(\mathbf{x}_i)$, differentiating
$\mathcal{L}_{f_i} h_i(y, x_{\mathcal{N}_i^+})$ with respect to $y = x_i$ in direction
$f_i(\mathbf{x}_i)$. -/
noncomputable def lieDriftSqH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i) : ℝ :=
  fderiv ℝ (fun y : NodeState N i ↦ lieDriftH net i h_i (WithLp.toLp 2 (y, x1.ofLp.2)))
    x1.ofLp.1 (net.drift i x1)

/-- Second-order actuation matrix $Q_i(x_i) = \mathcal{L}_{g_i}^2 h_i(x_i) \in
\mathbb{R}^{M_i \times M_i}$ with $(m, \ell)$-entry
$D(\mathcal{L}_{g_{i,m}} h_i)(x_i)[g_{i,\ell}(x_i)]$. -/
noncomputable def lieActuationSqH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) : Matrix (Fin (M i)) (Fin (M i)) ℝ :=
  Matrix.of fun m ℓ ↦
    fderiv ℝ (fun y : NodeState N i ↦ (lieActuationH net i h_i y).ofLp m)
      x_i (net.actuationCol i ℓ x_i)

/-- Mixed drift-of-actuation Lie derivative vector
$\mathcal{L}_{f_i} \mathcal{L}_{g_i} h_i(\mathbf{x}_i)^\top \in \mathbb{R}^{M_i}$. -/
noncomputable def lieDriftActuationH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i) : ControlVec M i :=
  WithLp.toLp 2 (fun m : Fin (M i) ↦
    fderiv ℝ (fun y : NodeState N i ↦ (lieActuationH net i h_i y).ofLp m)
      x1.ofLp.1 (net.drift i x1))

/-- Mixed actuation-of-drift Lie derivative vector
$\mathcal{L}_{g_i} \mathcal{L}_{f_i} h_i(\mathbf{x}_i) \in \mathbb{R}^{M_i}$. -/
noncomputable def lieActuationDriftH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i) : ControlVec M i :=
  WithLp.toLp 2 (fun m : Fin (M i) ↦
    fderiv ℝ (fun y : NodeState N i ↦ lieDriftH net i h_i (WithLp.toLp 2 (y, x1.ofLp.2)))
      x1.ofLp.1 (net.actuationCol i m x1.ofLp.1))

/-- Combined cross-linear control coefficient
$q_i(\mathbf{x}_i) = \mathcal{L}_{f_i} \mathcal{L}_{g_i} h_i(\mathbf{x}_i)^\top +
\mathcal{L}_{g_i} \mathcal{L}_{f_i} h_i(\mathbf{x}_i) \in \mathbb{R}^{M_i}$. -/
noncomputable def crossLinearTerm (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i) : ControlVec M i :=
  lieDriftActuationH net i h_i x1 + lieActuationDriftH net i h_i x1

/-- Replaces the $j$-th incoming-neighbor slice of `x_N` by `y` while keeping all other incoming
neighbors unchanged. -/
def updateInNeighbor {edges : Finset (Fin n × Fin n)} {i : Fin n}
    (x_N : InNeighborState edges N i) (j : inNeighbors edges i) (y : NodeState N j.1) :
    InNeighborState edges N i :=
  WithLp.toLp 2 (Function.update x_N.ofLp j y)

/-- Coupled neighbor-drift Lie derivative $\mathcal{L}_{f_j} \mathcal{L}_{f_i} h_i(\mathbf{x}_i^+)$
measuring the uncontrolled drift influence of incoming neighbor $j \in \mathcal{N}_i^+$. -/
noncomputable def neighborLieDriftH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x2 : TwoHopState net.edges N i)
    (j : inNeighbors net.edges i) : ℝ :=
  fderiv ℝ
    (fun y : NodeState N j.1 ↦
      lieDriftH net i h_i (WithLp.toLp 2 (x2.ofLp.1.ofLp.1, updateInNeighbor x2.ofLp.1.ofLp.2 j y)))
    (x2.ofLp.1.ofLp.2 j) (net.drift j.1 (neighborOneHopOfTwoHop x2 j))

/-- Neighbor control-coupling vector
$a_{ij}(\mathbf{x}_i) = \mathcal{L}_{g_j} \mathcal{L}_{f_i} h_i(\mathbf{x}_i) \in \mathbb{R}^{M_j}$
measuring the effect of neighbor $j$'s control input $u_j$ on $\ddot{h}_i$. -/
noncomputable def neighborControlEffect (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x1 : OneHopState net.edges N i)
    (j : inNeighbors net.edges i) : ControlVec M j.1 :=
  WithLp.toLp 2 (fun m : Fin (M j.1) ↦
    fderiv ℝ
      (fun y : NodeState N j.1 ↦
        lieDriftH net i h_i (WithLp.toLp 2 (x1.ofLp.1, updateInNeighbor x1.ofLp.2 j y)))
      (x1.ofLp.2 j) (net.actuationCol j.1 m (x1.ofLp.2 j)))

/-- Euclidean quadratic form evaluation $u^\top Q u$ for $Q \in \mathbb{R}^{d \times d}$ and
$u \in \mathbb{R}^d$. -/
def quadFormEval {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct u.ofLp (Q *ᵥ u.ofLp)

/-- Exact second-order barrier derivative $\ddot{h}_i(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+},
\dot{u}_i)$ along the coupled control-affine network dynamics. -/
noncomputable def ControlAffineNetwork.hDDot (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x2 : TwoHopState net.edges N i)
    (u_i : ControlVec M i) (u_N : InNeighborControl net.edges M i)
    (uDot_i : ControlVec M i) : ℝ :=
  (∑ j : inNeighbors net.edges i,
      (neighborLieDriftH net i h_i x2 j +
        ⟪neighborControlEffect net i h_i x2.ofLp.1 j, u_N j⟫_ℝ)) +
    lieDriftSqH net i h_i x2.ofLp.1 +
    quadFormEval (lieActuationSqH net i h_i x2.ofLp.1.ofLp.1) u_i +
    ⟪lieActuationH net i h_i x2.ofLp.1.ofLp.1, uDot_i⟫_ℝ +
    ⟪crossLinearTerm net i h_i x2.ofLp.1, u_i⟫_ℝ

/-! #### Internal Continuous Linear Embeddings for Slice & Chain-Rule Calculus -/

private noncomputable def oneHopInlCLM {edges : Finset (Fin n × Fin n)} {i : Fin n} :
    NodeState N i →L[ℝ] OneHopState edges N i :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (NodeState N i) (InNeighborState edges N i)).symm
    |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (NodeState N i) (InNeighborState edges N i))

private noncomputable def inNeighborSingleCLM {edges : Finset (Fin n × Fin n)} {i : Fin n}
    (j : inNeighbors edges i) :
    NodeState N j.1 →L[ℝ] InNeighborState edges N i :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun k : inNeighbors edges i ↦ NodeState N k.1)).symm
    |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.single (R := ℝ) (φ := fun k : inNeighbors edges i ↦ NodeState N k.1) j)

private noncomputable def oneHopInrSingleCLM {edges : Finset (Fin n × Fin n)} {i : Fin n}
    (j : inNeighbors edges i) :
    NodeState N j.1 →L[ℝ] OneHopState edges N i :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (NodeState N i) (InNeighborState edges N i)).symm
    |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (NodeState N i) (InNeighborState edges N i))).comp
    (inNeighborSingleCLM j)

private noncomputable def matrixColCLM {r c : ℕ} (m : Fin c) :
    Matrix (Fin r) (Fin c) ℝ →L[ℝ] EuclideanSpace ℝ (Fin r) where
  toLinearMap :=
    { toFun := fun A ↦ WithLp.toLp 2 (fun k ↦ A k m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k ↦ (continuous_apply m).comp (continuous_apply k))

private lemma oneHop_eq_inl_add_sum {edges : Finset (Fin n × Fin n)} {i : Fin n}
    (x1 : OneHopState edges N i) :
    x1 = oneHopInlCLM x1.ofLp.1 +
      ∑ j : inNeighbors edges i, oneHopInrSingleCLM j (x1.ofLp.2 j) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change x1.fst = (WithLp.fstL 2 ℝ (NodeState N i) (InNeighborState edges N i))
      (oneHopInlCLM x1.ofLp.1 + ∑ j : inNeighbors edges i, oneHopInrSingleCLM j (x1.ofLp.2 j))
    rw [map_add, map_sum]
    simp [oneHopInlCLM, oneHopInrSingleCLM]
  · ext k r
    change x1.snd k r =
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun j : inNeighbors edges i ↦ NodeState N j.1) k).comp
        (WithLp.sndL 2 ℝ (NodeState N i) (InNeighborState edges N i)))
        (oneHopInlCLM x1.ofLp.1 + ∑ j : inNeighbors edges i, oneHopInrSingleCLM j (x1.ofLp.2 j)) r
    rw [map_add, map_sum]
    change x1.snd k r = (0 : NodeState N k.1) r +
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin (N k.1) ↦ ℝ) r)
        (∑ j : inNeighbors edges i,
          ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun j : inNeighbors edges i ↦ NodeState N j.1) k).comp
            (WithLp.sndL 2 ℝ (NodeState N i) (InNeighborState edges N i)))
            (oneHopInrSingleCLM j (x1.ofLp.2 j)))
    rw [map_sum, Finset.sum_eq_single k]
    · simp [oneHopInrSingleCLM, inNeighborSingleCLM]
    · intro j _ hjk
      simp [oneHopInrSingleCLM, inNeighborSingleCLM, Pi.single_eq_of_ne hjk.symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
private lemma toLp_node_slice_eq {edges : Finset (Fin n × Fin n)} {i : Fin n}
    (x1 : OneHopState edges N i) (y : NodeState N i) :
    WithLp.toLp 2 (y, x1.ofLp.2) = x1 + oneHopInlCLM (y - x1.ofLp.1) := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by ext r; simp [oneHopInlCLM]) (by ext k r; simp [oneHopInlCLM])
private lemma toLp_updateInNeighbor_eq {edges : Finset (Fin n × Fin n)} {i : Fin n}
    (x1 : OneHopState edges N i) (j : inNeighbors edges i) (y : NodeState N j.1) :
    WithLp.toLp 2 (x1.ofLp.1, updateInNeighbor x1.ofLp.2 j y) =
      x1 + oneHopInrSingleCLM j (y - x1.ofLp.2 j) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (by ext r; simp [oneHopInrSingleCLM]) ?_
  ext k r
  by_cases hkj : k = j
  · subst hkj; simp [updateInNeighbor, oneHopInrSingleCLM, inNeighborSingleCLM]
  · simp [updateInNeighbor, oneHopInrSingleCLM, inNeighborSingleCLM, hkj]

private lemma fderiv_node_slice {edges : Finset (Fin n × Fin n)} {i : Fin n}
    {Φ : OneHopState edges N i → ℝ} {x1 : OneHopState edges N i}
    (hΦ : DifferentiableAt ℝ Φ x1) (v : NodeState N i) :
    fderiv ℝ (fun y : NodeState N i ↦ Φ (WithLp.toLp 2 (y, x1.ofLp.2))) x1.ofLp.1 v =
      fderiv ℝ Φ x1 (oneHopInlCLM v) := by
  have haff : HasFDerivAt (fun y : NodeState N i ↦ x1 + oneHopInlCLM (y - x1.ofLp.1))
      oneHopInlCLM x1.ofLp.1 := by
    simpa using (oneHopInlCLM.hasFDerivAt.comp x1.ofLp.1
      ((hasFDerivAt_id x1.ofLp.1).sub_const x1.ofLp.1)).const_add x1
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ x1) (x1 + oneHopInlCLM (x1.ofLp.1 - x1.ofLp.1)) := by
    simpa using hΦ.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : NodeState N i ↦ Φ (WithLp.toLp 2 (y, x1.ofLp.2)))
      ((fderiv ℝ Φ x1).comp oneHopInlCLM) x1.ofLp.1 := by
    simpa only [Function.comp_def, ← toLp_node_slice_eq] using hΦ'.comp x1.ofLp.1 haff
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]

private lemma fderiv_neighbor_slice {edges : Finset (Fin n × Fin n)} {i : Fin n}
    {Φ : OneHopState edges N i → ℝ} {x1 : OneHopState edges N i}
    (hΦ : DifferentiableAt ℝ Φ x1) (j : inNeighbors edges i) (v : NodeState N j.1) :
    fderiv ℝ (fun y : NodeState N j.1 ↦
        Φ (WithLp.toLp 2 (x1.ofLp.1, updateInNeighbor x1.ofLp.2 j y))) (x1.ofLp.2 j) v =
      fderiv ℝ Φ x1 (oneHopInrSingleCLM j v) := by
  have haff : HasFDerivAt (fun y : NodeState N j.1 ↦ x1 + oneHopInrSingleCLM j (y - x1.ofLp.2 j))
      (oneHopInrSingleCLM j) (x1.ofLp.2 j) := by
    simpa using ((oneHopInrSingleCLM j).hasFDerivAt.comp (x1.ofLp.2 j)
      ((hasFDerivAt_id (x1.ofLp.2 j)).sub_const (x1.ofLp.2 j))).const_add x1
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ x1)
      (x1 + oneHopInrSingleCLM j (x1.ofLp.2 j - x1.ofLp.2 j)) := by
    simpa using hΦ.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun y : NodeState N j.1 ↦ Φ (WithLp.toLp 2 (x1.ofLp.1, updateInNeighbor x1.ofLp.2 j y)))
      ((fderiv ℝ Φ x1).comp (oneHopInrSingleCLM j)) (x1.ofLp.2 j) := by
    simpa only [Function.comp_def, ← toLp_updateInNeighbor_eq] using hΦ'.comp (x1.ofLp.2 j) haff
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]

private lemma differentiableAt_lieDriftH (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {x1 : OneHopState net.edges N i}
    (hh : ContDiff ℝ 2 h_i) (hf : DifferentiableAt ℝ (net.drift i) x1) :
    DifferentiableAt ℝ (lieDriftH net i h_i) x1 := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ h_i) x1.ofLp.1 :=
    (hh.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (hdf.comp x1
    (WithLp.fstL 2 ℝ (NodeState N i) (InNeighborState net.edges N i)).differentiableAt).clm_apply hf

private lemma differentiableAt_lieActuationH_coord (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {x_i : NodeState N i} (m : Fin (M i))
    (hh : ContDiff ℝ 2 h_i) (hg : DifferentiableAt ℝ (net.actuation i) x_i) :
    DifferentiableAt ℝ (fun y : NodeState N i ↦ (lieActuationH net i h_i y).ofLp m) x_i := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ h_i) x_i :=
    (hh.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact hdf.clm_apply ((matrixColCLM m).differentiableAt.comp x_i hg)

/-! #### Bridges to `Dynamics.lieDeriv` and `Dynamics.iteratedLieDeriv` on `NetState n N` -/

/-- Lifts a node-local scalar function $h_i : \mathbb{R}^{N_i} \to \mathbb{R}$ to `NetState n N`. -/
def liftNodeBarrier (i : Fin n) (h_i : NodeState N i → ℝ) (x : NetState n N) : ℝ :=
  h_i (x i)

/-- Lifts node `i`'s drift $f_i(\mathbf{x}_i)$ to a vector field on `NetState n N` supported on
the `i`-th node coordinate. -/
def liftNodeDriftField (net : ControlAffineNetwork n N M) (i : Fin n)
    (x : NetState n N) : NetState n N :=
  PiLp.single 2 i (net.drift i (oneHopProj net.edges x i))

/-- Lifts the $m$-th actuation column $g_{i,m}(x_i)$ to a vector field on `NetState n N` supported
on the `i`-th node coordinate. -/
def liftNodeActuationColField (net : ControlAffineNetwork n N M) (i : Fin n) (m : Fin (M i))
    (x : NetState n N) : NetState n N :=
  PiLp.single 2 i (net.actuationCol i m (x i))

private lemma fderiv_liftNodeBarrier_apply_single {i : Fin n} (h_i : NodeState N i → ℝ)
    (x : NetState n N) (v : NodeState N i) :
    fderiv ℝ (liftNodeBarrier i h_i) x (PiLp.single 2 i v) = fderiv ℝ h_i (x i) v := by
  by_cases hh : DifferentiableAt ℝ h_i (x i)
  · have hcomp : HasFDerivAt (liftNodeBarrier i h_i)
        ((fderiv ℝ h_i (x i)).comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := NodeState N) i)) x :=
      hh.hasFDerivAt.comp x (PiLp.proj (p := 2) (𝕜 := ℝ) (β := NodeState N) i).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    simp [PiLp.proj_apply]
  · have hnot : ¬ DifferentiableAt ℝ (liftNodeBarrier i h_i) x := fun hlift ↦ by
      let emb : NodeState N i →L[ℝ] NetState n N :=
        (PiLp.continuousLinearEquiv 2 ℝ (NodeState N)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single (R := ℝ) (φ := NodeState N) i)
      have haff : DifferentiableAt ℝ (fun y : NodeState N i ↦ x + emb (y - x i)) (x i) :=
        (emb.differentiableAt.comp (x i) (differentiableAt_id.sub_const (x i))).const_add x
      have heval : x + emb (x i - x i) = x := by simp [emb]
      have hcomp := (heval.symm ▸ hlift).comp (x i) haff
      have heq : (liftNodeBarrier i h_i) ∘ (fun y : NodeState N i ↦ x + emb (y - x i)) = h_i := by
        ext y; simp [liftNodeBarrier, emb]
      exact hh (heq ▸ hcomp)
    rw [fderiv_zero_of_not_differentiableAt hh, fderiv_zero_of_not_differentiableAt hnot]
    simp

/-- Agreement between the local coupled drift Lie derivative `lieDriftH` and `Dynamics.lieDeriv`
along `liftNodeDriftField` on `NetState n N`. -/
theorem lieDeriv_liftNodeDriftField_eq (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x : NetState n N) :
    Dynamics.lieDeriv (liftNodeDriftField net i) (liftNodeBarrier i h_i) x =
      lieDriftH net i h_i (oneHopProj net.edges x i) := by
  rw [Dynamics.lieDeriv_def]
  exact fderiv_liftNodeBarrier_apply_single h_i x (net.drift i (oneHopProj net.edges x i))

/-- Agreement between each coordinate of `lieActuationH` and `Dynamics.lieDeriv` along
`liftNodeActuationColField` on `NetState n N`. -/
theorem lieDeriv_liftNodeActuationColField_eq (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (m : Fin (M i)) (x : NetState n N) :
    Dynamics.lieDeriv (liftNodeActuationColField net i m) (liftNodeBarrier i h_i) x =
      lieActuationH net i h_i (x i) m := by
  rw [Dynamics.lieDeriv_def]
  exact fderiv_liftNodeBarrier_apply_single h_i x (net.actuationCol i m (x i))

/-- Agreement between the second-order local drift Lie derivative `lieDriftSqH` and
`Dynamics.iteratedLieDeriv` along `liftNodeDriftField` on `NetState n N`. -/
theorem iteratedLieDeriv_two_liftNodeDriftField_eq (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} (x : NetState n N) (hh : ContDiff ℝ 2 h_i)
    (hf : DifferentiableAt ℝ (net.drift i) (oneHopProj net.edges x i)) :
    Dynamics.iteratedLieDeriv (liftNodeDriftField net i) 2 (liftNodeBarrier i h_i) x =
      lieDriftSqH net i h_i (oneHopProj net.edges x i) := by
  rw [Dynamics.iteratedLieDeriv_two]
  have hfun : Dynamics.lieDeriv (liftNodeDriftField net i) (liftNodeBarrier i h_i) =
      fun z : NetState n N ↦ lieDriftH net i h_i (oneHopProj net.edges z i) :=
    funext (lieDeriv_liftNodeDriftField_eq net i h_i)
  rw [hfun, Dynamics.lieDeriv_def]
  let projCLM : NetState n N →L[ℝ] OneHopState net.edges N i :=
    oneHopInlCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := NodeState N) i) +
      ∑ j : inNeighbors net.edges i,
        (oneHopInrSingleCLM j).comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := NodeState N) j.1)
  have hproj_fn : (fun z : NetState n N ↦ oneHopProj net.edges z i) = projCLM := by
    ext z : 1
    rw [oneHop_eq_inl_add_sum (oneHopProj net.edges z i)]
    simp only [projCLM, add_apply, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    rfl
  have hproj_fderiv : HasFDerivAt (fun z : NetState n N ↦ oneHopProj net.edges z i) projCLM x :=
    hproj_fn ▸ projCLM.hasFDerivAt
  have hΦ : DifferentiableAt ℝ (lieDriftH net i h_i) (oneHopProj net.edges x i) :=
    differentiableAt_lieDriftH net i hh hf
  have hcomp_raw := hΦ.hasFDerivAt.comp x hproj_fderiv
  have hcomp : HasFDerivAt (fun z : NetState n N ↦ lieDriftH net i h_i (oneHopProj net.edges z i))
      ((fderiv ℝ (lieDriftH net i h_i) (oneHopProj net.edges x i)).comp projCLM) x := hcomp_raw
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hsingle : projCLM (liftNodeDriftField net i x) =
      oneHopInlCLM (net.drift i (oneHopProj net.edges x i)) := by
    simp only [projCLM, add_apply, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    have hzero : ∑ j : inNeighbors net.edges i,
        oneHopInrSingleCLM j (liftNodeDriftField net i x j.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hji : j.1 ≠ i := (mem_inNeighbors_iff.mp j.2).1
      have hval : liftNodeDriftField net i x j.1 = 0 := by
        simp [liftNodeDriftField, Pi.single_eq_of_ne hji]
      rw [hval, map_zero]
    rw [hzero, add_zero]
    simp [liftNodeDriftField]
  rw [hsingle, ← fderiv_node_slice hΦ]
  rfl

/-! #### Exact First- and Second-Order Trajectory Chain-Rule Theorems -/

/-- Exact first-order barrier derivative along a coupled control-affine trajectory: if node `i`
satisfies $\dot{x}_i(t) = f_i(\mathbf{x}_i(t)) + g_i(x_i(t)) u_i(t)$ and $h_i$ is differentiable at
$x_i(t)$, then $\frac{d}{ds}\big|_{s=t} h_i(x_i(s)) = \dot{h}_i(\mathbf{x}_i(t), u_i(t))$. -/
theorem hasDerivAt_barrier_comp (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {x : ℝ → NetState n N} {u : ℝ → NetControl n M} {t : ℝ}
    (hh : DifferentiableAt ℝ h_i (x t i))
    (hx_i : HasDerivAt (fun s ↦ x s i)
      (net.nodeDynamics i (oneHopProj net.edges (x t) i) (u t i)) t) :
    HasDerivAt (fun s ↦ h_i (x s i))
      (net.hDot i h_i (oneHopProj net.edges (x t) i) (u t i)) t := by
  have hcomp := hh.hasFDerivAt.comp_hasDerivAt t hx_i
  have hval : fderiv ℝ h_i (x t i) (net.nodeDynamics i (oneHopProj net.edges (x t) i) (u t i)) =
      net.hDot i h_i (oneHopProj net.edges (x t) i) (u t i) := by
    simp only [ControlAffineNetwork.nodeDynamics, ControlAffineNetwork.hDot, map_add,
      oneHopProj_fst, ← inner_lieActuationH_eq]
    rfl
  exact hval ▸ hcomp

/-- Exact second-order barrier derivative along a coupled control-affine trajectory: if $h_i$ is
$C^2$, $f_i$ and $g_i$ are differentiable at the current state, node `i` and every incoming
neighbor $j \in \mathcal{N}_i^+$ follow their coupled control-affine node dynamics, and $u_i$ has
time derivative $\dot{u}_i$ at $t$, then the derivative of $s \mapsto \dot{h}_i(\mathbf{x}_i(s),
u_i(s))$ at $t$ equals `net.hDDot` at $(\mathbf{x}_i^+(t), u_i(t), u_{\mathcal{N}_i^+}(t),
\dot{u}_i)$. -/
theorem hasDerivAt_hDot_eq_hDDot (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {x : ℝ → NetState n N} {u : ℝ → NetControl n M}
    {uDot_i : ControlVec M i} {t : ℝ}
    (hh : ContDiff ℝ 2 h_i)
    (hf : DifferentiableAt ℝ (net.drift i) (oneHopProj net.edges (x t) i))
    (hg : DifferentiableAt ℝ (net.actuation i) (x t i))
    (hx_i : HasDerivAt (fun s ↦ x s i)
      (net.nodeDynamics i (oneHopProj net.edges (x t) i) (u t i)) t)
    (hx_N : ∀ j : inNeighbors net.edges i,
      HasDerivAt (fun s ↦ x s j.1)
        (net.nodeDynamics j.1 (oneHopProj net.edges (x t) j.1) (u t j.1)) t)
    (hu_i : HasDerivAt (fun s ↦ u s i) uDot_i t) :
    HasDerivAt (fun s ↦ net.hDot i h_i (oneHopProj net.edges (x s) i) (u s i))
      (net.hDDot i h_i (twoHopProj net.edges (x t) i) (u t i)
        (inNeighborControlProj net.edges (u t) i) uDot_i) t := by
  let x1 := oneHopProj net.edges (x t) i
  let v_i := net.nodeDynamics i x1 (u t i)
  let v_N : (j : inNeighbors net.edges i) → NodeState N j.1 :=
    fun j ↦ net.nodeDynamics j.1 (oneHopProj net.edges (x t) j.1) (u t j.1)
  have hx1_deriv : HasDerivAt (fun s ↦ oneHopProj net.edges (x s) i)
      (oneHopInlCLM v_i + ∑ j : inNeighbors net.edges i, oneHopInrSingleCLM j (v_N j)) t := by
    have hsum : HasDerivAt
        (fun s ↦ ∑ j : inNeighbors net.edges i, oneHopInrSingleCLM j (x s j.1))
        (∑ j : inNeighbors net.edges i, oneHopInrSingleCLM j (v_N j)) t := by
      have hraw := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        ((oneHopInrSingleCLM j).hasFDerivAt.comp_hasDerivAt t (hx_N j) :
          HasDerivAt (fun s ↦ oneHopInrSingleCLM j (x s j.1)) (oneHopInrSingleCLM j (v_N j)) t)
      have hfn : (∑ j : inNeighbors net.edges i, fun s ↦ oneHopInrSingleCLM j (x s j.1)) =
          fun s ↦ ∑ j : inNeighbors net.edges i, oneHopInrSingleCLM j (x s j.1) := by
        ext s; simp
      exact hfn ▸ hraw
    have hadd := (oneHopInlCLM.hasFDerivAt.comp_hasDerivAt t hx_i).add hsum
    have heq : (fun s ↦ oneHopProj net.edges (x s) i) = fun s ↦ oneHopInlCLM (x s i) +
        ∑ j : inNeighbors net.edges i, oneHopInrSingleCLM j (x s j.1) :=
      funext fun s ↦ oneHop_eq_inl_add_sum (oneHopProj net.edges (x s) i)
    exact heq ▸ hadd
  have hΦ : DifferentiableAt ℝ (lieDriftH net i h_i) x1 := differentiableAt_lieDriftH net i hh hf
  have hTerm1_val : fderiv ℝ (lieDriftH net i h_i) x1
      (oneHopInlCLM v_i + ∑ j : inNeighbors net.edges i, oneHopInrSingleCLM j (v_N j)) =
      lieDriftSqH net i h_i x1 + ⟪lieActuationDriftH net i h_i x1, u t i⟫_ℝ +
        ∑ j : inNeighbors net.edges i,
          (neighborLieDriftH net i h_i (twoHopProj net.edges (x t) i) j +
            ⟪neighborControlEffect net i h_i x1 j, u t j.1⟫_ℝ) := by
    rw [map_add, map_sum]
    have hinl : fderiv ℝ (lieDriftH net i h_i) x1 (oneHopInlCLM v_i) =
        lieDriftSqH net i h_i x1 + ⟪lieActuationDriftH net i h_i x1, u t i⟫_ℝ := by
      simp only [v_i, ControlAffineNetwork.nodeDynamics, map_add, ← fderiv_node_slice hΦ]
      congr 1
      rw [euclidean_inner_eq_sum_mul, net.actuationVec_eq_sum_smul_actuationCol, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [lieActuationDriftH, WithLp.ofLp_toLp, map_smul, smul_eq_mul]
      ring
    have hinr : ∀ j : inNeighbors net.edges i,
        fderiv ℝ (lieDriftH net i h_i) x1 (oneHopInrSingleCLM j (v_N j)) =
          neighborLieDriftH net i h_i (twoHopProj net.edges (x t) i) j +
            ⟪neighborControlEffect net i h_i x1 j, u t j.1⟫_ℝ := fun j ↦ by
      simp only [v_N, ControlAffineNetwork.nodeDynamics, map_add, ← fderiv_neighbor_slice hΦ j]
      congr 1
      rw [euclidean_inner_eq_sum_mul, net.actuationVec_eq_sum_smul_actuationCol, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [neighborControlEffect, WithLp.ofLp_toLp, map_smul, smul_eq_mul,
        oneHopProj_fst, x1, oneHopProj_snd, inNeighborProj_apply]
      ring
    rw [hinl, Finset.sum_congr rfl fun j _ ↦ hinr j]
  have hTerm1_raw := hΦ.hasFDerivAt.comp_hasDerivAt t hx1_deriv
  have hTerm1 : HasDerivAt (fun s ↦ lieDriftH net i h_i (oneHopProj net.edges (x s) i))
      (lieDriftSqH net i h_i x1 + ⟪lieActuationDriftH net i h_i x1, u t i⟫_ℝ +
        ∑ j : inNeighbors net.edges i,
          (neighborLieDriftH net i h_i (twoHopProj net.edges (x t) i) j +
            ⟪neighborControlEffect net i h_i x1 j, u t j.1⟫_ℝ)) t :=
    hTerm1_val ▸ hTerm1_raw
  have hTerm2_coord : ∀ m : Fin (M i),
      HasDerivAt (fun s ↦ (lieActuationH net i h_i (x s i)) m * u s i m)
        ((lieDriftActuationH net i h_i x1 m +
            ∑ ℓ : Fin (M i), u t i ℓ * lieActuationSqH net i h_i (x t i) m ℓ) * u t i m +
          lieActuationH net i h_i (x t i) m * uDot_i m) t := fun m ↦ by
    have hΨm := differentiableAt_lieActuationH_coord net i m hh hg
    have hΨm_raw := hΨm.hasFDerivAt.comp_hasDerivAt t hx_i
    have hΨm_val : fderiv ℝ (fun y : NodeState N i ↦ (lieActuationH net i h_i y).ofLp m) (x t i)
        (net.nodeDynamics i x1 (u t i)) =
        lieDriftActuationH net i h_i x1 m +
          ∑ ℓ : Fin (M i), u t i ℓ * lieActuationSqH net i h_i (x t i) m ℓ := by
      simp only [ControlAffineNetwork.nodeDynamics, net.actuationVec_eq_sum_smul_actuationCol,
        map_add, map_sum, map_smul, smul_eq_mul]
      rfl
    have hΨm_deriv : HasDerivAt (fun s ↦ lieActuationH net i h_i (x s i) m)
        (lieDriftActuationH net i h_i x1 m +
          ∑ ℓ : Fin (M i), u t i ℓ * lieActuationSqH net i h_i (x t i) m ℓ) t :=
      hΨm_val ▸ hΨm_raw
    have hum_deriv : HasDerivAt (fun s ↦ u s i m) (uDot_i m) t :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin (M i) ↦ ℝ) m).hasFDerivAt.comp_hasDerivAt
        t hu_i
    exact hΨm_deriv.mul hum_deriv
  have hTerm2_sum :
      HasDerivAt (fun s ↦ ∑ m : Fin (M i), lieActuationH net i h_i (x s i) m * u s i m)
        (∑ m : Fin (M i), ((lieDriftActuationH net i h_i x1 m +
            ∑ ℓ : Fin (M i), u t i ℓ * lieActuationSqH net i h_i (x t i) m ℓ) * u t i m +
          lieActuationH net i h_i (x t i) m * uDot_i m)) t := by
    have hraw := HasDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦ hTerm2_coord m
    have hfn : (∑ m : Fin (M i), fun s ↦ lieActuationH net i h_i (x s i) m * u s i m) =
        fun s ↦ ∑ m : Fin (M i), lieActuationH net i h_i (x s i) m * u s i m := by
      ext s; simp
    exact hfn ▸ hraw
  have hTerm2_eq_fn : (fun s ↦ ⟪lieActuationH net i h_i (x s i), u s i⟫_ℝ) =
      fun s ↦ ∑ m : Fin (M i), lieActuationH net i h_i (x s i) m * u s i m :=
    funext fun s ↦ euclidean_inner_eq_sum_mul _ _
  have hTerm2_val : (∑ m : Fin (M i),
      ((lieDriftActuationH net i h_i x1 m +
          ∑ ℓ : Fin (M i), u t i ℓ * lieActuationSqH net i h_i (x t i) m ℓ) * u t i m +
        lieActuationH net i h_i (x t i) m * uDot_i m)) =
      ⟪lieDriftActuationH net i h_i x1, u t i⟫_ℝ +
        quadFormEval (lieActuationSqH net i h_i (x t i)) (u t i) +
        ⟪lieActuationH net i h_i (x t i), uDot_i⟫_ℝ := by
    simp only [add_mul, Finset.sum_add_distrib, ← euclidean_inner_eq_sum_mul]
    congr 1; congr 1
    unfold quadFormEval Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _
  have hTerm2 : HasDerivAt (fun s ↦ ⟪lieActuationH net i h_i (x s i), u s i⟫_ℝ)
      (⟪lieDriftActuationH net i h_i x1, u t i⟫_ℝ +
        quadFormEval (lieActuationSqH net i h_i (x t i)) (u t i) +
        ⟪lieActuationH net i h_i (x t i), uDot_i⟫_ℝ) t :=
    hTerm2_eq_fn ▸ (hTerm2_val ▸ hTerm2_sum)
  have hcomb := hTerm1.add hTerm2
  have hfinal : (lieDriftSqH net i h_i x1 + ⟪lieActuationDriftH net i h_i x1, u t i⟫_ℝ +
        ∑ j : inNeighbors net.edges i,
          (neighborLieDriftH net i h_i (twoHopProj net.edges (x t) i) j +
            ⟪neighborControlEffect net i h_i x1 j, u t j.1⟫_ℝ)) +
      (⟪lieDriftActuationH net i h_i x1, u t i⟫_ℝ +
        quadFormEval (lieActuationSqH net i h_i (x t i)) (u t i) +
        ⟪lieActuationH net i h_i (x t i), uDot_i⟫_ℝ) =
      net.hDDot i h_i (twoHopProj net.edges (x t) i) (u t i)
        (inNeighborControlProj net.edges (u t) i) uDot_i := by
    simp only [ControlAffineNetwork.hDDot, crossLinearTerm, inner_add_left, twoHopProj_fst,
      oneHopProj_fst, inNeighborControlProj_apply, x1]
    ring
  exact hfinal ▸ hcomb

end LieDerivativesAndTrajectoryCalculus

/-! ### 4. High-Order Control Barrier Functions, Node Capability, CCBFs & Forward Invariance -/

section CollaborativeCBF

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Zeroth-order barrier function $\psi_i^0(x_i) := h_i(x_i)$. -/
def psi0 {i : Fin n} (h_i : NodeState N i → ℝ) (x_i : NodeState N i) : ℝ := h_i x_i

/-- Definitional unfolding of `psi0`. -/
theorem psi0_def {i : Fin n} (h_i : NodeState N i → ℝ) (x_i : NodeState N i) :
    psi0 h_i x_i = h_i x_i := rfl

@[simp, grind =]
theorem psi0_apply {i : Fin n} (h_i : NodeState N i → ℝ) (x_i : NodeState N i) :
    psi0 h_i x_i = h_i x_i := rfl

/-- First-order high-order barrier function
$\psi_i^1(\mathbf{x}_i, u_i) := \dot{\psi}_i^0(\mathbf{x}_i, u_i) + \eta_i(\psi_i^0(x_i))$. -/
noncomputable def psi1 (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ)
    (x1 : OneHopState net.edges N i) (u_i : ControlVec M i) : ℝ :=
  net.hDot i h_i x1 u_i + η_i (psi0 h_i x1.ofLp.1)

/-- Time derivative $\dot{\psi}_i^1(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+})$ along $\dot{u}_i =
d(u_i)$, equal to $\ddot{h}_i(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+}, d(u_i)) +
\eta_i'(h_i(x_i)) \dot{h}_i(\mathbf{x}_i, u_i)$. -/
noncomputable def psi1Dot (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i : ℝ → ℝ)
    (x2 : TwoHopState net.edges N i) (u_i : ControlVec M i)
    (u_N : InNeighborControl net.edges M i) : ℝ :=
  net.hDDot i h_i x2 u_i u_N (d u_i) +
    deriv η_i (h_i x2.ofLp.1.ofLp.1) * net.hDot i h_i x2.ofLp.1 u_i

/-- Second-order high-order control barrier function
$\psi_i^2(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+}) := \dot{\psi}_i^1(\mathbf{x}_i^+, u_i,
u_{\mathcal{N}_i^+}) + \kappa_i(\psi_i^1(\mathbf{x}_i, u_i))$ under $\dot{u}_i = d(u_i)$. -/
noncomputable def psi2 (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ → ℝ)
    (x2 : TwoHopState net.edges N i) (u_i : ControlVec M i)
    (u_N : InNeighborControl net.edges M i) : ℝ :=
  psi1Dot net i h_i d η_i x2 u_i u_N + κ_i (psi1 net i h_i η_i x2.ofLp.1 u_i)

/-- Node `i`'s self-safety capability $c_i(\mathbf{x}_i^+, u_i)$, collecting all terms in
$\psi_i^2$ independent of incoming-neighbor controls $u_{\mathcal{N}_i^+}$. -/
noncomputable def nodeCapability (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ → ℝ)
    (x2 : TwoHopState net.edges N i) (u_i : ControlVec M i) : ℝ :=
  (∑ j : inNeighbors net.edges i, neighborLieDriftH net i h_i x2 j) +
    lieDriftSqH net i h_i x2.ofLp.1 +
    quadFormEval (lieActuationSqH net i h_i x2.ofLp.1.ofLp.1) u_i +
    ⟪crossLinearTerm net i h_i x2.ofLp.1, u_i⟫_ℝ +
    ⟪lieActuationH net i h_i x2.ofLp.1.ofLp.1, d u_i⟫_ℝ +
    deriv η_i (h_i x2.ofLp.1.ofLp.1) * net.hDot i h_i x2.ofLp.1 u_i +
    κ_i (net.hDot i h_i x2.ofLp.1 u_i + η_i (h_i x2.ofLp.1.ofLp.1))

/-- Expansion of $\psi_i^2$ directly in terms of $\ddot{h}_i$, $\dot{\eta}_i$, and $\kappa_i$. -/
theorem psi2_eq_hDDot_add (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ → ℝ)
    (x2 : TwoHopState net.edges N i) (u_i : ControlVec M i)
    (u_N : InNeighborControl net.edges M i) :
    psi2 net i h_i d η_i κ_i x2 u_i u_N =
      net.hDDot i h_i x2 u_i u_N (d u_i) +
        deriv η_i (h_i x2.ofLp.1.ofLp.1) * net.hDot i h_i x2.ofLp.1 u_i +
        κ_i (net.hDot i h_i x2.ofLp.1 u_i + η_i (h_i x2.ofLp.1.ofLp.1)) := rfl

/-- Decomposition $\psi_i^2(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+}) =
\sum_{j \in \mathcal{N}_i^+} \langle a_{ij}(\mathbf{x}_i), u_j \rangle_{\mathbb{R}} +
c_i(\mathbf{x}_i^+, u_i)$ into incoming-neighbor control effects and node `i`'s capability. -/
theorem psi2_eq_sum_neighborControlEffect_add_nodeCapability
    (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ → ℝ)
    (x2 : TwoHopState net.edges N i) (u_i : ControlVec M i)
    (u_N : InNeighborControl net.edges M i) :
    psi2 net i h_i d η_i κ_i x2 u_i u_N =
      (∑ j : inNeighbors net.edges i,
          ⟪neighborControlEffect net i h_i x2.ofLp.1 j, u_N j⟫_ℝ) +
        nodeCapability net i h_i d η_i κ_i x2 u_i := by
  simp only [psi2, psi1Dot, ControlAffineNetwork.hDDot, psi1, psi0, nodeCapability,
    Finset.sum_add_distrib]
  ring

/-- Quadratic-program expansion of `nodeCapability` for linear comparison functions
$\eta_i(z) = \eta z$ and $\kappa_i(z) = \kappa z$, grouping $(\eta + \kappa)$ into the linear
control term $q_i(\mathbf{x}_i) + (\eta + \kappa) \mathcal{L}_{g_i} h_i(x_i)$. -/
theorem nodeCapability_linear (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η κ : ℝ)
    (x2 : TwoHopState net.edges N i) (u_i : ControlVec M i) :
    nodeCapability net i h_i d (fun z ↦ η * z) (fun z ↦ κ * z) x2 u_i =
      (∑ j : inNeighbors net.edges i, neighborLieDriftH net i h_i x2 j) +
        lieDriftSqH net i h_i x2.ofLp.1 +
        quadFormEval (lieActuationSqH net i h_i x2.ofLp.1.ofLp.1) u_i +
        κ * η * h_i x2.ofLp.1.ofLp.1 +
        (η + κ) * lieDriftH net i h_i x2.ofLp.1 +
        ⟪lieActuationH net i h_i x2.ofLp.1.ofLp.1, d u_i⟫_ℝ +
        ⟪crossLinearTerm net i h_i x2.ofLp.1 +
          (η + κ) • lieActuationH net i h_i x2.ofLp.1.ofLp.1, u_i⟫_ℝ := by
  have hd : deriv (fun z : ℝ ↦ η * z) (h_i x2.ofLp.1.ofLp.1) = η := by simp
  simp only [nodeCapability, hd, ControlAffineNetwork.hDot, inner_add_left, real_inner_smul_left]
  ring

/-- Trajectory chain rule for $\psi_i^1$: along coupled network dynamics with $\dot{u}_i(t) =
d(u_i(t))$ and differentiable $\eta_i$ at $h_i(x_i(t))$, the function
$s \mapsto \psi_i^1(\mathbf{x}_i(s), u_i(s))$ has derivative `psi1Dot`, so its time derivative
plus $\kappa_i(\psi_i^1)$ equals $\psi_i^2$. -/
theorem hasDerivAt_psi1_add_kappa_eq_psi2 (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {d : ControlVec M i → ControlVec M i} {η_i κ_i : ℝ → ℝ}
    {x : ℝ → NetState n N} {u : ℝ → NetControl n M} {t : ℝ}
    (hh : ContDiff ℝ 2 h_i)
    (hη : DifferentiableAt ℝ η_i (h_i (x t i)))
    (hf : DifferentiableAt ℝ (net.drift i) (oneHopProj net.edges (x t) i))
    (hg : DifferentiableAt ℝ (net.actuation i) (x t i))
    (hx_i : HasDerivAt (fun s ↦ x s i)
      (net.nodeDynamics i (oneHopProj net.edges (x t) i) (u t i)) t)
    (hx_N : ∀ j : inNeighbors net.edges i,
      HasDerivAt (fun s ↦ x s j.1)
        (net.nodeDynamics j.1 (oneHopProj net.edges (x t) j.1) (u t j.1)) t)
    (hu_i : HasDerivAt (fun s ↦ u s i) (d (u t i)) t) :
    HasDerivAt (fun s ↦ psi1 net i h_i η_i (oneHopProj net.edges (x s) i) (u s i))
        (psi1Dot net i h_i d η_i (twoHopProj net.edges (x t) i) (u t i)
          (inNeighborControlProj net.edges (u t) i)) t ∧
      psi1Dot net i h_i d η_i (twoHopProj net.edges (x t) i) (u t i)
          (inNeighborControlProj net.edges (u t) i) +
        κ_i (psi1 net i h_i η_i (oneHopProj net.edges (x t) i) (u t i)) =
        psi2 net i h_i d η_i κ_i (twoHopProj net.edges (x t) i) (u t i)
          (inNeighborControlProj net.edges (u t) i) := by
  refine ⟨?_, rfl⟩
  have hbar := hasDerivAt_barrier_comp net i (hh.differentiable two_ne_zero (x t i)) hx_i
  exact (hasDerivAt_hDot_eq_hDDot net i hh hf hg hx_i hx_N hu_i).add (hη.hasDerivAt.comp t hbar)

/-- First high-order constraint set
$\mathcal{C}_i^1 = \{\mathbf{x}_i \in \mathbb{R}^{N_i + N_i^+} : \psi_i^0(x_i) \ge 0\}$. -/
def constraintSet1 (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) : Set (OneHopState net.edges N i) :=
  {x1 | 0 ≤ psi0 h_i x1.ofLp.1}

/-- Second high-order constraint set
$\mathcal{C}_i^2 = \{\mathbf{x}_i \in \mathbb{R}^{N_i + N_i^+} :
\exists u_i \in \mathcal{U}_i,\; \psi_i^1(\mathbf{x}_i, u_i) \ge 0\}$. -/
def constraintSet2 (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (U_i : Set (ControlVec M i)) :
    Set (OneHopState net.edges N i) :=
  {x1 | ∃ u_i ∈ U_i, 0 ≤ psi1 net i h_i η_i x1 u_i}

@[simp, grind =]
theorem mem_constraintSet1_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {x1 : OneHopState net.edges N i} :
    x1 ∈ constraintSet1 net i h_i ↔ 0 ≤ h_i x1.ofLp.1 := Iff.rfl

@[simp, grind =]
theorem mem_constraintSet2_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {η_i : ℝ → ℝ} {U_i : Set (ControlVec M i)}
    {x1 : OneHopState net.edges N i} :
    x1 ∈ constraintSet2 net i h_i η_i U_i ↔ ∃ u_i ∈ U_i, 0 ≤ psi1 net i h_i η_i x1 u_i := Iff.rfl

/-- Collaborative control barrier function (CCBF) predicate for node `i`: $h_i \in C^2$,
$\eta_i, \kappa_i$ are extended class-$\mathcal{K}$ comparison functions with $\eta_i \in C^1$,
$d$ is locally Lipschitz, and for every 2-hop state $\mathbf{x}_i^+$ whose 1-hop projection lies in
$\mathcal{C}_i^1 \cap \mathcal{C}_i^2$ there exist admissible local and incoming-neighbor controls
$(u_i, u_{\mathcal{N}_i^+}) \in \mathcal{U}_i \times \mathcal{U}_{\mathcal{N}_i^+}$ satisfying
$\psi_i^2(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+}) \ge 0$. -/
def IsCollaborativeCBF (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ → ℝ)
    (U_i : Set (ControlVec M i))
    (U_N : (j : inNeighbors net.edges i) → Set (ControlVec M j.1)) : Prop :=
  ContDiff ℝ 2 h_i ∧ IsExtendedClassK η_i ∧ IsExtendedClassK κ_i ∧
    ContDiff ℝ 1 η_i ∧ LocallyLipschitz d ∧
    ∀ x2 : TwoHopState net.edges N i,
      x2.ofLp.1 ∈ constraintSet1 net i h_i ∩ constraintSet2 net i h_i η_i U_i →
      ∃ u_i ∈ U_i, ∃ u_N : InNeighborControl net.edges M i,
        (∀ j : inNeighbors net.edges i, u_N j ∈ U_N j) ∧
          0 ≤ psi2 net i h_i d η_i κ_i x2 u_i u_N

/-- Definitional unfolding of `IsCollaborativeCBF`. -/
theorem isCollaborativeCBF_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ → ℝ)
    (U_i : Set (ControlVec M i))
    (U_N : (j : inNeighbors net.edges i) → Set (ControlVec M j.1)) :
    IsCollaborativeCBF net i h_i d η_i κ_i U_i U_N =
      (ContDiff ℝ 2 h_i ∧ IsExtendedClassK η_i ∧ IsExtendedClassK κ_i ∧
        ContDiff ℝ 1 η_i ∧ LocallyLipschitz d ∧
        ∀ x2 : TwoHopState net.edges N i,
          x2.ofLp.1 ∈ constraintSet1 net i h_i ∩ constraintSet2 net i h_i η_i U_i →
          ∃ u_i ∈ U_i, ∃ u_N : InNeighborControl net.edges M i,
            (∀ j : inNeighbors net.edges i, u_N j ∈ U_N j) ∧
              0 ≤ psi2 net i h_i d η_i κ_i x2 u_i u_N) := rfl

@[simp, grind =]
theorem isCollaborativeCBF_iff {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d : ControlVec M i → ControlVec M i} {η_i κ_i : ℝ → ℝ}
    {U_i : Set (ControlVec M i)}
    {U_N : (j : inNeighbors net.edges i) → Set (ControlVec M j.1)} :
    IsCollaborativeCBF net i h_i d η_i κ_i U_i U_N ↔
      ContDiff ℝ 2 h_i ∧ IsExtendedClassK η_i ∧ IsExtendedClassK κ_i ∧
        ContDiff ℝ 1 η_i ∧ LocallyLipschitz d ∧
        ∀ x2 : TwoHopState net.edges N i,
          x2.ofLp.1 ∈ constraintSet1 net i h_i ∩ constraintSet2 net i h_i η_i U_i →
          ∃ u_i ∈ U_i, ∃ u_N : InNeighborControl net.edges M i,
            (∀ j : inNeighbors net.edges i, u_N j ∈ U_N j) ∧
              0 ≤ psi2 net i h_i d η_i κ_i x2 u_i u_N := Iff.rfl

/-- Maximum safety capability $\bar{c}_i = \sup_{u_i \in \overline{\mathcal{U}}_i}
c_i(\mathbf{x}_i^+, u_i)$ over an allowable control set `Ubar`. -/
noncomputable def maxNodeCapability (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ → ℝ)
    (x2 : TwoHopState net.edges N i) (Ubar : Set (ControlVec M i)) : ℝ :=
  sSup ((nodeCapability net i h_i d η_i κ_i x2) '' Ubar)

/-- Continuity of `quadFormEval Q` on $\mathbb{R}^d$. -/
theorem continuous_quadFormEval {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (quadFormEval Q) := by
  unfold quadFormEval Matrix.mulVec dotProduct
  fun_prop

/-- Continuity of $u_i \mapsto c_i(\mathbf{x}_i^+, u_i)$ when $d$ is locally Lipschitz and
$\kappa_i$ is continuous. -/
theorem continuous_nodeCapability (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (η_i : ℝ → ℝ) {κ_i : ℝ → ℝ} (x2 : TwoHopState net.edges N i)
    (hd : LocallyLipschitz d) (hκ : Continuous κ_i) :
    Continuous (nodeCapability net i h_i d η_i κ_i x2) := by
  have hhDot_cont : Continuous (fun u_i : ControlVec M i ↦ net.hDot i h_i x2.ofLp.1 u_i) :=
    continuous_const.add (continuous_const.inner continuous_id)
  unfold nodeCapability
  refine (((((continuous_const.add (continuous_quadFormEval _)).add
    (continuous_const.inner continuous_id)).add
    (continuous_const.inner hd.continuous)).add
    (continuous_const.mul hhDot_cont)).add
    (hκ.comp (hhDot_cont.add continuous_const)))

/-- Attainment of the maximum node capability $\bar{c}_i = \max_{u_i \in \overline{\mathcal{U}}_i}
c_i(\mathbf{x}_i^+, u_i)$ on any nonempty compact allowable control set `Ubar`. -/
theorem isGreatest_nodeCapability_of_isCompact (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (η_i : ℝ → ℝ) {κ_i : ℝ → ℝ} (x2 : TwoHopState net.edges N i)
    {Ubar : Set (ControlVec M i)}
    (hcomp : IsCompact Ubar) (hne : Ubar.Nonempty)
    (hd : LocallyLipschitz d) (hκ : Continuous κ_i) :
    IsGreatest ((nodeCapability net i h_i d η_i κ_i x2) '' Ubar)
      (maxNodeCapability net i h_i d η_i κ_i x2 Ubar) := by
  have himg_comp : IsCompact ((nodeCapability net i h_i d η_i κ_i x2) '' Ubar) :=
    hcomp.image (continuous_nodeCapability net i h_i η_i x2 hd hκ)
  exact ⟨himg_comp.sSup_mem (hne.image _), fun _ hy ↦ le_csSup himg_comp.bddAbove hy⟩

/-! #### Scalar Comparison Lemma & High-Order Barrier Forward Safety Invariance -/

/-- Scalar barrier differential-inequality comparison principle: if $\varphi : \mathbb{R} \to
\mathbb{R}$ is differentiable on $[t_0, T]$ with $\varphi(t_0) \ge 0$, $\alpha(z) \le 0$ whenever
$z < 0$, and $\varphi'(t) + \alpha(\varphi(t)) \ge 0$ for all $t \in [t_0, T]$, then
$\varphi(t) \ge 0$ for all $t \in [t_0, T]$. -/
theorem nonneg_of_hasDerivAt_add_nonneg {φ φ' α : ℝ → ℝ} {t₀ T : ℝ}
    (hderiv : ∀ t ∈ Set.Icc t₀ T, HasDerivAt φ (φ' t) t)
    (h0 : 0 ≤ φ t₀)
    (hα : ∀ z < 0, α z ≤ 0)
    (hineq : ∀ t ∈ Set.Icc t₀ T, 0 ≤ φ' t + α (φ t)) :
    ∀ t ∈ Set.Icc t₀ T, 0 ≤ φ t := by
  intro t₁ ht₁
  by_contra hneg_not
  have hneg : φ t₁ < 0 := not_le.mp hneg_not
  have hsub₁ : Set.Icc t₀ t₁ ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht₁.2
  have hcont₁ : ContinuousOn φ (Set.Icc t₀ t₁) :=
    fun s hs ↦ (hderiv s (hsub₁ hs)).continuousAt.continuousWithinAt
  let S : Set ℝ := {s ∈ Set.Icc t₀ t₁ | 0 ≤ φ s}
  have ht₀_mem : t₀ ∈ S := ⟨⟨le_rfl, ht₁.1⟩, h0⟩
  have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let tStar : ℝ := sSup S
  have ht₀_le : t₀ ≤ tStar := le_csSup hS_bdd ht₀_mem
  have htStar_le : tStar ≤ t₁ := csSup_le hS_ne fun _ hs ↦ hs.1.2
  have hφ_tStar : 0 ≤ φ tStar := by
    by_contra hlt_not
    have hlt : φ tStar < 0 := not_le.mp hlt_not
    have hnhds := (hcont₁ tStar ⟨ht₀_le, htStar_le⟩).tendsto (Iio_mem_nhds hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    have hupper : ∀ s ∈ S, s ≤ tStar - δ := fun s hs ↦ by
      by_contra hs_gt
      have hdist : dist s tStar < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_csSup hS_bdd hs))]
        linarith
      have hφs_lt : φ s < 0 := hball ⟨hdist, hs.1⟩
      linarith [hs.2]
    linarith [csSup_le hS_ne hupper]
  have htStar_lt : tStar < t₁ := lt_of_le_of_ne htStar_le fun heq ↦ by
    rw [heq] at hφ_tStar; linarith
  let m : ℝ := (φ t₁ - φ tStar) / (t₁ - tStar)
  let g : ℝ → ℝ := fun s ↦ φ s - m * (s - tStar)
  have hg_cont : ContinuousOn g (Set.Icc tStar t₁) :=
    (hcont₁.mono (Set.Icc_subset_Icc_left ht₀_le)).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_eq : g tStar = g t₁ := by
    have hne : t₁ - tStar ≠ 0 := sub_ne_zero.mpr htStar_lt.ne'
    simp only [g, m, sub_self, mul_zero, sub_zero]; field_simp [hne]; ring
  have hg_deriv : ∀ s ∈ Set.Ioo tStar t₁, HasDerivAt g (φ' s - m) s := fun s hs ↦ by
    have hs_T : s ∈ Set.Icc t₀ T := ⟨ht₀_le.trans hs.1.le, hs.2.le.trans ht₁.2⟩
    have hlin : HasDerivAt (fun r ↦ m * (r - tStar)) m s := by
      simpa using ((hasDerivAt_id s).sub_const tStar).const_mul m
    exact (hderiv s hs_T).sub hlin
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_zero htStar_lt hg_cont hg_eq hg_deriv
  have hc_T : c ∈ Set.Icc t₀ T := ⟨ht₀_le.trans hc_mem.1.le, hc_mem.2.le.trans ht₁.2⟩
  have hc_not_S : c ∉ S := fun hcS ↦ not_lt_of_ge (le_csSup hS_bdd hcS) hc_mem.1
  have hφc_neg : φ c < 0 :=
    not_le.mp fun hge ↦ hc_not_S ⟨⟨ht₀_le.trans hc_mem.1.le, hc_mem.2.le⟩, hge⟩
  have hm_neg : m < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr htStar_lt)
  linarith [hineq c hc_T, hα (φ c) hφc_neg]

/-- High-order collaborative barrier forward safety invariance: along any coupled control-affine
network trajectory $(x(t), u(t))$ on $[t_0, T]$ with $\dot{u}_i(t) = d(u_i(t))$, extended
class-$\mathcal{K}$ functions $\eta_i, \kappa_i$ ($\eta_i \in C^1$), $h_i \in C^2$, initial
satisfaction $x_i(t_0) \in \mathcal{C}_i$ and $\psi_i^1(\mathbf{x}_i(t_0), u_i(t_0)) \ge 0$, and
collaborative barrier condition $\psi_i^2(\mathbf{x}_i^+(t), u_i(t), u_{\mathcal{N}_i^+}(t)) \ge 0$
throughout $[t_0, T]$, both $\psi_i^1(\mathbf{x}_i(t), u_i(t)) \ge 0$ and $x_i(t) \in \mathcal{C}_i$
hold for all $t \in [t_0, T]$. -/
theorem psi1_and_barrier_nonneg_of_psi2_nonneg (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {d : ControlVec M i → ControlVec M i} {η_i κ_i : ℝ → ℝ}
    {x : ℝ → NetState n N} {u : ℝ → NetControl n M} {t₀ T : ℝ}
    (hh : ContDiff ℝ 2 h_i) (hηK : IsExtendedClassK η_i) (hκK : IsExtendedClassK κ_i)
    (hηC1 : ContDiff ℝ 1 η_i)
    (hf : ∀ t ∈ Set.Icc t₀ T, DifferentiableAt ℝ (net.drift i) (oneHopProj net.edges (x t) i))
    (hg : ∀ t ∈ Set.Icc t₀ T, DifferentiableAt ℝ (net.actuation i) (x t i))
    (hx_i : ∀ t ∈ Set.Icc t₀ T,
      HasDerivAt (fun s ↦ x s i) (net.nodeDynamics i (oneHopProj net.edges (x t) i) (u t i)) t)
    (hx_N : ∀ t ∈ Set.Icc t₀ T, ∀ j : inNeighbors net.edges i,
      HasDerivAt (fun s ↦ x s j.1)
        (net.nodeDynamics j.1 (oneHopProj net.edges (x t) j.1) (u t j.1)) t)
    (hu_i : ∀ t ∈ Set.Icc t₀ T, HasDerivAt (fun s ↦ u s i) (d (u t i)) t)
    (h0_init : x t₀ i ∈ nodeSafeSet h_i)
    (hpsi1_init : 0 ≤ psi1 net i h_i η_i (oneHopProj net.edges (x t₀) i) (u t₀ i))
    (hpsi2 : ∀ t ∈ Set.Icc t₀ T, 0 ≤ psi2 net i h_i d η_i κ_i (twoHopProj net.edges (x t) i)
      (u t i) (inNeighborControlProj net.edges (u t) i)) :
    ∀ t ∈ Set.Icc t₀ T,
      0 ≤ psi1 net i h_i η_i (oneHopProj net.edges (x t) i) (u t i) ∧
        x t i ∈ nodeSafeSet h_i := by
  have hpsi1_all : ∀ t ∈ Set.Icc t₀ T,
      0 ≤ psi1 net i h_i η_i (oneHopProj net.edges (x t) i) (u t i) :=
    nonneg_of_hasDerivAt_add_nonneg
      (φ' := fun s ↦ psi1Dot net i h_i d η_i (twoHopProj net.edges (x s) i) (u s i)
        (inNeighborControlProj net.edges (u s) i)) (α := κ_i)
      (fun s hs ↦ (hasDerivAt_psi1_add_kappa_eq_psi2 net i (κ_i := κ_i) hh
        (hηC1.differentiable one_ne_zero (h_i (x s i)))
        (hf s hs) (hg s hs) (hx_i s hs) (hx_N s hs) (hu_i s hs)).1)
      hpsi1_init (fun _ hz ↦ hκK.nonpos_of_neg hz) hpsi2
  have hbar_all : ∀ t ∈ Set.Icc t₀ T, 0 ≤ h_i (x t i) :=
    nonneg_of_hasDerivAt_add_nonneg
      (φ' := fun s ↦ net.hDot i h_i (oneHopProj net.edges (x s) i) (u s i)) (α := η_i)
      (fun s hs ↦ hasDerivAt_barrier_comp net i (hh.differentiable two_ne_zero (x s i))
        (hx_i s hs))
      h0_init (fun _ hz ↦ hηK.nonpos_of_neg hz) hpsi1_all
  exact fun t ht ↦ ⟨hpsi1_all t ht, hbar_all t ht⟩

end CollaborativeCBF

/-! ### 5. Concrete Coupled 2-Node Benchmark Witness -/

section BenchmarkWitness

/-- State/control dimension assignment `N = fun _ ↦ 1` for a coupled 2-node benchmark network. -/
abbrev benchmarkDim : Fin 2 → ℕ := fun _ ↦ 1

/-- Directed edge set `{(0, 1)}` coupling node `1` into node `0`'s dynamics. -/
def benchmarkEdges : Finset (Fin 2 × Fin 2) := {(0, 1)}

/-- Node `1` is an incoming neighbor of node `0` in `benchmarkEdges`. -/
theorem mem_benchmarkEdges_inNeighbors : (1 : Fin 2) ∈ inNeighbors benchmarkEdges 0 := by decide

/-- Concrete coupled 2-node control-affine network on `Fin 2`:
node `0` evolves as $\dot{x}_0 = -x_0 + x_1 + u_0$, and node `1` evolves as
$\dot{x}_1 = -x_1 + u_1$. -/
def benchmarkNetwork : ControlAffineNetwork 2 benchmarkDim benchmarkDim where
  edges := benchmarkEdges
  drift i x1 :=
    if h : i = 0 then
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        -(x1.ofLp.1 0) + x1.ofLp.2 ⟨1, h ▸ mem_benchmarkEdges_inNeighbors⟩ 0)
    else
      WithLp.toLp 2 (fun _ : Fin 1 ↦ -(x1.ofLp.1 0))
  actuation _ _ := Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Affine safety barrier $h_0(x_0) = 1 - x_{0,0}$ on node `0` of `benchmarkNetwork`. -/
def benchmarkBarrier (x0 : NodeState benchmarkDim 0) : ℝ := 1 - x0 0

private lemma fderiv_benchmarkBarrier_eq (y : NodeState benchmarkDim 0) :
    fderiv ℝ benchmarkBarrier y = -(PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0) := by
  have h : HasFDerivAt benchmarkBarrier
      (0 - PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0) y :=
    (hasFDerivAt_const (1 : ℝ) y).sub
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  simpa only [zero_sub] using h.fderiv

/-- The coupled 2-node benchmark network satisfies `IsLocallyLipschitzNetwork`. -/
theorem isLocallyLipschitzNetwork_benchmarkNetwork :
    IsLocallyLipschitzNetwork benchmarkNetwork := by
  intro i
  refine ⟨?_, (LipschitzWith.const (Matrix.of fun _ _ ↦ (1 : ℝ))).locallyLipschitz⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · let L : OneHopState benchmarkEdges benchmarkDim 0 →L[ℝ] NodeState benchmarkDim 0 :=
      { toLinearMap :=
          { toFun := fun x1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
              -(x1.ofLp.1 0) + x1.ofLp.2 ⟨1, mem_benchmarkEdges_inNeighbors⟩ 0)
            map_add' := fun x1 y1 ↦ by ext k; simp; ring
            map_smul' := fun c x1 ↦ by ext k; simp; ring }
        cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).continuous.comp
            (WithLp.fstL 2 ℝ _ _).continuous).neg).add
          ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).continuous.comp
            ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun j : inNeighbors benchmarkEdges 0 ↦
              NodeState benchmarkDim j.1) ⟨1, mem_benchmarkEdges_inNeighbors⟩).continuous.comp
              (WithLp.sndL 2 ℝ _ _).continuous))) }
    have heq : benchmarkNetwork.drift 0 = L := by ext x1 k; simp [benchmarkNetwork, L]
    rw [heq]; exact L.lipschitzWith.locallyLipschitz
  · let L : OneHopState benchmarkEdges benchmarkDim 1 →L[ℝ] NodeState benchmarkDim 1 :=
      { toLinearMap :=
          { toFun := fun x1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -(x1.ofLp.1 0))
            map_add' := fun x1 y1 ↦ by ext k; simp; ring
            map_smul' := fun c x1 ↦ by ext k; simp }
        cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).continuous.comp
            (WithLp.fstL 2 ℝ _ _).continuous).neg) }
    have heq : benchmarkNetwork.drift 1 = L := by ext x1 k; simp [benchmarkNetwork, L]
    rw [heq]; exact L.lipschitzWith.locallyLipschitz

/-- `benchmarkBarrier` is a genuine collaborative control barrier function (`IsCollaborativeCBF`)
for node `0` of `benchmarkNetwork` with unit linear comparison gains $\eta(z) = z$, $\kappa(z) = z$,
zero control-rate drift $d = 0$, and unconstrained Euclidean controls $\mathcal{U} = \mathbb{R}$. -/
theorem isCollaborativeCBF_benchmarkBarrier :
    IsCollaborativeCBF benchmarkNetwork 0 benchmarkBarrier (fun _ ↦ 0) id id Set.univ
      (fun _ ↦ Set.univ) := by
  refine ⟨contDiff_const.sub
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).contDiff,
    isExtendedClassK_id, isExtendedClassK_id, contDiff_id,
    (LipschitzWith.const 0).locallyLipschitz, ?_⟩
  intro x2 _
  have hact_all : ∀ y : NodeState benchmarkDim 0,
      lieActuationH benchmarkNetwork 0 benchmarkBarrier y =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := fun y ↦ by
    ext m; fin_cases m
    simp [lieActuationH, fderiv_benchmarkBarrier_eq, ControlAffineNetwork.actuationCol,
      benchmarkNetwork]
  have hconst0 : (fun y : NodeState benchmarkDim 0 ↦
      (lieActuationH benchmarkNetwork 0 benchmarkBarrier y).ofLp 0) = fun _ ↦ (-1 : ℝ) := by
    ext y; rw [hact_all]
  have hsq0 : lieActuationSqH benchmarkNetwork 0 benchmarkBarrier x2.ofLp.1.ofLp.1 = 0 := by
    ext m ℓ; fin_cases m; fin_cases ℓ
    change fderiv ℝ (fun y ↦ (lieActuationH benchmarkNetwork 0 benchmarkBarrier y).ofLp 0)
      x2.ofLp.1.ofLp.1 _ = 0
    rw [hconst0]; simp
  have hquad0 : ∀ u0 : ControlVec benchmarkDim 0,
      quadFormEval (lieActuationSqH benchmarkNetwork 0 benchmarkBarrier x2.ofLp.1.ofLp.1) u0 =
        0 := fun u0 ↦ by rw [hsq0]; simp [quadFormEval]
  have hcross : crossLinearTerm benchmarkNetwork 0 benchmarkBarrier x2.ofLp.1 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    have hda : lieDriftActuationH benchmarkNetwork 0 benchmarkBarrier x2.ofLp.1 = 0 := by
      ext m; fin_cases m
      change fderiv ℝ (fun y ↦ (lieActuationH benchmarkNetwork 0 benchmarkBarrier y).ofLp 0)
        x2.ofLp.1.ofLp.1 _ = 0
      rw [hconst0]; simp
    have had : lieActuationDriftH benchmarkNetwork 0 benchmarkBarrier x2.ofLp.1 =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext m; fin_cases m
      have hslice : (fun y : NodeState benchmarkDim 0 ↦
          lieDriftH benchmarkNetwork 0 benchmarkBarrier (WithLp.toLp 2 (y, x2.ofLp.1.ofLp.2))) =
          fun y ↦ y 0 - x2.ofLp.1.ofLp.2 ⟨1, mem_benchmarkEdges_inNeighbors⟩ 0 := by
        ext y
        simp only [lieDriftH, fderiv_benchmarkBarrier_eq, neg_apply,
          PiLp.proj_apply, benchmarkNetwork, ↓reduceDIte]
        ring
      have hslice_fderiv : fderiv ℝ (fun y : NodeState benchmarkDim 0 ↦
          y 0 - x2.ofLp.1.ofLp.2 ⟨1, mem_benchmarkEdges_inNeighbors⟩ 0) x2.ofLp.1.ofLp.1 =
          PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0 :=
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.sub_const _).fderiv
      change fderiv ℝ (fun y ↦
        lieDriftH benchmarkNetwork 0 benchmarkBarrier (WithLp.toLp 2 (y, x2.ofLp.1.ofLp.2)))
        x2.ofLp.1.ofLp.1 (benchmarkNetwork.actuationCol 0 0 x2.ofLp.1.ofLp.1) = 1
      rw [hslice, hslice_fderiv]
      simp [ControlAffineNetwork.actuationCol, benchmarkNetwork]
    unfold crossLinearTerm
    rw [hda, had, zero_add]
  let cBase : ℝ := nodeCapability benchmarkNetwork 0 benchmarkBarrier (fun _ ↦ 0) id id x2 0
  let u0 : ControlVec benchmarkDim 0 := WithLp.toLp 2 (fun _ : Fin 1 ↦ cBase)
  refine ⟨u0, Set.mem_univ _, 0, fun _ ↦ Set.mem_univ _, ?_⟩
  rw [psi2_eq_sum_neighborControlEffect_add_nodeCapability]
  have hsum0 : (∑ j : inNeighbors benchmarkNetwork.edges 0,
      ⟪neighborControlEffect benchmarkNetwork 0 benchmarkBarrier x2.ofLp.1 j,
        (0 : InNeighborControl benchmarkNetwork.edges benchmarkDim 0) j⟫_ℝ) = 0 := by simp
  rw [hsum0, zero_add]
  have hcap_diff : nodeCapability benchmarkNetwork 0 benchmarkBarrier (fun _ ↦ 0) id id x2 u0 -
      cBase = -(u0 0) := by
    have hd1 : deriv (id : ℝ → ℝ) (benchmarkBarrier x2.ofLp.1.ofLp.1) = 1 := by simp
    simp only [cBase, nodeCapability, hquad0, hcross, hact_all, hd1, ControlAffineNetwork.hDot,
      id_eq, euclidean_inner_eq_sum_mul, Fin.sum_univ_one, PiLp.zero_apply]
    ring
  have hu0_val : u0 0 = cBase := rfl
  linarith

end BenchmarkWitness

end Papers.arxiv_2410_16280
