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

public import Papers.arxiv_2410_16280.CollaborativeSafety

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Instances.Matrix

/-!
# Networked SIS Epidemic Model, Symbolic Lie Calculus, and 3-Node Resilience Benchmark

This module formalizes the coupled $n$-node networked Susceptible-Infected-Susceptible (SIS)
epidemic spreading process as a genuine `ControlAffineNetwork`, derives closed-form symbolic
evaluations for all first- and second-order coupled Lie derivatives and quadratic capability
programs, characterizes the exact scalar resilience threshold on box control sets $[0, \bar{u}_i]$,
and instantiates the concrete 3-node epidemic benchmark under standard Lean axioms.

## Mathematical overview

1. **General $n$-node coupled networked SIS epidemic model (`sisNetwork`)**: scalar state and
   healing-boost control carriers (`sisDim`, `sisScalarVec`, `sisNetState`, `sisNetControl`,
   `sisControlSet`), directed coupling graph (`sisEdges`), genuine `ControlAffineNetwork`
   formulation matching $\dot{x}_i = -(\gamma_i + u_i) x_i + (1 - x_i) \sum_j \beta_{ij} x_j$
   (`sisNetwork_nodeDynamics_eq`, `sisNetwork_networkDynamics_eq`), $C^\infty$ smoothness and local
   Lipschitz regularity (`contDiff_sisDrift`, `contDiff_sisActuation`,
   `isLocallyLipschitzNetwork_sisNetwork`), and affine threshold barrier functions and safe sets
   (`sisBarrier`, `contDiff_sisBarrier`, `sisJointSafeSet`).
2. **Closed-form high-order coupled Lie-derivative calculus**: exact symbolic evaluations of
   $\mathcal{L}_{g_i} h_i$, $\mathcal{L}_{f_i} h_i$, $a_{ij}(\mathbf{x}_i)$, $Q_i(x_i) = -x_i$,
   $\mathcal{L}_{f_i} \mathcal{L}_{g_i} h_i^\top$, $\mathcal{L}_{g_i} \mathcal{L}_{f_i} h_i$,
   $q_i(\mathbf{x}_i)$, $\mathcal{L}_{f_i}^2 h_i$, $\mathcal{L}_{f_j} \mathcal{L}_{f_i} h_i$, and
   linear-gain `nodeCapability` (`nodeCapability_sisNetwork_linear`).
3. **Scalar box-constrained capability maximization & resilience threshold**: unique maximizers
   $u_i^* = \bar{u}_i$ and $u_i^c = \min(\bar{u}_i, \max(0, (q_i + \nu_i x_i) / (2 x_i)))$ on
   $[0, \bar{u}_i]$ when $x_i > 0$, together with the closed-form resilience threshold
   $\nu_i^* = \max(0, 2 \bar{u}_i - q_i(\mathbf{x}_i) / x_i)$ (`sisResilienceThreshold`,
   `sisCapabilityMaxControl_eq_sisLinearMaxControl_iff`).
4. **Concrete 3-node SIS epidemic benchmark (`sisThreeNodeNetwork`)**: exact rational parameters
   $\gamma_i = 3/10$, $\beta_{ii} = 1/2$, $\beta_{ij} = 1/4$ ($j \ne i$),
   $\bar{x} = [1/10, 12/100, 18/100]$, $x(0) = [4/100, 1/100, 2/100]$, boundary benchmark
   evaluations at $x = [1/10, 1/10, 1/10]$, pre- and post-failure thresholds $\nu_0^* = 17/20$ and
   $11/20$, small-infection vanishing $\nu_0^* = 0$, and post-failure feasibility contrast.

## Main declarations

* `Papers.arxiv_2410_16280.sisDim`, `Papers.arxiv_2410_16280.sisScalarVec`,
  `Papers.arxiv_2410_16280.sisNetState`, `Papers.arxiv_2410_16280.sisNetControl`,
  `Papers.arxiv_2410_16280.sisControlSet`, `Papers.arxiv_2410_16280.sisEdges`,
  `Papers.arxiv_2410_16280.sisNetwork`, `Papers.arxiv_2410_16280.sisNetwork_nodeDynamics_eq`,
  `Papers.arxiv_2410_16280.isLocallyLipschitzNetwork_sisNetwork`
* `Papers.arxiv_2410_16280.sisBarrier`, `Papers.arxiv_2410_16280.contDiff_sisBarrier`,
  `Papers.arxiv_2410_16280.sisJointSafeSet`
* `Papers.arxiv_2410_16280.lieActuationH_sisNetwork`,
  `Papers.arxiv_2410_16280.lieDriftH_sisNetwork`,
  `Papers.arxiv_2410_16280.neighborControlEffect_sisNetwork`,
  `Papers.arxiv_2410_16280.lieActuationSqH_sisNetwork`,
  `Papers.arxiv_2410_16280.quadFormEval_lieActuationSqH_sisNetwork`,
  `Papers.arxiv_2410_16280.lieDriftActuationH_sisNetwork`,
  `Papers.arxiv_2410_16280.lieActuationDriftH_sisNetwork`,
  `Papers.arxiv_2410_16280.crossLinearTerm_sisNetwork`,
  `Papers.arxiv_2410_16280.lieDriftSqH_sisNetwork`,
  `Papers.arxiv_2410_16280.neighborLieDriftH_sisNetwork`,
  `Papers.arxiv_2410_16280.nodeCapability_sisNetwork_linear`
* `Papers.arxiv_2410_16280.sisLinearMaxControl`,
  `Papers.arxiv_2410_16280.sisCapabilityMaxControl`,
  `Papers.arxiv_2410_16280.sisResilienceThreshold`,
  `Papers.arxiv_2410_16280.sisCapabilityMaxControl_eq_sisLinearMaxControl_iff`
* `Papers.arxiv_2410_16280.sisThreeNodeNetwork`,
  `Papers.arxiv_2410_16280.inNeighbors_sisThreeNodeNetwork_zero`,
  `Papers.arxiv_2410_16280.sisThreeNodeInit_mem_sisJointSafeSet`,
  `Papers.arxiv_2410_16280.crossLinearTerm_sisThreeNode_boundary_zero`,
  `Papers.arxiv_2410_16280.neighborControlEffect_sisThreeNode_boundary_zero`

## Source correspondence

* `main.tex`, `\label{sec:simulations}`:
  - `\label{eq:sis_networked}` (Eq. 30): `sisDim`, `sisEdges`, `sisNetwork`,
    `sisNetwork_nodeDynamics_eq`, `sisNetwork_networkDynamics_eq`, `contDiff_sisDrift`,
    `contDiff_sisActuation`, `isLocallyLipschitzNetwork_sisNetwork`, `sisControlSet`.
  - `\label{eq:sis_indv_bar_func}` (Eq. 31), `\label{eq:sis_indv_safe_set}` (Eq. 32): `sisBarrier`,
    `contDiff_sisBarrier`, `sisJointSafeSet`, `mem_sisJointSafeSet_iff_mem_nodeSafeSet`.
  - Symbolic Lie derivatives for `\label{eq:sec_der_h_i_control_aff}`,
    `\label{eq:max_prob_quad}` on `\label{eq:sis_networked}`:
    `lieActuationH_sisNetwork`, `lieDriftH_sisNetwork`, `neighborControlEffect_sisNetwork`,
    `lieActuationSqH_sisNetwork`, `quadFormEval_lieActuationSqH_sisNetwork`,
    `lieDriftActuationH_sisNetwork`, `lieActuationDriftH_sisNetwork`, `crossLinearTerm_sisNetwork`,
    `lieDriftSqH_sisNetwork`, `neighborLieDriftH_sisNetwork`, `nodeCapability_sisNetwork_linear`.
  - 3-node benchmark and resilience boundary:
    `sisResilienceThreshold`, `sisCapabilityMaxControl_eq_sisLinearMaxControl_iff`,
    `sisResilienceThreshold_eq_zero_of_crossLinearTerm_dominates`, `sisThreeNodeNetwork`,
    `inNeighbors_sisThreeNodeNetwork_zero`, `sisThreeNodeInit_mem_sisJointSafeSet`,
    `lieActuationH_sisThreeNode_boundary_zero`, `lieDriftH_sisThreeNode_boundary_zero`,
    `lieActuationSqH_sisThreeNode_boundary_zero_apply`,
    `crossLinearTerm_sisThreeNode_boundary_zero`,
    `neighborControlEffect_sisThreeNode_boundary_zero`,
    `sisResilienceThreshold_sisThreeNode_boundary_preFailure`,
    `sisResilienceThreshold_sisThreeNode_boundary_postFailure`,
    `sisResilienceThreshold_sisThreeNode_small_x0_eq_zero`,
    `sisThreeNode_thresholdState_notMem_constraintSet2_postFailure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_16280

open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. General $n$-Node Coupled Networked SIS Epidemic Model -/

section SISModel

/-- Scalar state/control dimension assignment `fun _ ↦ 1` for an $n$-node SIS epidemic network. -/
abbrev sisDim (n : ℕ) : Fin n → ℕ := fun _ ↦ 1

/-- Packs a scalar real number `r` into `EuclideanSpace ℝ (Fin 1)`. -/
def sisScalarVec (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

/-- Definitional unfolding of `sisScalarVec`. -/
theorem sisScalarVec_def (r : ℝ) : sisScalarVec r = WithLp.toLp 2 (fun _ : Fin 1 ↦ r) := rfl

@[simp, grind =]
theorem sisScalarVec_apply (r : ℝ) (k : Fin 1) : sisScalarVec r k = r := rfl

/-- Injectivity of `sisScalarVec`. -/
theorem sisScalarVec_injective : Function.Injective sisScalarVec := fun _ _ h ↦
  congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h

@[simp, grind =]
theorem sisScalarVec_eq_iff {r s : ℝ} : sisScalarVec r = sisScalarVec s ↔ r = s :=
  sisScalarVec_injective.eq_iff

/-- Every 1-dimensional Euclidean vector equals `sisScalarVec` of its `0`-th coordinate. -/
theorem sisScalarVec_coord_zero (v : EuclideanSpace ℝ (Fin 1)) : sisScalarVec (v 0) = v := by
  ext k; fin_cases k; rfl

@[simp] theorem sisScalarVec_zero : sisScalarVec 0 = 0 := by ext; rfl
theorem sisScalarVec_add (r s : ℝ) : sisScalarVec (r + s) = sisScalarVec r + sisScalarVec s := by
  ext; rfl
theorem sisScalarVec_smul (c r : ℝ) : sisScalarVec (c * r) = c • sisScalarVec r := by
  ext; simp [sisScalarVec]

/-- Real inner product on `EuclideanSpace ℝ (Fin 1)` reduces to scalar multiplication at `0`. -/
theorem sisInner_eq_mul (v w : EuclideanSpace ℝ (Fin 1)) : ⟪v, w⟫_ℝ = v 0 * w 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Packs an $n$-node infection-proportion vector `x : Fin n → ℝ` into `NetState n (sisDim n)`. -/
def sisNetState {n : ℕ} (x : Fin n → ℝ) : NetState n (sisDim n) :=
  WithLp.toLp 2 (fun i ↦ sisScalarVec (x i))

/-- Definitional unfolding of `sisNetState`. -/
theorem sisNetState_def {n : ℕ} (x : Fin n → ℝ) :
    sisNetState x = WithLp.toLp 2 (fun i ↦ sisScalarVec (x i)) := rfl

@[simp, grind =]
theorem sisNetState_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sisNetState x i = sisScalarVec (x i) := rfl

/-- Packs an $n$-node scalar healing-boost control `u : Fin n → ℝ` into
`NetControl n (sisDim n)`. -/
def sisNetControl {n : ℕ} (u : Fin n → ℝ) : NetControl n (sisDim n) :=
  WithLp.toLp 2 (fun i ↦ sisScalarVec (u i))

/-- Definitional unfolding of `sisNetControl`. -/
theorem sisNetControl_def {n : ℕ} (u : Fin n → ℝ) :
    sisNetControl u = WithLp.toLp 2 (fun i ↦ sisScalarVec (u i)) := rfl

@[simp, grind =]
theorem sisNetControl_apply {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    sisNetControl u i = sisScalarVec (u i) := rfl

/-- Box healing-boost control constraint set $\mathcal{U}_i = [0, \bar{u}_i]$ in
`EuclideanSpace ℝ (Fin 1)`. -/
def sisControlSet (uBar_i : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ∈ Set.Icc 0 uBar_i}

/-- Definitional unfolding of `sisControlSet`. -/
theorem sisControlSet_def (uBar_i : ℝ) :
    sisControlSet uBar_i = {u | u 0 ∈ Set.Icc 0 uBar_i} := rfl

@[simp, grind =]
theorem mem_sisControlSet_iff {uBar_i : ℝ} {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ sisControlSet uBar_i ↔ 0 ≤ u 0 ∧ u 0 ≤ uBar_i := Iff.rfl

/-- Scalar membership characterization for `sisControlSet uBar_i`. -/
theorem sisScalarVec_mem_sisControlSet_iff {uBar_i r : ℝ} :
    sisScalarVec r ∈ sisControlSet uBar_i ↔ 0 ≤ r ∧ r ≤ uBar_i := Iff.rfl

/-- `sisControlSet uBar_i` is a closed subset of `EuclideanSpace ℝ (Fin 1)`. -/
theorem isClosed_sisControlSet (uBar_i : ℝ) : IsClosed (sisControlSet uBar_i) :=
  isClosed_Icc.preimage (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).continuous

/-- `sisControlSet uBar_i` equals the image of `[0, uBar_i]` under `sisScalarVec`. -/
theorem sisControlSet_eq_image (uBar_i : ℝ) :
    sisControlSet uBar_i = sisScalarVec '' Set.Icc 0 uBar_i := by
  ext u; exact ⟨fun hu ↦ ⟨u 0, hu, sisScalarVec_coord_zero u⟩, fun ⟨_, hr, h⟩ ↦ h ▸ hr⟩

/-- `sisControlSet uBar_i` is compact in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCompact_sisControlSet (uBar_i : ℝ) : IsCompact (sisControlSet uBar_i) := by
  rw [sisControlSet_eq_image]
  exact isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))

/-- `sisControlSet uBar_i` is nonempty whenever `0 ≤ uBar_i`. -/
theorem sisControlSet_nonempty {uBar_i : ℝ} (hu : 0 ≤ uBar_i) : (sisControlSet uBar_i).Nonempty :=
  ⟨sisScalarVec 0, le_rfl, hu⟩

/-- Directed coupling edge set of an $n$-node SIS epidemic network with transmission matrix `β`,
retaining all off-diagonal pairs `(i, j)` with `i ≠ j` and `β i j ≠ 0`. -/
noncomputable def sisEdges {n : ℕ} (β : Fin n → Fin n → ℝ) : Finset (Fin n × Fin n) := by
  classical exact Finset.univ.filter fun e ↦ e.1 ≠ e.2 ∧ β e.1 e.2 ≠ 0

@[simp, grind =]
theorem mem_sisEdges_iff {n : ℕ} {β : Fin n → Fin n → ℝ} {e : Fin n × Fin n} :
    e ∈ sisEdges β ↔ e.1 ≠ e.2 ∧ β e.1 e.2 ≠ 0 := by
  classical simp [sisEdges]

/-- Incoming neighbors of node `i` in `sisEdges β` are distinct nodes `j ≠ i` with `β i j ≠ 0`. -/
@[grind =]
theorem mem_inNeighbors_sisEdges_iff {n : ℕ} {β : Fin n → Fin n → ℝ} {i j : Fin n} :
    j ∈ inNeighbors (sisEdges β) i ↔ j ≠ i ∧ β i j ≠ 0 := by
  rw [mem_inNeighbors_iff, mem_sisEdges_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.symm, h.2⟩⟩

/-- Outgoing neighbors of node `i` in `sisEdges β` are distinct nodes `j ≠ i` with `β j i ≠ 0`. -/
@[grind =]
theorem mem_outNeighbors_sisEdges_iff {n : ℕ} {β : Fin n → Fin n → ℝ} {i j : Fin n} :
    j ∈ outNeighbors (sisEdges β) i ↔ j ≠ i ∧ β j i ≠ 0 := by
  rw [mem_outNeighbors_iff, mem_sisEdges_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1, h.2⟩⟩

/-- Decomposes the full transmission sum $\sum_{j} \beta_{ij} x_j$ into $\beta_{ii} x_i$ plus
$\sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j$. -/
theorem sisSum_beta_mul_eq {n : ℕ} (β : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, β i j * x j) =
      β i i * x i + ∑ j : inNeighbors (sisEdges β) i, β i j.1 * x j.1 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ β i j * x j) (Finset.mem_univ i)]
  congr 1
  rw [Finset.sum_coe_sort (inNeighbors (sisEdges β) i) (fun j ↦ β i j * x j)]
  symm
  refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_erase.mpr ⟨(mem_inNeighbors_sisEdges_iff.mp hj).1, Finset.mem_univ j⟩)
    fun j hj hnot ↦ ?_
  have hβ0 : β i j = 0 := by
    by_contra hβ
    exact hnot (mem_inNeighbors_sisEdges_iff.mpr ⟨(Finset.mem_erase.mp hj).1, hβ⟩)
  rw [hβ0, zero_mul]

/-- Coupled $n$-node control-affine networked SIS epidemic system with recovery rates `γ` and
transmission matrix `β`:
$f_i(\mathbf{x}_i) = -\gamma_i x_i + (1 - x_i)(\beta_{ii} x_i + \sum_{j \in \mathcal{N}_i^+}
\beta_{ij} x_j)$ and $g_i(x_i) = -x_i$. -/
noncomputable def sisNetwork {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) :
    ControlAffineNetwork n (sisDim n) (sisDim n) where
  edges := sisEdges β
  drift i x1 := sisScalarVec (-(γ i) * (x1.ofLp.1 0) + (1 - x1.ofLp.1 0) *
    (β i i * (x1.ofLp.1 0) + ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)))
  actuation _ x_i := Matrix.of fun _ _ ↦ -(x_i 0)

@[simp] theorem sisNetwork_edges {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) :
    (sisNetwork γ β).edges = sisEdges β := rfl

@[simp] theorem sisNetwork_drift_apply {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (x1 : OneHopState (sisEdges β) (sisDim n) i) (k : Fin 1) :
    (sisNetwork γ β).drift i x1 k = -(γ i) * (x1.ofLp.1 0) + (1 - x1.ofLp.1 0) *
      (β i i * (x1.ofLp.1 0) + ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) := rfl

@[simp] theorem sisNetwork_actuation_apply {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (x_i : NodeState (sisDim n) i) (r c : Fin 1) :
    (sisNetwork γ β).actuation i x_i r c = -(x_i 0) := rfl

@[simp] theorem sisNetwork_actuationCol_apply {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (m r : Fin 1) (x_i : NodeState (sisDim n) i) :
    (sisNetwork γ β).actuationCol i m x_i r = -(x_i 0) := rfl

/-- Actuation vector $g_i(x_i) u_i = -x_i u_i$ for `sisNetwork`. -/
theorem sisNetwork_actuationVec_eq {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (x_i : NodeState (sisDim n) i) (u_i : ControlVec (sisDim n) i) :
    (sisNetwork γ β).actuationVec i x_i u_i = sisScalarVec (-(x_i 0) * (u_i 0)) := by
  rw [ControlAffineNetwork.actuationVec_eq_sum_smul_actuationCol, Fin.sum_univ_one]
  ext k; fin_cases k
  change (u_i 0) * ((sisNetwork γ β).actuationCol i 0 x_i 0) = -(x_i 0) * (u_i 0)
  rw [sisNetwork_actuationCol_apply]; ring

/-- Local 1-hop node dynamics of `sisNetwork` at coordinate `0`. -/
theorem sisNetwork_nodeDynamics_apply {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (x1 : OneHopState (sisEdges β) (sisDim n) i) (u_i : ControlVec (sisDim n) i) :
    ((sisNetwork γ β).nodeDynamics i x1 u_i) 0 = -(γ i + u_i 0) * (x1.ofLp.1 0) +
      (1 - x1.ofLp.1 0) * (β i i * (x1.ofLp.1 0) +
        ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) := by
  change (sisNetwork γ β).drift i x1 0 + ((sisNetwork γ β).actuationVec i x1.ofLp.1 u_i) 0 = _
  rw [sisNetwork_drift_apply, sisNetwork_actuationVec_eq, sisScalarVec_apply]; ring

/-- Exact equivalence between the `ControlAffineNetwork` formulation `sisNetwork γ β` and the
networked SIS differential equation
$\dot{x}_i = -(\gamma_i + u_i) x_i + (1 - x_i) \sum_{j=1}^n \beta_{ij} x_j$. -/
theorem sisNetwork_nodeDynamics_eq {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (x u : Fin n → ℝ) (i : Fin n) :
    ((sisNetwork γ β).nodeDynamics i
        (oneHopProj (sisEdges β) (sisNetState x) i) (sisScalarVec (u i))) 0 =
      -(γ i + u i) * x i + (1 - x i) * ∑ j : Fin n, β i j * x j := by
  rw [sisNetwork_nodeDynamics_apply, oneHopProj_fst, oneHopProj_snd, sisNetState_apply,
    sisScalarVec_apply, sisSum_beta_mul_eq β x i]; rfl

/-- Full network dynamics of `sisNetwork` on `sisNetState x` and `sisNetControl u`. -/
theorem sisNetwork_networkDynamics_eq {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (x u : Fin n → ℝ) (i : Fin n) :
    ((sisNetwork γ β).networkDynamics (sisNetState x) (sisNetControl u) i) 0 =
      -(γ i + u i) * x i + (1 - x i) * ∑ j : Fin n, β i j * x j := by
  rw [ControlAffineNetwork.networkDynamics_apply, sisNetControl_apply]
  exact sisNetwork_nodeDynamics_eq γ β x u i

/-! #### Smoothness (`ContDiff ℝ ∞`) and Local Lipschitz Regularity of `sisNetwork` -/

private noncomputable def sisProjZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0

private noncomputable def sisScalarVecCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearMap :=
    { toFun := sisScalarVec
      map_add' := sisScalarVec_add
      map_smul' := sisScalarVec_smul }
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

private noncomputable def sisActuationCLM :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ where
  toLinearMap :=
    { toFun := fun x_i ↦ Matrix.of fun _ _ ↦ -(x_i 0)
      map_add' := fun _ _ ↦ by ext; simp [add_comm]
      map_smul' := fun _ _ ↦ by ext; simp }
  cont := continuous_matrix fun _ _ ↦ sisProjZeroCLM.continuous.neg

/-- Smoothness ($C^\infty$) of the coupled SIS drift map `(sisNetwork γ β).drift i`. -/
theorem contDiff_sisDrift {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ ∞ ((sisNetwork γ β).drift i) := by
  let selfCoord : OneHopState (sisEdges β) (sisDim n) i →L[ℝ] ℝ :=
    sisProjZeroCLM.comp
      (WithLp.fstL 2 ℝ (NodeState (sisDim n) i) (InNeighborState (sisEdges β) (sisDim n) i))
  let nbrCoord : inNeighbors (sisEdges β) i → (OneHopState (sisEdges β) (sisDim n) i →L[ℝ] ℝ) :=
    fun j ↦ sisProjZeroCLM.comp ((PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun k : inNeighbors (sisEdges β) i ↦ NodeState (sisDim n) k.1) j).comp
      (WithLp.sndL 2 ℝ (NodeState (sisDim n) i) (InNeighborState (sisEdges β) (sisDim n) i)))
  have hSelf : ContDiff ℝ ∞ (fun x1 : OneHopState (sisEdges β) (sisDim n) i ↦ x1.ofLp.1 0) :=
    selfCoord.contDiff
  have hNbrSum : ContDiff ℝ ∞ (fun x1 : OneHopState (sisEdges β) (sisDim n) i ↦
      ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (nbrCoord j).contDiff
  exact sisScalarVecCLM.contDiff.comp ((contDiff_const.mul hSelf).add
    ((contDiff_const.sub hSelf).mul ((contDiff_const.mul hSelf).add hNbrSum)))

/-- Smoothness ($C^\infty$) of the SIS actuation matrix map `(sisNetwork γ β).actuation i`. -/
theorem contDiff_sisActuation {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ ∞ ((sisNetwork γ β).actuation i) := sisActuationCLM.contDiff

/-- Differentiability of `(sisNetwork γ β).drift i` everywhere on `OneHopState`. -/
theorem differentiable_sisDrift {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n) :
    Differentiable ℝ ((sisNetwork γ β).drift i) :=
  (contDiff_sisDrift γ β i).differentiable (by simp)

/-- Differentiability of `(sisNetwork γ β).actuation i` everywhere on `NodeState`. -/
theorem differentiable_sisActuation {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n) :
    Differentiable ℝ ((sisNetwork γ β).actuation i) :=
  (contDiff_sisActuation γ β i).differentiable (by simp)

/-- Every coupled SIS epidemic network `sisNetwork γ β` satisfies `IsLocallyLipschitzNetwork`. -/
theorem isLocallyLipschitzNetwork_sisNetwork {n : ℕ} (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) :
    IsLocallyLipschitzNetwork (sisNetwork γ β) := by
  rw [isLocallyLipschitzNetwork_iff]
  exact fun i ↦ ⟨((contDiff_sisDrift γ β i).of_le (by simp)).locallyLipschitz,
    ((contDiff_sisActuation γ β i).of_le (by simp)).locallyLipschitz⟩

/-! #### Individual SIS Barrier Function and Safe Sets -/

/-- Individual affine safety barrier $h_i(x_i) = \bar{x}_i - x_{i,0}$ bounding the acceptable
infected proportion at node `i` by threshold `xBar_i`. -/
def sisBarrier {n : ℕ} {i : Fin n} (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) : ℝ :=
  xBar_i - x_i 0

/-- Definitional unfolding of `sisBarrier`. -/
theorem sisBarrier_def {n : ℕ} {i : Fin n} (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) :
    sisBarrier xBar_i x_i = xBar_i - x_i 0 := rfl

@[simp, grind =]
theorem sisBarrier_apply {n : ℕ} {i : Fin n} (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) :
    sisBarrier xBar_i x_i = xBar_i - x_i 0 := rfl

/-- Smoothness ($C^\infty$) of `sisBarrier xBar_i`. -/
theorem contDiff_sisBarrier {n : ℕ} {i : Fin n} (xBar_i : ℝ) :
    ContDiff ℝ ∞ (sisBarrier (n := n) (i := i) xBar_i) :=
  contDiff_const.sub sisProjZeroCLM.contDiff

/-- Differentiability of `sisBarrier xBar_i`. -/
theorem differentiable_sisBarrier {n : ℕ} {i : Fin n} (xBar_i : ℝ) :
    Differentiable ℝ (sisBarrier (n := n) (i := i) xBar_i) :=
  (contDiff_sisBarrier xBar_i).differentiable (by simp)

/-- Individual safe set $\mathcal{C}_i = \{x \in [0, 1]^n : h_i(x_i) \ge 0\}$ on $[0, 1]^n$. -/
def sisJointSafeSet {n : ℕ} (xBar : Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    0 ≤ sisBarrier (n := n) (i := i) (xBar i) (sisScalarVec (x i))}

/-- Definitional unfolding of `sisJointSafeSet`. -/
theorem sisJointSafeSet_def {n : ℕ} (xBar : Fin n → ℝ) (i : Fin n) :
    sisJointSafeSet xBar i = {x | (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧
      0 ≤ sisBarrier (n := n) (i := i) (xBar i) (sisScalarVec (x i))} := rfl

@[simp, grind =]
theorem mem_sisJointSafeSet_iff {n : ℕ} {xBar : Fin n → ℝ} {i : Fin n} {x : Fin n → ℝ} :
    x ∈ sisJointSafeSet xBar i ↔ (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧ x i ≤ xBar i := by
  simp only [sisJointSafeSet_def, Set.mem_ofPred_eq, sisBarrier_apply, sisScalarVec_apply,
    sub_nonneg]

/-- Equivalence between `sisJointSafeSet xBar i` on `[0, 1]^n` and membership of `sisNetState x i`
in `nodeSafeSet (sisBarrier (xBar i))`. -/
theorem mem_sisJointSafeSet_iff_mem_nodeSafeSet {n : ℕ} (xBar : Fin n → ℝ) (i : Fin n)
    (x : Fin n → ℝ) :
    x ∈ sisJointSafeSet xBar i ↔ (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧
      sisNetState x i ∈ nodeSafeSet (sisBarrier (n := n) (i := i) (xBar i)) := by
  rw [mem_sisJointSafeSet_iff, mem_nodeSafeSet_iff, sisNetState_apply, sisBarrier_apply,
    sisScalarVec_apply, sub_nonneg]

end SISModel

/-! ### 2. Closed-Form Symbolic First- and Second-Order Lie-Derivative Calculus -/

section SISLieCalculus

variable {n : ℕ}

private lemma fderiv_sisBarrier_eq {i : Fin n} (xBar_i : ℝ) (y : NodeState (sisDim n) i) :
    fderiv ℝ (sisBarrier (n := n) (i := i) xBar_i) y = -sisProjZeroCLM := by
  have h : HasFDerivAt (sisBarrier (n := n) (i := i) xBar_i) (0 - sisProjZeroCLM) y :=
    (hasFDerivAt_const xBar_i y).sub sisProjZeroCLM.hasFDerivAt
  simpa only [zero_sub] using h.fderiv

/-- Actuation Lie derivative $\mathcal{L}_{g_i} h_i(x_i) = x_i$ for `sisNetwork` and
`sisBarrier`. -/
@[simp]
theorem lieActuationH_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) :
    lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x_i = sisScalarVec (x_i 0) := by
  ext m; fin_cases m
  rw [lieActuationH_apply, fderiv_sisBarrier_eq]
  change -(((sisNetwork γ β).actuationCol i 0 x_i) 0) = x_i 0
  rw [sisNetwork_actuationCol_apply, neg_neg]

/-- Coordinate evaluation of `lieActuationH` on `sisNetwork`. -/
theorem lieActuationH_sisNetwork_apply (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) (m : Fin 1) :
    lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x_i m = x_i 0 := by
  rw [lieActuationH_sisNetwork, sisScalarVec_apply]

/-- Non-vanishing of all entries of $\mathcal{L}_{g_i} h_i(x_i)$ holds iff $x_{i,0} \ne 0$. -/
theorem lieActuationH_sisNetwork_ne_zero_iff (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) :
    (∀ m : Fin 1, lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x_i m ≠ 0) ↔ x_i 0 ≠ 0 := by
  simp

/-- Coupled drift Lie derivative $\mathcal{L}_{f_i} h_i(\mathbf{x}_i) = \gamma_i x_i -
(1 - x_i)(\beta_{ii} x_i + \sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j)$ on `x1`. -/
@[simp]
theorem lieDriftH_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) :
    lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x1 = γ i * (x1.ofLp.1 0) -
      (1 - x1.ofLp.1 0) * (β i i * (x1.ofLp.1 0) +
        ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) := by
  change fderiv ℝ (sisBarrier xBar_i) x1.ofLp.1 ((sisNetwork γ β).drift i x1) = _
  rw [fderiv_sisBarrier_eq]
  change -(((sisNetwork γ β).drift i x1) 0) = _
  rw [sisNetwork_drift_apply]; ring

/-- Full-state evaluation of `lieDriftH` on `oneHopProj (sisEdges β) (sisNetState x) i`. -/
theorem lieDriftH_sisNetwork_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) :
    lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i)
        (oneHopProj (sisEdges β) (sisNetState x) i) =
      γ i * x i - (1 - x i) * ∑ j : Fin n, β i j * x j := by
  rw [lieDriftH_sisNetwork, oneHopProj_fst, oneHopProj_snd, sisNetState_apply, sisScalarVec_apply,
    sisSum_beta_mul_eq β x i]; rfl

/-- Closed-form first-order barrier derivative $\dot{h}_i(\mathbf{x}_i, u_i)$ on `sisNetwork`. -/
theorem sisNetwork_hDot (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) (u_i : ControlVec (sisDim n) i) :
    (sisNetwork γ β).hDot i (sisBarrier xBar_i) x1 u_i = (γ i + u_i 0) * (x1.ofLp.1 0) -
      (1 - x1.ofLp.1 0) * (β i i * (x1.ofLp.1 0) +
        ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) := by
  change lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x1 +
    ⟪lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x1.ofLp.1, u_i⟫_ℝ = _
  rw [lieDriftH_sisNetwork, lieActuationH_sisNetwork, sisInner_eq_mul, sisScalarVec_apply]; ring

/-- Full-state evaluation of `hDot` on `oneHopProj (sisEdges β) (sisNetState x) i`. -/
theorem sisNetwork_hDot_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) (u_i : ControlVec (sisDim n) i) :
    (sisNetwork γ β).hDot i (sisBarrier xBar_i) (oneHopProj (sisEdges β) (sisNetState x) i) u_i =
      (γ i + u_i 0) * x i - (1 - x i) * ∑ j : Fin n, β i j * x j := by
  rw [sisNetwork_hDot, oneHopProj_fst, oneHopProj_snd, sisNetState_apply, sisScalarVec_apply,
    sisSum_beta_mul_eq β x i]; rfl

/-- Full-state evaluation of $\psi_i^1(\mathbf{x}_i, u_i)$ on `sisNetwork`. -/
theorem sisNetwork_psi1_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (η_i : ℝ → ℝ) (x : Fin n → ℝ) (u_i : ControlVec (sisDim n) i) :
    psi1 (sisNetwork γ β) i (sisBarrier xBar_i) η_i
        (oneHopProj (sisEdges β) (sisNetState x) i) u_i =
      (γ i + u_i 0) * x i - (1 - x i) * (∑ j : Fin n, β i j * x j) + η_i (xBar_i - x i) := by
  change (sisNetwork γ β).hDot i (sisBarrier xBar_i)
      (oneHopProj (sisEdges β) (sisNetState x) i) u_i +
    η_i (psi0 (sisBarrier xBar_i) (oneHopProj (sisEdges β) (sisNetState x) i).ofLp.1) = _
  rw [sisNetwork_hDot_proj, psi0_apply, oneHopProj_fst, sisNetState_apply, sisBarrier_apply,
    sisScalarVec_apply]

private lemma fderiv_lieDriftH_sisNetwork_node_slice (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i)
    (v : NodeState (sisDim n) i) :
    fderiv ℝ (fun y : NodeState (sisDim n) i ↦
        lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) (WithLp.toLp 2 (y, x1.ofLp.2)))
      x1.ofLp.1 v = (γ i + (∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) -
        β i i * (1 - 2 * x1.ofLp.1 0)) * (v 0) := by
  let S : ℝ := ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)
  let φ : ℝ → ℝ := fun t ↦ γ i * t - (1 - t) * (β i i * t + S)
  have hfun : (fun y : NodeState (sisDim n) i ↦
      lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) (WithLp.toLp 2 (y, x1.ofLp.2))) =
      φ ∘ sisProjZeroCLM := by ext y; simp [φ, S, sisProjZeroCLM]
  have hφ : HasDerivAt φ
      (γ i * 1 - ((0 - 1) * (β i i * (x1.ofLp.1 0) + S) + (1 - x1.ofLp.1 0) * (β i i * 1 + 0)))
      (sisProjZeroCLM x1.ofLp.1) := by
    change HasDerivAt φ _ (x1.ofLp.1 0)
    exact ((hasDerivAt_id (x1.ofLp.1 0)).const_mul (γ i)).sub
      (((hasDerivAt_const (x1.ofLp.1 0) (1 : ℝ)).sub (hasDerivAt_id (x1.ofLp.1 0))).mul
        (((hasDerivAt_id (x1.ofLp.1 0)).const_mul (β i i)).add
          (hasDerivAt_const (x1.ofLp.1 0) S)))
  have hcomp := hφ.comp_hasFDerivAt x1.ofLp.1 sisProjZeroCLM.hasFDerivAt
  rw [hfun, hcomp.fderiv, smul_apply, smul_eq_mul]
  change _ * (v 0) = (γ i + S - β i i * (1 - 2 * x1.ofLp.1 0)) * (v 0); ring

private lemma sum_updateInNeighbor_sisEdges (β : Fin n → Fin n → ℝ) (i : Fin n)
    (x_N : InNeighborState (sisEdges β) (sisDim n) i) (j : inNeighbors (sisEdges β) i)
    (y : NodeState (sisDim n) j.1) :
    (∑ k : inNeighbors (sisEdges β) i, β i k.1 * (updateInNeighbor x_N j y k 0)) =
      (∑ k : inNeighbors (sisEdges β) i, β i k.1 * (x_N k 0)) + β i j.1 * (y 0 - x_N j 0) := by
  have hsplit : ∀ k : inNeighbors (sisEdges β) i,
      β i k.1 * (updateInNeighbor x_N j y k 0) =
        β i k.1 * (x_N k 0) + (if k = j then β i j.1 * (y 0 - x_N j 0) else 0) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; change β i k.1 * (Function.update x_N.ofLp k y k 0) = _
      simp only [Function.update_self, ↓reduceIte]; ring
    · change β i k.1 * (Function.update x_N.ofLp j y k 0) = _
      simp only [Function.update_of_ne hkj, hkj, ↓reduceIte, add_zero]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma fderiv_lieDriftH_sisNetwork_neighbor_slice (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i)
    (j : inNeighbors (sisEdges β) i) (v : NodeState (sisDim n) j.1) :
    fderiv ℝ (fun y : NodeState (sisDim n) j.1 ↦ lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i)
        (WithLp.toLp 2 (x1.ofLp.1, updateInNeighbor x1.ofLp.2 j y))) (x1.ofLp.2 j) v =
      -(1 - x1.ofLp.1 0) * β i j.1 * (v 0) := by
  let C : ℝ := lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x1 +
    (1 - x1.ofLp.1 0) * β i j.1 * (x1.ofLp.2 j 0)
  let ψ : ℝ → ℝ := fun t ↦ C - (1 - x1.ofLp.1 0) * β i j.1 * t
  have hfun : (fun y : NodeState (sisDim n) j.1 ↦ lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i)
      (WithLp.toLp 2 (x1.ofLp.1, updateInNeighbor x1.ofLp.2 j y))) = ψ ∘ sisProjZeroCLM := by
    ext y
    refine (lieDriftH_sisNetwork γ β i xBar_i
      (WithLp.toLp 2 (x1.ofLp.1, updateInNeighbor x1.ofLp.2 j y))).trans ?_
    change γ i * (x1.ofLp.1 0) - (1 - x1.ofLp.1 0) * (β i i * (x1.ofLp.1 0) +
      ∑ k : inNeighbors (sisEdges β) i, β i k.1 * (updateInNeighbor x1.ofLp.2 j y k 0)) = ψ (y 0)
    rw [sum_updateInNeighbor_sisEdges]
    simp only [ψ, C, lieDriftH_sisNetwork γ β i xBar_i x1]; ring
  have hψ : HasDerivAt ψ (0 - (1 - x1.ofLp.1 0) * β i j.1 * 1) (sisProjZeroCLM (x1.ofLp.2 j)) :=
    (hasDerivAt_const (sisProjZeroCLM (x1.ofLp.2 j)) C).sub
      ((hasDerivAt_id (sisProjZeroCLM (x1.ofLp.2 j))).const_mul ((1 - x1.ofLp.1 0) * β i j.1))
  rw [hfun, (hψ.comp_hasFDerivAt (x1.ofLp.2 j) sisProjZeroCLM.hasFDerivAt).fderiv,
    smul_apply, smul_eq_mul]
  change (0 - (1 - x1.ofLp.1 0) * β i j.1 * 1) * (v 0) = _; ring

/-- Neighbor control-coupling vector $a_{ij}(\mathbf{x}_i) = \mathcal{L}_{g_j} \mathcal{L}_{f_i}
h_i(\mathbf{x}_i) = (1 - x_i) \beta_{ij} x_j$ for `sisNetwork` and `sisBarrier`. -/
@[simp]
theorem neighborControlEffect_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) (j : inNeighbors (sisEdges β) i) :
    neighborControlEffect (sisNetwork γ β) i (sisBarrier xBar_i) x1 j =
      sisScalarVec ((1 - x1.ofLp.1 0) * β i j.1 * (x1.ofLp.2 j 0)) := by
  ext m; fin_cases m; simp only [sisScalarVec_apply]
  change fderiv ℝ (fun y : NodeState (sisDim n) j.1 ↦ lieDriftH (sisNetwork γ β) i
      (sisBarrier xBar_i) (WithLp.toLp 2 (x1.ofLp.1, updateInNeighbor x1.ofLp.2 j y)))
    (x1.ofLp.2 j) ((sisNetwork γ β).actuationCol j.1 0 (x1.ofLp.2 j)) = _
  rw [fderiv_lieDriftH_sisNetwork_neighbor_slice, sisNetwork_actuationCol_apply]; ring

/-- Full-state evaluation of `neighborControlEffect` on
`oneHopProj (sisEdges β) (sisNetState x) i`. -/
theorem neighborControlEffect_sisNetwork_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) (j : inNeighbors (sisEdges β) i) :
    neighborControlEffect (sisNetwork γ β) i (sisBarrier xBar_i)
        (oneHopProj (sisEdges β) (sisNetState x) i) j =
      sisScalarVec ((1 - x i) * β i j.1 * x j.1) := by
  rw [neighborControlEffect_sisNetwork, oneHopProj_fst, oneHopProj_snd, inNeighborProj_apply,
    sisNetState_apply, sisNetState_apply, sisScalarVec_apply, sisScalarVec_apply]

/-- Positivity of $a_{ij}(\mathbf{x}_i) > 0$ when $x_i < 1$, $\beta_{ij} > 0$, and $x_j > 0$. -/
theorem neighborControlEffect_sisNetwork_pos (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) (j : inNeighbors (sisEdges β) i)
    (hxi : x i < 1) (hβ : 0 < β i j.1) (hxj : 0 < x j.1) :
    0 < neighborControlEffect (sisNetwork γ β) i (sisBarrier xBar_i)
        (oneHopProj (sisEdges β) (sisNetState x) i) j 0 := by
  rw [neighborControlEffect_sisNetwork_proj, sisScalarVec_apply]
  exact mul_pos (mul_pos (sub_pos.mpr hxi) hβ) hxj

/-- Second-order actuation matrix $Q_i(x_i) = \mathcal{L}_{g_i}^2 h_i(x_i) = [-x_i]$ for
`sisNetwork` and `sisBarrier`. -/
@[simp]
theorem lieActuationSqH_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) :
    lieActuationSqH (sisNetwork γ β) i (sisBarrier xBar_i) x_i = Matrix.of fun _ _ ↦ -(x_i 0) := by
  ext m ℓ; fin_cases m; fin_cases ℓ
  change fderiv ℝ (fun y : NodeState (sisDim n) i ↦
      (lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) y).ofLp 0)
    x_i ((sisNetwork γ β).actuationCol i 0 x_i) = -(x_i 0)
  have hfun : (fun y : NodeState (sisDim n) i ↦
      (lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) y).ofLp 0) = sisProjZeroCLM := by
    ext y; simp [sisProjZeroCLM]
  rw [hfun, sisProjZeroCLM.fderiv]; exact sisNetwork_actuationCol_apply γ β i 0 0 x_i

@[simp]
theorem lieActuationSqH_sisNetwork_apply (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) (m ℓ : Fin 1) :
    lieActuationSqH (sisNetwork γ β) i (sisBarrier xBar_i) x_i m ℓ = -(x_i 0) := by
  rw [lieActuationSqH_sisNetwork]; rfl

/-- Evaluation of the quadratic form $u_i^\top Q_i(x_i) u_i = -x_{i,0} u_{i,0}^2$ on
`sisNetwork`. -/
theorem quadFormEval_lieActuationSqH_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i : ℝ) (x_i : NodeState (sisDim n) i) (u_i : ControlVec (sisDim n) i) :
    quadFormEval (lieActuationSqH (sisNetwork γ β) i (sisBarrier xBar_i) x_i) u_i =
      -(x_i 0) * (u_i 0) ^ 2 := by
  rw [lieActuationSqH_sisNetwork]
  change dotProduct u_i.ofLp ((Matrix.of fun _ _ : Fin 1 ↦ -(x_i 0)) *ᵥ u_i.ofLp) = _
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]; ring

/-- Strict negative definiteness of $Q_i(x_i)$ whenever $x_{i,0} > 0$. -/
theorem quadFormEval_lieActuationSqH_sisNetwork_neg (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i : ℝ) {x_i : NodeState (sisDim n) i} {u_i : ControlVec (sisDim n) i}
    (hx : 0 < x_i 0) (hu : u_i ≠ 0) :
    quadFormEval (lieActuationSqH (sisNetwork γ β) i (sisBarrier xBar_i) x_i) u_i < 0 := by
  rw [quadFormEval_lieActuationSqH_sisNetwork]
  have hu0 : u_i 0 ≠ 0 := fun h0 ↦ hu (by rw [← sisScalarVec_coord_zero u_i, h0, sisScalarVec_zero])
  linarith [mul_pos hx (sq_pos_of_ne_zero hu0)]

/-- Mixed drift-of-actuation Lie derivative
$\mathcal{L}_{f_i} \mathcal{L}_{g_i} h_i(\mathbf{x}_i)^\top = f_i(\mathbf{x}_i)$ on `sisNetwork`. -/
@[simp]
theorem lieDriftActuationH_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) :
    lieDriftActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x1 =
      sisScalarVec (-(γ i) * (x1.ofLp.1 0) + (1 - x1.ofLp.1 0) *
        (β i i * (x1.ofLp.1 0) + ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0))) := by
  ext m; fin_cases m
  change fderiv ℝ (fun y : NodeState (sisDim n) i ↦
      (lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) y).ofLp 0)
    x1.ofLp.1 ((sisNetwork γ β).drift i x1) = _
  have hfun : (fun y : NodeState (sisDim n) i ↦
      (lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) y).ofLp 0) = sisProjZeroCLM := by
    ext y; simp [sisProjZeroCLM]
  rw [hfun, sisProjZeroCLM.fderiv]; exact sisNetwork_drift_apply γ β i x1 0

/-- Full-state evaluation of `lieDriftActuationH` on `oneHopProj (sisEdges β) (sisNetState x) i`. -/
theorem lieDriftActuationH_sisNetwork_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) :
    lieDriftActuationH (sisNetwork γ β) i (sisBarrier xBar_i)
        (oneHopProj (sisEdges β) (sisNetState x) i) =
      sisScalarVec (-(γ i) * x i + (1 - x i) * ∑ j : Fin n, β i j * x j) := by
  rw [lieDriftActuationH_sisNetwork, oneHopProj_fst, oneHopProj_snd, sisNetState_apply,
    sisScalarVec_apply, sisSum_beta_mul_eq β x i]; rfl

/-- Mixed actuation-of-drift Lie derivative
$\mathcal{L}_{g_i} \mathcal{L}_{f_i} h_i(\mathbf{x}_i) = -x_i(\gamma_i +
\sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j - \beta_{ii}(1 - 2 x_i))$ on `sisNetwork`. -/
@[simp]
theorem lieActuationDriftH_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) :
    lieActuationDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x1 =
      sisScalarVec (-(x1.ofLp.1 0) * (γ i +
        (∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) -
          β i i * (1 - 2 * x1.ofLp.1 0))) := by
  ext m; fin_cases m; simp only [sisScalarVec_apply]
  change fderiv ℝ (fun y : NodeState (sisDim n) i ↦
      lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) (WithLp.toLp 2 (y, x1.ofLp.2)))
    x1.ofLp.1 ((sisNetwork γ β).actuationCol i 0 x1.ofLp.1) = _
  rw [fderiv_lieDriftH_sisNetwork_node_slice, sisNetwork_actuationCol_apply]; ring

/-- Full-state evaluation of `lieActuationDriftH` on `oneHopProj (sisEdges β) (sisNetState x) i`. -/
theorem lieActuationDriftH_sisNetwork_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) :
    lieActuationDriftH (sisNetwork γ β) i (sisBarrier xBar_i)
        (oneHopProj (sisEdges β) (sisNetState x) i) =
      sisScalarVec (-(x i) * (γ i + (∑ j : Fin n, β i j * x j) - β i i * (1 - x i))) := by
  rw [lieActuationDriftH_sisNetwork, oneHopProj_fst, oneHopProj_snd, sisNetState_apply,
    sisScalarVec_apply, sisSum_beta_mul_eq β x i]
  congr 1
  change -(x i) * (γ i + (∑ j : inNeighbors (sisEdges β) i, β i j.1 * x j.1) - _) = _; ring

/-- Combined cross-linear control coefficient $q_i(\mathbf{x}_i) = \mathcal{L}_{f_i}
\mathcal{L}_{g_i} h_i(\mathbf{x}_i)^\top + \mathcal{L}_{g_i} \mathcal{L}_{f_i} h_i(\mathbf{x}_i)$
on `sisNetwork`. -/
@[simp]
theorem crossLinearTerm_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) :
    crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x1 =
      sisScalarVec (-2 * γ i * (x1.ofLp.1 0) +
        (1 - 2 * x1.ofLp.1 0) * (∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) +
        β i i * (x1.ofLp.1 0) * (2 - 3 * x1.ofLp.1 0)) := by
  change lieDriftActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x1 +
    lieActuationDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x1 = _
  rw [lieDriftActuationH_sisNetwork, lieActuationDriftH_sisNetwork, ← sisScalarVec_add]
  congr 1; ring

/-- Full-state evaluation of `crossLinearTerm` on `oneHopProj (sisEdges β) (sisNetState x) i`. -/
theorem crossLinearTerm_sisNetwork_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) :
    crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i)
        (oneHopProj (sisEdges β) (sisNetState x) i) =
      sisScalarVec (-2 * γ i * x i + (1 - 2 * x i) * (∑ j : Fin n, β i j * x j) +
        β i i * x i * (1 - x i)) := by
  rw [crossLinearTerm_sisNetwork, oneHopProj_fst, oneHopProj_snd, sisNetState_apply,
    sisScalarVec_apply, sisSum_beta_mul_eq β x i]
  congr 1
  change -2 * γ i * x i + (1 - 2 * x i) * (∑ j : inNeighbors (sisEdges β) i, β i j.1 * x j.1) +
    β i i * x i * (2 - 3 * x i) = _; ring

/-- Second-order self-drift Lie derivative $\mathcal{L}_{f_i}^2 h_i(\mathbf{x}_i)$ on
`sisNetwork`. -/
@[simp]
theorem lieDriftSqH_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) :
    lieDriftSqH (sisNetwork γ β) i (sisBarrier xBar_i) x1 =
      (γ i + (∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0)) -
          β i i * (1 - 2 * x1.ofLp.1 0)) *
        (-(γ i) * (x1.ofLp.1 0) + (1 - x1.ofLp.1 0) * (β i i * (x1.ofLp.1 0) +
          ∑ j : inNeighbors (sisEdges β) i, β i j.1 * (x1.ofLp.2 j 0))) := by
  change fderiv ℝ (fun y : NodeState (sisDim n) i ↦
      lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) (WithLp.toLp 2 (y, x1.ofLp.2)))
    x1.ofLp.1 ((sisNetwork γ β).drift i x1) = _
  rw [fderiv_lieDriftH_sisNetwork_node_slice, sisNetwork_drift_apply]

/-- Full-state evaluation of `lieDriftSqH` on `oneHopProj (sisEdges β) (sisNetState x) i`. -/
theorem lieDriftSqH_sisNetwork_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) :
    lieDriftSqH (sisNetwork γ β) i (sisBarrier xBar_i)
        (oneHopProj (sisEdges β) (sisNetState x) i) =
      (γ i + (∑ j : Fin n, β i j * x j) - β i i * (1 - x i)) *
        (-(γ i) * x i + (1 - x i) * ∑ j : Fin n, β i j * x j) := by
  rw [lieDriftSqH_sisNetwork, oneHopProj_fst, oneHopProj_snd, sisNetState_apply,
    sisScalarVec_apply, sisSum_beta_mul_eq β x i]
  change (γ i + (∑ j : inNeighbors (sisEdges β) i, β i j.1 * x j.1) - _) *
    (-(γ i) * x i + (1 - x i) * (β i i * x i +
      ∑ j : inNeighbors (sisEdges β) i, β i j.1 * x j.1)) = _; ring

/-- Coupled neighbor-drift Lie derivative $\mathcal{L}_{f_j} \mathcal{L}_{f_i} h_i(\mathbf{x}_i^+)$
on `sisNetwork`. -/
@[simp]
theorem neighborLieDriftH_sisNetwork (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x2 : TwoHopState (sisEdges β) (sisDim n) i)
    (j : inNeighbors (sisEdges β) i) :
    neighborLieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x2 j =
      -(1 - x2.ofLp.1.ofLp.1 0) * β i j.1 * (-(γ j.1) * (x2.ofLp.1.ofLp.2 j 0) +
        (1 - x2.ofLp.1.ofLp.2 j 0) * (β j.1 j.1 * (x2.ofLp.1.ofLp.2 j 0) +
          ∑ k : inNeighbors (sisEdges β) j.1, β j.1 k.1 * (x2.ofLp.2 j k 0))) := by
  change fderiv ℝ (fun y : NodeState (sisDim n) j.1 ↦ lieDriftH (sisNetwork γ β) i
      (sisBarrier xBar_i) (WithLp.toLp 2 (x2.ofLp.1.ofLp.1, updateInNeighbor x2.ofLp.1.ofLp.2 j y)))
    (x2.ofLp.1.ofLp.2 j) ((sisNetwork γ β).drift j.1 (neighborOneHopOfTwoHop x2 j)) = _
  rw [fderiv_lieDriftH_sisNetwork_neighbor_slice (x1 := x2.ofLp.1), sisNetwork_drift_apply]; rfl

/-- Full-state evaluation of `neighborLieDriftH` on `twoHopProj (sisEdges β) (sisNetState x) i`. -/
theorem neighborLieDriftH_sisNetwork_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x : Fin n → ℝ) (j : inNeighbors (sisEdges β) i) :
    neighborLieDriftH (sisNetwork γ β) i (sisBarrier xBar_i)
        (twoHopProj (sisEdges β) (sisNetState x) i) j =
      -(1 - x i) * β i j.1 * (-(γ j.1) * x j.1 + (1 - x j.1) * ∑ k : Fin n, β j.1 k * x k) := by
  rw [neighborLieDriftH_sisNetwork, twoHopProj_fst, oneHopProj_fst, oneHopProj_snd,
    inNeighborProj_apply, twoHopProj_snd_apply, sisNetState_apply, sisNetState_apply,
    sisScalarVec_apply, sisScalarVec_apply, sisSum_beta_mul_eq β x j.1]; rfl

/-- Symbolic closed-form expansion of `nodeCapability` on `sisNetwork` for linear comparison
gains $\eta_i(z) = \eta z$ and $\kappa_i(z) = \kappa z$. -/
theorem nodeCapability_sisNetwork_linear (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (d : ControlVec (sisDim n) i → ControlVec (sisDim n) i) (η κ : ℝ)
    (x2 : TwoHopState (sisEdges β) (sisDim n) i) (u_i : ControlVec (sisDim n) i) :
    nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) d
        (fun z ↦ η * z) (fun z ↦ κ * z) x2 u_i =
      (∑ j : inNeighbors (sisEdges β) i,
          neighborLieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x2 j) +
        lieDriftSqH (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 +
        κ * η * (xBar_i - x2.ofLp.1.ofLp.1 0) +
        (η + κ) * lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 +
        -(x2.ofLp.1.ofLp.1 0) * (u_i 0) ^ 2 + (x2.ofLp.1.ofLp.1 0) * (d u_i 0) +
        (crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 0 +
          (η + κ) * (x2.ofLp.1.ofLp.1 0)) * (u_i 0) := by
  rw [nodeCapability_linear (sisNetwork γ β) i (sisBarrier xBar_i) d η κ x2 u_i,
    quadFormEval_lieActuationSqH_sisNetwork, sisBarrier_apply, lieActuationH_sisNetwork,
    sisInner_eq_mul, sisInner_eq_mul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sisScalarVec_apply]
  let S_nbr : ℝ :=
    ∑ j : inNeighbors (sisEdges β) i, neighborLieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x2 j
  change S_nbr + lieDriftSqH (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 +
      -(x2.ofLp.1.ofLp.1 0) * (u_i 0) ^ 2 + κ * η * (xBar_i - x2.ofLp.1.ofLp.1 0) +
      (η + κ) * lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 +
      (x2.ofLp.1.ofLp.1 0) * (d u_i 0) +
      (crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 0 +
        (η + κ) * (x2.ofLp.1.ofLp.1 0)) * (u_i 0) =
    S_nbr + lieDriftSqH (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 +
      κ * η * (xBar_i - x2.ofLp.1.ofLp.1 0) +
      (η + κ) * lieDriftH (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 +
      -(x2.ofLp.1.ofLp.1 0) * (u_i 0) ^ 2 + (x2.ofLp.1.ofLp.1 0) * (d u_i 0) +
      (crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 0 +
        (η + κ) * (x2.ofLp.1.ofLp.1 0)) * (u_i 0)
  ring

/-- Full-state symbolic closed form of `nodeCapability` on
`twoHopProj (sisEdges β) (sisNetState x) i` for linear gains $\eta, \kappa$. -/
theorem nodeCapability_sisNetwork_linear_proj (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (d : ControlVec (sisDim n) i → ControlVec (sisDim n) i) (η κ : ℝ)
    (x : Fin n → ℝ) (u_i : ControlVec (sisDim n) i) :
    nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) d (fun z ↦ η * z) (fun z ↦ κ * z)
        (twoHopProj (sisEdges β) (sisNetState x) i) u_i =
      (∑ j : inNeighbors (sisEdges β) i, -(1 - x i) * β i j.1 *
          (-(γ j.1) * x j.1 + (1 - x j.1) * ∑ k : Fin n, β j.1 k * x k)) +
        (γ i + (∑ j : Fin n, β i j * x j) - β i i * (1 - x i)) *
          (-(γ i) * x i + (1 - x i) * ∑ j : Fin n, β i j * x j) +
        κ * η * (xBar_i - x i) + (η + κ) * (γ i * x i - (1 - x i) * ∑ j : Fin n, β i j * x j) +
        -(x i) * (u_i 0) ^ 2 + x i * (d u_i 0) +
        (-2 * γ i * x i + (1 - 2 * x i) * (∑ j : Fin n, β i j * x j) +
          β i i * x i * (1 - x i) + (η + κ) * x i) * (u_i 0) := by
  have hsum : (∑ j : inNeighbors (sisEdges β) i, neighborLieDriftH (sisNetwork γ β) i
      (sisBarrier xBar_i) (twoHopProj (sisEdges β) (sisNetState x) i) j) =
      ∑ j : inNeighbors (sisEdges β) i, -(1 - x i) * β i j.1 *
        (-(γ j.1) * x j.1 + (1 - x j.1) * ∑ k : Fin n, β j.1 k * x k) :=
    Finset.sum_congr rfl fun j _ ↦ neighborLieDriftH_sisNetwork_proj γ β i xBar_i x j
  rw [nodeCapability_sisNetwork_linear, hsum, twoHopProj_fst, oneHopProj_fst, sisNetState_apply,
    sisScalarVec_apply, lieDriftSqH_sisNetwork_proj, lieDriftH_sisNetwork_proj,
    crossLinearTerm_sisNetwork_proj, sisScalarVec_apply]

end SISLieCalculus

/-! ### 3. Exact Scalar Capability Maximization & Resilience Threshold on $[0, \bar{u}_i]$ -/

section SISResilienceThreshold

variable {n : ℕ}

/-- First-order optimal healing-boost control $u_i^* = \bar{u}_i$ maximizing
$\mathcal{L}_{g_i} h_i(x_i) u_i = x_i u_i$ over $\mathcal{U}_i = [0, \bar{u}_i]$ when $x_i > 0$. -/
def sisLinearMaxControl (uBar_i : ℝ) : EuclideanSpace ℝ (Fin 1) := sisScalarVec uBar_i

@[simp] theorem sisLinearMaxControl_apply (uBar_i : ℝ) (k : Fin 1) :
    sisLinearMaxControl uBar_i k = uBar_i := rfl

theorem sisLinearMaxControl_mem_sisControlSet {uBar_i : ℝ} (hu : 0 ≤ uBar_i) :
    sisLinearMaxControl uBar_i ∈ sisControlSet uBar_i := ⟨hu, le_rfl⟩

/-- When $x_{i,0} > 0$ and $\bar{u}_i \ge 0$, `sisLinearMaxControl uBar_i` is the unique strict
maximizer of $u_i \mapsto \langle \mathcal{L}_{g_i} h_i(x_i), u_i \rangle_{\mathbb{R}}$ on
`sisControlSet uBar_i`. -/
theorem sisUnique_lieActuationH_max_on_sisControlSet (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i : ℝ) {x_i : NodeState (sisDim n) i} {uBar_i : ℝ}
    (hx : 0 < x_i 0) (huBar : 0 ≤ uBar_i) :
    sisLinearMaxControl uBar_i ∈ sisControlSet uBar_i ∧
      ∀ u ∈ sisControlSet uBar_i, u ≠ sisLinearMaxControl uBar_i →
        ⟪lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x_i, u⟫_ℝ <
          ⟪lieActuationH (sisNetwork γ β) i (sisBarrier xBar_i) x_i,
            sisLinearMaxControl uBar_i⟫_ℝ := by
  refine ⟨sisLinearMaxControl_mem_sisControlSet huBar, fun u hu hne ↦ ?_⟩
  rw [lieActuationH_sisNetwork, sisInner_eq_mul, sisInner_eq_mul, sisScalarVec_apply,
    sisLinearMaxControl_apply]
  exact mul_lt_mul_of_pos_left (lt_of_le_of_ne hu.2 fun heq ↦
    hne (by rw [← sisScalarVec_coord_zero u, heq]; rfl)) hx

/-- Clamped quadratic capability maximizer scalar
$u_i^c = \min(\bar{u}_i, \max(0, (q_i(\mathbf{x}_i) + \nu_i x_i) / (2 x_i)))$ on
$[0, \bar{u}_i]$. -/
noncomputable def sisCapabilityMaxScalar (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) (ν_i uBar_i : ℝ) : ℝ :=
  min uBar_i (max 0
    ((crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x1 0 + ν_i * (x1.ofLp.1 0)) /
      (2 * x1.ofLp.1 0)))

/-- Euclidean vector form of `sisCapabilityMaxScalar`. -/
noncomputable def sisCapabilityMaxControl (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) (ν_i uBar_i : ℝ) :
    ControlVec (sisDim n) i :=
  sisScalarVec (sisCapabilityMaxScalar γ β i xBar_i x1 ν_i uBar_i)

theorem sisCapabilityMaxControl_mem_sisControlSet (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) (ν_i : ℝ)
    {uBar_i : ℝ} (huBar : 0 ≤ uBar_i) :
    sisCapabilityMaxControl γ β i xBar_i x1 ν_i uBar_i ∈ sisControlSet uBar_i :=
  ⟨le_min huBar (le_max_left _ _), min_le_left _ _⟩

private lemma concave_quad_unique_max_on_Icc {a b uBar : ℝ} (ha : 0 < a) (huBar : 0 ≤ uBar) :
    let uStar := min uBar (max 0 (b / (2 * a)))
    ∀ u ∈ Set.Icc 0 uBar, u ≠ uStar → -a * u ^ 2 + b * u < -a * uStar ^ 2 + b * uStar := by
  intro uStar u hu hne
  have hdiff : (-a * uStar ^ 2 + b * uStar) - (-a * u ^ 2 + b * u) =
      a * (u - uStar) ^ 2 + (uStar - u) * (b - 2 * a * uStar) := by ring
  have hsq_pos : 0 < a * (u - uStar) ^ 2 := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have h2a : 0 < 2 * a := by linarith
  have hlin : 0 ≤ (uStar - u) * (b - 2 * a * uStar) := by
    by_cases h1 : b / (2 * a) ≤ 0
    · have hu0 : uStar = 0 := by simp only [uStar, max_eq_left h1, min_eq_right huBar]
      rw [hu0, mul_zero, sub_zero, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hu.1)
        ((div_le_iff₀ h2a).mp h1 |>.trans (by linarith))
    · push Not at h1
      by_cases h2 : uBar ≤ b / (2 * a)
      · have huB : uStar = uBar := by simp only [uStar, max_eq_right h1.le, min_eq_left h2]
        rw [huB]
        exact mul_nonneg (sub_nonneg.mpr hu.2) (by linarith [(le_div_iff₀ h2a).mp h2])
      · push Not at h2
        have huM : uStar = b / (2 * a) := by
          simp only [uStar, max_eq_right h1.le, min_eq_right h2.le]
        have hzero : b - 2 * a * uStar = 0 := by rw [huM]; field_simp [h2a.ne']; ring
        rw [hzero, mul_zero]
  linarith

/-- Under zero control-rate drift $d = 0$, linear comparison gains $\eta_i(z) = \eta z$ and
$\kappa_i(z) = \kappa z$, $x_{i,0} > 0$, and $\bar{u}_i \ge 0$, `sisCapabilityMaxControl` is the
unique strict maximizer of `nodeCapability` over `sisControlSet uBar_i`. -/
theorem sisCapabilityMaxControl_unique_max (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i η κ : ℝ) (x2 : TwoHopState (sisEdges β) (sisDim n) i) {uBar_i : ℝ}
    (hx : 0 < x2.ofLp.1.ofLp.1 0) (huBar : 0 ≤ uBar_i) :
    let u_c := sisCapabilityMaxControl γ β i xBar_i x2.ofLp.1 (η + κ) uBar_i
    u_c ∈ sisControlSet uBar_i ∧
      ∀ u ∈ sisControlSet uBar_i, u ≠ u_c →
        nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
            (fun z ↦ η * z) (fun z ↦ κ * z) x2 u <
          nodeCapability (sisNetwork γ β) i (sisBarrier xBar_i) (fun _ ↦ 0)
            (fun z ↦ η * z) (fun z ↦ κ * z) x2 u_c := by
  intro u_c
  refine ⟨sisCapabilityMaxControl_mem_sisControlSet γ β i xBar_i x2.ofLp.1 (η + κ) huBar, ?_⟩
  intro u hu hne
  have hne0 : u 0 ≠ u_c 0 := fun heq ↦
    hne (by rw [← sisScalarVec_coord_zero u, ← sisScalarVec_coord_zero u_c, heq])
  have hquad := concave_quad_unique_max_on_Icc
    (b := crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x2.ofLp.1 0 +
      (η + κ) * (x2.ofLp.1.ofLp.1 0)) hx huBar (u 0) hu hne0
  rw [nodeCapability_sisNetwork_linear γ β i xBar_i (fun _ ↦ 0) η κ x2 u,
    nodeCapability_sisNetwork_linear γ β i xBar_i (fun _ ↦ 0) η κ x2 u_c]
  have huc0 : u_c 0 = sisCapabilityMaxScalar γ β i xBar_i x2.ofLp.1 (η + κ) uBar_i := rfl
  simp only [PiLp.zero_apply, mul_zero, huc0, sisCapabilityMaxScalar]
  linarith

/-- Exact closed-form resilience threshold
$\nu_i^*(\mathbf{x}_i, \bar{u}_i) = \max(0, 2 \bar{u}_i - q_i(\mathbf{x}_i) / x_{i,0})$
characterizing the minimum nonnegative linear gain sum $\nu_i = \eta_i + \kappa_i$ at which
$u_i^c = u_i^*$ on $[0, \bar{u}_i]$ when $x_{i,0} > 0$. -/
noncomputable def sisResilienceThreshold (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) (uBar_i : ℝ) : ℝ :=
  max 0 (2 * uBar_i - (crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x1 0) / (x1.ofLp.1 0))

theorem sisResilienceThreshold_nonneg (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n)
    (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i) (uBar_i : ℝ) :
    0 ≤ sisResilienceThreshold γ β i xBar_i x1 uBar_i := le_max_left _ _

/-- For $x_{i,0} > 0$, $\bar{u}_i > 0$, and $\nu_i \ge 0$, `sisCapabilityMaxControl` coincides
with `sisLinearMaxControl uBar_i` if and only if $\nu_i \ge \nu_i^*$. -/
theorem sisCapabilityMaxControl_eq_sisLinearMaxControl_iff (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ)
    (i : Fin n) (xBar_i : ℝ) (x1 : OneHopState (sisEdges β) (sisDim n) i)
    {ν_i uBar_i : ℝ} (hx : 0 < x1.ofLp.1 0) (huBar : 0 < uBar_i) (hν : 0 ≤ ν_i) :
    sisCapabilityMaxControl γ β i xBar_i x1 ν_i uBar_i = sisLinearMaxControl uBar_i ↔
      sisResilienceThreshold γ β i xBar_i x1 uBar_i ≤ ν_i := by
  let q : ℝ := crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x1 0
  let x0 : ℝ := x1.ofLp.1 0
  have hx0 : 0 < x0 := hx
  have h2x0 : 0 < 2 * x0 := by linarith
  have hx0_ne : x0 ≠ 0 := hx0.ne'
  let r : ℝ := (q + ν_i * x0) / (2 * x0)
  change sisScalarVec (min uBar_i (max 0 r)) = sisScalarVec uBar_i ↔
    max 0 (2 * uBar_i - q / x0) ≤ ν_i
  rw [sisScalarVec_eq_iff, max_le_iff]
  have hr_iff : uBar_i ≤ r ↔ 2 * uBar_i - q / x0 ≤ ν_i := by
    simp only [r, le_div_iff₀ h2x0, sub_le_iff_le_add]
    have hmul : x0 * (ν_i + q / x0) = q + ν_i * x0 := by field_simp [hx0_ne]; ring
    constructor <;> intro h
    · by_contra hlt; push Not at hlt; linarith [mul_lt_mul_of_pos_left hlt hx0]
    · linarith [mul_le_mul_of_nonneg_left h hx0.le]
  refine ⟨fun hmin ↦ ?_, fun ⟨_, hb⟩ ↦ ?_⟩
  · rcases le_max_iff.mp (hmin ▸ min_le_right uBar_i (max 0 r)) with h0 | hr
    · linarith
    · exact ⟨hν, hr_iff.mp hr⟩
  · rw [max_eq_right (huBar.le.trans (hr_iff.mpr hb)), min_eq_left (hr_iff.mpr hb)]

/-- When $q_i(\mathbf{x}_i) \ge 2 x_{i,0} \bar{u}_i$ and $x_{i,0} > 0$, the resilience threshold
vanishes: $\nu_i^* = 0$. -/
theorem sisResilienceThreshold_eq_zero_of_crossLinearTerm_dominates
    (γ : Fin n → ℝ) (β : Fin n → Fin n → ℝ) (i : Fin n) (xBar_i : ℝ)
    (x1 : OneHopState (sisEdges β) (sisDim n) i) {uBar_i : ℝ} (hx : 0 < x1.ofLp.1 0)
    (hdom : 2 * (x1.ofLp.1 0) * uBar_i ≤
      crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x1 0) :
    sisResilienceThreshold γ β i xBar_i x1 uBar_i = 0 := by
  let q : ℝ := crossLinearTerm (sisNetwork γ β) i (sisBarrier xBar_i) x1 0
  change max 0 (2 * uBar_i - q / (x1.ofLp.1 0)) = 0
  rw [max_eq_left_iff, sub_nonpos, le_div_iff₀ hx]; linarith

end SISResilienceThreshold

/-! ### 4. Concrete 3-Node Benchmark SIS Network & Resilience Analysis -/

section SISThreeNodeBenchmark

/-- Recovery rate vector $\gamma = [3/10, 3/10, 3/10]$ ($\gamma_i = 0.3$). -/
noncomputable def sisThreeNodeGamma : Fin 3 → ℝ := fun _ ↦ 3 / 10

/-- Transmission matrix $\beta$: $\beta_{ii} = 1/2$ ($0.5$) and $\beta_{ij} = 1/4$ ($0.25$) for
$j \ne i$. -/
noncomputable def sisThreeNodeBeta : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 1 / 2 else 1 / 4

/-- Individual safety thresholds $\bar{x} = [1/10, 12/100, 18/100]$ ($[0.1, 0.12, 0.18]$). -/
noncomputable def sisThreeNodeThreshold : Fin 3 → ℝ := ![1 / 10, 12 / 100, 18 / 100]

/-- Initial infection proportions $x(0) = [4/100, 1/100, 2/100]$ ($[0.04, 0.01, 0.02]$). -/
noncomputable def sisThreeNodeInit : Fin 3 → ℝ := ![4 / 100, 1 / 100, 2 / 100]

/-- Boundary benchmark state $x = [1/10, 1/10, 1/10]$ ($x_1 = \bar{x}_1 = 0.1$,
$x_2 = x_3 = 0.1$). -/
noncomputable def sisThreeNodeBoundaryState : Fin 3 → ℝ := fun _ ↦ 1 / 10

/-- Pre-failure healing-boost upper bound $\bar{u}_i = 3/4$ ($0.75$, for $t < 10$). -/
noncomputable def sisThreeNodePreFailureMax : ℝ := 3 / 4

/-- Post-failure healing-boost upper bound $\bar{u}_i = 3/5$ ($0.6$, for $t \ge 10$). -/
noncomputable def sisThreeNodePostFailureMax : ℝ := 3 / 5

/-- Concrete 3-node coupled `ControlAffineNetwork` for the benchmark SIS epidemic process. -/
noncomputable def sisThreeNodeNetwork : ControlAffineNetwork 3 (sisDim 3) (sisDim 3) :=
  sisNetwork sisThreeNodeGamma sisThreeNodeBeta

theorem sisThreeNodeGamma_pos (i : Fin 3) : 0 < sisThreeNodeGamma i := by simp [sisThreeNodeGamma]

theorem sisThreeNodeBeta_pos (i j : Fin 3) : 0 < sisThreeNodeBeta i j := by
  unfold sisThreeNodeBeta; split_ifs <;> norm_num

/-- Incoming neighbors of node `0` in `sisThreeNodeNetwork` are `{1, 2}`. -/
theorem inNeighbors_sisThreeNodeNetwork_zero :
    inNeighbors sisThreeNodeNetwork.edges 0 = {1, 2} := by
  ext j; change j ∈ inNeighbors (sisEdges sisThreeNodeBeta) 0 ↔ j ∈ ({1, 2} : Finset (Fin 3))
  rw [mem_inNeighbors_sisEdges_iff]; fin_cases j <;> simp [sisThreeNodeBeta]

/-- Incoming neighbors of node `1` in `sisThreeNodeNetwork` are `{0, 2}`. -/
theorem inNeighbors_sisThreeNodeNetwork_one :
    inNeighbors sisThreeNodeNetwork.edges 1 = {0, 2} := by
  ext j; change j ∈ inNeighbors (sisEdges sisThreeNodeBeta) 1 ↔ j ∈ ({0, 2} : Finset (Fin 3))
  rw [mem_inNeighbors_sisEdges_iff]; fin_cases j <;> simp [sisThreeNodeBeta]

/-- Incoming neighbors of node `2` in `sisThreeNodeNetwork` are `{0, 1}`. -/
theorem inNeighbors_sisThreeNodeNetwork_two :
    inNeighbors sisThreeNodeNetwork.edges 2 = {0, 1} := by
  ext j; change j ∈ inNeighbors (sisEdges sisThreeNodeBeta) 2 ↔ j ∈ ({0, 1} : Finset (Fin 3))
  rw [mem_inNeighbors_sisEdges_iff]; fin_cases j <;> simp [sisThreeNodeBeta]

/-- The initial infection state `sisThreeNodeInit` lies in `sisJointSafeSet sisThreeNodeThreshold i`
for every node `i : Fin 3`. -/
theorem sisThreeNodeInit_mem_sisJointSafeSet (i : Fin 3) :
    sisThreeNodeInit ∈ sisJointSafeSet sisThreeNodeThreshold i := by
  rw [mem_sisJointSafeSet_iff]
  exact ⟨fun k ↦ by fin_cases k <;> norm_num [sisThreeNodeInit],
    by fin_cases i <;> norm_num [sisThreeNodeInit, sisThreeNodeThreshold]⟩

/-- `sisThreeNodeBoundaryState` lies in `sisJointSafeSet sisThreeNodeThreshold i` for all `i`. -/
theorem sisThreeNodeBoundaryState_mem_sisJointSafeSet (i : Fin 3) :
    sisThreeNodeBoundaryState ∈ sisJointSafeSet sisThreeNodeThreshold i := by
  rw [mem_sisJointSafeSet_iff]
  exact ⟨fun _ ↦ by norm_num [sisThreeNodeBoundaryState],
    by fin_cases i <;> norm_num [sisThreeNodeBoundaryState, sisThreeNodeThreshold]⟩

/-- Node `0` sits on the zero boundary of its barrier at `sisThreeNodeBoundaryState`. -/
theorem sisBarrier_sisThreeNodeBoundaryState_zero :
    sisBarrier (sisThreeNodeThreshold 0) (sisNetState sisThreeNodeBoundaryState 0) = 0 := by
  norm_num [sisThreeNodeThreshold, sisThreeNodeBoundaryState]

private lemma sum_sisThreeNodeBeta_boundary_zero :
    (∑ j : Fin 3, sisThreeNodeBeta 0 j * sisThreeNodeBoundaryState j) = 1 / 10 := by
  rw [Fin.sum_univ_three]; norm_num [sisThreeNodeBeta, sisThreeNodeBoundaryState]

/-- At `sisThreeNodeBoundaryState`, `lieActuationH` at node `0` equals `sisScalarVec (1 / 10)`. -/
theorem lieActuationH_sisThreeNode_boundary_zero :
    lieActuationH sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (sisNetState sisThreeNodeBoundaryState 0) = sisScalarVec (1 / 10) := by
  change lieActuationH (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0)) (sisNetState sisThreeNodeBoundaryState 0) = _
  rw [lieActuationH_sisNetwork, sisNetState_apply, sisScalarVec_apply, sisThreeNodeBoundaryState]

/-- At `sisThreeNodeBoundaryState`, `lieDriftH` at node `0` equals `-6 / 100` (`-3 / 50`). -/
theorem lieDriftH_sisThreeNode_boundary_zero :
    lieDriftH sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) =
      -6 / 100 := by
  change lieDriftH (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0) = _
  rw [lieDriftH_sisNetwork_proj, sum_sisThreeNodeBeta_boundary_zero]
  norm_num [sisThreeNodeGamma, sisThreeNodeBoundaryState]

/-- At `sisThreeNodeBoundaryState`, `lieActuationSqH` at node `0` has `(0, 0)`-entry `-1 / 10`. -/
theorem lieActuationSqH_sisThreeNode_boundary_zero_apply :
    lieActuationSqH sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (sisNetState sisThreeNodeBoundaryState 0) 0 0 = -1 / 10 := by
  change lieActuationSqH (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0)) (sisNetState sisThreeNodeBoundaryState 0) 0 0 = _
  rw [lieActuationSqH_sisNetwork_apply, sisNetState_apply, sisScalarVec_apply,
    sisThreeNodeBoundaryState]
  norm_num

/-- At `sisThreeNodeBoundaryState`, `lieDriftActuationH` at node `0` equals
`sisScalarVec (6 / 100)`. -/
theorem lieDriftActuationH_sisThreeNode_boundary_zero :
    lieDriftActuationH sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) =
      sisScalarVec (6 / 100) := by
  change lieDriftActuationH (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0) = _
  rw [lieDriftActuationH_sisNetwork_proj, sum_sisThreeNodeBeta_boundary_zero, sisScalarVec_eq_iff]
  norm_num [sisThreeNodeGamma, sisThreeNodeBoundaryState]

/-- At `sisThreeNodeBoundaryState`, `lieActuationDriftH` at node `0` equals
`sisScalarVec (5 / 1000)`. -/
theorem lieActuationDriftH_sisThreeNode_boundary_zero :
    lieActuationDriftH sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) =
      sisScalarVec (5 / 1000) := by
  change lieActuationDriftH (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0) = _
  rw [lieActuationDriftH_sisNetwork_proj, sum_sisThreeNodeBeta_boundary_zero, sisScalarVec_eq_iff]
  norm_num [sisThreeNodeGamma, sisThreeNodeBeta, sisThreeNodeBoundaryState]

/-- At `sisThreeNodeBoundaryState`, `crossLinearTerm` at node `0` equals
`sisScalarVec (65 / 1000)` (`sisScalarVec (13 / 200)`). -/
theorem crossLinearTerm_sisThreeNode_boundary_zero :
    crossLinearTerm sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) =
      sisScalarVec (65 / 1000) := by
  change crossLinearTerm (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0) = _
  rw [crossLinearTerm_sisNetwork_proj, sum_sisThreeNodeBeta_boundary_zero, sisScalarVec_eq_iff]
  norm_num [sisThreeNodeGamma, sisThreeNodeBeta, sisThreeNodeBoundaryState]

/-- At `sisThreeNodeBoundaryState`, `neighborControlEffect` at node `0` for every incoming neighbor
`j ∈ inNeighbors sisThreeNodeNetwork.edges 0` (nodes `1` and `2`) equals
`sisScalarVec (9 / 400)`. -/
theorem neighborControlEffect_sisThreeNode_boundary_zero
    (j : inNeighbors sisThreeNodeNetwork.edges 0) :
    neighborControlEffect sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) j =
      sisScalarVec (9 / 400) := by
  let j' : inNeighbors (sisEdges sisThreeNodeBeta) 0 := j
  have hj_ne : (0 : Fin 3) ≠ j'.1 := (mem_inNeighbors_sisEdges_iff.mp j'.2).1.symm
  change neighborControlEffect (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0) j' = _
  rw [neighborControlEffect_sisNetwork_proj, sisScalarVec_eq_iff]
  simp only [sisThreeNodeBeta, hj_ne, ↓reduceIte, sisThreeNodeBoundaryState]; norm_num

private lemma sisResilienceThreshold_sisThreeNode_boundary_eq (uBar : ℝ) :
    sisResilienceThreshold sisThreeNodeGamma sisThreeNodeBeta 0 (sisThreeNodeThreshold 0)
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0) uBar =
      max 0 (2 * uBar - 13 / 20) := by
  have hq : crossLinearTerm (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0))
      (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0) 0 =
      65 / 1000 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) crossLinearTerm_sisThreeNode_boundary_zero
  change max 0 (2 * uBar - crossLinearTerm (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
    (sisBarrier (sisThreeNodeThreshold 0))
    (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0) 0 /
    (1 / 10)) = _
  rw [hq]; congr 1; ring

/-- Pre-failure resilience threshold $\nu_0^* = 17 / 20$ ($0.85$) at `sisThreeNodeBoundaryState`
under $\bar{u}_0 = 3 / 4$ ($0.75$). -/
theorem sisResilienceThreshold_sisThreeNode_boundary_preFailure :
    sisResilienceThreshold sisThreeNodeGamma sisThreeNodeBeta 0 (sisThreeNodeThreshold 0)
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0)
        sisThreeNodePreFailureMax = 17 / 20 := by
  rw [sisResilienceThreshold_sisThreeNode_boundary_eq]; norm_num [sisThreeNodePreFailureMax]

/-- Post-failure resilience threshold $\nu_0^* = 11 / 20$ ($0.55$) at `sisThreeNodeBoundaryState`
under $\bar{u}_0 = 3 / 5$ ($0.6$). -/
theorem sisResilienceThreshold_sisThreeNode_boundary_postFailure :
    sisResilienceThreshold sisThreeNodeGamma sisThreeNodeBeta 0 (sisThreeNodeThreshold 0)
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0)
        sisThreeNodePostFailureMax = 11 / 20 := by
  rw [sisResilienceThreshold_sisThreeNode_boundary_eq]; norm_num [sisThreeNodePostFailureMax]

/-- Vanishing of the resilience threshold $\nu_0^* = 0$ at small node-`0` infection
$x = [2/100, 1/10, 1/10]$ under $\bar{u}_0 = 3 / 4$, where $q_0(\mathbf{x}_0)$ dominates
$Q_0(x_0)$. -/
theorem sisResilienceThreshold_sisThreeNode_small_x0_eq_zero :
    sisResilienceThreshold sisThreeNodeGamma sisThreeNodeBeta 0 (sisThreeNodeThreshold 0)
        (oneHopProj sisThreeNodeNetwork.edges (sisNetState ![2 / 100, 1 / 10, 1 / 10]) 0)
        sisThreeNodePreFailureMax = 0 := by
  apply sisResilienceThreshold_eq_zero_of_crossLinearTerm_dominates
  · rw [oneHopProj_fst, sisNetState_apply, sisScalarVec_apply]; norm_num
  · change _ ≤ crossLinearTerm (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
        (sisBarrier (sisThreeNodeThreshold 0))
        (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState ![2 / 100, 1 / 10, 1 / 10]) 0) 0
    rw [crossLinearTerm_sisNetwork_proj, oneHopProj_fst, sisNetState_apply, sisScalarVec_apply,
      sisScalarVec_apply, Fin.sum_univ_three]
    norm_num [sisThreeNodeGamma, sisThreeNodeBeta, sisThreeNodePreFailureMax]

/-- When incoming neighbors are held at $x_2 = x_3 = 1/10$ (`sisThreeNodeBoundaryState`), node `0`
remains first-order safe (`constraintSet2`) under the post-failure limit
$\mathcal{U}_0 = [0, 3/5]$. -/
theorem sisThreeNode_boundary_mem_constraintSet2_postFailure (η_0 : ℝ → ℝ) (hη0 : η_0 0 = 0) :
    oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeBoundaryState) 0 ∈
      constraintSet2 sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0)) η_0
        (sisControlSet sisThreeNodePostFailureMax) := by
  rw [mem_constraintSet2_iff]
  refine ⟨sisScalarVec sisThreeNodePostFailureMax, by norm_num [sisThreeNodePostFailureMax], ?_⟩
  change 0 ≤ psi1 (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
      (sisBarrier (sisThreeNodeThreshold 0)) η_0
      (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeBoundaryState) 0)
      (sisScalarVec sisThreeNodePostFailureMax)
  rw [sisNetwork_psi1_proj, sum_sisThreeNodeBeta_boundary_zero]
  have hsub : sisThreeNodeThreshold 0 - sisThreeNodeBoundaryState 0 = 0 := by
    norm_num [sisThreeNodeThreshold, sisThreeNodeBoundaryState]
  rw [hsub, hη0]
  norm_num [sisThreeNodeGamma, sisThreeNodeBoundaryState, sisThreeNodePostFailureMax]

/-- If incoming neighbors rise to their own safety thresholds $x = \bar{x} = [1/10, 12/100, 18/100]$
without collaborative assistance to node `0`, no post-failure control in $\mathcal{U}_0 = [0, 3/5]$
can achieve $\psi_0^1(\mathbf{x}_0, u_0) \ge 0$. -/
theorem sisThreeNode_thresholdState_notMem_constraintSet2_postFailure
    (η_0 : ℝ → ℝ) (hη0 : η_0 0 = 0) :
    oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeThreshold) 0 ∉
      constraintSet2 sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0)) η_0
        (sisControlSet sisThreeNodePostFailureMax) := by
  rw [mem_constraintSet2_iff]
  rintro ⟨u0, hu0, hpsi1⟩
  have hu0_le : u0 0 ≤ 3 / 5 := hu0.2
  have hval : psi1 sisThreeNodeNetwork 0 (sisBarrier (sisThreeNodeThreshold 0)) η_0
      (oneHopProj sisThreeNodeNetwork.edges (sisNetState sisThreeNodeThreshold) 0) u0 =
      (1 / 10) * (u0 0) - 33 / 400 := by
    change psi1 (sisNetwork sisThreeNodeGamma sisThreeNodeBeta) 0
        (sisBarrier (sisThreeNodeThreshold 0)) η_0
        (oneHopProj (sisEdges sisThreeNodeBeta) (sisNetState sisThreeNodeThreshold) 0) u0 = _
    rw [sisNetwork_psi1_proj, sub_self, hη0, Fin.sum_univ_three]
    simp only [sisThreeNodeGamma, sisThreeNodeBeta, sisThreeNodeThreshold, Fin.isValue,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  linarith

end SISThreeNodeBenchmark

end Papers.arxiv_2410_16280
