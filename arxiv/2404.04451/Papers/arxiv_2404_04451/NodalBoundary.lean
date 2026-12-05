module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Brodskyi, Vitaliy Gyrya, Anatoly
   Zlotnik, "Simulation of Gas Mixture Dynamics in a Pipeline Network using Explicit
   Staggered-Grid Discretization", arXiv:2404.04451 (v1), https://arxiv.org/abs/2404.04451v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04451.PipelineNetwork
public import Papers.arxiv_2404_04451.StaggeredPipe
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Discrete Nodal Boundary Conditions and Global Discrete Mass Conservation

This module formalizes the discrete nodal boundary conditions, explicit nodal pressure
elimination, post-mixing explicit nodal density formulas under ideal and non-ideal equations of
state, pipe first-cell boundary updates, and global discrete network mass conservation for the
explicit staggered-grid pipeline network discretization under standard Lean axioms.

## Main declarations

* `SatisfiesDiscreteNodalBalance`, `SatisfiesLocalOutwardBalance`, `localOutwardFlux`,
  `localOutwardComponentFlux`, `satisfiesLocalOutwardBalance_iff_satisfiesDiscreteNodalBalance`:
  global and local-outward discrete Kirchhoff component balance and exact equivalence on loopless
  digraphs.
* `withdrawalComponentFlow`, `SatisfiesGhostCellCompatibility`,
  `upwindComponentFlux_ghost_eq_of_pos`: nodal withdrawal split and ghost-cell upwind boundary
  flux evaluation.
* `upwindBoundaryFriction`, `boundaryMomentumResidual`, `boundaryFluxOfPressure`,
  `boundaryFluxIdeal`, `boundaryFluxNonIdeal`, `nodalPressureExplicit`,
  `nodalPressureExplicitGeneral`, `sum_boundaryFluxOfPressure_eq_iff_eq_nodalPressureExplicit`:
  upwinded boundary friction, discrete momentum residual, affine pressure-to-flux maps, and
  explicit nodal pressure elimination.
* `nodalIncomingComponentMassRate`, `nodalPostMixMassFraction`, `nodalDensityScaleGeneral`,
  `nodalDensityScaleIdeal`, `nodalComponentDensityIdeal`, `nodalDensityScaleNonIdeal`,
  `nodalComponentDensityNonIdeal`: post-mixing nodal mass fractions, scaling coefficients, explicit
  ideal/non-ideal component densities, EOS consistency, and mass-fraction invariance.
* `stepBoundaryFirstCellDensity`, `discrete_network_component_mass_conservation`,
  `discrete_network_total_mass_conservation`: pipe first-cell boundary update and exact global
  discrete mass conservation across any finite pipeline digraph.

## Source correspondence

* `\label{sec:Nodal_BC}` (Section 3.2, Nodal Boundary Conditions):
  - `\label{eq:disc_flow_balance_at_node}`, `\label{eq:disc_flow_balance_at_node_appendix}`:
    `SatisfiesDiscreteNodalBalance`, `total_discrete_nodal_balance_of_component_balance`.
  - `\label{eq:disc_flow_balance_at_node_simple}`,
    `\label{eq:disc_flow_balance_at_node_simple_appendix}`: `SatisfiesLocalOutwardBalance`,
    `localOutwardFlux`, `localOutwardComponentFlux`,
    `satisfiesLocalOutwardBalance_iff_satisfiesDiscreteNodalBalance`.
  - `\label{eq:F_alpham}`: `withdrawalComponentFlow`, `sum_withdrawalComponentFlow_eq`.
  - `\label{eq:node_edge_density_grid_compatibility}`, Figure `\label{fig:nodal BC}`:
    `SatisfiesGhostCellCompatibility`.
  - `\label{eq:conservation_of_momentum_discrete_alt}`,
    `\label{eq:friction_discrete_alt_2_appendix}`:
    `upwindBoundaryFriction`, `upwindBoundaryFriction_neg`, `boundaryMomentumResidual`,
    `boundaryMomentumResidual_incoming_iff`,
    `boundaryMomentumResidual_eq_zero_iff_eq_boundaryFluxOfPressure`.
  - `\label{eq:flow_balance_scalar_coef1}`, `\label{eq:flow_balance_scalar_coef1_appendix}`:
    `nodalPressureExplicit`, `nodalPressureExplicitGeneral`,
    `nodalPressureExplicitGeneral_eq_nodalPressureExplicit`,
    `sum_boundaryFluxOfPressure_eq_iff_eq_nodalPressureExplicit`,
    `eq_nodalPressureExplicit_of_localOutwardBalance_and_momentum`.
  - `\label{eq:boundary_flow}`,
    `\label{eq:boundary_flow_as_f_of_p_ideal_appendix}`: `boundaryFluxIdeal`,
    `boundaryFluxIdeal_one`.
  - `\label{eq:conservation_of_momentum_discrete_flux_pipe_nonideal_appendix}`,
    `\label{eq:boundary_flow_as_f_of_p_nonideal_appendix}`:
    `boundaryFluxNonIdeal`, `boundaryFluxNonIdeal_one`, `boundaryFluxNonIdeal_zero_slope`.
  - `\label{eq:conservation_of_mass_discrete_ideal}`,
    `\label{eq:conservation_of_mass_discrete_nonideal_appendix}`: `stepBoundaryFirstCellDensity`,
    `stepBoundaryFirstCellDensity_eq_stepCellDensity`, `totalDensity_stepBoundaryFirstCellDensity`.
* `\label{sec:append_nodal_bc}` (Appendix 7.1, Nodal boundary conditions):
  - `\label{eq:component_flux_appendix}`: `upwindComponentFlux_ghost_eq_of_pos`.
  - `\label{eq:flow_balance_vector_1_appendix}`,
    `\label{eq:explicit_nodal_density2_appendix_d}`: `nodalIncomingComponentMassRate`,
    `nodalPostMixMassFraction`, `nodalIncomingFlowBalance_vector1_iff_vector2`,
    `nodalIncomingFlowBalance_vector2_iff_eq_nodalPostMixMassFraction`,
    `nodalIncomingFlowBalance_vector2_iff_eq_nodalDensity`, `sum_nodalPostMixMassFraction_eq_one`.
  - `\label{eq:nodal_pressure_explicit_ideal_pres_in_dens_appendix}`,
    `\label{eq:nodal_pressure_explicit_nonideal_pres_in_dens_appendix}`:
    `nodalPressureExplicitIdeal`, `nodalPressureExplicitNonIdeal`.
  - `\label{eq:explicit_nodal_density_appendix_d}`,
    `\label{eq:explicit_nodal_density_appendix_g}`: `nodalDensityScaleGeneral`,
    `nodalPostMixMassFraction_mul_totalDensity_eq`.
  - `\label{eq:nodal_pressure_ideal_gas_appendix}`,
    `\label{eq:explicit_nodal_density_ideal_appendix}`: `nodalDensityScaleIdeal`,
    `nodalComponentDensityIdeal`, `idealMixturePressure_eq_iff_eq_nodalDensityScaleIdeal`,
    `idealMixturePressure_nodalComponentDensityIdeal`, `massFraction_nodalComponentDensityIdeal`.
  - `\label{eq:nodal_pressure_nonideal_gas_appendix}`,
    `\label{eq:explicit_nodal_density_nonideal_appendix}`: `nodalDensityScaleNonIdeal`,
    `nodalComponentDensityNonIdeal`, `linearMixturePressure_eq_iff_eq_nodalDensityScaleNonIdeal`,
    `one_sub_sum_nodalComponentDensityNonIdeal_eq`,
    `linearMixturePressure_nodalComponentDensityNonIdeal`,
    `massFraction_nodalComponentDensityNonIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04451

/-! ### Discrete Nodal Flow Balance, Local Outward Orientation, and Ghost-Cell Compatibility -/

section DiscreteNodalBalance

/-- Discrete component-wise Kirchhoff mass-flow balance at node `q` in global pipe orientation:
incoming pipe end fluxes minus outgoing pipe start fluxes equal constituent withdrawal minus
external supply injection. -/
def SatisfiesDiscreteNodalBalance {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S : V × V → ℝ)
    (fluxStart fluxEnd : V × V → Fin n → ℝ) (Fqd Fqs : Fin n → ℝ) : Prop :=
  ∀ α : Fin n,
    (∑ k ∈ incomingEdges G q, S k * fluxEnd k α) -
      (∑ k ∈ outgoingEdges G q, S k * fluxStart k α) = Fqd α - Fqs α

lemma satisfiesDiscreteNodalBalance_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S : V × V → ℝ)
    (fluxStart fluxEnd : V × V → Fin n → ℝ) (Fqd Fqs : Fin n → ℝ) :
    SatisfiesDiscreteNodalBalance G q S fluxStart fluxEnd Fqd Fqs ↔
      ∀ α : Fin n,
        (∑ k ∈ incomingEdges G q, S k * fluxEnd k α) -
          (∑ k ∈ outgoingEdges G q, S k * fluxStart k α) = Fqd α - Fqs α := by rfl

/-- Summing discrete component-wise nodal balance over all `n` constituents recovers total scalar
discrete Kirchhoff flow balance at node `q`. -/
theorem total_discrete_nodal_balance_of_component_balance {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S : V × V → ℝ}
    {fluxStart fluxEnd : V × V → Fin n → ℝ} {phiStart phiEnd : V × V → ℝ}
    {Fqd Fqs : Fin n → ℝ} {Fd Fs : ℝ}
    (hbal : SatisfiesDiscreteNodalBalance G q S fluxStart fluxEnd Fqd Fqs)
    (hStart : ∀ k ∈ outgoingEdges G q, ∑ α, fluxStart k α = phiStart k)
    (hEnd : ∀ k ∈ incomingEdges G q, ∑ α, fluxEnd k α = phiEnd k)
    (hFqd : ∑ α, Fqd α = Fd) (hFqs : ∑ α, Fqs α = Fs) :
    (∑ k ∈ incomingEdges G q, S k * phiEnd k) -
        (∑ k ∈ outgoingEdges G q, S k * phiStart k) = Fd - Fs := by
  have hsum := congrArg (fun g : Fin n → ℝ ↦ ∑ α : Fin n, g α) (funext hbal)
  simp only [Finset.sum_sub_distrib] at hsum
  have hin : (∑ α : Fin n, ∑ k ∈ incomingEdges G q, S k * fluxEnd k α) =
      ∑ k ∈ incomingEdges G q, S k * phiEnd k := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k hk ↦ by rw [← Finset.mul_sum, hEnd k hk]
  have hout : (∑ α : Fin n, ∑ k ∈ outgoingEdges G q, S k * fluxStart k α) =
      ∑ k ∈ outgoingEdges G q, S k * phiStart k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [← Finset.mul_sum, hStart k hk]
  rw [hin, hout, hFqd, hFqs] at hsum; exact hsum

/-- Local outward-oriented discrete component-wise Kirchhoff mass-flow balance at node `q`:
the sum over all incident pipes `k ∈ incidentEdges G q` of locally outward fluxes plus nodal
withdrawal minus nodal supply vanishes for every constituent `α`. -/
def SatisfiesLocalOutwardBalance {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S : V × V → ℝ)
    (fluxLoc : V × V → Fin n → ℝ) (Fqd Fqs : Fin n → ℝ) : Prop :=
  ∀ α : Fin n,
    (∑ k ∈ incidentEdges G q, S k * fluxLoc k α) + Fqd α - Fqs α = 0

lemma satisfiesLocalOutwardBalance_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S : V × V → ℝ)
    (fluxLoc : V × V → Fin n → ℝ) (Fqd Fqs : Fin n → ℝ) :
    SatisfiesLocalOutwardBalance G q S fluxLoc Fqd Fqs ↔
      ∀ α : Fin n,
        (∑ k ∈ incidentEdges G q, S k * fluxLoc k α) + Fqd α - Fqs α = 0 := by rfl

/-- Summing local outward-oriented component balance over all `n` constituents yields the total
scalar outward balance `(∑ k ∈ incidentEdges G q, S k * phiLoc k) + Fd - Fs = 0`. -/
theorem total_local_outward_balance_of_component_balance {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S : V × V → ℝ}
    {fluxLoc : V × V → Fin n → ℝ} {phiLoc : V × V → ℝ}
    {Fqd Fqs : Fin n → ℝ} {Fd Fs : ℝ}
    (hbal : SatisfiesLocalOutwardBalance G q S fluxLoc Fqd Fqs)
    (hLoc : ∀ k ∈ incidentEdges G q, ∑ α, fluxLoc k α = phiLoc k)
    (hFqd : ∑ α, Fqd α = Fd) (hFqs : ∑ α, Fqs α = Fs) :
    (∑ k ∈ incidentEdges G q, S k * phiLoc k) + Fd - Fs = 0 := by
  have hsum := congrArg (fun g : Fin n → ℝ ↦ ∑ α : Fin n, g α) (funext hbal)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const_zero] at hsum
  have hinc : (∑ α : Fin n, ∑ k ∈ incidentEdges G q, S k * fluxLoc k α) =
      ∑ k ∈ incidentEdges G q, S k * phiLoc k := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k hk ↦ by rw [← Finset.mul_sum, hLoc k hk]
  rw [hinc, hFqd, hFqs] at hsum; exact hsum

/-- Local outward flux adapter at node `q`: assigns `fluxStart k` when edge `k` starts at `q`
(`k.1 = q`) and `-fluxEnd k` otherwise (when `k` enters `q`). -/
noncomputable def localOutwardFlux {V : Type*} (q : V) (fluxStart fluxEnd : V × V → ℝ)
    (k : V × V) : ℝ := by
  classical
  exact if k.1 = q then fluxStart k else -fluxEnd k

/-- Evaluation of `localOutwardFlux` on an edge starting at `q` (`k.1 = q`). -/
@[simp, grind =]
lemma localOutwardFlux_of_fst_eq {V : Type*} {q : V} (fluxStart fluxEnd : V × V → ℝ)
    {k : V × V} (hk : k.1 = q) :
    localOutwardFlux q fluxStart fluxEnd k = fluxStart k := by
  classical
  change (if k.1 = q then fluxStart k else -fluxEnd k) = fluxStart k
  rw [ite_eq_left_iff]; exact fun hne ↦ False.elim (hne hk)

/-- Evaluation of `localOutwardFlux` on an edge not starting at `q` (`k.1 ≠ q`). -/
@[simp, grind =]
lemma localOutwardFlux_of_fst_ne {V : Type*} {q : V} (fluxStart fluxEnd : V × V → ℝ)
    {k : V × V} (hk : k.1 ≠ q) :
    localOutwardFlux q fluxStart fluxEnd k = -fluxEnd k := by
  classical
  change (if k.1 = q then fluxStart k else -fluxEnd k) = -fluxEnd k
  rw [ite_eq_right_iff]; exact fun heq ↦ False.elim (hk heq)

/-- Component-wise local outward flux adapter at node `q` for constituent `α : Fin n`. -/
noncomputable def localOutwardComponentFlux {V : Type*} {n : ℕ} (q : V)
    (fluxStart fluxEnd : V × V → Fin n → ℝ) (k : V × V) (α : Fin n) : ℝ :=
  localOutwardFlux q (fun e ↦ fluxStart e α) (fun e ↦ fluxEnd e α) k

lemma localOutwardComponentFlux_def {V : Type*} {n : ℕ} (q : V)
    (fluxStart fluxEnd : V × V → Fin n → ℝ) (k : V × V) (α : Fin n) :
    localOutwardComponentFlux q fluxStart fluxEnd k α =
      localOutwardFlux q (fun e ↦ fluxStart e α) (fun e ↦ fluxEnd e α) k := by rfl

/-- Evaluation of `localOutwardComponentFlux` on an edge starting at `q`. -/
@[simp, grind =]
lemma localOutwardComponentFlux_of_fst_eq {V : Type*} {n : ℕ} {q : V}
    (fluxStart fluxEnd : V × V → Fin n → ℝ) {k : V × V} (hk : k.1 = q) (α : Fin n) :
    localOutwardComponentFlux q fluxStart fluxEnd k α = fluxStart k α :=
  localOutwardFlux_of_fst_eq (fun e ↦ fluxStart e α) (fun e ↦ fluxEnd e α) hk

/-- Evaluation of `localOutwardComponentFlux` on an edge not starting at `q`. -/
@[simp, grind =]
lemma localOutwardComponentFlux_of_fst_ne {V : Type*} {n : ℕ} {q : V}
    (fluxStart fluxEnd : V × V → Fin n → ℝ) {k : V × V} (hk : k.1 ≠ q) (α : Fin n) :
    localOutwardComponentFlux q fluxStart fluxEnd k α = -fluxEnd k α :=
  localOutwardFlux_of_fst_ne (fun e ↦ fluxStart e α) (fun e ↦ fluxEnd e α) hk

/-- On any edge `k ∈ outgoingEdges G q`, `localOutwardComponentFlux` evaluates to
`fluxStart k α`. -/
lemma localOutwardComponentFlux_of_mem_outgoingEdges {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} (fluxStart fluxEnd : V × V → Fin n → ℝ)
    {k : V × V} (hk : k ∈ outgoingEdges G q) (α : Fin n) :
    localOutwardComponentFlux q fluxStart fluxEnd k α = fluxStart k α :=
  localOutwardComponentFlux_of_fst_eq fluxStart fluxEnd (mem_outgoingEdges.mp hk).2 α

/-- On a loopless digraph (`Std.Irrefl G.Adj`), for any `k ∈ incomingEdges G q`,
`localOutwardComponentFlux` evaluates to `-fluxEnd k α`. -/
lemma localOutwardComponentFlux_of_mem_incomingEdges {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} [Std.Irrefl G.Adj] {q : V} (fluxStart fluxEnd : V × V → Fin n → ℝ)
    {k : V × V} (hk : k ∈ incomingEdges G q) (α : Fin n) :
    localOutwardComponentFlux q fluxStart fluxEnd k α = -fluxEnd k α :=
  localOutwardComponentFlux_of_fst_ne fluxStart fluxEnd
    (fun heq ↦ irrefl q (heq ▸ (mem_incomingEdges.mp hk).1)) α

/-- Summing `localOutwardComponentFlux` over all constituents recovers `localOutwardFlux` of the
summed start and end fluxes. -/
lemma sum_localOutwardComponentFlux_eq {V : Type*} {n : ℕ} {q : V}
    {fluxStart fluxEnd : V × V → Fin n → ℝ} {phiStart phiEnd : V × V → ℝ} {k : V × V}
    (hStart : ∑ α, fluxStart k α = phiStart k) (hEnd : ∑ α, fluxEnd k α = phiEnd k) :
    ∑ α, localOutwardComponentFlux q fluxStart fluxEnd k α =
      localOutwardFlux q phiStart phiEnd k := by
  by_cases hfst : k.1 = q <;> simp [hfst, hStart, hEnd, Finset.sum_neg_distrib]

/-- On a loopless digraph (`Std.Irrefl G.Adj`), summing `S k * localOutwardFlux q phiStart phiEnd k`
over `incidentEdges G q` equals outgoing minus incoming pipe flow at `q`. -/
theorem sum_incidentEdges_localOutwardFlux_eq {V : Type*} [Fintype V]
    (G : Digraph V) [Std.Irrefl G.Adj] (q : V) (S phiStart phiEnd : V × V → ℝ) :
    ∑ k ∈ incidentEdges G q, S k * localOutwardFlux q phiStart phiEnd k =
      (∑ k ∈ outgoingEdges G q, S k * phiStart k) -
        ∑ k ∈ incomingEdges G q, S k * phiEnd k := by
  rw [sum_incidentEdges_eq_add G q]
  have hout : (∑ k ∈ outgoingEdges G q, S k * localOutwardFlux q phiStart phiEnd k) =
      ∑ k ∈ outgoingEdges G q, S k * phiStart k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [localOutwardFlux_of_fst_eq phiStart phiEnd (mem_outgoingEdges.mp hk).2]
  have hin : (∑ k ∈ incomingEdges G q, S k * localOutwardFlux q phiStart phiEnd k) =
      -∑ k ∈ incomingEdges G q, S k * phiEnd k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [localOutwardFlux_of_fst_ne phiStart phiEnd
        (fun heq ↦ irrefl q (heq ▸ (mem_incomingEdges.mp hk).1)), mul_neg]
  rw [hout, hin, sub_eq_add_neg]

/-- **Exact Equivalence of Global and Local-Outward Nodal Balance**: on any loopless finite digraph
(`Std.Irrefl G.Adj`), `SatisfiesLocalOutwardBalance` with the local outward component flux adapter
holds if and only if `SatisfiesDiscreteNodalBalance` holds. -/
theorem satisfiesLocalOutwardBalance_iff_satisfiesDiscreteNodalBalance
    {V : Type*} [Fintype V] {n : ℕ} (G : Digraph V) [Std.Irrefl G.Adj]
    (q : V) (S : V × V → ℝ)
    (fluxStart fluxEnd : V × V → Fin n → ℝ) (Fqd Fqs : Fin n → ℝ) :
    SatisfiesLocalOutwardBalance G q S
        (localOutwardComponentFlux q fluxStart fluxEnd) Fqd Fqs ↔
      SatisfiesDiscreteNodalBalance G q S fluxStart fluxEnd Fqd Fqs := by
  simp only [satisfiesLocalOutwardBalance_def, satisfiesDiscreteNodalBalance_def]
  refine forall_congr' fun α ↦ ?_
  have hsum : ∑ k ∈ incidentEdges G q, S k * localOutwardComponentFlux q fluxStart fluxEnd k α =
      (∑ k ∈ outgoingEdges G q, S k * fluxStart k α) -
        ∑ k ∈ incomingEdges G q, S k * fluxEnd k α := by
    simpa [localOutwardComponentFlux_def] using
      sum_incidentEdges_localOutwardFlux_eq G q S (fun e ↦ fluxStart e α) (fun e ↦ fluxEnd e α)
  rw [hsum]; constructor <;> intro h <;> linarith

/-- Component withdrawal flow rate `F_q^{\alpha, d} = c_q^\alpha * F_q^d` distributed according to
nodal mass fractions `massFraction dNode α`. -/
noncomputable def withdrawalComponentFlow {n : ℕ} (dNode : Fin n → ℝ) (FdTot : ℝ)
    (α : Fin n) : ℝ :=
  massFraction dNode α * FdTot

lemma withdrawalComponentFlow_def {n : ℕ} (dNode : Fin n → ℝ) (FdTot : ℝ) (α : Fin n) :
    withdrawalComponentFlow dNode FdTot α = massFraction dNode α * FdTot := by rfl

@[simp, grind =]
lemma withdrawalComponentFlow_zero_flow {n : ℕ} (dNode : Fin n → ℝ) (α : Fin n) :
    withdrawalComponentFlow dNode 0 α = 0 := by simp [withdrawalComponentFlow]

/-- Nonnegativity of constituent withdrawal flow when partial densities and total withdrawal are
nonnegative. -/
lemma withdrawalComponentFlow_nonneg {n : ℕ} {dNode : Fin n → ℝ} {FdTot : ℝ}
    (hd : ∀ β, 0 ≤ dNode β) (hFd : 0 ≤ FdTot) (α : Fin n) :
    0 ≤ withdrawalComponentFlow dNode FdTot α :=
  mul_nonneg (massFraction_nonneg hd α) hFd

/-- Summing constituent withdrawal flows over all `n` components recovers total nodal withdrawal
`FdTot` whenever total nodal density is nonzero. -/
theorem sum_withdrawalComponentFlow_eq {n : ℕ} {dNode : Fin n → ℝ}
    (hd : totalDensity dNode ≠ 0) (FdTot : ℝ) :
    ∑ α, withdrawalComponentFlow dNode FdTot α = FdTot := by
  simp only [withdrawalComponentFlow_def, ← Finset.sum_mul, sum_massFraction_eq_one hd, one_mul]

/-- Ghost-cell density compatibility at junction `q`: the ghost cell `i = -1/2` adjacent to `q` for
every incident pipe `k ∈ incidentEdges G q` shares the nodal constituent density vector `dNode`. -/
def SatisfiesGhostCellCompatibility {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (dGhost : V × V → Fin n → ℝ) (dNode : Fin n → ℝ) : Prop :=
  ∀ k ∈ incidentEdges G q, dGhost k = dNode

lemma satisfiesGhostCellCompatibility_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (dGhost : V × V → Fin n → ℝ) (dNode : Fin n → ℝ) :
    SatisfiesGhostCellCompatibility G q dGhost dNode ↔
      ∀ k ∈ incidentEdges G q, dGhost k = dNode := by rfl

/-- Under `SatisfiesGhostCellCompatibility`, for any incident pipe `k` with nonnegative outgoing
flux `0 ≤ phiStart k`, the upwind boundary component flux equals
`phiStart k * massFraction dNode α`. -/
lemma upwindComponentFlux_ghost_eq_of_nonneg {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {dGhost : V × V → Fin n → ℝ} {dNode : Fin n → ℝ}
    (hcompat : SatisfiesGhostCellCompatibility G q dGhost dNode)
    {phiStart : V × V → ℝ} {dFirstCell : V × V → Fin n → ℝ}
    {k : V × V} (hk : k ∈ incidentEdges G q) (hphi : 0 ≤ phiStart k) (α : Fin n) :
    upwindComponentFlux (phiStart k) (dGhost k) (dFirstCell k) α =
      phiStart k * massFraction dNode α := by
  rw [upwindComponentFlux_of_nonneg hphi, hcompat k hk]

/-- Under `SatisfiesGhostCellCompatibility`, for any incident pipe `k` with strictly positive
outgoing flux `0 < phiStart k`, the upwind boundary component flux equals
`phiStart k * massFraction dNode α`. -/
theorem upwindComponentFlux_ghost_eq_of_pos {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {dGhost : V × V → Fin n → ℝ} {dNode : Fin n → ℝ}
    (hcompat : SatisfiesGhostCellCompatibility G q dGhost dNode)
    {phiStart : V × V → ℝ} {dFirstCell : V × V → Fin n → ℝ}
    {k : V × V} (hk : k ∈ incidentEdges G q) (hphi : 0 < phiStart k) (α : Fin n) :
    upwindComponentFlux (phiStart k) (dGhost k) (dFirstCell k) α =
      phiStart k * massFraction dNode α :=
  upwindComponentFlux_ghost_eq_of_nonneg hcompat hk hphi.le α

end DiscreteNodalBalance

/-! ### Boundary Momentum Discretization, Upwinded Friction, and Explicit Pressure Elimination -/

section BoundaryMomentumAndPressure

/-- Upwinded Darcy-Weisbach boundary friction `(lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot)`
evaluated using the previous half-step flux `phiPrev` and adjacent interior cell total density
`dHalfTot`. -/
noncomputable def upwindBoundaryFriction (lam D phiPrev dHalfTot : ℝ) : ℝ :=
  (lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot)

lemma upwindBoundaryFriction_def (lam D phiPrev dHalfTot : ℝ) :
    upwindBoundaryFriction lam D phiPrev dHalfTot =
      (lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot) := by rfl

@[simp, grind =]
lemma upwindBoundaryFriction_zero_lam (D phiPrev dHalfTot : ℝ) :
    upwindBoundaryFriction 0 D phiPrev dHalfTot = 0 := by simp [upwindBoundaryFriction]

@[simp, grind =]
lemma upwindBoundaryFriction_zero_flux (lam D dHalfTot : ℝ) :
    upwindBoundaryFriction lam D 0 dHalfTot = 0 := by simp [upwindBoundaryFriction]

/-- Orientation antisymmetry (oddness in flux) of `upwindBoundaryFriction`: reversing the boundary
flux negates the friction term. -/
@[simp]
theorem upwindBoundaryFriction_neg (lam D phiPrev dHalfTot : ℝ) :
    upwindBoundaryFriction lam D (-phiPrev) dHalfTot =
      -upwindBoundaryFriction lam D phiPrev dHalfTot := by
  simp only [upwindBoundaryFriction, abs_neg]; ring

/-- Discrete boundary momentum residual at the start of an outgoing pipe with compressor ratio
`mu`: `(phiCurr - phiPrev) / dt + (pHalf - mu * pNode) / dx + upwindBoundaryFriction ...`. -/
noncomputable def boundaryMomentumResidual
    (dt dx lam D mu phiCurr phiPrev pHalf pNode dHalfTot : ℝ) : ℝ :=
  (phiCurr - phiPrev) / dt + (pHalf - mu * pNode) / dx +
    upwindBoundaryFriction lam D phiPrev dHalfTot

lemma boundaryMomentumResidual_def
    (dt dx lam D mu phiCurr phiPrev pHalf pNode dHalfTot : ℝ) :
    boundaryMomentumResidual dt dx lam D mu phiCurr phiPrev pHalf pNode dHalfTot =
      (phiCurr - phiPrev) / dt + (pHalf - mu * pNode) / dx +
        upwindBoundaryFriction lam D phiPrev dHalfTot := by rfl

/-- Negation identity linking the momentum balance at an uncompressed incoming pipe end (`j = N_k`)
to `boundaryMomentumResidual` in local outward orientation (`-phiEndCurr`, `-phiEndPrev`, `mu = 1`).
-/
lemma boundaryMomentumResidual_incoming_neg_eq
    (dt dx lam D phiEndCurr phiEndPrev pNode pLastCell dLastCellTot : ℝ) :
    boundaryMomentumResidual dt dx lam D 1 (-phiEndCurr) (-phiEndPrev)
        pLastCell pNode dLastCellTot =
      -((phiEndCurr - phiEndPrev) / dt + (pNode - pLastCell) / dx +
        upwindBoundaryFriction lam D phiEndPrev dLastCellTot) := by
  rw [boundaryMomentumResidual_def, upwindBoundaryFriction_neg]
  simp only [one_mul, div_eq_mul_inv]; ring

/-- Orientation symmetry at an incoming pipe end (`j = N_k`, uncompressed `mu = 1`): the incoming
end momentum equation vanishes if and only if `boundaryMomentumResidual` vanishes for the negated
local outward fluxes. -/
theorem boundaryMomentumResidual_incoming_iff
    (dt dx lam D phiEndCurr phiEndPrev pNode pLastCell dLastCellTot : ℝ) :
    (phiEndCurr - phiEndPrev) / dt + (pNode - pLastCell) / dx +
        upwindBoundaryFriction lam D phiEndPrev dLastCellTot = 0 ↔
      boundaryMomentumResidual dt dx lam D 1 (-phiEndCurr) (-phiEndPrev)
        pLastCell pNode dLastCellTot = 0 := by
  rw [boundaryMomentumResidual_incoming_neg_eq, neg_eq_zero]

/-- Explicit affine boundary mass flux as a function of nodal pressure `pNode`. -/
noncomputable def boundaryFluxOfPressure
    (dt dx lam D mu phiPrev pHalf dHalfTot pNode : ℝ) : ℝ :=
  (phiPrev - (dt * lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot) - (dt / dx) * pHalf) +
    (dt / dx) * mu * pNode

lemma boundaryFluxOfPressure_def
    (dt dx lam D mu phiPrev pHalf dHalfTot pNode : ℝ) :
    boundaryFluxOfPressure dt dx lam D mu phiPrev pHalf dHalfTot pNode =
      (phiPrev - (dt * lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot) - (dt / dx) * pHalf) +
        (dt / dx) * mu * pNode := by rfl

/-- For `dt ≠ 0` and `dx ≠ 0`, the discrete boundary momentum residual vanishes if and only if
`phiCurr` equals `boundaryFluxOfPressure dt dx lam D mu phiPrev pHalf dHalfTot pNode`. -/
theorem boundaryMomentumResidual_eq_zero_iff_eq_boundaryFluxOfPressure
    {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (lam D mu phiCurr phiPrev pHalf dHalfTot pNode : ℝ) :
    boundaryMomentumResidual dt dx lam D mu phiCurr phiPrev pHalf pNode dHalfTot = 0 ↔
      phiCurr = boundaryFluxOfPressure dt dx lam D mu phiPrev pHalf dHalfTot pNode := by
  rw [boundaryMomentumResidual_def, upwindBoundaryFriction_def, boundaryFluxOfPressure_def]
  have hmul : dt * ((phiCurr - phiPrev) / dt + (pHalf - mu * pNode) / dx +
      (lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot)) =
      phiCurr - ((phiPrev - (dt * lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot) -
        (dt / dx) * pHalf) + (dt / dx) * mu * pNode) := by field_simp; ring
  constructor
  · intro h; have h0 := congrArg (dt * ·) h; rw [mul_zero, hmul, sub_eq_zero] at h0; exact h0
  · intro h; exact (mul_eq_zero.mp (hmul.trans (sub_eq_zero.mpr h))).resolve_left hdt

/-- Evaluating `boundaryMomentumResidual` at `boundaryFluxOfPressure` yields `0` whenever `dt ≠ 0`
and `dx ≠ 0`. -/
lemma boundaryMomentumResidual_boundaryFluxOfPressure
    {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (lam D mu phiPrev pHalf dHalfTot pNode : ℝ) :
    boundaryMomentumResidual dt dx lam D mu
      (boundaryFluxOfPressure dt dx lam D mu phiPrev pHalf dHalfTot pNode)
      phiPrev pHalf pNode dHalfTot = 0 :=
  (boundaryMomentumResidual_eq_zero_iff_eq_boundaryFluxOfPressure hdt hdx
    lam D mu _ phiPrev pHalf dHalfTot pNode).mpr rfl

/-- Boundary mass flux into a pipe from node `q` under ideal-gas EOS modeling
`idealMixturePressure R T dHalf`. -/
noncomputable def boundaryFluxIdeal {n : ℕ} (dt dx lam D mu phiPrev : ℝ)
    (R : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) : ℝ :=
  boundaryFluxOfPressure dt dx lam D mu phiPrev
    (idealMixturePressure R T dHalf) (totalDensity dHalf) pNode

lemma boundaryFluxIdeal_def {n : ℕ} (dt dx lam D mu phiPrev : ℝ)
    (R : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) :
    boundaryFluxIdeal dt dx lam D mu phiPrev R T dHalf pNode =
      boundaryFluxOfPressure dt dx lam D mu phiPrev
        (idealMixturePressure R T dHalf) (totalDensity dHalf) pNode := by rfl

/-- Unit-compression (`mu = 1`) specialization of `boundaryFluxIdeal` for pipes without a
compressor. -/
lemma boundaryFluxIdeal_one {n : ℕ} (dt dx lam D phiPrev : ℝ)
    (R : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) :
    boundaryFluxIdeal dt dx lam D 1 phiPrev R T dHalf pNode =
      (phiPrev - (dt * lam / (2 * D)) * (phiPrev * |phiPrev| / totalDensity dHalf) -
        (dt / dx) * idealMixturePressure R T dHalf) + (dt / dx) * pNode := by
  rw [boundaryFluxIdeal_def, boundaryFluxOfPressure_def, mul_one]

/-- Ideal-gas discrete boundary momentum residual equivalence. -/
theorem boundaryMomentumResidual_ideal_eq_zero_iff {n : ℕ}
    {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (lam D mu phiCurr phiPrev : ℝ) (R : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) :
    boundaryMomentumResidual dt dx lam D mu phiCurr phiPrev
        (idealMixturePressure R T dHalf) pNode (totalDensity dHalf) = 0 ↔
      phiCurr = boundaryFluxIdeal dt dx lam D mu phiPrev R T dHalf pNode :=
  boundaryMomentumResidual_eq_zero_iff_eq_boundaryFluxOfPressure hdt hdx
    lam D mu phiCurr phiPrev (idealMixturePressure R T dHalf) (totalDensity dHalf) pNode

/-- Boundary mass flux into a pipe from node `q` under non-ideal linear-compressibility EOS
modeling `linearMixturePressure R a T dHalf`. -/
noncomputable def boundaryFluxNonIdeal {n : ℕ} (dt dx lam D mu phiPrev : ℝ)
    (R a : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) : ℝ :=
  boundaryFluxOfPressure dt dx lam D mu phiPrev
    (linearMixturePressure R a T dHalf) (totalDensity dHalf) pNode

lemma boundaryFluxNonIdeal_def {n : ℕ} (dt dx lam D mu phiPrev : ℝ)
    (R a : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) :
    boundaryFluxNonIdeal dt dx lam D mu phiPrev R a T dHalf pNode =
      boundaryFluxOfPressure dt dx lam D mu phiPrev
        (linearMixturePressure R a T dHalf) (totalDensity dHalf) pNode := by rfl

/-- Unit-compression (`mu = 1`) specialization of `boundaryFluxNonIdeal` for pipes without a
compressor. -/
lemma boundaryFluxNonIdeal_one {n : ℕ} (dt dx lam D phiPrev : ℝ)
    (R a : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) :
    boundaryFluxNonIdeal dt dx lam D 1 phiPrev R a T dHalf pNode =
      (phiPrev - (dt * lam / (2 * D)) * (phiPrev * |phiPrev| / totalDensity dHalf) -
        (dt / dx) * linearMixturePressure R a T dHalf) + (dt / dx) * pNode := by
  rw [boundaryFluxNonIdeal_def, boundaryFluxOfPressure_def, mul_one]

/-- When all linear compressibility slopes vanish (`a = 0`), `boundaryFluxNonIdeal` reduces
identically to `boundaryFluxIdeal`. -/
@[simp]
theorem boundaryFluxNonIdeal_zero_slope {n : ℕ} (dt dx lam D mu phiPrev : ℝ)
    (R : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) :
    boundaryFluxNonIdeal dt dx lam D mu phiPrev R 0 T dHalf pNode =
      boundaryFluxIdeal dt dx lam D mu phiPrev R T dHalf pNode := by
  simp only [boundaryFluxNonIdeal_def, boundaryFluxIdeal_def, linearMixturePressure_zero_slope]

/-- Non-ideal linear-compressibility discrete boundary momentum residual equivalence. -/
theorem boundaryMomentumResidual_nonIdeal_eq_zero_iff {n : ℕ}
    {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (lam D mu phiCurr phiPrev : ℝ) (R a : Fin n → ℝ) (T : ℝ) (dHalf : Fin n → ℝ) (pNode : ℝ) :
    boundaryMomentumResidual dt dx lam D mu phiCurr phiPrev
        (linearMixturePressure R a T dHalf) pNode (totalDensity dHalf) = 0 ↔
      phiCurr = boundaryFluxNonIdeal dt dx lam D mu phiPrev R a T dHalf pNode :=
  boundaryMomentumResidual_eq_zero_iff_eq_boundaryFluxOfPressure hdt hdx
    lam D mu phiCurr phiPrev (linearMixturePressure R a T dHalf) (totalDensity dHalf) pNode

/-- Explicit nodal pressure `p_n^q` obtained by eliminating boundary mass fluxes between the total
Kirchhoff flow balance and the discrete boundary momentum equations at node `q` for uniform spatial
grid step `dx`. -/
noncomputable def nodalPressureExplicit {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs Fd : ℝ) : ℝ :=
  (dx / dt) * ((Fs - Fd - ∑ k ∈ incidentEdges G q, S k *
    (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
      (dt / dx) * pHalf k)) / (∑ k ∈ incidentEdges G q, S k * mu k))

lemma nodalPressureExplicit_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs Fd : ℝ) :
    nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs Fd =
      (dx / dt) * ((Fs - Fd - ∑ k ∈ incidentEdges G q, S k *
        (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
          (dt / dx) * pHalf k)) / (∑ k ∈ incidentEdges G q, S k * mu k)) := by rfl

/-- Pipe-dependent spatial step-size generalization of explicit nodal pressure elimination `p_n^q`
allowing each incident pipe `k ∈ incidentEdges G q` to carry its own mesh width `dx k`. -/
noncomputable def nodalPressureExplicitGeneral {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt : ℝ)
    (dx S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs Fd : ℝ) : ℝ :=
  (Fs - Fd - ∑ k ∈ incidentEdges G q, S k *
    (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
      (dt / dx k) * pHalf k)) / (dt * ∑ k ∈ incidentEdges G q, S k * mu k / dx k)

lemma nodalPressureExplicitGeneral_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt : ℝ)
    (dx S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs Fd : ℝ) :
    nodalPressureExplicitGeneral G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs Fd =
      (Fs - Fd - ∑ k ∈ incidentEdges G q, S k *
        (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
          (dt / dx k) * pHalf k)) / (dt * ∑ k ∈ incidentEdges G q, S k * mu k / dx k) := by rfl

/-- When every pipe incident to node `q` has the same spatial step `dx k = dx0`,
`nodalPressureExplicitGeneral` reduces identically to `nodalPressureExplicit`. -/
theorem nodalPressureExplicitGeneral_eq_nodalPressureExplicit {V : Type*} [Fintype V]
    {G : Digraph V} {q : V} (dt : ℝ) {dx : V × V → ℝ} {dx0 : ℝ}
    (hdx : ∀ k ∈ incidentEdges G q, dx k = dx0)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs Fd : ℝ) :
    nodalPressureExplicitGeneral G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs Fd =
      nodalPressureExplicit G q dt dx0 S lam D mu phiPrev pHalf dHalfTot Fs Fd := by
  rw [nodalPressureExplicitGeneral_def, nodalPressureExplicit_def]
  have hnum : (∑ k ∈ incidentEdges G q, S k * (phiPrev k - (dt * lam k / (2 * D k)) *
      (phiPrev k * |phiPrev k| / dHalfTot k) - (dt / dx k) * pHalf k)) =
      ∑ k ∈ incidentEdges G q, S k * (phiPrev k - (dt * lam k / (2 * D k)) *
        (phiPrev k * |phiPrev k| / dHalfTot k) - (dt / dx0) * pHalf k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hdx k hk]
  have hden : (∑ k ∈ incidentEdges G q, S k * mu k / dx k) =
      (∑ k ∈ incidentEdges G q, S k * mu k) / dx0 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hdx k hk]
  rw [hnum, hden]
  set N : ℝ := Fs - Fd - ∑ k ∈ incidentEdges G q, S k * (phiPrev k - (dt * lam k / (2 * D k)) *
    (phiPrev k * |phiPrev k| / dHalfTot k) - (dt / dx0) * pHalf k)
  set Den : ℝ := ∑ k ∈ incidentEdges G q, S k * mu k
  by_cases hdt : dt = 0
  · rw [hdt]; simp
  · by_cases hdx0 : dx0 = 0
    · rw [hdx0]; simp
    · by_cases hDen : Den = 0
      · rw [hDen]; simp
      · field_simp

/-- **Exact Kirchhoff-Momentum Elimination Theorem**: for `dt ≠ 0`, `dx ≠ 0`, and nonvanishing
compressor-weighted cross-sectional area sum `∑ k ∈ incidentEdges G q, S k * mu k ≠ 0`, the total
nodal balance driven by `boundaryFluxOfPressure` holds if and only if `pNode` equals
`nodalPressureExplicit`. -/
theorem sum_boundaryFluxOfPressure_eq_iff_eq_nodalPressureExplicit
    {V : Type*} [Fintype V] (G : Digraph V) (q : V) {dt dx : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : ∑ k ∈ incidentEdges G q, S k * mu k ≠ 0)
    (Fs Fd pNode : ℝ) :
    (∑ k ∈ incidentEdges G q, S k *
        boundaryFluxOfPressure dt dx (lam k) (D k) (mu k)
          (phiPrev k) (pHalf k) (dHalfTot k) pNode) + Fd - Fs = 0 ↔
      pNode = nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs Fd := by
  let c : V × V → ℝ := fun k ↦ phiPrev k -
    (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) - (dt / dx) * pHalf k
  have hsum : (∑ k ∈ incidentEdges G q, S k * boundaryFluxOfPressure dt dx (lam k) (D k) (mu k)
      (phiPrev k) (pHalf k) (dHalfTot k) pNode) = (∑ k ∈ incidentEdges G q, S k * c k) +
        pNode * ((dt / dx) * ∑ k ∈ incidentEdges G q, S k * mu k) := by
    have ht : (∑ k ∈ incidentEdges G q, S k * boundaryFluxOfPressure dt dx (lam k) (D k) (mu k)
        (phiPrev k) (pHalf k) (dHalfTot k) pNode) =
        ∑ k ∈ incidentEdges G q, (S k * c k + pNode * ((dt / dx) * (S k * mu k))) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [boundaryFluxOfPressure_def]; dsimp [c]; ring
    rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hslope_ne : (dt / dx) * ∑ k ∈ incidentEdges G q, S k * mu k ≠ 0 :=
    mul_ne_zero (div_ne_zero hdt hdx) hden
  rw [hsum, nodalPressureExplicit_def]
  have hlin : (∑ k ∈ incidentEdges G q, S k * c k) +
      pNode * ((dt / dx) * ∑ k ∈ incidentEdges G q, S k * mu k) + Fd - Fs = 0 ↔
        pNode * ((dt / dx) * ∑ k ∈ incidentEdges G q, S k * mu k) =
          Fs - Fd - ∑ k ∈ incidentEdges G q, S k * c k := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change ((∑ k ∈ incidentEdges G q, S k * c k) + pNode * ((dt / dx) * ∑ k ∈ incidentEdges G q,
      S k * mu k) + Fd - Fs = 0) ↔ pNode = (dx / dt) * ((Fs - Fd - ∑ k ∈ incidentEdges G q,
        S k * c k) / (∑ k ∈ incidentEdges G q, S k * mu k))
  rw [hlin, ← eq_div_iff hslope_ne, show (Fs - Fd - ∑ k ∈ incidentEdges G q, S k * c k) /
    ((dt / dx) * ∑ k ∈ incidentEdges G q, S k * mu k) = (dx / dt) * ((Fs - Fd -
      ∑ k ∈ incidentEdges G q, S k * c k) / (∑ k ∈ incidentEdges G q, S k * mu k)) by field_simp]

/-- Exact Kirchhoff-momentum elimination theorem for pipe-dependent step sizes `dx : V × V → ℝ`.
-/
theorem sum_boundaryFluxOfPressure_general_eq_iff_eq_nodalPressureExplicitGeneral
    {V : Type*} [Fintype V] (G : Digraph V) (q : V) (dt : ℝ)
    (dx S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : dt * ∑ k ∈ incidentEdges G q, S k * mu k / dx k ≠ 0)
    (Fs Fd pNode : ℝ) :
    (∑ k ∈ incidentEdges G q, S k *
        boundaryFluxOfPressure dt (dx k) (lam k) (D k) (mu k)
          (phiPrev k) (pHalf k) (dHalfTot k) pNode) + Fd - Fs = 0 ↔
      pNode = nodalPressureExplicitGeneral G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs Fd := by
  let c : V × V → ℝ := fun k ↦ phiPrev k -
    (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) - (dt / dx k) * pHalf k
  have hsum : (∑ k ∈ incidentEdges G q, S k * boundaryFluxOfPressure dt (dx k) (lam k) (D k) (mu k)
      (phiPrev k) (pHalf k) (dHalfTot k) pNode) = (∑ k ∈ incidentEdges G q, S k * c k) +
        pNode * (dt * ∑ k ∈ incidentEdges G q, S k * mu k / dx k) := by
    have ht : (∑ k ∈ incidentEdges G q, S k * boundaryFluxOfPressure dt (dx k) (lam k) (D k) (mu k)
        (phiPrev k) (pHalf k) (dHalfTot k) pNode) =
        ∑ k ∈ incidentEdges G q, (S k * c k + pNode * (dt * (S k * mu k / dx k))) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [boundaryFluxOfPressure_def]; dsimp [c]; ring
    rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, nodalPressureExplicitGeneral_def]
  have hlin : (∑ k ∈ incidentEdges G q, S k * c k) +
      pNode * (dt * ∑ k ∈ incidentEdges G q, S k * mu k / dx k) + Fd - Fs = 0 ↔
        pNode * (dt * ∑ k ∈ incidentEdges G q, S k * mu k / dx k) =
          Fs - Fd - ∑ k ∈ incidentEdges G q, S k * c k := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change ((∑ k ∈ incidentEdges G q, S k * c k) + pNode * (dt * ∑ k ∈ incidentEdges G q,
      S k * mu k / dx k) + Fd - Fs = 0) ↔ pNode = (Fs - Fd - ∑ k ∈ incidentEdges G q, S k * c k) /
        (dt * ∑ k ∈ incidentEdges G q, S k * mu k / dx k)
  rw [hlin, eq_div_iff hden]

/-- Deriving explicit nodal pressure `pNode = nodalPressureExplicit ...` directly from
`SatisfiesLocalOutwardBalance` and vanishing `boundaryMomentumResidual` across every incident pipe.
-/
theorem eq_nodalPressureExplicit_of_localOutwardBalance_and_momentum
    {V : Type*} [Fintype V] {n : ℕ} (G : Digraph V) (q : V) {dt dx : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (S lam D mu phiCurr phiPrev pHalf dHalfTot : V × V → ℝ)
    (fluxLoc : V × V → Fin n → ℝ) (Fqd Fqs : Fin n → ℝ) (Fd Fs pNode : ℝ)
    (hbal : SatisfiesLocalOutwardBalance G q S fluxLoc Fqd Fqs)
    (hLoc : ∀ k ∈ incidentEdges G q, ∑ α, fluxLoc k α = phiCurr k)
    (hFqd : ∑ α, Fqd α = Fd) (hFqs : ∑ α, Fqs α = Fs)
    (hmom : ∀ k ∈ incidentEdges G q,
      boundaryMomentumResidual dt dx (lam k) (D k) (mu k)
        (phiCurr k) (phiPrev k) (pHalf k) pNode (dHalfTot k) = 0)
    (hden : ∑ k ∈ incidentEdges G q, S k * mu k ≠ 0) :
    pNode = nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs Fd := by
  have htot := total_local_outward_balance_of_component_balance hbal hLoc hFqd hFqs
  have hflux : (∑ k ∈ incidentEdges G q, S k * phiCurr k) = ∑ k ∈ incidentEdges G q, S k *
      boundaryFluxOfPressure dt dx (lam k) (D k) (mu k)
        (phiPrev k) (pHalf k) (dHalfTot k) pNode :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [(boundaryMomentumResidual_eq_zero_iff_eq_boundaryFluxOfPressure hdt hdx
        (lam k) (D k) (mu k) (phiCurr k) (phiPrev k) (pHalf k) (dHalfTot k) pNode).mp (hmom k hk)]
  rw [hflux] at htot
  exact (sum_boundaryFluxOfPressure_eq_iff_eq_nodalPressureExplicit
    G q hdt hdx S lam D mu phiPrev pHalf dHalfTot hden Fs Fd pNode).mp htot

/-- Ideal-gas specialization of `nodalPressureExplicit` evaluating adjacent cell pressures via
`idealMixturePressure R T` and total density via `totalDensity`. -/
noncomputable def nodalPressureExplicitIdeal {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev : V × V → ℝ) (R : Fin n → ℝ) (T : ℝ)
    (dHalf : V × V → Fin n → ℝ) (Fs Fd : ℝ) : ℝ :=
  nodalPressureExplicit G q dt dx S lam D mu phiPrev
    (fun k ↦ idealMixturePressure R T (dHalf k)) (fun k ↦ totalDensity (dHalf k)) Fs Fd

lemma nodalPressureExplicitIdeal_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev : V × V → ℝ) (R : Fin n → ℝ) (T : ℝ)
    (dHalf : V × V → Fin n → ℝ) (Fs Fd : ℝ) :
    nodalPressureExplicitIdeal G q dt dx S lam D mu phiPrev R T dHalf Fs Fd =
      nodalPressureExplicit G q dt dx S lam D mu phiPrev
        (fun k ↦ idealMixturePressure R T (dHalf k))
        (fun k ↦ totalDensity (dHalf k)) Fs Fd := by rfl

/-- Non-ideal linear-compressibility specialization of `nodalPressureExplicit` evaluating adjacent
cell pressures via `linearMixturePressure R a T` and total density via `totalDensity`. -/
noncomputable def nodalPressureExplicitNonIdeal {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev : V × V → ℝ) (R a : Fin n → ℝ) (T : ℝ)
    (dHalf : V × V → Fin n → ℝ) (Fs Fd : ℝ) : ℝ :=
  nodalPressureExplicit G q dt dx S lam D mu phiPrev
    (fun k ↦ linearMixturePressure R a T (dHalf k)) (fun k ↦ totalDensity (dHalf k)) Fs Fd

lemma nodalPressureExplicitNonIdeal_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev : V × V → ℝ) (R a : Fin n → ℝ) (T : ℝ)
    (dHalf : V × V → Fin n → ℝ) (Fs Fd : ℝ) :
    nodalPressureExplicitNonIdeal G q dt dx S lam D mu phiPrev R a T dHalf Fs Fd =
      nodalPressureExplicit G q dt dx S lam D mu phiPrev
        (fun k ↦ linearMixturePressure R a T (dHalf k))
        (fun k ↦ totalDensity (dHalf k)) Fs Fd := by rfl

/-- At zero compressibility slopes `a = 0`, `nodalPressureExplicitNonIdeal` reduces to
`nodalPressureExplicitIdeal`. -/
@[simp]
theorem nodalPressureExplicitNonIdeal_zero_slope {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev : V × V → ℝ) (R : Fin n → ℝ) (T : ℝ)
    (dHalf : V × V → Fin n → ℝ) (Fs Fd : ℝ) :
    nodalPressureExplicitNonIdeal G q dt dx S lam D mu phiPrev R 0 T dHalf Fs Fd =
      nodalPressureExplicitIdeal G q dt dx S lam D mu phiPrev R T dHalf Fs Fd := by
  simp only [nodalPressureExplicitNonIdeal_def, nodalPressureExplicitIdeal_def,
    linearMixturePressure_zero_slope]

end BoundaryMomentumAndPressure

/-! ### Post-Mixing Nodal Densities, Boundary Cell Updates, and Global Mass Conservation -/

section PostMixingAndGlobalConservation

/-- Total incoming mass flow rate of gas constituent `α` entering node `q` from all incoming pipes
`k ∈ incomingEdges G q` and from external supply injection `Fqs α`. -/
noncomputable def nodalIncomingComponentMassRate {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S phiEnd : V × V → ℝ)
    (cEnd : V × V → Fin n → ℝ) (Fqs : Fin n → ℝ) (α : Fin n) : ℝ :=
  (∑ k ∈ incomingEdges G q, S k * phiEnd k * cEnd k α) + Fqs α

lemma nodalIncomingComponentMassRate_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S phiEnd : V × V → ℝ)
    (cEnd : V × V → Fin n → ℝ) (Fqs : Fin n → ℝ) (α : Fin n) :
    nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α =
      (∑ k ∈ incomingEdges G q, S k * phiEnd k * cEnd k α) + Fqs α := by rfl

/-- Nonnegativity of `nodalIncomingComponentMassRate` when incoming pipe mass flows, incoming
concentrations, and external supply injection of constituent `α` are nonnegative. -/
lemma nodalIncomingComponentMassRate_nonneg {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S phiEnd : V × V → ℝ}
    {cEnd : V × V → Fin n → ℝ} {Fqs : Fin n → ℝ}
    (hflow : ∀ k ∈ incomingEdges G q, 0 ≤ S k * phiEnd k)
    (hcEnd : ∀ k ∈ incomingEdges G q, ∀ β : Fin n, 0 ≤ cEnd k β)
    (hFqs : ∀ β : Fin n, 0 ≤ Fqs β) (α : Fin n) :
    0 ≤ nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α := by
  rw [nodalIncomingComponentMassRate_def]
  exact add_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hflow k hk) (hcEnd k hk α)) (hFqs α)

/-- Summing `nodalIncomingComponentMassRate` over all constituents recovers total incoming mass
flow plus total supply injection `Fs`. -/
theorem sum_nodalIncomingComponentMassRate_eq {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S phiEnd : V × V → ℝ}
    {cEnd : V × V → Fin n → ℝ} {Fqs : Fin n → ℝ} {Fs : ℝ}
    (hcEnd : ∀ k ∈ incomingEdges G q, ∑ α, cEnd k α = 1) (hFqs : ∑ α, Fqs α = Fs) :
    ∑ α, nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α =
      (∑ k ∈ incomingEdges G q, S k * phiEnd k) + Fs := by
  simp only [nodalIncomingComponentMassRate_def, Finset.sum_add_distrib, hFqs]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [← Finset.mul_sum, hcEnd k hk, mul_one]

/-- Discrete post-mixing nodal mass fraction `c_m^{\alpha,q}` obtained by dividing the incoming
constituent mass rate by total nodal outflow `FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k`. -/
noncomputable def nodalPostMixMassFraction {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S phiStart phiEnd : V × V → ℝ)
    (cEnd : V × V → Fin n → ℝ) (FdTot : ℝ) (Fqs : Fin n → ℝ) (α : Fin n) : ℝ :=
  nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α /
    (FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k)

lemma nodalPostMixMassFraction_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S phiStart phiEnd : V × V → ℝ)
    (cEnd : V × V → Fin n → ℝ) (FdTot : ℝ) (Fqs : Fin n → ℝ) (α : Fin n) :
    nodalPostMixMassFraction G q S phiStart phiEnd cEnd FdTot Fqs α =
      nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α /
        (FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k) := by rfl

/-- General nodal density scaling coefficient `g(p_n^q) = (FdTot + ∑_{k ∈ ∂⁻q} S k * phiStart k)⁻¹ *
∑ β, dNode β` factoring out the common proportionality between incoming component mass rates and
nodal partial densities. -/
noncomputable def nodalDensityScaleGeneral {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S phiStart : V × V → ℝ)
    (FdTot : ℝ) (dNode : Fin n → ℝ) : ℝ :=
  (FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k)⁻¹ * totalDensity dNode

lemma nodalDensityScaleGeneral_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S phiStart : V × V → ℝ)
    (FdTot : ℝ) (dNode : Fin n → ℝ) :
    nodalDensityScaleGeneral G q S phiStart FdTot dNode =
      (FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k)⁻¹ * totalDensity dNode := by rfl

/-- Equivalence between the expanded incoming/outgoing component flow balance and the factored
mass-fraction balance at node `q`. -/
theorem nodalIncomingFlowBalance_vector1_iff_vector2 {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S phiStart phiEnd : V × V → ℝ)
    (cEnd : V × V → Fin n → ℝ) (FdTot : ℝ) (Fqs dNode : Fin n → ℝ) (α : Fin n) :
    nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α =
        withdrawalComponentFlow dNode FdTot α +
          ∑ k ∈ outgoingEdges G q, S k * phiStart k * massFraction dNode α ↔
      nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α =
        (FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k) * massFraction dNode α := by
  rw [withdrawalComponentFlow_def, ← Finset.sum_mul, add_mul, mul_comm (massFraction dNode α) FdTot]

/-- Under nonzero total nodal outflow, the factored nodal mixing balance holds if and only if
`massFraction dNode α` equals `nodalPostMixMassFraction`. -/
theorem nodalIncomingFlowBalance_vector2_iff_eq_nodalPostMixMassFraction
    {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S phiStart phiEnd : V × V → ℝ}
    {cEnd : V × V → Fin n → ℝ} {FdTot : ℝ} {Fqs dNode : Fin n → ℝ}
    (hout : FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k ≠ 0) (α : Fin n) :
    nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α =
        (FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k) * massFraction dNode α ↔
      massFraction dNode α =
        nodalPostMixMassFraction G q S phiStart phiEnd cEnd FdTot Fqs α := by
  rw [nodalPostMixMassFraction_def, eq_div_iff_mul_eq hout, eq_comm, mul_comm]

/-- Product rewrite expressing the explicit nodal partial density formula in terms of
`nodalIncomingComponentMassRate` and `nodalDensityScaleGeneral`. -/
lemma nodalPostMixMassFraction_mul_totalDensity_eq {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S phiStart phiEnd : V × V → ℝ)
    (cEnd : V × V → Fin n → ℝ) (FdTot : ℝ) (Fqs dNode : Fin n → ℝ) (α : Fin n) :
    nodalPostMixMassFraction G q S phiStart phiEnd cEnd FdTot Fqs α * totalDensity dNode =
      nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α *
        nodalDensityScaleGeneral G q S phiStart FdTot dNode := by
  rw [nodalPostMixMassFraction_def, nodalDensityScaleGeneral_def, div_eq_mul_inv, mul_assoc]

/-- Under nonzero total nodal outflow and nonzero total nodal density, the factored nodal mixing
balance holds if and only if `dNode α` satisfies the explicit post-mixing density formula. -/
theorem nodalIncomingFlowBalance_vector2_iff_eq_nodalDensity
    {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S phiStart phiEnd : V × V → ℝ}
    {cEnd : V × V → Fin n → ℝ} {FdTot : ℝ} {Fqs dNode : Fin n → ℝ}
    (hout : FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k ≠ 0)
    (hd : totalDensity dNode ≠ 0) (α : Fin n) :
    nodalIncomingComponentMassRate G q S phiEnd cEnd Fqs α =
        (FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k) * massFraction dNode α ↔
      dNode α = nodalPostMixMassFraction G q S phiStart phiEnd cEnd FdTot Fqs α *
        totalDensity dNode := by
  rw [nodalIncomingFlowBalance_vector2_iff_eq_nodalPostMixMassFraction hout α,
    massFraction_def, div_eq_iff hd]

/-- Summing `nodalPostMixMassFraction` over all constituents equals `1` whenever total nodal
inflow equals total nodal outflow and total nodal outflow is nonzero. -/
theorem sum_nodalPostMixMassFraction_eq_one {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S phiStart phiEnd : V × V → ℝ}
    {cEnd : V × V → Fin n → ℝ} {FdTot Fs : ℝ} {Fqs : Fin n → ℝ}
    (hcEnd : ∀ k ∈ incomingEdges G q, ∑ α, cEnd k α = 1) (hFqs : ∑ α, Fqs α = Fs)
    (htot : (∑ k ∈ incomingEdges G q, S k * phiEnd k) + Fs =
      FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k)
    (hout : FdTot + ∑ k ∈ outgoingEdges G q, S k * phiStart k ≠ 0) :
    ∑ α, nodalPostMixMassFraction G q S phiStart phiEnd cEnd FdTot Fqs α = 1 := by
  simp only [nodalPostMixMassFraction_def, ← Finset.sum_div]
  rw [sum_nodalIncomingComponentMassRate_eq hcEnd hFqs, htot, div_self hout]

/-- Explicit scaling coefficient `g(p_n^q) = pNode / ∑ α, A α * R α * T` under ideal-gas
equation-of-state modeling. -/
noncomputable def nodalDensityScaleIdeal {n : ℕ}
    (R : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) : ℝ :=
  pNode / ∑ α, A α * R α * T

lemma nodalDensityScaleIdeal_def {n : ℕ} (R : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) :
    nodalDensityScaleIdeal R T A pNode = pNode / ∑ α, A α * R α * T := by rfl

/-- Explicit post-mixing nodal constituent density `d_n^{\alpha,q}(p_n^q)` under ideal-gas
equation-of-state modeling. -/
noncomputable def nodalComponentDensityIdeal {n : ℕ}
    (R : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) (α : Fin n) : ℝ :=
  pNode * (A α / ∑ β, A β * R β * T)

lemma nodalComponentDensityIdeal_def {n : ℕ}
    (R : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) (α : Fin n) :
    nodalComponentDensityIdeal R T A pNode α = pNode * (A α / ∑ β, A β * R β * T) := by rfl

/-- Relation `nodalComponentDensityIdeal R T A pNode α = A α * nodalDensityScaleIdeal R T A pNode`.
-/
lemma nodalComponentDensityIdeal_eq_mul_scale {n : ℕ}
    (R : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) (α : Fin n) :
    nodalComponentDensityIdeal R T A pNode α = A α * nodalDensityScaleIdeal R T A pNode := by
  rw [nodalComponentDensityIdeal_def, nodalDensityScaleIdeal_def]; ring

/-- Total nodal density under ideal-gas post-mixing update equals
`nodalDensityScaleIdeal R T A pNode * totalDensity A`. -/
lemma totalDensity_nodalComponentDensityIdeal {n : ℕ}
    (R : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) :
    totalDensity (nodalComponentDensityIdeal R T A pNode) =
      nodalDensityScaleIdeal R T A pNode * totalDensity A := by
  rw [totalDensity_def, totalDensity_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [nodalComponentDensityIdeal_eq_mul_scale, mul_comm]

/-- Equivalence characterizing `nodalDensityScaleIdeal` as the unique solution to the ideal-gas
nodal pressure equation `pNode = ∑ α, (A α * g) * R α * T` when `∑ α, A α * R α * T ≠ 0`. -/
theorem idealMixturePressure_eq_iff_eq_nodalDensityScaleIdeal {n : ℕ}
    {R A : Fin n → ℝ} {T pNode g : ℝ} (hden : ∑ α, A α * R α * T ≠ 0) :
    pNode = ∑ α, (A α * g) * R α * T ↔ g = nodalDensityScaleIdeal R T A pNode := by
  have hsum : (∑ α, (A α * g) * R α * T) = g * ∑ α, A α * R α * T := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hsum, nodalDensityScaleIdeal_def, eq_div_iff_mul_eq hden, eq_comm]

/-- Exact EOS consistency of the ideal-gas nodal density update: whenever `∑ β, A β * R β * T ≠ 0`,
`idealMixturePressure R T (nodalComponentDensityIdeal R T A pNode) = pNode`. -/
theorem idealMixturePressure_nodalComponentDensityIdeal {n : ℕ}
    {R A : Fin n → ℝ} {T pNode : ℝ} (hden : ∑ β, A β * R β * T ≠ 0) :
    idealMixturePressure R T (nodalComponentDensityIdeal R T A pNode) = pNode := by
  rw [idealMixturePressure_def]
  have hsum : (∑ α, nodalComponentDensityIdeal R T A pNode α * R α * T) =
      nodalDensityScaleIdeal R T A pNode * ∑ α, A α * R α * T := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [nodalComponentDensityIdeal_eq_mul_scale]; ring
  rw [hsum, nodalDensityScaleIdeal_def, div_mul_cancel₀ pNode hden]

/-- Mass-fraction preservation under the ideal-gas nodal density update whenever `pNode ≠ 0` and
`∑ β, A β * R β * T ≠ 0`. -/
theorem massFraction_nodalComponentDensityIdeal {n : ℕ}
    {R A : Fin n → ℝ} {T pNode : ℝ}
    (hp : pNode ≠ 0) (hden : ∑ β, A β * R β * T ≠ 0) (α : Fin n) :
    massFraction (nodalComponentDensityIdeal R T A pNode) α = massFraction A α := by
  have hfun : nodalComponentDensityIdeal R T A pNode =
      fun β ↦ nodalDensityScaleIdeal R T A pNode * A β :=
    funext fun β ↦ by rw [nodalComponentDensityIdeal_eq_mul_scale, mul_comm]
  rw [hfun]
  exact massFraction_fun_mul_left (div_ne_zero hp hden) A α

/-- Physical positivity corollary for `massFraction_nodalComponentDensityIdeal` assuming
nonnegative incoming rates `A` with nonzero `totalDensity A`, positive `R`, positive `T`, and
`pNode ≠ 0`. -/
theorem massFraction_nodalComponentDensityIdeal_of_nonneg {n : ℕ}
    {R A : Fin n → ℝ} {T pNode : ℝ}
    (hA : ∀ β, 0 ≤ A β) (hAtot : totalDensity A ≠ 0)
    (hR : ∀ β, 0 < R β) (hT : 0 < T) (hp : pNode ≠ 0) (α : Fin n) :
    massFraction (nodalComponentDensityIdeal R T A pNode) α = massFraction A α := by
  have hAtot_pos : 0 < totalDensity A := lt_of_le_of_ne (totalDensity_nonneg hA) hAtot.symm
  have hden_pos : 0 < ∑ β, A β * R β * T := by
    simpa [idealMixturePressure_def] using idealMixturePressure_pos hA hAtot_pos hR hT
  exact massFraction_nodalComponentDensityIdeal hp hden_pos.ne' α

/-- Explicit scaling coefficient `g(p_n^q) = pNode / ∑ α, A α * R α * T * (1 + a α * pNode)`
under non-ideal linear-compressibility EOS modeling. -/
noncomputable def nodalDensityScaleNonIdeal {n : ℕ}
    (R a : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) : ℝ :=
  pNode / ∑ α, A α * R α * T * (1 + a α * pNode)

lemma nodalDensityScaleNonIdeal_def {n : ℕ}
    (R a : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) :
    nodalDensityScaleNonIdeal R a T A pNode =
      pNode / ∑ α, A α * R α * T * (1 + a α * pNode) := by rfl

/-- Explicit post-mixing nodal constituent density `d_n^{\alpha,q}(p_n^q)` under non-ideal
linear-compressibility EOS modeling. -/
noncomputable def nodalComponentDensityNonIdeal {n : ℕ}
    (R a : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) (α : Fin n) : ℝ :=
  pNode * (A α / ∑ β, A β * R β * T * (1 + a β * pNode))

lemma nodalComponentDensityNonIdeal_def {n : ℕ}
    (R a : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) (α : Fin n) :
    nodalComponentDensityNonIdeal R a T A pNode α =
      pNode * (A α / ∑ β, A β * R β * T * (1 + a β * pNode)) := by rfl

/-- Relation `nodalComponentDensityNonIdeal R a T A pNode α =
A α * nodalDensityScaleNonIdeal R a T A pNode`. -/
lemma nodalComponentDensityNonIdeal_eq_mul_scale {n : ℕ}
    (R a : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) (α : Fin n) :
    nodalComponentDensityNonIdeal R a T A pNode α =
      A α * nodalDensityScaleNonIdeal R a T A pNode := by
  rw [nodalComponentDensityNonIdeal_def, nodalDensityScaleNonIdeal_def]; ring

/-- At zero compressibility slopes `a = 0`, `nodalDensityScaleNonIdeal` reduces to
`nodalDensityScaleIdeal`. -/
@[simp]
theorem nodalDensityScaleNonIdeal_zero_slope {n : ℕ}
    (R : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) :
    nodalDensityScaleNonIdeal R 0 T A pNode = nodalDensityScaleIdeal R T A pNode := by
  simp [nodalDensityScaleNonIdeal_def, nodalDensityScaleIdeal_def]

/-- At zero compressibility slopes `a = 0`, `nodalComponentDensityNonIdeal` reduces to
`nodalComponentDensityIdeal`. -/
@[simp]
theorem nodalComponentDensityNonIdeal_zero_slope {n : ℕ}
    (R : Fin n → ℝ) (T : ℝ) (A : Fin n → ℝ) (pNode : ℝ) (α : Fin n) :
    nodalComponentDensityNonIdeal R 0 T A pNode α = nodalComponentDensityIdeal R T A pNode α := by
  simp [nodalComponentDensityNonIdeal_def, nodalComponentDensityIdeal_def]

/-- Equivalence characterizing `nodalDensityScaleNonIdeal` as the unique solution to the non-ideal
nodal pressure balance when both denominator sums are nonzero. -/
theorem linearMixturePressure_eq_iff_eq_nodalDensityScaleNonIdeal {n : ℕ}
    {R a A : Fin n → ℝ} {T pNode g : ℝ}
    (hden_eos : 1 - ∑ α, (A α * g) * R α * T * a α ≠ 0)
    (hden : ∑ α, A α * R α * T * (1 + a α * pNode) ≠ 0) :
    pNode = (∑ α, (A α * g) * R α * T) / (1 - ∑ α, (A α * g) * R α * T * a α) ↔
      g = nodalDensityScaleNonIdeal R a T A pNode := by
  have hnum : (∑ α, (A α * g) * R α * T) = g * ∑ α, A α * R α * T := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hden_a : (∑ α, (A α * g) * R α * T * a α) = g * ∑ α, A α * R α * T * a α := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hsum_split : (∑ α, A α * R α * T * (1 + a α * pNode)) =
      (∑ α, A α * R α * T) + pNode * ∑ α, A α * R α * T * a α := by
    have hterm : (∑ α, A α * R α * T * (1 + a α * pNode)) =
        ∑ α, (A α * R α * T + pNode * (A α * R α * T * a α)) :=
      Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [eq_div_iff hden_eos, nodalDensityScaleNonIdeal_def, eq_div_iff hden, hnum, hden_a,
    hsum_split]
  constructor <;> intro h <;> linarith

/-- Exact EOS-denominator factorization for the non-ideal nodal density update:
`1 - ∑ β, d_n^β * R β * T * a β = (∑ β, A β * R β * T) / (∑ β, A β * R β * T * (1 + a β * pNode))`
whenever the denominator sum `∑ β, A β * R β * T * (1 + a β * pNode)` is nonzero. -/
theorem one_sub_sum_nodalComponentDensityNonIdeal_eq {n : ℕ}
    {R a A : Fin n → ℝ} {T pNode : ℝ}
    (hden : ∑ β, A β * R β * T * (1 + a β * pNode) ≠ 0) :
    1 - ∑ β, nodalComponentDensityNonIdeal R a T A pNode β * R β * T * a β =
      (∑ β, A β * R β * T) / ∑ β, A β * R β * T * (1 + a β * pNode) := by
  have hsum_a : (∑ β, nodalComponentDensityNonIdeal R a T A pNode β * R β * T * a β) =
      (pNode * ∑ β, A β * R β * T * a β) / ∑ β, A β * R β * T * (1 + a β * pNode) := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [nodalComponentDensityNonIdeal_def]; ring
  have hsum_split :
      (∑ β, A β * R β * T * (1 + a β * pNode)) - pNode * ∑ β, A β * R β * T * a β =
        ∑ β, A β * R β * T := by
    have hterm : (∑ β, A β * R β * T * (1 + a β * pNode)) =
        ∑ β, (A β * R β * T + pNode * (A β * R β * T * a β)) :=
      Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hsum_a, one_sub_div hden, hsum_split]

/-- Exact EOS consistency of the non-ideal nodal density update from nonvanishing of the ideal
weighted sum `∑ β, A β * R β * T ≠ 0` and non-ideal denominator
`∑ β, A β * R β * T * (1 + a β * pNode) ≠ 0`. -/
theorem linearMixturePressure_nodalComponentDensityNonIdeal {n : ℕ}
    {R a A : Fin n → ℝ} {T pNode : ℝ}
    (hD0 : ∑ β, A β * R β * T ≠ 0)
    (hD1 : ∑ β, A β * R β * T * (1 + a β * pNode) ≠ 0) :
    linearMixturePressure R a T (nodalComponentDensityNonIdeal R a T A pNode) = pNode := by
  rw [linearMixturePressure_def, one_sub_sum_nodalComponentDensityNonIdeal_eq hD1]
  have hnum : (∑ α, nodalComponentDensityNonIdeal R a T A pNode α * R α * T) =
      (pNode * ∑ α, A α * R α * T) / ∑ β, A β * R β * T * (1 + a β * pNode) := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [nodalComponentDensityNonIdeal_def]; ring
  rw [hnum, div_div_div_cancel_right₀ hD1, mul_div_cancel_right₀ pNode hD0]

/-- Alternative EOS consistency theorem assuming directly nonvanishing of the mixture EOS
denominator `1 - ∑ β, d_n^β * R β * T * a β ≠ 0` together with
`∑ β, A β * R β * T * (1 + a β * pNode) ≠ 0`. -/
theorem linearMixturePressure_nodalComponentDensityNonIdeal_of_eos_den {n : ℕ}
    {R a A : Fin n → ℝ} {T pNode : ℝ}
    (hden_eos : 1 - ∑ β, nodalComponentDensityNonIdeal R a T A pNode β * R β * T * a β ≠ 0)
    (hD1 : ∑ β, A β * R β * T * (1 + a β * pNode) ≠ 0) :
    linearMixturePressure R a T (nodalComponentDensityNonIdeal R a T A pNode) = pNode := by
  have hD0_div : (∑ β, A β * R β * T) / ∑ β, A β * R β * T * (1 + a β * pNode) ≠ 0 := by
    rwa [← one_sub_sum_nodalComponentDensityNonIdeal_eq hD1]
  have hD0 : ∑ β, A β * R β * T ≠ 0 := fun h ↦ hD0_div (by rw [h, zero_div])
  exact linearMixturePressure_nodalComponentDensityNonIdeal hD0 hD1

/-- Mass-fraction preservation under the non-ideal nodal density update whenever `pNode ≠ 0` and
`∑ β, A β * R β * T * (1 + a β * pNode) ≠ 0`. -/
theorem massFraction_nodalComponentDensityNonIdeal {n : ℕ}
    {R a A : Fin n → ℝ} {T pNode : ℝ}
    (hp : pNode ≠ 0) (hden : ∑ β, A β * R β * T * (1 + a β * pNode) ≠ 0) (α : Fin n) :
    massFraction (nodalComponentDensityNonIdeal R a T A pNode) α = massFraction A α := by
  have hfun : nodalComponentDensityNonIdeal R a T A pNode =
      fun β ↦ nodalDensityScaleNonIdeal R a T A pNode * A β :=
    funext fun β ↦ by rw [nodalComponentDensityNonIdeal_eq_mul_scale, mul_comm]
  rw [hfun]
  exact massFraction_fun_mul_left (div_ne_zero hp hden) A α

/-- Physical positivity corollary for `massFraction_nodalComponentDensityNonIdeal` assuming
nonnegative incoming rates `A` with nonzero `totalDensity A`, positive `R`, positive `T`, positive
linear compressibility factors `1 + a β * pNode`, and `pNode ≠ 0`. -/
theorem massFraction_nodalComponentDensityNonIdeal_of_nonneg {n : ℕ}
    {R a A : Fin n → ℝ} {T pNode : ℝ}
    (hA : ∀ β, 0 ≤ A β) (hAtot : totalDensity A ≠ 0)
    (hR : ∀ β, 0 < R β) (hT : 0 < T) (hZ : ∀ β, 0 < 1 + a β * pNode)
    (hp : pNode ≠ 0) (α : Fin n) :
    massFraction (nodalComponentDensityNonIdeal R a T A pNode) α = massFraction A α := by
  have hAtot_pos : 0 < totalDensity A := lt_of_le_of_ne (totalDensity_nonneg hA) hAtot.symm
  obtain ⟨β₀, hβ₀⟩ := exists_pos_of_totalDensity_pos hAtot_pos
  have hden_pos : 0 < ∑ β, A β * R β * T * (1 + a β * pNode) :=
    Finset.sum_pos'
      (fun β _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hA β) (hR β).le) hT.le) (hZ β).le)
      ⟨β₀, Finset.mem_univ β₀, mul_pos (mul_pos (mul_pos hβ₀ (hR β₀)) hT) (hZ β₀)⟩
  exact massFraction_nodalComponentDensityNonIdeal hp hden_pos.ne' α

/-- Explicit pipe first-cell boundary density update at `i = 1/2` driven by the interface mass
flux `phiFirst` at `j = 1` and boundary flux `phiStart` at `j = 0` using nodal constituent densities
`dNode`. -/
noncomputable def stepBoundaryFirstCellDensity {n : ℕ}
    (dt dx phiFirst phiStart : ℝ) (dFirstCell dNode : Fin n → ℝ) (α : Fin n) : ℝ :=
  dFirstCell α - (dt / dx) *
    (phiFirst * massFraction dFirstCell α - phiStart * massFraction dNode α)

lemma stepBoundaryFirstCellDensity_def {n : ℕ}
    (dt dx phiFirst phiStart : ℝ) (dFirstCell dNode : Fin n → ℝ) (α : Fin n) :
    stepBoundaryFirstCellDensity dt dx phiFirst phiStart dFirstCell dNode α =
      dFirstCell α - (dt / dx) *
        (phiFirst * massFraction dFirstCell α - phiStart * massFraction dNode α) := by rfl

/-- Under nonnegative outgoing and first-interface fluxes (`0 ≤ phiStart`, `0 ≤ phiFirst`),
`stepBoundaryFirstCellDensity` coincides with `stepCellDensity` driven by `upwindComponentFlux` with
ghost-cell density `dNode`. -/
theorem stepBoundaryFirstCellDensity_eq_stepCellDensity {n : ℕ}
    {dt dx phiFirst phiStart : ℝ} (hFirst : 0 ≤ phiFirst) (hStart : 0 ≤ phiStart)
    (dFirstCell dSecondCell dNode : Fin n → ℝ) (α : Fin n) :
    stepBoundaryFirstCellDensity dt dx phiFirst phiStart dFirstCell dNode α =
      stepCellDensity dt dx (dFirstCell α)
        (upwindComponentFlux phiFirst dFirstCell dSecondCell α)
        (upwindComponentFlux phiStart dNode dFirstCell α) := by
  rw [stepBoundaryFirstCellDensity_def, stepCellDensity_def,
    upwindComponentFlux_of_nonneg hFirst, upwindComponentFlux_of_nonneg hStart]

/-- Summing `stepBoundaryFirstCellDensity` over all `n` constituents recovers the total first-cell
density update `stepCellDensity dt dx (totalDensity dFirstCell) phiFirst phiStart` when both
first-cell and nodal total densities are nonzero. -/
theorem totalDensity_stepBoundaryFirstCellDensity {n : ℕ}
    (dt dx phiFirst phiStart : ℝ) {dFirstCell dNode : Fin n → ℝ}
    (hFirst : totalDensity dFirstCell ≠ 0) (hNode : totalDensity dNode ≠ 0) :
    totalDensity (stepBoundaryFirstCellDensity dt dx phiFirst phiStart dFirstCell dNode) =
      stepCellDensity dt dx (totalDensity dFirstCell) phiFirst phiStart := by
  rw [totalDensity_def, stepCellDensity_def]
  simp only [stepBoundaryFirstCellDensity_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← totalDensity_def, sum_massFraction_eq_one hFirst, sum_massFraction_eq_one hNode,
    mul_one, mul_one]

/-- Nonnegativity preservation of `stepBoundaryFirstCellDensity` under nonnegative partial densities
and the outgoing CFL bound `(dt / dx) * phiFirst ≤ totalDensity dFirstCell`. -/
theorem stepBoundaryFirstCellDensity_nonneg {n : ℕ}
    {dt dx phiFirst phiStart : ℝ} {dFirstCell dNode : Fin n → ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hdFirst : ∀ α, 0 ≤ dFirstCell α) (hdNode : ∀ α, 0 ≤ dNode α)
    (htot : 0 < totalDensity dFirstCell)
    (hFirst : 0 ≤ phiFirst) (hStart : 0 ≤ phiStart)
    (hcfl : (dt / dx) * phiFirst ≤ totalDensity dFirstCell) (α : Fin n) :
    0 ≤ stepBoundaryFirstCellDensity dt dx phiFirst phiStart dFirstCell dNode α := by
  rw [stepBoundaryFirstCellDensity_eq_stepCellDensity hFirst hStart dFirstCell dFirstCell dNode α]
  refine stepCellDensity_upwind_nonneg hdt hdx hdFirst hdNode hdFirst htot ?_ α
  rw [max_eq_left hFirst, max_eq_right (neg_nonpos.mpr hStart), add_zero]; exact hcfl

/-- **Discrete Global Network Component Mass Conservation Theorem**: for any finite pipeline digraph
`G`, edge cell counts `N`, cross-sectional areas `S`, nonzero edge step sizes `dx`, cell densities
`dCurr`, and interface component fluxes `F` satisfying `SatisfiesDiscreteNodalBalance` at every
node `q : V`, the discrete change in total network mass of constituent `α` over one time step `dt`
equals `dt` times the net external supply minus withdrawal of `α` summed over all nodes. -/
theorem discrete_network_component_mass_conservation {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (N : V × V → ℕ) (S dx : V × V → ℝ) (dt : ℝ)
    (hdx : ∀ k ∈ edgeFinset G, dx k ≠ 0)
    (dCurr : (k : V × V) → Fin (N k) → Fin n → ℝ)
    (F : (k : V × V) → Fin (N k + 1) → Fin n → ℝ)
    (Fqd Fqs : V → Fin n → ℝ)
    (hbal : ∀ q : V, SatisfiesDiscreteNodalBalance G q S
      (fun k ↦ F k 0) (fun k ↦ F k (Fin.last (N k))) (Fqd q) (Fqs q))
    (α : Fin n) :
    ∑ k ∈ edgeFinset G, S k *
        (dx k * (∑ r : Fin (N k),
          stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α)) -
        dx k * (∑ r : Fin (N k), dCurr k r α)) =
      dt * ∑ q : V, (Fqs q α - Fqd q α) := by
  have hpipe : (∑ k ∈ edgeFinset G, S k *
      (dx k * (∑ r : Fin (N k),
        stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α)) -
      dx k * (∑ r : Fin (N k), dCurr k r α))) =
      dt * ∑ k ∈ edgeFinset G, (S k * F k 0 α - S k * F k (Fin.last (N k)) α) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_stepCellDensity_telescoping (hdx k hk) dt (dCurr k) (F k) α]; ring
  have hnode : ∀ q : V, (∑ k ∈ outgoingEdges G q, S k * F k 0 α) -
      (∑ k ∈ incomingEdges G q, S k * F k (Fin.last (N k)) α) = Fqs q α - Fqd q α :=
    fun q ↦ by linarith [hbal q α]
  have hsum := congrArg (fun g : V → ℝ ↦ ∑ q : V, g q) (funext hnode)
  simp only [Finset.sum_sub_distrib] at hsum
  rw [sum_outgoingEdges_eq_sum_edgeFinset, sum_incomingEdges_eq_sum_edgeFinset,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at hsum
  rw [hpipe, hsum]

/-- **Discrete Global Network Total Mass Conservation Theorem**: summing
`discrete_network_component_mass_conservation` over all `n` constituents recovers exact discrete
conservation of total mixture mass across the entire pipeline network. -/
theorem discrete_network_total_mass_conservation {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (N : V × V → ℕ) (S dx : V × V → ℝ) (dt : ℝ)
    (hdx : ∀ k ∈ edgeFinset G, dx k ≠ 0)
    (dCurr : (k : V × V) → Fin (N k) → Fin n → ℝ)
    (F : (k : V × V) → Fin (N k + 1) → Fin n → ℝ)
    (Fqd Fqs : V → Fin n → ℝ) (Fd Fs : V → ℝ)
    (hbal : ∀ q : V, SatisfiesDiscreteNodalBalance G q S
      (fun k ↦ F k 0) (fun k ↦ F k (Fin.last (N k))) (Fqd q) (Fqs q))
    (hFqd : ∀ q : V, ∑ α, Fqd q α = Fd q)
    (hFqs : ∀ q : V, ∑ α, Fqs q α = Fs q) :
    ∑ k ∈ edgeFinset G, S k *
        (dx k * (∑ r : Fin (N k), totalDensity (fun α ↦
          stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α))) -
        dx k * (∑ r : Fin (N k), totalDensity (dCurr k r))) =
      dt * ∑ q : V, (Fs q - Fd q) := by
  have hsum := congrArg (fun g : Fin n → ℝ ↦ ∑ α : Fin n, g α)
    (funext (discrete_network_component_mass_conservation G N S dx dt hdx dCurr F Fqd Fqs hbal))
  have hlhs : (∑ α : Fin n, ∑ k ∈ edgeFinset G, S k *
        (dx k * (∑ r : Fin (N k),
          stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α)) -
        dx k * (∑ r : Fin (N k), dCurr k r α))) =
      ∑ k ∈ edgeFinset G, S k *
        (dx k * (∑ r : Fin (N k), totalDensity (fun α ↦
          stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α))) -
        dx k * (∑ r : Fin (N k), totalDensity (dCurr k r))) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, totalDensity_def]
    congr 2 <;> rw [Finset.sum_comm]
  have hrhs : (∑ α : Fin n, dt * ∑ q : V, (Fqs q α - Fqd q α)) =
      dt * ∑ q : V, (Fs q - Fd q) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.sum_sub_distrib, hFqs q, hFqd q]
  rw [hlhs, hrhs] at hsum; exact hsum

end PostMixingAndGlobalConservation

/-! ### Five-Node Benchmark Verification and Non-Vacuity Witnesses -/

section BenchmarkVerification

/-- Non-vacuity witness at the diamond-merge junction `q = 3` (`N4`) of `benchmarkDigraph` for
a non-ideal two-gas mixture (`n = 2`, hydrogen and natural gas with `R = ![5808, 476.2]`,
`a = ![0.59e-8, -0.25e-7]`, `T = 300`, compressor ratio `1.2242249` on outgoing pipe `(3, 4)`). -/
theorem benchmark_junction_nodal_pressure_nonvacuous :
    let dt : ℝ := 0.1
    let dx : ℝ := 500
    let D : Fin 5 × Fin 5 → ℝ := fun k ↦ if k = (1, 3) then 0.6350 else 0.9144
    let lam : Fin 5 × Fin 5 → ℝ := fun k ↦ if k = (1, 3) then 0.015 else 0.01
    let S : Fin 5 × Fin 5 → ℝ := fun k ↦ crossSectionArea (D k)
    let mu : Fin 5 × Fin 5 → ℝ := fun k ↦ if k = (3, 4) then 1.2242249 else 1
    let phiPrev : Fin 5 × Fin 5 → ℝ := fun _ ↦ 100
    let R : Fin 2 → ℝ := ![5808, 476.2]
    let a : Fin 2 → ℝ := ![0.59e-8, -0.25e-7]
    let T : ℝ := 300
    let dHalf : Fin 5 × Fin 5 → Fin 2 → ℝ := fun _ ↦ ![0.5, 44.5]
    let Fs : ℝ := 2
    let Fd : ℝ := 0
    let pNode := nodalPressureExplicitNonIdeal benchmarkDigraph 3 dt dx S lam D mu
      phiPrev R a T dHalf Fs Fd
    let A : Fin 2 → ℝ := ![7.5, 144.5]
    let dNode := nodalComponentDensityNonIdeal R a T A pNode
    (∑ k ∈ incidentEdges benchmarkDigraph 3, S k *
        boundaryFluxNonIdeal dt dx (lam k) (D k) (mu k) (phiPrev k) R a T (dHalf k) pNode) +
        Fd - Fs = 0 ∧
      0 < pNode ∧ linearMixturePressure R a T dNode = pNode ∧
      (∀ α : Fin 2, 0 < dNode α) ∧
      (∀ α : Fin 2, massFraction dNode α = massFraction A α) := by
  intro dt dx D lam S mu phiPrev R a T dHalf Fs Fd pNode A dNode
  let c : Fin 5 × Fin 5 → ℝ := fun k ↦ phiPrev k -
    (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / totalDensity (dHalf k)) -
    (dt / dx) * linearMixturePressure R a T (dHalf k)
  have hinc_set : incidentEdges benchmarkDigraph 3 = {(3, 4), (2, 3), (1, 3)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  have hS_pos : ∀ k, 0 < S k := fun k ↦
    crossSectionArea_pos (by dsimp [D]; split_ifs <;> norm_num)
  have hmu1 : ∀ k, 1 ≤ mu k := fun k ↦ by dsimp [mu]; split_ifs <;> norm_num
  have hS34 : 0.4 < S (3, 4) := by
    have := Real.two_le_pi; dsimp [S, D]; rw [crossSectionArea_def]; nlinarith
  have hden_pos : 0.4 < ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * mu k := by
    rw [hinc_set, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h23 : 0 ≤ S (2, 3) * mu (2, 3) := mul_nonneg (hS_pos _).le (by linarith [hmu1 (2, 3)])
    have h13 : 0 ≤ S (1, 3) * mu (1, 3) := mul_nonneg (hS_pos _).le (by linarith [hmu1 (1, 3)])
    have hmu34 : (1 : ℝ) ≤ mu (3, 4) := hmu1 (3, 4)
    nlinarith
  have hden_ne : ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * mu k ≠ 0 := by linarith
  have hk0 :
      (∑ k ∈ incidentEdges benchmarkDigraph 3, S k *
          boundaryFluxNonIdeal dt dx (lam k) (D k) (mu k) (phiPrev k) R a T (dHalf k) pNode) +
          Fd - Fs = 0 := by
    simpa [boundaryFluxNonIdeal_def, nodalPressureExplicitNonIdeal_def, pNode] using
      (sum_boundaryFluxOfPressure_eq_iff_eq_nodalPressureExplicit benchmarkDigraph 3
        (by norm_num) (by norm_num) S lam D mu phiPrev
        (fun k ↦ linearMixturePressure R a T (dHalf k)) (fun k ↦ totalDensity (dHalf k))
        hden_ne Fs Fd pNode).mpr rfl
  have hp_half : 6000000 < linearMixturePressure R a T (![0.5, 44.5] : Fin 2 → ℝ) ∧
      linearMixturePressure R a T (![0.5, 44.5] : Fin 2 → ℝ) < 6500000 := by
    rw [linearMixturePressure_def, Fin.sum_univ_two, Fin.sum_univ_two]; dsimp [R, a]; norm_num
  have hd_tot : totalDensity (![0.5, 44.5] : Fin 2 → ℝ) = 45 := by
    rw [totalDensity_def, Fin.sum_univ_two]; norm_num
  have hterm : ∀ k ∈ incidentEdges benchmarkDigraph 3,
      4000000 * mu k < -(dx / dt) * c k ∧ -(dx / dt) * c k < 6600000 * mu k := by
    intro k _
    have hlam : 0 ≤ lam k ∧ lam k ≤ 0.015 := by dsimp [lam]; split_ifs <;> constructor <;> norm_num
    have hD : 0.6350 ≤ D k := by dsimp [D]; split_ifs <;> norm_num
    have hfric_nn : 0 ≤ (dt * lam k / (2 * D k)) * (100 * |100| / 45) := by
      have : 0 ≤ lam k := hlam.1
      have : 0 < D k := by linarith
      positivity
    have hfric_lt : (dt * lam k / (2 * D k)) * (100 * |100| / 45) < 1 := by
      rw [show (100 : ℝ) * |100| = 10000 by norm_num,
        show (dt * lam k / (2 * D k)) * (10000 / 45) = (0.1 * lam k * 10000) / (2 * D k * 45) by
          dsimp [dt]; ring, div_lt_one (by linarith)]
      nlinarith [hlam.2, hD]
    have hmu_le : mu k ≤ 1.2242249 := by dsimp [mu]; split_ifs <;> norm_num
    have hmu_ge : 1 ≤ mu k := hmu1 k
    dsimp [c, phiPrev, dHalf]; rw [hd_tot, show dx / dt = 5000 by norm_num [dx, dt],
      show dt / dx = 1 / 5000 by norm_num [dx, dt]]
    constructor <;> nlinarith [hp_half.1, hp_half.2, hfric_nn, hfric_lt]
  have hpNode_eq : pNode = ((dx / dt) * (Fs - Fd) +
      ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * (-(dx / dt) * c k)) /
        (∑ k ∈ incidentEdges benchmarkDigraph 3, S k * mu k) := by
    dsimp [pNode]; rw [nodalPressureExplicitNonIdeal_def, nodalPressureExplicit_def]
    rw [mul_div_assoc', show (dx / dt) * (Fs - Fd - ∑ k ∈ incidentEdges benchmarkDigraph 3,
        S k * c k) = (dx / dt) * (Fs - Fd) + ∑ k ∈ incidentEdges benchmarkDigraph 3,
          S k * (-(dx / dt) * c k) from
      by rw [mul_sub, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1
         exact Finset.sum_congr rfl fun k _ ↦ by ring]
  have hpNode_bounds : 4000000 < pNode ∧ pNode < 7000000 := by
    have hlo : 4000000 * (∑ k ∈ incidentEdges benchmarkDigraph 3, S k * mu k) <
        (dx / dt) * (Fs - Fd) +
          ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * (-(dx / dt) * c k) := by
      have h1 := Finset.sum_lt_sum
        (fun k hk ↦ mul_le_mul_of_nonneg_left (hterm k hk).1.le (hS_pos k).le)
        ⟨(3, 4), by rw [hinc_set]; simp,
          mul_lt_mul_of_pos_left (hterm (3, 4) (by rw [hinc_set]; simp)).1 (hS_pos (3, 4))⟩
      rw [show (∑ k ∈ incidentEdges benchmarkDigraph 3, S k * (4000000 * mu k)) =
          4000000 * ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * mu k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring] at h1
      have : (0 : ℝ) < (dx / dt) * (Fs - Fd) := by norm_num [dx, dt, Fs, Fd]
      linarith
    have hhi : (dx / dt) * (Fs - Fd) +
          ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * (-(dx / dt) * c k) <
        7000000 * (∑ k ∈ incidentEdges benchmarkDigraph 3, S k * mu k) := by
      have h1 := Finset.sum_lt_sum
        (fun k hk ↦ mul_le_mul_of_nonneg_left (hterm k hk).2.le (hS_pos k).le)
        ⟨(3, 4), by rw [hinc_set]; simp,
          mul_lt_mul_of_pos_left (hterm (3, 4) (by rw [hinc_set]; simp)).2 (hS_pos (3, 4))⟩
      rw [show (∑ k ∈ incidentEdges benchmarkDigraph 3, S k * (6600000 * mu k)) =
          6600000 * ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * mu k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring] at h1
      have : (dx / dt) * (Fs - Fd) = 10000 := by norm_num [dx, dt, Fs, Fd]
      nlinarith
    rw [hpNode_eq]
    have hdp : 0 < ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * mu k := by linarith
    exact ⟨(lt_div_iff₀ hdp).mpr hlo, (div_lt_iff₀ hdp).mpr hhi⟩
  have hpNode_pos : 0 < pNode := by linarith [hpNode_bounds.1]
  have hZ_pos : ∀ β : Fin 2, 0 < 1 + a β * pNode := fun β ↦ by
    fin_cases β <;> dsimp [a] <;> nlinarith [hpNode_bounds.1, hpNode_bounds.2]
  have hD0_pos : 0 < ∑ β : Fin 2, A β * R β * T := by
    rw [Fin.sum_univ_two]; dsimp [A, R, T]; norm_num
  have hD1_pos : 0 < ∑ β : Fin 2, A β * R β * T * (1 + a β * pNode) :=
    Finset.sum_pos (fun β _ ↦ mul_pos (mul_pos (mul_pos
      (by fin_cases β <;> norm_num [A]) (by fin_cases β <;> norm_num [R]))
      (by norm_num [T])) (hZ_pos β)) Finset.univ_nonempty
  have hdNode_pos : ∀ α : Fin 2, 0 < dNode α := fun α ↦ by
    dsimp [dNode]; rw [nodalComponentDensityNonIdeal_def]
    exact mul_pos hpNode_pos (div_pos (by fin_cases α <;> norm_num [A]) hD1_pos)
  exact ⟨hk0, hpNode_pos,
    linearMixturePressure_nodalComponentDensityNonIdeal hD0_pos.ne' hD1_pos.ne',
    hdNode_pos, massFraction_nodalComponentDensityNonIdeal hpNode_pos.ne' hD1_pos.ne'⟩

/-- Concrete non-vacuity witness for discrete global network component and total mass conservation
on the five-node benchmark network `benchmarkDigraph` with two-cell pipe grids (`N = 2`) and a
two-component hydrogen/natural-gas mixture (`n = 2`). -/
theorem benchmark_network_discrete_mass_conservation_witness :
    let S : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).area
    let dx : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).length / 2
    let dt : ℝ := 0.02
    let dCurr : (k : Fin 5 × Fin 5) → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ ![0.9, 44.1]
    let F : (k : Fin 5 × Fin 5) → Fin 3 → Fin 2 → ℝ := fun k _ ↦
      if k = (0, 1) then ![6 / S k, 294 / S k]
      else if k = (1, 2) then ![4 / S k, 226 / S k]
      else if k = (2, 3) then ![2 / S k, 78 / S k]
      else if k = (1, 3) then ![2 / S k, 68 / S k]
      else ![4 / S k, 146 / S k]
    let Fqd : Fin 5 → Fin 2 → ℝ := fun q ↦
      if q = 2 then ![2, 148] else if q = 4 then ![4, 146] else ![0, 0]
    let Fqs : Fin 5 → Fin 2 → ℝ := fun q ↦ if q = 0 then ![6, 294] else ![0, 0]
    (∀ q : Fin 5, SatisfiesDiscreteNodalBalance benchmarkDigraph q S
      (fun k ↦ F k 0) (fun k ↦ F k (Fin.last 2)) (Fqd q) (Fqs q)) ∧
      (∀ q : Fin 5, SatisfiesLocalOutwardBalance benchmarkDigraph q S
        (localOutwardComponentFlux q (fun k ↦ F k 0) (fun k ↦ F k (Fin.last 2)))
        (Fqd q) (Fqs q)) ∧
      (∀ α : Fin 2, ∑ k ∈ edgeFinset benchmarkDigraph, S k *
          (dx k * (∑ r : Fin 2,
            stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α)) -
          dx k * (∑ r : Fin 2, dCurr k r α)) =
        dt * ∑ q : Fin 5, (Fqs q α - Fqd q α)) ∧
      (∑ k ∈ edgeFinset benchmarkDigraph, S k *
          (dx k * (∑ r : Fin 2, totalDensity (fun α ↦
            stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α))) -
          dx k * (∑ r : Fin 2, totalDensity (dCurr k r))) =
        dt * (300 - 300)) := by
  intro S dx dt dCurr F Fqd Fqs
  have hS_ne : ∀ k, S k ≠ 0 :=
    fun k ↦ PipeGeometry.area_ne_zero (benchmarkPipeGeometry_isPhysical k)
  have hdx_ne : ∀ k ∈ edgeFinset benchmarkDigraph, dx k ≠ 0 := fun k _ ↦
    div_ne_zero ((PipeGeometry.isPhysical_iff _).mp (benchmarkPipeGeometry_isPhysical k)).1.ne'
      (by norm_num)
  have hdiv : ∀ k x, S k * (x / S k) = x := fun k x ↦ mul_div_cancel₀ x (hS_ne k)
  have hed : ∀ q : Fin 5,
      (incomingEdges benchmarkDigraph q, outgoingEdges benchmarkDigraph q) =
        if q = 0 then (∅, {(0, 1)})
        else if q = 1 then ({(0, 1)}, {(1, 2), (1, 3)})
        else if q = 2 then ({(1, 2)}, {(2, 3)})
        else if q = 3 then ({(2, 3), (1, 3)}, {(3, 4)})
        else ({(3, 4)}, ∅) := fun q ↦ by
    fin_cases q <;> exact Prod.ext (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp)
      (by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp)
  have hbal : ∀ q : Fin 5, SatisfiesDiscreteNodalBalance benchmarkDigraph q S
      (fun k ↦ F k 0) (fun k ↦ F k (Fin.last 2)) (Fqd q) (Fqs q) := by
    intro q α
    have hq := hed q
    fin_cases q
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Prod.mk.injEq] at hq
      change (∑ k ∈ incomingEdges benchmarkDigraph 0, S k * F k (Fin.last 2) α) -
          (∑ k ∈ outgoingEdges benchmarkDigraph 0, S k * F k 0 α) = Fqd 0 α - Fqs 0 α
      rw [hq.1, hq.2, Finset.sum_empty, Finset.sum_singleton]
      fin_cases α <;> simp [F, Fqd, Fqs, hdiv]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Prod.mk.injEq] at hq
      change (∑ k ∈ incomingEdges benchmarkDigraph 1, S k * F k (Fin.last 2) α) -
          (∑ k ∈ outgoingEdges benchmarkDigraph 1, S k * F k 0 α) = Fqd 1 α - Fqs 1 α
      rw [hq.1, hq.2, Finset.sum_singleton, Finset.sum_pair (by decide)]
      fin_cases α <;> simp [F, Fqd, Fqs, hdiv] <;> norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Prod.mk.injEq] at hq
      change (∑ k ∈ incomingEdges benchmarkDigraph 2, S k * F k (Fin.last 2) α) -
          (∑ k ∈ outgoingEdges benchmarkDigraph 2, S k * F k 0 α) = Fqd 2 α - Fqs 2 α
      rw [hq.1, hq.2, Finset.sum_singleton, Finset.sum_singleton]
      fin_cases α <;> simp [F, Fqd, Fqs, hdiv] <;> norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Prod.mk.injEq] at hq
      change (∑ k ∈ incomingEdges benchmarkDigraph 3, S k * F k (Fin.last 2) α) -
          (∑ k ∈ outgoingEdges benchmarkDigraph 3, S k * F k 0 α) = Fqd 3 α - Fqs 3 α
      rw [hq.1, hq.2, Finset.sum_pair (by decide), Finset.sum_singleton]
      fin_cases α <;> simp [F, Fqd, Fqs, hdiv] <;> norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Prod.mk.injEq] at hq
      change (∑ k ∈ incomingEdges benchmarkDigraph 4, S k * F k (Fin.last 2) α) -
          (∑ k ∈ outgoingEdges benchmarkDigraph 4, S k * F k 0 α) = Fqd 4 α - Fqs 4 α
      rw [hq.1, hq.2, Finset.sum_singleton, Finset.sum_empty]
      fin_cases α <;> simp [F, Fqd, Fqs, hdiv]
  have hloc : ∀ q : Fin 5, SatisfiesLocalOutwardBalance benchmarkDigraph q S
      (localOutwardComponentFlux q (fun k ↦ F k 0) (fun k ↦ F k (Fin.last 2)))
      (Fqd q) (Fqs q) := fun q ↦
    (satisfiesLocalOutwardBalance_iff_satisfiesDiscreteNodalBalance benchmarkDigraph q S
      (fun k ↦ F k 0) (fun k ↦ F k (Fin.last 2)) (Fqd q) (Fqs q)).mpr (hbal q)
  have hcomp := fun α ↦ discrete_network_component_mass_conservation
    benchmarkDigraph (fun _ ↦ 2) S dx dt hdx_ne dCurr F Fqd Fqs hbal α
  let Fd : Fin 5 → ℝ := fun q ↦ if q = 2 then 150 else if q = 4 then 150 else 0
  let Fs : Fin 5 → ℝ := fun q ↦ if q = 0 then 300 else 0
  have hFqd : ∀ q : Fin 5, ∑ α, Fqd q α = Fd q := fun q ↦ by
    fin_cases q <;> simp [Fqd, Fd, Fin.sum_univ_two] <;> norm_num
  have hFqs : ∀ q : Fin 5, ∑ α, Fqs q α = Fs q := fun q ↦ by
    fin_cases q <;> simp [Fqs, Fs, Fin.sum_univ_two]; norm_num
  have htot := discrete_network_total_mass_conservation
    benchmarkDigraph (fun _ ↦ 2) S dx dt hdx_ne dCurr F Fqd Fqs Fd Fs hbal hFqd hFqs
  rw [show ∑ q : Fin 5, (Fs q - Fd q) = 300 - 300 by
    simp [Fin.sum_univ_five, Fs, Fd]; norm_num] at htot
  exact ⟨hbal, hloc, hcomp, htot⟩

end BenchmarkVerification

end Papers.arxiv_2404_04451
