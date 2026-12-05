module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matin Macktoobian, Zhan Shu, Qing Zhao,
   "Traffic Divergence Theory: An Analysis Formalism for Dynamic Networks", arXiv:2404.03066 (v1),
   https://arxiv.org/abs/2404.03066 (DOI: 10.1109/ACCESS.2024.3383436). Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03066.Basic
public import Papers.arxiv_2404_03066.SpatialTemporal
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Traffic Divergence Theory: Throughput Analysis and Power-Optimized Planning

This module formalizes congestion-avoiding throughput analysis on uni-regular and bi-regular
datacenter switch topologies and power-optimized communication planning for ad-hoc robot networks
on `SimpleGraph` under standard Lean axioms (`arXiv:2404.03066v1`).

## Main declarations

- `serverIndicator`, `sum_active_ports_uni_regular`, `sum_active_ports_bi_regular`,
  `total_transient_traffic_eq`, `offDiag_rowSum_eq_of_doublyStochastic`: switch port-capacity
  balance identities and off-diagonal row sums for `H`-scaled doubly-stochastic hose-model traffic
  matrices (`doublyStochastic ℝ K`).
- `splitRatio`, `IsAdmissibleSplitCoeff`, `route_splitRatio_eq_routeTD`, `throughput_repaired`,
  `throughput_repaired_uniform`, `thm_throughput_literal_counterexample`: route split ratios,
  admissible split-coefficient profiles, exact closed-form congestion-avoiding throughput for
  uni-regular and bi-regular topologies, uniform hose-model specialization, and a concrete
  five-switch complete-graph counterexample satisfying `IsPosLinkFlow`, `IsAdmissibleSplitCoeff`,
  `doublyStochastic`, simple-path routing, and positive transient traffic that refutes every
  reading of the literal unweighted formula.
- `robotRingGraph`, `robotRingGraph_adj`, `robotRingGraph_connected`,
  `robotRingGraph_degree_zero`, `robotRingGraph_degree_six`: the 19-node ring-plus-branches robot
  network topology, its connectivity, and backbone/leaf degrees.
- `IsPowerPlanFeasible`, `powerPlanObjective`, `powerPlan_rate_feasible_of_cauchy_schwarz`,
  `isPowerPlanFeasible_of_cauchy_schwarz`: power-optimized communication planning constraints,
  product objective, and Cauchy–Schwarz temporal divergence rate feasibility criterion.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2404.03066v1`):
- Section 4.1, Theorem 14, eq. (16) & Appendix J, `\label{eq:second}`: `serverIndicator`,
  `sum_active_ports_uni_regular`, `sum_active_ports_bi_regular`, `total_transient_traffic_eq`,
  `total_transient_traffic_uni_regular`, `total_transient_traffic_bi_regular`,
  `offDiag_rowSum_eq_of_doublyStochastic`, `splitRatio`, `route_splitRatio_eq_routeTD`,
  `throughput_repaired`, `throughput_repaired_uniform`, `thm_throughput_literal_counterexample`.
- Section 4.1, Remark 15, eq. (17): `IsAdmissibleSplitCoeff`.
- Section 4.2, Figure 6, & optimization constraints: `robotRingEdges`, `robotRingGraph`,
  `robotRingGraph_connected`, `robotRingGraph_degree_zero`, `robotRingGraph_degree_six`,
  `IsPowerPlanFeasible`, `powerPlanObjective`, `powerPlan_rate_feasible_of_cauchy_schwarz`,
  `isPowerPlanFeasible_of_cauchy_schwarz`.

## Formalization Notes

In `arXiv:2404.03066v1` (Section 4.1, Theorem 14 `\label{thm:throughput}`, eq. (16)
`\label{eq:throughput}`, Remark 15 `\label{eq:coeff}`, eq. (17), and Appendix J
`\label{app:throughput}`), equating switch-capacity transient balance with
route-level transient traffic under normalized split ratios
$\sum_{\rho \in \psi_{u,v}} \beta_\rho^{\mathscr{T}} = 1$ cancels the $-1$ hop terms against
$+\sum_{u \ne v} \mathscr{T}_{uv}$ and yields the $\mathscr{T}_{uv}$-weighted closed form
formalized in `throughput_repaired` (and `throughput_repaired_uniform` in the uniform hose model).
Dropping the $\mathscr{T}_{uv}$ weights inside the route sum, replacing
$\sum_{u \ne v} \mathscr{T}_{uv} = |\mathscr{K}|\mathscr{H}$ by $\mathscr{H}$, and retaining
$1 - |\psi_{u,v}|$ in eq. (16) is inconsistent with the conservation equations:
`thm_throughput_literal_counterexample` constructs an explicit five-switch complete-graph witness
(`⊤ : SimpleGraph (Fin 5)`, $\mathscr{E} = 10$, $\mathscr{H} = 4$) satisfying all standing
assumptions (`IsPosLinkFlow`, `IsAdmissibleSplitCoeff`, `(4⁻¹ • T) ∈ doublyStochastic ℝ (Fin 5)`,
genuine simple-path routes with positive route TDs, normalized positive split ratios, positive
transient traffic $\Lambda_u > 0$, and positive throughput $\theta > 0$) that refutes every reading
of eq. (16) under both hop-count and vertex-cardinality conventions and both per-pair and global
$-|\psi_{u,v}|$ scopes.
-/

public section

namespace Papers.arxiv_2404_03066

open SimpleGraph
open scoped Papers.arxiv_2404_03066

section SwitchCapacityBalance

/-- Selector indicator `serverIndicator conn u` taking value `1` if switch `u` is connected to
servers (`conn u`) and `0` otherwise. -/
def serverIndicator {K : Type*} (conn : K → Prop) [DecidablePred conn] (u : K) : ℝ :=
  if conn u then 1 else 0

/-- Unapplied definitional expansion of `serverIndicator`. -/
theorem serverIndicator_def {K : Type*} (conn : K → Prop) [DecidablePred conn] :
    serverIndicator conn = fun u ↦ if conn u then 1 else 0 := by rfl

/-- Evaluation of `serverIndicator` at a switch `u`. -/
@[simp, grind =]
theorem serverIndicator_apply {K : Type*} (conn : K → Prop) [DecidablePred conn] (u : K) :
    serverIndicator conn u = if conn u then 1 else 0 := by rfl

/-- In a uni-regular switch topology where `R u - Q u - H` equals the switch-to-switch degree
`G.degree u` at each switch `u`, the total active switch-to-switch port capacity equals
`2 * G.edgeFinset.card`. -/
theorem sum_active_ports_uni_regular {K : Type*} [Fintype K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (R Q : K → ℝ) (H : ℝ)
    (hdeg : ∀ u, R u - Q u - H = (G.degree u : ℝ)) :
    ∑ u : K, (R u - Q u - H) = 2 * (G.edgeFinset.card : ℝ) := by
  rw [Finset.sum_congr rfl fun u _ ↦ hdeg u]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- In a bi-regular switch topology where `R u - Q u - H u * serverIndicator conn u` equals
`G.degree u` at each switch `u`, the total active switch-to-switch port capacity equals
`2 * G.edgeFinset.card`. -/
theorem sum_active_ports_bi_regular {K : Type*} [Fintype K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (conn : K → Prop) [DecidablePred conn]
    (R Q H : K → ℝ)
    (hdeg : ∀ u, R u - Q u - H u * serverIndicator conn u = (G.degree u : ℝ)) :
    ∑ u : K, (R u - Q u - H u * serverIndicator conn u) = 2 * (G.edgeFinset.card : ℝ) := by
  rw [Finset.sum_congr rfl fun u _ ↦ hdeg u]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Summing per-switch capacity conservation `Λ u + θ * ∑ v ≠ u, T u v = cap u` across switches
`u : K` with total switch-to-switch port sum `2 * G.edgeFinset.card` yields the total transient
traffic identity. -/
theorem total_transient_traffic_eq {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (Λ cap : K → ℝ) (T : Matrix K K ℝ) (θ : ℝ)
    (hbal : ∀ u, Λ u + θ * (∑ v ∈ Finset.univ.erase u, T u v) = cap u)
    (hcap : ∑ u : K, cap u = 2 * (G.edgeFinset.card : ℝ)) :
    ∑ u : K, Λ u =
      2 * (G.edgeFinset.card : ℝ) - θ * ∑ u : K, ∑ v ∈ Finset.univ.erase u, T u v := by
  have hsum : (∑ u : K, Λ u) + θ * (∑ u : K, ∑ v ∈ Finset.univ.erase u, T u v) =
      2 * (G.edgeFinset.card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun u _ ↦ hbal u, hcap]
  linarith

/-- Specialization of `total_transient_traffic_eq` to a uni-regular switch topology. -/
theorem total_transient_traffic_uni_regular {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (Λ R Q : K → ℝ) (H θ : ℝ) (T : Matrix K K ℝ)
    (hbal : ∀ u, Λ u + θ * (∑ v ∈ Finset.univ.erase u, T u v) = R u - Q u - H)
    (hdeg : ∀ u, R u - Q u - H = (G.degree u : ℝ)) :
    ∑ u : K, Λ u =
      2 * (G.edgeFinset.card : ℝ) - θ * ∑ u : K, ∑ v ∈ Finset.univ.erase u, T u v :=
  total_transient_traffic_eq G Λ (fun u ↦ R u - Q u - H) T θ hbal
    (sum_active_ports_uni_regular G R Q H hdeg)

/-- Specialization of `total_transient_traffic_eq` to a bi-regular switch topology. -/
theorem total_transient_traffic_bi_regular {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (conn : K → Prop) [DecidablePred conn]
    (Λ R Q H : K → ℝ) (θ : ℝ) (T : Matrix K K ℝ)
    (hbal : ∀ u,
      Λ u + θ * (∑ v ∈ Finset.univ.erase u, T u v) = R u - Q u - H u * serverIndicator conn u)
    (hdeg : ∀ u, R u - Q u - H u * serverIndicator conn u = (G.degree u : ℝ)) :
    ∑ u : K, Λ u =
      2 * (G.edgeFinset.card : ℝ) - θ * ∑ u : K, ∑ v ∈ Finset.univ.erase u, T u v :=
  total_transient_traffic_eq G Λ (fun u ↦ R u - Q u - H u * serverIndicator conn u) T θ hbal
    (sum_active_ports_bi_regular G conn R Q H hdeg)

/-- For a zero-diagonal traffic matrix `T` in the saturated hose model (`H⁻¹ • T` doubly
stochastic with `0 < H`), each off-diagonal row sum equals `H` and the total off-diagonal sum
equals `Fintype.card K * H`. -/
theorem offDiag_rowSum_eq_of_doublyStochastic {K : Type*} [Fintype K] [DecidableEq K]
    {T : Matrix K K ℝ} {H : ℝ} (hH : 0 < H) (hdiag : ∀ u, T u u = 0)
    (hds : H⁻¹ • T ∈ doublyStochastic ℝ K) :
    (∀ u, ∑ v ∈ Finset.univ.erase u, T u v = H) ∧
      (∑ u : K, ∑ v ∈ Finset.univ.erase u, T u v) = (Fintype.card K : ℝ) * H := by
  have hrow : ∀ u, ∑ v ∈ Finset.univ.erase u, T u v = H := fun u ↦ by
    have h1 : ∑ v : K, (H⁻¹ • T) u v = 1 := sum_row_of_mem_doublyStochastic hds u
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
    have hfull : ∑ v : K, T u v = H := by
      calc ∑ v : K, T u v = H * (H⁻¹ * ∑ v : K, T u v) := by field_simp [hH.ne']
        _ = H := by rw [h1, mul_one]
    linarith [Finset.sum_erase_add Finset.univ (fun v ↦ T u v) (Finset.mem_univ u), hdiag u]
  refine ⟨hrow, ?_⟩
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end SwitchCapacityBalance

section ThroughputAnalysis

/-- Congestion-avoiding split ratio `splitRatio G f α ρ = α ρ * (∑ w ∈ ρ, nodeTD G f w)⁻¹` of a
route `ρ : Finset K` with respect to flow `f` and route coefficient profile `α`. -/
noncomputable def splitRatio {K : Type*} [Fintype K] (G : SimpleGraph K) [DecidableRel G.Adj]
    (f : K → K → ℝ) (α : Finset K → ℝ) (ρ : Finset K) : ℝ :=
  α ρ * (∑ w ∈ ρ, nodeTD G f w)⁻¹

/-- Unapplied definitional expansion of `splitRatio`. -/
theorem splitRatio_def {K : Type*} [Fintype K] (G : SimpleGraph K) [DecidableRel G.Adj]
    (f : K → K → ℝ) (α : Finset K → ℝ) :
    splitRatio G f α = fun ρ ↦ α ρ * (∑ w ∈ ρ, nodeTD G f w)⁻¹ := by rfl

/-- Evaluation of `splitRatio` on a route `ρ`. -/
@[simp, grind =]
theorem splitRatio_apply {K : Type*} [Fintype K] (G : SimpleGraph K) [DecidableRel G.Adj]
    (f : K → K → ℝ) (α : Finset K → ℝ) (ρ : Finset K) :
    splitRatio G f α ρ = α ρ * (∑ w ∈ ρ, nodeTD G f w)⁻¹ := by rfl

/-- Admissibility predicate `0 ≤ α ρ ∧ α ρ < 1` for every route `ρ ∈ ψ u v` across distinct switch
pairs `u ≠ v`. -/
def IsAdmissibleSplitCoeff {K : Type*} (ψ : K → K → Finset (Finset K))
    (α : Finset K → ℝ) : Prop :=
  ∀ u v, u ≠ v → ∀ ρ ∈ ψ u v, 0 ≤ α ρ ∧ α ρ < 1

/-- Definitional expansion of `IsAdmissibleSplitCoeff`. -/
theorem isAdmissibleSplitCoeff_def {K : Type*} (ψ : K → K → Finset (Finset K))
    (α : Finset K → ℝ) :
    IsAdmissibleSplitCoeff ψ α = (∀ u v, u ≠ v → ∀ ρ ∈ ψ u v, 0 ≤ α ρ ∧ α ρ < 1) := by rfl

/-- Characterization of `IsAdmissibleSplitCoeff`. -/
@[simp, grind =]
theorem isAdmissibleSplitCoeff_iff {K : Type*} {ψ : K → K → Finset (Finset K)}
    {α : Finset K → ℝ} :
    IsAdmissibleSplitCoeff ψ α ↔ ∀ u v, u ≠ v → ∀ ρ ∈ ψ u v, 0 ≤ α ρ ∧ α ρ < 1 := by
  exact Iff.rfl

/-- For a link flow `f` on `G`, the sum of node TDs along a route `ρ` equals `routeTD f ρ`, so
`splitRatio G f α ρ = α ρ * (routeTD f ρ)⁻¹`. -/
theorem route_splitRatio_eq_routeTD {K : Type*} [Fintype K] [DecidableEq K]
    {G : SimpleGraph K} [DecidableRel G.Adj] {f : K → K → ℝ} (hf : IsLinkFlow G f)
    (α : Finset K → ℝ) (ρ : Finset K) :
    (∑ w ∈ ρ, nodeTD G f w) = routeTD f ρ ∧
      splitRatio G f α ρ = α ρ * (routeTD f ρ)⁻¹ := by
  have hsum : (∑ w ∈ ρ, nodeTD G f w) = routeTD f ρ := (routeTD_eq_sum_nodeTD hf ρ).symm
  exact ⟨hsum, by rw [splitRatio_apply, hsum]⟩

/-- Repaired closed-form congestion-avoiding throughput formula valid for both uni-regular and
bi-regular topologies: equating switch-level port balance and route-level transient traffic under
normalized split ratios `∑ ρ ∈ ψ u v, splitRatio G f α ρ = 1` cancels the `-1` hop terms against
the direct traffic demand `T u v` and yields
`θ = 2 * G.edgeFinset.card / ∑ u, ∑ v ≠ u, T u v * ∑ ρ ∈ ψ u v, α ρ * ρ.card * (∑ w ∈ ρ, ∇_w)⁻¹`.
-/
theorem throughput_repaired {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (f : K → K → ℝ) (Λ cap : K → ℝ) (T : Matrix K K ℝ)
    (ψ : K → K → Finset (Finset K)) (α : Finset K → ℝ) (θ : ℝ)
    (hbal : ∀ u, Λ u + θ * (∑ v ∈ Finset.univ.erase u, T u v) = cap u)
    (hcap : ∑ u : K, cap u = 2 * (G.edgeFinset.card : ℝ))
    (hnorm : ∀ u v, u ≠ v → ∑ ρ ∈ ψ u v, splitRatio G f α ρ = 1)
    (htrans : ∑ u : K, Λ u =
      θ * ∑ u : K, ∑ v ∈ Finset.univ.erase u,
        T u v * ∑ ρ ∈ ψ u v, splitRatio G f α ρ * ((ρ.card : ℝ) - 1))
    (hden : (∑ u : K, ∑ v ∈ Finset.univ.erase u,
      T u v * ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) ≠ 0) :
    θ = (2 * (G.edgeFinset.card : ℝ)) /
      (∑ u : K, ∑ v ∈ Finset.univ.erase u,
        T u v * ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) := by
  have htot := total_transient_traffic_eq G Λ cap T θ hbal hcap
  set D : ℝ := ∑ u : K, ∑ v ∈ Finset.univ.erase u,
    T u v * ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹
  have hinner : ∀ u : K, ∀ v ∈ Finset.univ.erase u,
      T u v * (∑ ρ ∈ ψ u v, splitRatio G f α ρ * ((ρ.card : ℝ) - 1)) + T u v =
        T u v * ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹ := by
    intro u v hv
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have hsub : (∑ ρ ∈ ψ u v, splitRatio G f α ρ * ((ρ.card : ℝ) - 1)) =
        (∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) -
          ∑ ρ ∈ ψ u v, splitRatio G f α ρ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ρ _ ↦ by rw [splitRatio_apply]; ring
    rw [hsub, hnorm u v huv]; ring
  have hD_eq : (∑ u : K, ∑ v ∈ Finset.univ.erase u,
        T u v * ∑ ρ ∈ ψ u v, splitRatio G f α ρ * ((ρ.card : ℝ) - 1)) +
      (∑ u : K, ∑ v ∈ Finset.univ.erase u, T u v) = D := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (hinner u)
  have hlin : θ * D = 2 * (G.edgeFinset.card : ℝ) := by
    calc θ * D
        = θ * ((∑ u : K, ∑ v ∈ Finset.univ.erase u,
              T u v * ∑ ρ ∈ ψ u v, splitRatio G f α ρ * ((ρ.card : ℝ) - 1)) +
            (∑ u : K, ∑ v ∈ Finset.univ.erase u, T u v)) := by rw [hD_eq]
      _ = 2 * (G.edgeFinset.card : ℝ) := by rw [mul_add]; linarith [htrans, htot]
  exact eq_div_of_mul_eq hden hlin

/-- Uniform all-to-all hose-model specialization of `throughput_repaired`: when `T u v` equals
`H / (Fintype.card K - 1)` for `u ≠ v` (`1 < Fintype.card K`), `T u v` factors out. -/
theorem throughput_repaired_uniform {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (f : K → K → ℝ) (Λ cap : K → ℝ) (T : Matrix K K ℝ)
    (ψ : K → K → Finset (Finset K)) (α : Finset K → ℝ) (H θ : ℝ)
    (hK : 1 < Fintype.card K) (hH : 0 < H)
    (hT : ∀ u v, u ≠ v → T u v = H / ((Fintype.card K : ℝ) - 1))
    (hbal : ∀ u, Λ u + θ * (∑ v ∈ Finset.univ.erase u, T u v) = cap u)
    (hcap : ∑ u : K, cap u = 2 * (G.edgeFinset.card : ℝ))
    (hnorm : ∀ u v, u ≠ v → ∑ ρ ∈ ψ u v, splitRatio G f α ρ = 1)
    (htrans : ∑ u : K, Λ u =
      θ * ∑ u : K, ∑ v ∈ Finset.univ.erase u,
        T u v * ∑ ρ ∈ ψ u v, splitRatio G f α ρ * ((ρ.card : ℝ) - 1))
    (hden : (∑ u : K, ∑ v ∈ Finset.univ.erase u,
      ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) ≠ 0) :
    θ = (2 * (G.edgeFinset.card : ℝ) * ((Fintype.card K : ℝ) - 1) / H) /
      (∑ u : K, ∑ v ∈ Finset.univ.erase u,
        ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) := by
  have hk1 : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by
    have hk_cast : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hK
    linarith
  have hc_ne : H / ((Fintype.card K : ℝ) - 1) ≠ 0 := div_ne_zero hH.ne' hk1.ne'
  have hfactor : (∑ u : K, ∑ v ∈ Finset.univ.erase u,
      T u v * ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) =
      (H / ((Fintype.card K : ℝ) - 1)) * ∑ u : K, ∑ v ∈ Finset.univ.erase u,
        ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hT u v (Finset.ne_of_mem_erase hv).symm]
  have hθ := throughput_repaired G f Λ cap T ψ α θ hbal hcap hnorm htrans
    (by rw [hfactor]; exact mul_ne_zero hc_ne hden)
  rw [hθ, hfactor]
  field_simp [hH.ne', hk1.ne', hden]

private noncomputable def k5PosCounterFlow (a b : Fin 5) : ℝ :=
  if a = b then 0 else if 2 ≤ a.val ∧ b.val < 2 then 11 / 5 else 2

private lemma isPosLinkFlow_k5PosCounterFlow :
    IsPosLinkFlow (⊤ : SimpleGraph (Fin 5)) k5PosCounterFlow := by
  rw [isPosLinkFlow_iff, isLinkFlow_iff]
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [top_adj, not_not] at hab; simp [k5PosCounterFlow, hab]
  · rw [top_adj] at hab; dsimp only [k5PosCounterFlow]
    rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]; split_ifs <;> norm_num

private def k5NodeTD5 (w : Fin 5) : ℤ := if w.val < 2 then 3 else -2

private lemma nodeTD_k5PosCounterFlow (w : Fin 5) :
    nodeTD (⊤ : SimpleGraph (Fin 5)) k5PosCounterFlow w = (k5NodeTD5 w : ℝ) / 5 := by
  rw [isPosLinkFlow_k5PosCounterFlow.isLinkFlow.nodeTD_eq_univ_sum]
  have h5 : ∀ g : Fin 5 → ℝ, (∑ z : Fin 5, g z) = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := fun g ↦ by
    simp only [Fin.sum_univ_succ, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]; rfl
  rw [h5]; fin_cases w <;> dsimp [k5PosCounterFlow, k5NodeTD5] <;> norm_num

private def k5Route (u v : Fin 5) : Finset (Fin 5) :=
  if u.val < 2 ∧ v.val < 2 then {0, 1, 2}
  else if 2 ≤ u.val ∧ 2 ≤ v.val then {u, v, 0, 1}
  else {u, v}

private def k5CounterRoutes (u v : Fin 5) : Finset (Finset (Fin 5)) := {k5Route u v}

private lemma exists_isPath_k5Route {u v : Fin 5} (huv : u ≠ v) :
    ∃ p : (⊤ : SimpleGraph (Fin 5)).Walk u v,
      p.IsPath ∧ p.support.toFinset = k5Route u v := by
  by_cases h1 : u.val < 2 ∧ v.val < 2
  · have hu2 : (⊤ : SimpleGraph (Fin 5)).Adj u 2 := (top_adj u 2).mpr fun h ↦ by subst h; omega
    have h2v : (⊤ : SimpleGraph (Fin 5)).Adj 2 v := (top_adj 2 v).mpr fun h ↦ by subst h; omega
    refine ⟨Walk.cons hu2 (Walk.cons h2v Walk.nil), ?_, ?_⟩
    · rw [Walk.isPath_def]; simp [hu2.ne, huv, h2v.ne]
    · rw [k5Route, ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      have huv01 : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by rcases h1 with ⟨_, _⟩; omega
      ext x
      simp only [Walk.support_cons, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.insert_empty, Finset.mem_insert, Finset.mem_singleton]
      rcases huv01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · by_cases h2 : 2 ≤ u.val ∧ 2 ≤ v.val
    · have hu0 : (⊤ : SimpleGraph (Fin 5)).Adj u 0 := (top_adj u 0).mpr fun h ↦ by subst h; omega
      have h01 : (⊤ : SimpleGraph (Fin 5)).Adj 0 1 := by decide
      have h1v : (⊤ : SimpleGraph (Fin 5)).Adj 1 v := (top_adj 1 v).mpr fun h ↦ by subst h; omega
      have hu1 : u ≠ 1 := fun h ↦ by subst h; omega
      have hv0 : 0 ≠ v := fun h ↦ by subst h; omega
      refine ⟨Walk.cons hu0 (Walk.cons h01 (Walk.cons h1v Walk.nil)), ?_, ?_⟩
      · rw [Walk.isPath_def]; simp [hu0.ne, hu1, huv, h01.ne, hv0, h1v.ne]
      · rw [k5Route, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
        ext x
        simp only [Walk.support_cons, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.insert_empty, Finset.mem_insert, Finset.mem_singleton]
        tauto
    · refine ⟨Walk.cons ((top_adj u v).mpr huv) Walk.nil, ?_, ?_⟩
      · rw [Walk.isPath_def]; simp [huv]
      · rw [k5Route, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
        simp [Walk.support_cons]

private lemma sum_nodeTD_k5Route_bounds {u v : Fin 5} (huv : u ≠ v) :
    0 < ∑ w ∈ k5Route u v, nodeTD (⊤ : SimpleGraph (Fin 5)) k5PosCounterFlow w ∧
      (∑ w ∈ k5Route u v, nodeTD (⊤ : SimpleGraph (Fin 5)) k5PosCounterFlow w) < 1 := by
  have hz : ∀ a b : Fin 5, a ≠ b →
      (0 : ℤ) < ∑ w ∈ k5Route a b, k5NodeTD5 w ∧ (∑ w ∈ k5Route a b, k5NodeTD5 w) < 5 := by
    decide
  have h1 : (0 : ℝ) < ((∑ w ∈ k5Route u v, k5NodeTD5 w : ℤ) : ℝ) := by exact_mod_cast (hz u v huv).1
  have h2 : ((∑ w ∈ k5Route u v, k5NodeTD5 w : ℤ) : ℝ) < 5 := by exact_mod_cast (hz u v huv).2
  simp only [nodeTD_k5PosCounterFlow, ← Finset.sum_div, ← Int.cast_sum]
  constructor <;> linarith

private lemma sum_k5Route_card_sub (c : ℝ) :
    (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u, (((k5Route u v).card : ℝ) - c)) =
      54 - 20 * c := by
  have h54 : (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u, ((k5Route u v).card : ℝ)) = 54 := by
    exact_mod_cast (by decide :
      (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u, (k5Route u v).card) = 54)
  simp only [Finset.sum_sub_distrib, h54, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul]
  ring

/-- Concrete counterexample on the five-switch complete graph `⊤ : SimpleGraph (Fin 5)` (`E = 10`,
degree `4`) with `H = 4`, `R u = 8`, `Q u = 0`, uniform zero-diagonal hose-model traffic `T u v = 1`
(`(4⁻¹ • T) ∈ doublyStochastic ℝ (Fin 5)`), strictly positive edge flow `f` (`IsPosLinkFlow G f`),
singleton simple-path route sets `ψ u v` with route TDs in `{1 / 5, 2 / 5, 4 / 5} ⊂ (0, 1)`, and
admissible split coefficients `α` (`IsAdmissibleSplitCoeff ψ α`) normalized so
`splitRatio G f α ρ = 1`: all switch port-balance and route transient-traffic conservation
identities hold simultaneously with strictly positive transient traffic and true throughput
`θ = 10 / 17` (under hop count `ρ.card - 1`, where `Λ u = 28 / 17 > 0`) and `θ = 10 / 27` (under
vertex-set cardinality `ρ.card`, where `Λ u = 68 / 27 > 0`), whereas every reading of the literal
unweighted formula disagrees with the true throughput under both conventions and all scopes of
`- |\psi_{u,v}|`. -/
theorem thm_throughput_literal_counterexample :
    ∃ (f : Fin 5 → Fin 5 → ℝ) (ψ : Fin 5 → Fin 5 → Finset (Finset (Fin 5)))
      (α : Finset (Fin 5) → ℝ),
      let G : SimpleGraph (Fin 5) := ⊤
      let H : ℝ := 4
      let T : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun u v ↦ if u = v then 0 else 1
      let R : Fin 5 → ℝ := fun _ ↦ 8
      let Q : Fin 5 → ℝ := fun _ ↦ 0
      IsPosLinkFlow G f ∧ IsAdmissibleSplitCoeff ψ α ∧
      0 < H ∧ (∀ u, T u u = 0) ∧ (H⁻¹ • T ∈ doublyStochastic ℝ (Fin 5)) ∧
      (∀ u, 0 ≤ Q u) ∧ (∀ u, R u - Q u - H = (G.degree u : ℝ)) ∧
      (∀ u v, u ≠ v → (ψ u v).card = 1 ∧
        ∀ ρ ∈ ψ u v, (∃ p : G.Walk u v, p.IsPath ∧ p.support.toFinset = ρ) ∧
          0 < routeTD f ρ ∧ 0 < splitRatio G f α ρ) ∧
      (∀ u v, u ≠ v → ∑ ρ ∈ ψ u v, splitRatio G f α ρ = 1) ∧
      (let Λ_hop : Fin 5 → ℝ := fun _ ↦ 28 / 17
       let θ_hop : ℝ := 10 / 17
       0 < θ_hop ∧ (∀ u, 0 < Λ_hop u) ∧
       (∀ u, Λ_hop u + θ_hop * (∑ v ∈ Finset.univ.erase u, T u v) = R u - Q u - H) ∧
       (∑ u : Fin 5, Λ_hop u =
         θ_hop * ∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           T u v * ∑ ρ ∈ ψ u v, splitRatio G f α ρ * ((ρ.card : ℝ) - 2)) ∧
       θ_hop = (2 * (G.edgeFinset.card : ℝ)) /
         (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           T u v * ∑ ρ ∈ ψ u v, α ρ * ((ρ.card : ℝ) - 1) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) ∧
       (2 * (G.edgeFinset.card : ℝ) / H) *
         (1 + ∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           ∑ ρ ∈ ψ u v, α ρ * ((ρ.card : ℝ) - 1) * (∑ w ∈ ρ, nodeTD G f w)⁻¹)⁻¹ ≠ θ_hop ∧
       (2 * (G.edgeFinset.card : ℝ) / H) *
         (1 + (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           ∑ ρ ∈ ψ u v, α ρ * ((ρ.card : ℝ) - 1) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) - 1)⁻¹ ≠ θ_hop ∧
       (2 * (G.edgeFinset.card : ℝ) / H) *
         (1 + ∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           ((∑ ρ ∈ ψ u v, α ρ * ((ρ.card : ℝ) - 1) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) -
             ((ψ u v).card : ℝ)))⁻¹ ≠ θ_hop) ∧
      (let Λ_vert : Fin 5 → ℝ := fun _ ↦ 68 / 27
       let θ_vert : ℝ := 10 / 27
       0 < θ_vert ∧ (∀ u, 0 < Λ_vert u) ∧
       (∀ u, Λ_vert u + θ_vert * (∑ v ∈ Finset.univ.erase u, T u v) = R u - Q u - H) ∧
       (∑ u : Fin 5, Λ_vert u =
         θ_vert * ∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           T u v * ∑ ρ ∈ ψ u v, splitRatio G f α ρ * ((ρ.card : ℝ) - 1)) ∧
       θ_vert = (2 * (G.edgeFinset.card : ℝ)) /
         (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           T u v * ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) ∧
       (2 * (G.edgeFinset.card : ℝ) / H) *
         (1 + ∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹)⁻¹ ≠ θ_vert ∧
       (2 * (G.edgeFinset.card : ℝ) / H) *
         (1 + (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) - 1)⁻¹ ≠ θ_vert ∧
       (2 * (G.edgeFinset.card : ℝ) / H) *
         (1 + ∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
           ((∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G f w)⁻¹) -
             ((ψ u v).card : ℝ)))⁻¹ ≠ θ_vert) := by
  let G : SimpleGraph (Fin 5) := ⊤
  let f : Fin 5 → Fin 5 → ℝ := k5PosCounterFlow
  let ψ : Fin 5 → Fin 5 → Finset (Finset (Fin 5)) := k5CounterRoutes
  let α : Finset (Fin 5) → ℝ := fun ρ ↦ ∑ w ∈ ρ, nodeTD G f w
  refine ⟨f, ψ, α, ?_⟩
  intro G' H T R Q
  have hpos : IsPosLinkFlow G' f := isPosLinkFlow_k5PosCounterFlow
  have hedges : G'.edgeFinset.card = 10 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hdeg : ∀ u : Fin 5, G'.degree u = 4 := fun u ↦ by
    rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
  have hT_off : ∀ {u v : Fin 5}, u ≠ v → T u v = 1 := fun {u v} huv ↦ by
    dsimp [T]; exact ite_eq_right_iff.mpr fun h ↦ (huv h).elim
  have herase_T : ∀ u : Fin 5, ∑ v ∈ Finset.univ.erase u, T u v = 4 := fun u ↦ by
    rw [Finset.sum_congr rfl fun v hv ↦ hT_off (Finset.ne_of_mem_erase hv).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin,
      nsmul_eq_mul]; norm_num
  have hsplit_one : ∀ {u v : Fin 5}, u ≠ v → splitRatio G' f α (k5Route u v) = 1 :=
    fun {u v} huv ↦ by
      rw [splitRatio_apply]; exact mul_inv_cancel₀ (sum_nodeTD_k5Route_bounds huv).1.ne'
  have hnorm : ∀ u v : Fin 5, u ≠ v → ∑ ρ ∈ ψ u v, splitRatio G' f α ρ = 1 :=
    fun u v huv ↦ by dsimp [ψ, k5CounterRoutes]; rw [Finset.sum_singleton, hsplit_one huv]
  have hadm : IsAdmissibleSplitCoeff ψ α := by
    rw [isAdmissibleSplitCoeff_iff]; intro u v huv ρ hρ
    dsimp [ψ, k5CounterRoutes] at hρ; rw [Finset.mem_singleton] at hρ; subst hρ
    exact ⟨(sum_nodeTD_k5Route_bounds huv).1.le, (sum_nodeTD_k5Route_bounds huv).2⟩
  have hroutes : ∀ u v : Fin 5, u ≠ v → (ψ u v).card = 1 ∧
      ∀ ρ ∈ ψ u v, (∃ p : G'.Walk u v, p.IsPath ∧ p.support.toFinset = ρ) ∧
        0 < routeTD f ρ ∧ 0 < splitRatio G' f α ρ := fun u v huv ↦ by
    refine ⟨by dsimp [ψ, k5CounterRoutes]; simp, fun ρ hρ ↦ ?_⟩
    dsimp [ψ, k5CounterRoutes] at hρ; rw [Finset.mem_singleton] at hρ; subst hρ
    refine ⟨exists_isPath_k5Route huv, ?_, by rw [hsplit_one huv]; norm_num⟩
    rw [routeTD_eq_sum_nodeTD hpos.isLinkFlow]; exact (sum_nodeTD_k5Route_bounds huv).1
  have hds : H⁻¹ • T ∈ doublyStochastic ℝ (Fin 5) := by
    rw [mem_doublyStochastic_iff_sum]
    have hrow : ∀ i : Fin 5, ∑ j : Fin 5, (H⁻¹ • T) i j = 1 := fun i ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have htot : ∑ j : Fin 5, T i j = 4 := by
        have h0 : T i i = 0 := by simp [T]
        linarith [Finset.sum_erase_add Finset.univ (fun j ↦ T i j) (Finset.mem_univ i),
          herase_T i, h0]
      rw [htot]; dsimp [H]; norm_num
    refine ⟨fun i j ↦ by dsimp [H, T]; split_ifs <;> norm_num, hrow, fun j ↦ ?_⟩
    have hsymm : ∀ i : Fin 5, (H⁻¹ • T) i j = (H⁻¹ • T) j i := fun i ↦ by
      dsimp [H, T]; by_cases h : i = j <;> [subst h; skip] <;> simp [*, Ne.symm]
    rw [Finset.sum_congr rfl fun i _ ↦ hsymm i]; exact hrow j
  have hterm_sub : ∀ (c : ℝ) (u : Fin 5), ∀ v ∈ Finset.univ.erase u,
      (∑ ρ ∈ ψ u v, α ρ * (((ρ.card : ℝ) - c)) * (∑ w ∈ ρ, nodeTD G' f w)⁻¹) =
        ((k5Route u v).card : ℝ) - c := fun c u v hv ↦ by
    have huv := (Finset.ne_of_mem_erase hv).symm
    dsimp [ψ, k5CounterRoutes]; rw [Finset.sum_singleton]
    have hne := (sum_nodeTD_k5Route_bounds huv).1.ne'
    calc α (k5Route u v) * (((k5Route u v).card : ℝ) - c) *
          (∑ w ∈ k5Route u v, nodeTD G' f w)⁻¹
        = (((k5Route u v).card : ℝ) - c) *
            (α (k5Route u v) * (∑ w ∈ k5Route u v, nodeTD G' f w)⁻¹) := by ring
      _ = ((k5Route u v).card : ℝ) - c := by dsimp [α, G']; rw [mul_inv_cancel₀ hne, mul_one]
  have hsum_unw : ∀ c : ℝ,
      (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
        ∑ ρ ∈ ψ u v, α ρ * (((ρ.card : ℝ) - c)) * (∑ w ∈ ρ, nodeTD G' f w)⁻¹) =
        54 - 20 * c := fun c ↦ by
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl (hterm_sub c u)]
    exact sum_k5Route_card_sub c
  have hsum_T : ∀ c : ℝ,
      (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
        T u v * ∑ ρ ∈ ψ u v, α ρ * (((ρ.card : ℝ) - c)) * (∑ w ∈ ρ, nodeTD G' f w)⁻¹) =
        54 - 20 * c := fun c ↦ by
    rw [← sum_k5Route_card_sub c]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hT_off (Finset.ne_of_mem_erase hv).symm, one_mul, hterm_sub c u v hv]
  have hsum_split : ∀ c : ℝ,
      (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
        T u v * ∑ ρ ∈ ψ u v, splitRatio G' f α ρ * (((ρ.card : ℝ) - c))) =
        54 - 20 * c := fun c ↦ by
    rw [← sum_k5Route_card_sub c]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have huv := (Finset.ne_of_mem_erase hv).symm
    dsimp [ψ, k5CounterRoutes]
    rw [hT_off huv, one_mul, Finset.sum_singleton, hsplit_one huv, one_mul]
  have hsum_pair : ∀ c : ℝ,
      (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
        ((∑ ρ ∈ ψ u v, α ρ * (((ρ.card : ℝ) - c)) * (∑ w ∈ ρ, nodeTD G' f w)⁻¹) -
          ((ψ u v).card : ℝ))) = 54 - 20 * (c + 1) := fun c ↦ by
    rw [← sum_k5Route_card_sub (c + 1)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hterm_sub c u v hv]; dsimp [ψ, k5CounterRoutes]; rw [Finset.card_singleton]
    push_cast; ring
  have hcard0_unw : (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
      ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G' f w)⁻¹) = 54 := by
    simpa [sub_zero] using hsum_unw 0
  have hcard0_T : (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
      T u v * ∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G' f w)⁻¹) = 54 := by
    simpa [sub_zero] using hsum_T 0
  have hcard0_pair : (∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
      ((∑ ρ ∈ ψ u v, α ρ * (ρ.card : ℝ) * (∑ w ∈ ρ, nodeTD G' f w)⁻¹) -
        ((ψ u v).card : ℝ))) = 34 := by
    have h0 := hsum_pair 0; simp only [sub_zero, zero_add] at h0; linarith
  refine ⟨hpos, hadm, by dsimp [H]; norm_num, fun u ↦ by simp [T], hds,
    fun u ↦ by dsimp [Q]; norm_num, fun u ↦ by rw [hdeg u]; dsimp [R, Q, H]; norm_num,
    hroutes, hnorm, ?_, ?_⟩
  · intro Λ_hop θ_hop
    refine ⟨by dsimp [θ_hop]; norm_num, fun _ ↦ by dsimp [Λ_hop]; norm_num,
      fun u ↦ by rw [herase_T u]; dsimp [Λ_hop, θ_hop, R, Q, H]; norm_num,
      by
        rw [hsum_split 2]; dsimp [Λ_hop, θ_hop]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num,
      by rw [hedges, hsum_T 1]; dsimp [θ_hop]; norm_num,
      by rw [hedges, hsum_unw 1]; dsimp [H, θ_hop]; norm_num,
      by rw [hedges, hsum_unw 1]; dsimp [H, θ_hop]; norm_num,
      by rw [hedges, hsum_pair 1]; dsimp [H, θ_hop]; norm_num⟩
  · intro Λ_vert θ_vert
    have hbal_v : ∀ u, Λ_vert u + θ_vert * (∑ v ∈ Finset.univ.erase u, T u v) = R u - Q u - H :=
      fun u ↦ by rw [herase_T u]; dsimp [Λ_vert, θ_vert, R, Q, H]; norm_num
    have htrans_v : ∑ u : Fin 5, Λ_vert u =
        θ_vert * ∑ u : Fin 5, ∑ v ∈ Finset.univ.erase u,
          T u v * ∑ ρ ∈ ψ u v, splitRatio G' f α ρ * ((ρ.card : ℝ) - 1) := by
      rw [hsum_split 1]; dsimp [Λ_vert, θ_vert]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    refine ⟨by dsimp [θ_vert]; norm_num, fun _ ↦ by dsimp [Λ_vert]; norm_num, hbal_v, htrans_v,
      ?_, by rw [hedges, hcard0_unw]; dsimp [H, θ_vert]; norm_num,
      by rw [hedges, hcard0_unw]; dsimp [H, θ_vert]; norm_num,
      by rw [hedges, hcard0_pair]; dsimp [H, θ_vert]; norm_num⟩
    exact throughput_repaired G' f Λ_vert (fun u ↦ R u - Q u - H) T ψ α θ_vert hbal_v
      (sum_active_ports_uni_regular G' R Q H fun u ↦ by rw [hdeg u]; dsimp [R, Q, H]; norm_num)
      hnorm htrans_v (by rw [hcard0_T]; norm_num)

end ThroughputAnalysis

section PowerOptimizedPlanning

/-- Undirected edge list of the 19-node ring-plus-branches ad-hoc robot network (`0..18`
representing nodes `#1..#19`): backbone 6-cycle `0-1-2-3-4-5-0` together with branches `0-6`,
`1-7-8`, `2-9`, `2-10`, `3-11`, `3-12`, `4-13-14`, `4-13-15`, `5-16-17`, and `5-16-18`. -/
def robotRingEdges : List (Fin 19 × Fin 19) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
   (0, 6), (1, 7), (7, 8), (2, 9), (2, 10), (3, 11), (3, 12),
   (4, 13), (13, 14), (13, 15), (5, 16), (16, 17), (16, 18)]

/-- The 19-node ring-plus-branches robot network topology on `Fin 19`. -/
def robotRingGraph : SimpleGraph (Fin 19) where
  Adj a b := (a, b) ∈ robotRingEdges ∨ (b, a) ∈ robotRingEdges
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization for `robotRingGraph`. -/
theorem robotRingGraph_adj (a b : Fin 19) :
    robotRingGraph.Adj a b ↔ (a, b) ∈ robotRingEdges ∨ (b, a) ∈ robotRingEdges := by
  exact Iff.rfl

/-- Decidable adjacency instance for `robotRingGraph`. -/
scoped instance instDecidableRelRobotRingGraphAdj : DecidableRel robotRingGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (robotRingGraph_adj a b).symm

private lemma robotRingGraph_reachable_zero (v : Fin 19) : robotRingGraph.Reachable 0 v := by
  have r1 : robotRingGraph.Reachable 0 1 := (by decide : robotRingGraph.Adj 0 1).reachable
  have r2 : robotRingGraph.Reachable 0 2 :=
    r1.trans (by decide : robotRingGraph.Adj 1 2).reachable
  have r3 : robotRingGraph.Reachable 0 3 :=
    r2.trans (by decide : robotRingGraph.Adj 2 3).reachable
  have r4 : robotRingGraph.Reachable 0 4 :=
    r3.trans (by decide : robotRingGraph.Adj 3 4).reachable
  have r5 : robotRingGraph.Reachable 0 5 := (by decide : robotRingGraph.Adj 0 5).reachable
  have r7 : robotRingGraph.Reachable 0 7 :=
    r1.trans (by decide : robotRingGraph.Adj 1 7).reachable
  have r13 : robotRingGraph.Reachable 0 13 :=
    r4.trans (by decide : robotRingGraph.Adj 4 13).reachable
  have r16 : robotRingGraph.Reachable 0 16 :=
    r5.trans (by decide : robotRingGraph.Adj 5 16).reachable
  fin_cases v
  · exact Reachable.refl 0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact (by decide : robotRingGraph.Adj 0 6).reachable
  · exact r7
  · exact r7.trans (by decide : robotRingGraph.Adj 7 8).reachable
  · exact r2.trans (by decide : robotRingGraph.Adj 2 9).reachable
  · exact r2.trans (by decide : robotRingGraph.Adj 2 10).reachable
  · exact r3.trans (by decide : robotRingGraph.Adj 3 11).reachable
  · exact r3.trans (by decide : robotRingGraph.Adj 3 12).reachable
  · exact r13
  · exact r13.trans (by decide : robotRingGraph.Adj 13 14).reachable
  · exact r13.trans (by decide : robotRingGraph.Adj 13 15).reachable
  · exact r16
  · exact r16.trans (by decide : robotRingGraph.Adj 16 17).reachable
  · exact r16.trans (by decide : robotRingGraph.Adj 16 18).reachable

/-- The 19-node ring-plus-branches robot network `robotRingGraph` is connected. -/
theorem robotRingGraph_connected : robotRingGraph.Connected :=
  ⟨fun u v ↦ (robotRingGraph_reachable_zero u).symm.trans (robotRingGraph_reachable_zero v)⟩

/-- Backbone node `0` (`#1`) in `robotRingGraph` has degree `3` (neighbors `#2`, `#6`, `#7`). -/
theorem robotRingGraph_degree_zero : robotRingGraph.degree 0 = 3 := by
  decide

/-- Leaf node `6` (`#7`) in `robotRingGraph` has degree `1` (sole neighbor `#1`). -/
theorem robotRingGraph_degree_six : robotRingGraph.degree 6 = 1 := by
  decide

/-- Feasibility predicate for power-optimized communication planning on switch/robot set `K`:
each entry of `T` scaled by throughput `θ x` is bounded by link capacity `C u v`, and each node's
temporal TD variation rate `|dTime u|` is bounded by the power threshold `m`. -/
def IsPowerPlanFeasible {K : Type*} (T C : Matrix K K ℝ) (θ : (K → ℝ) → ℝ) (m : ℝ)
    (x dTime : K → ℝ) : Prop :=
  (∀ u v, T u v * θ x ≤ C u v) ∧ ∀ u, |dTime u| ≤ m

/-- Definitional expansion of `IsPowerPlanFeasible`. -/
theorem isPowerPlanFeasible_def {K : Type*} (T C : Matrix K K ℝ) (θ : (K → ℝ) → ℝ) (m : ℝ)
    (x dTime : K → ℝ) :
    IsPowerPlanFeasible T C θ m x dTime =
      ((∀ u v, T u v * θ x ≤ C u v) ∧ ∀ u, |dTime u| ≤ m) := by
  rfl

/-- Characterization of `IsPowerPlanFeasible`. -/
@[simp, grind =]
theorem isPowerPlanFeasible_iff {K : Type*} {T C : Matrix K K ℝ} {θ : (K → ℝ) → ℝ} {m : ℝ}
    {x dTime : K → ℝ} :
    IsPowerPlanFeasible T C θ m x dTime ↔
      (∀ u v, T u v * θ x ≤ C u v) ∧ ∀ u, |dTime u| ≤ m := by
  exact Iff.rfl

/-- Product objective `∏ u : K, x u` of the power-optimized communication planning problem. -/
def powerPlanObjective {K : Type*} [Fintype K] (x : K → ℝ) : ℝ :=
  ∏ u : K, x u

/-- Unapplied definitional expansion of `powerPlanObjective`. -/
theorem powerPlanObjective_def {K : Type*} [Fintype K] :
    powerPlanObjective (K := K) = fun x ↦ ∏ u : K, x u := by rfl

/-- Evaluation of `powerPlanObjective` on a divergence profile `x`. -/
@[simp, grind =]
theorem powerPlanObjective_apply {K : Type*} [Fintype K] (x : K → ℝ) :
    powerPlanObjective x = ∏ u : K, x u := by rfl

/-- Sufficient Cauchy–Schwarz condition for the temporal divergence rate constraint in
power-optimized communication planning: if `0 ≤ m` and the product of neighbor spatial sensitivity
squares and neighbor temporal TD derivative squares at `u` is at most `m ^ 2`, then
`|deriv (fun s ↦ nodeTD G (f s) u) t| ≤ m`. -/
theorem powerPlan_rate_feasible_of_cauchy_schwarz {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (f : ℝ → K → K → ℝ) (Φ : (K → ℝ) → ℝ)
    (D : (K → ℝ) →L[ℝ] ℝ) (dSpatial : K → K → ℝ) (u : K) (t m : ℝ)
    (hm : 0 ≤ m)
    (hcouple : ∀ s, nodeTD G (f s) u = Φ (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ a b : K → ℝ, (∀ z ∈ G.neighborFinset u, a z = b z) → Φ a = Φ b)
    (hΦ : HasFDerivAt Φ D (fun z ↦ nodeTD G (f t) z))
    (hdSpatial : ∀ z ∈ G.neighborFinset u, dSpatial u z = D (Pi.single z 1))
    (hdTime : ∀ z ∈ G.neighborFinset u, DifferentiableAt ℝ (fun s ↦ nodeTD G (f s) z) t)
    (hbound :
      (∑ z ∈ G.neighborFinset u, dSpatial u z ^ 2) *
        (∑ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t ^ 2) ≤ m ^ 2) :
    |deriv (fun s ↦ nodeTD G (f s) u) t| ≤ m := by
  have hcs := nodeTD_temporal_cauchy_schwarz G f Φ D dSpatial u t
    hcouple hlocal hΦ hdSpatial hdTime
  exact abs_le_of_sq_le_sq (hcs.trans hbound) hm

/-- Network-wide feasibility corollary: if the capacity constraint holds for
`x u = nodeTD G (f t) u` and the neighbor Cauchy–Schwarz bound holds with threshold `0 ≤ m` at
every node `u : K`, then `(fun u ↦ nodeTD G (f t) u)` and
`(fun u ↦ deriv (fun s ↦ nodeTD G (f s) u) t)` satisfy `IsPowerPlanFeasible`. -/
theorem isPowerPlanFeasible_of_cauchy_schwarz {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) [DecidableRel G.Adj] (f : ℝ → K → K → ℝ)
    (T C : Matrix K K ℝ) (θ : (K → ℝ) → ℝ)
    (Φ : K → (K → ℝ) → ℝ) (D : K → (K → ℝ) →L[ℝ] ℝ) (dSpatial : K → K → ℝ)
    (t m : ℝ) (hm : 0 ≤ m)
    (hcap : ∀ u v, T u v * θ (fun w ↦ nodeTD G (f t) w) ≤ C u v)
    (hcouple : ∀ u s, nodeTD G (f s) u = Φ u (fun z ↦ nodeTD G (f s) z))
    (hlocal : ∀ u (a b : K → ℝ), (∀ z ∈ G.neighborFinset u, a z = b z) → Φ u a = Φ u b)
    (hΦ : ∀ u, HasFDerivAt (Φ u) (D u) (fun z ↦ nodeTD G (f t) z))
    (hdSpatial : ∀ u, ∀ z ∈ G.neighborFinset u, dSpatial u z = D u (Pi.single z 1))
    (hdTime : ∀ u, ∀ z ∈ G.neighborFinset u, DifferentiableAt ℝ (fun s ↦ nodeTD G (f s) z) t)
    (hbound : ∀ u,
      (∑ z ∈ G.neighborFinset u, dSpatial u z ^ 2) *
        (∑ z ∈ G.neighborFinset u, deriv (fun s ↦ nodeTD G (f s) z) t ^ 2) ≤ m ^ 2) :
    IsPowerPlanFeasible T C θ m (fun u ↦ nodeTD G (f t) u)
      (fun u ↦ deriv (fun s ↦ nodeTD G (f s) u) t) :=
  ⟨hcap, fun u ↦ powerPlan_rate_feasible_of_cauchy_schwarz G f (Φ u) (D u) dSpatial u t m hm
    (hcouple u) (hlocal u) (hΦ u) (hdSpatial u) (hdTime u) (hbound u)⟩

end PowerOptimizedPlanning

end Papers.arxiv_2404_03066
