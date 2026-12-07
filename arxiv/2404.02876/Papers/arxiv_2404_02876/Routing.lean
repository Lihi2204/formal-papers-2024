module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue Yu, Adam J. Thorpe, Jesse Milzman, David Fridovich-Keil, and Ufuk Topcu,
"Sensing Resource Allocation Against Data-Poisoning Attacks in Traffic Routing",
arXiv:2404.02876 (v2), https://arxiv.org/abs/2404.02876v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactness.Compact
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Transportation Network Routing and Expected BPR Cost Under Gaussian Attacks

This module formalizes Section 2 (`routing/routing.tex`) and the
best-response expected-cost derivation of Section 3.1
(`selection/selection.tex`) of Yu, Thorpe, Milzman, Fridovich-Keil,
and Topcu, *Sensing Resource Allocation Against Data-Poisoning Attacks in Traffic Routing*
(`arXiv:2404.02876v2`).

## Main declarations

* `Papers.arxiv_2404_02876.DirectedLink`, `Papers.arxiv_2404_02876.ODPair`,
  `Papers.arxiv_2404_02876.Route`:
  directed transportation network links, origin-destination pairs, and link-sequences forming
  routes connecting a designated OD pair.
* `Papers.arxiv_2404_02876.linkRouteIncidence`, `Papers.arxiv_2404_02876.routeODIncidence`,
  `Papers.arxiv_2404_02876.flow_conservation_at_node`:
  the $0$--$1$ link-route incidence matrix $F \in \mathbb{R}^{n_l \times n_r}$ and route-OD
  incidence matrix $H \in \mathbb{R}^{n_d \times n_r}$, together with node-level flow conservation
  under $H z = d$ and $F z = y$ for link-simple routes.
* `Papers.arxiv_2404_02876.bprLinkCost`, `Papers.arxiv_2404_02876.bprLinkTotalCost`:
  the Bureau of Public Roads (BPR) link cost $\phi_j(f_j + y_j) = b_j + w_j ((f_j + y_j)/c_j)^4$,
  its continuous differentiability, monotonicity, convexity, and strict convexity.
* `Papers.arxiv_2404_02876.FeasibleRouteFlow`, `Papers.arxiv_2404_02876.IsSystemOptimalFlow`,
  `Papers.arxiv_2404_02876.exists_isSystemOptimalFlow`,
  `Papers.arxiv_2404_02876.unique_linkFlow_of_isSystemOptimalFlow`,
  `Papers.arxiv_2404_02876.attackedAmbientFlow`,
  `Papers.arxiv_2404_02876.exists_attack_diverts_systemOptimalFlow`:
  feasible flow conservation polytope $\{z \ge 0 : H z = d\}$, compactness, existence and link-flow
  uniqueness of system-optimal routing flows, additive ambient-flow data-poisoning attacks
  $\hat{f} = f + a$, and concrete proof that naive routing under $\hat{f}$ diverts optimal flow.
* `Papers.arxiv_2404_02876.expectedBprLinkCost`,
  `Papers.arxiv_2404_02876.integral_bprLinkCost_gaussianReal`,
  `Papers.arxiv_2404_02876.expectedBestResponseObjective_eq_deterministic`:
  exact fourth-moment identity showing that for $a_j \sim \mathcal{N}(\mu_j^i, (\sigma_j^i)^2)$,
  $\mathbb{E}[\phi_j(y_j + \hat{f}_j - a_j)] = \psi_j^i(y_j)$, establishing equivalence between
  the stochastic best-response problem and its deterministic quartic reformulation, along with
  strict convexity on $\mathbb{R}_{\ge 0}$ under $\mu_j^i \le \hat{f}_j$, existence of best-response
  flows, and uniqueness of the optimal link flow vector.
* `Papers.arxiv_2404_02876.exists_systemOptimal_and_bestResponse_witness`:
  non-degenerate intended-domain witness on a 3-node, 3-link, 2-route network with positive demand
  and Gaussian attack.

## Source correspondence

* `routing/routing.tex`:
  `DirectedLink`, `ODPair`, `Route`, `linkRouteIncidence`, `routeODIncidence`,
  `flow_conservation_at_node`, `bprLinkCost`, `bprLinkTotalCost`, `FeasibleRouteFlow`,
  `systemOptimalObjective`, `IsSystemOptimalFlow`, `exists_isSystemOptimalFlow`,
  `unique_linkFlow_of_isSystemOptimalFlow`, `attackedAmbientFlow`,
  `exists_attack_diverts_systemOptimalFlow`.
* `selection/selection.tex`:
  `expectedBprLinkCost`, `integral_bprLinkCost_gaussianReal`, `expectedBestResponseObjective`,
  `deterministicBestResponseObjective`, `expectedBestResponseObjective_eq_deterministic`,
  `IsBestResponseFlow`, `exists_isBestResponseFlow`, `unique_linkFlow_of_isBestResponseFlow`.

## Formalization Notes

* In `routing/routing.tex` line 26, the prose writes `$F_{ij}$` instead of `$H_{ij}$` right before
  display `\label{eqn: rod incidence}`, which defines $H_{ij}$ correctly.
* In `selection/selection.tex` line 31, the covariance is written
  $\mathrm{diag}(\sigma^i)$ instead of $\mathrm{diag}(\sigma^i \odot \sigma^i)$ (which
  is written correctly in the preceding sentence on line 25 and used in `\label{eqn: exp link cost}`
  on lines 38--40). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02876

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators NNReal

/-! ### 1. Directed Transportation Network and Incidence Matrices -/

section NetworkModel

/-- A directed link in a transportation network on node set `V`, represented as an ordered pair of
distinct nodes `(tail, head)`. -/
@[ext]
structure DirectedLink (V : Type*) where
  /-- Tail (start) node of the directed link. -/
  tail : V
  /-- Head (end) node of the directed link. -/
  head : V
  /-- Tail and head nodes are distinct (no self-loops). -/
  ne : tail ≠ head

/-- An origin-destination (OD) pair on node set `V`, consisting of two distinct nodes. -/
@[ext]
structure ODPair (V : Type*) where
  /-- Origin node of the OD pair. -/
  origin : V
  /-- Destination node of the OD pair. -/
  destination : V
  /-- Origin and destination nodes are distinct. -/
  ne : origin ≠ destination

/-- A route in a transportation network with link family `links : L → DirectedLink V` and
origin-destination family `odPairs : D → ODPair V` is a nonempty sequence of links where each
link's head equals the next link's tail, connecting a unique designated OD pair `od`. -/
structure Route {V L D : Type*} (links : L → DirectedLink V) (odPairs : D → ODPair V) where
  /-- Index of the unique OD pair connected by this route. -/
  od : D
  /-- Ordered list of link indices traversed by the route. -/
  path : List L
  /-- A route traverses at least one link. -/
  nonempty : path ≠ []
  /-- The first link starts at the origin of `od`. -/
  start_eq : ∀ h : path ≠ [], (links (path.head h)).tail = (odPairs od).origin
  /-- The last link ends at the destination of `od`. -/
  end_eq : ∀ h : path ≠ [], (links (path.getLast h)).head = (odPairs od).destination
  /-- Consecutive links in the route are head-to-tail adjacent. -/
  chain : path.IsChain fun l₁ l₂ ↦ (links l₁).head = (links l₂).tail

variable {V L D R : Type*}

/-- The link-route incidence matrix `F ∈ ℝ^{L × R}`, with entry
`F i j = 1` if link `i` lies on route `j` and `0` otherwise. -/
def linkRouteIncidence [DecidableEq L] {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) : Matrix L R ℝ :=
  Matrix.of fun i j ↦ if i ∈ (routes j).path then (1 : ℝ) else 0

lemma linkRouteIncidence_def [DecidableEq L] {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) :
    linkRouteIncidence routes =
      Matrix.of fun i j ↦ if i ∈ (routes j).path then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma linkRouteIncidence_apply [DecidableEq L] {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (i : L) (j : R) :
    linkRouteIncidence routes i j = if i ∈ (routes j).path then (1 : ℝ) else 0 := rfl

/-- The route-OD incidence matrix `H ∈ ℝ^{D × R}`, with entry
`H i j = 1` if route `j` connects OD pair `i` and `0` otherwise. -/
def routeODIncidence [DecidableEq D] {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) : Matrix D R ℝ :=
  Matrix.of fun i j ↦ if (routes j).od = i then (1 : ℝ) else 0

lemma routeODIncidence_def [DecidableEq D] {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) :
    routeODIncidence routes =
      Matrix.of fun i j ↦ if (routes j).od = i then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma routeODIncidence_apply [DecidableEq D] {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (i : D) (j : R) :
    routeODIncidence routes i j = if (routes j).od = i then (1 : ℝ) else 0 := rfl

/-- Every entry of the link-route incidence matrix is nonnegative. -/
theorem linkRouteIncidence_nonneg [DecidableEq L] {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (i : L) (j : R) :
    0 ≤ linkRouteIncidence routes i j := by
  simp only [linkRouteIncidence_apply]
  split_ifs <;> norm_num

/-- Every entry of the route-OD incidence matrix is nonnegative. -/
theorem routeODIncidence_nonneg [DecidableEq D] {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (i : D) (j : R) :
    0 ≤ routeODIncidence routes i j := by
  simp only [routeODIncidence_apply]
  split_ifs <;> norm_num

/-- Each column of the route-OD incidence matrix sums to `1`, reflecting that every route connects
one unique OD pair. -/
theorem sum_routeODIncidence_col [Fintype D] [DecidableEq D] {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (j : R) :
    ∑ i : D, routeODIncidence routes i j = 1 := by
  simp [routeODIncidence_apply]

/-- For a nonnegative route flow `z ≥ 0` satisfying `H z = d`, every route flow entry is bounded
above by the demand of its OD pair (and in particular by the total demand `∑ i, d i`). -/
theorem routeFlow_le_demand_of_incidence [Fintype R] [DecidableEq D]
    {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) {d : D → ℝ} {z : R → ℝ}
    (hHz : (routeODIncidence routes).mulVec z = d) (hz : ∀ r, 0 ≤ z r) (r : R) :
    z r ≤ d (routes r).od := by
  have hrow := congr_fun hHz (routes r).od
  simp only [Matrix.mulVec, dotProduct, routeODIncidence_apply] at hrow
  rw [← hrow]
  have hsingle : z r = (if (routes r).od = (routes r).od then (1 : ℝ) else 0) * z r := by simp
  rw [hsingle]
  refine Finset.single_le_sum
    (f := fun j : R ↦ (if (routes j).od = (routes r).od then (1 : ℝ) else 0) * z j)
    (fun j _ ↦ ?_) (Finset.mem_univ r)
  split_ifs
  · simpa using hz j
  · simp

/-- Any nonnegative route flow induces a nonnegative link flow `y = F z`. -/
theorem linkFlow_nonneg_of_routeFlow_nonneg [Fintype R] [DecidableEq L]
    {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) {z : R → ℝ} (hz : ∀ r, 0 ≤ z r) (l : L) :
    0 ≤ (linkRouteIncidence routes).mulVec z l := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (linkRouteIncidence_nonneg routes l r) (hz r)

private lemma list_chain_telescope {L : Type*} (g h : L → ℝ) :
    ∀ (p : List L) (hne : p ≠ []),
      p.IsChain (fun l₁ l₂ ↦ h l₁ = g l₂) →
      (p.map fun l ↦ g l - h l).sum = g (p.head hne) - h (p.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp
  | _ :: l₂ :: rest, _, hchain => by
      rw [List.isChain_cons_cons] at hchain
      have ih := list_chain_telescope g h (l₂ :: rest) (List.cons_ne_nil l₂ rest) hchain.2
      simp only [List.map_cons, List.sum_cons, List.head_cons, List.getLast_cons_cons] at ih ⊢
      linarith [hchain.1]

/-- Node-level flow conservation (`routing/routing.tex:45, 60`): for link-simple routes
(`(routes r).path.Nodup`), if `H z = d` and `y = F z`, then at every node `v`, net link outflow
minus link inflow equals net OD origin demand minus OD destination demand (so inflow equals
outflow at every intermediate node). -/
theorem flow_conservation_at_node [Fintype L] [Fintype D] [Fintype R]
    [DecidableEq V] [DecidableEq L] [DecidableEq D]
    {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (hnodup : ∀ r, (routes r).path.Nodup)
    {d : D → ℝ} {y : L → ℝ} {z : R → ℝ}
    (hHz : (routeODIncidence routes).mulVec z = d)
    (hFz : (linkRouteIncidence routes).mulVec z = y) (v : V) :
    (∑ l : L, (if (links l).tail = v then (1 : ℝ) else 0) * y l) -
      (∑ l : L, (if (links l).head = v then (1 : ℝ) else 0) * y l) =
    (∑ i : D, (if (odPairs i).origin = v then (1 : ℝ) else 0) * d i) -
      (∑ i : D, (if (odPairs i).destination = v then (1 : ℝ) else 0) * d i) := by
  let indTail : L → ℝ := fun l ↦ if (links l).tail = v then 1 else 0
  let indHead : L → ℝ := fun l ↦ if (links l).head = v then 1 else 0
  have hroute : ∀ r : R,
      (∑ l : L, linkRouteIncidence routes l r * (indTail l - indHead l)) =
        (if (odPairs (routes r).od).origin = v then (1 : ℝ) else 0) -
          (if (odPairs (routes r).od).destination = v then (1 : ℝ) else 0) := by
    intro r
    have hsum_univ :
        (∑ l : L, linkRouteIncidence routes l r * (indTail l - indHead l)) =
          ∑ l ∈ (routes r).path.toFinset, (indTail l - indHead l) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [List.mem_toFinset] at hl
        simp [linkRouteIncidence_apply, hl]
      · intro l _ hl
        rw [List.mem_toFinset] at hl
        simp [linkRouteIncidence_apply, hl]
    rw [hsum_univ, List.sum_toFinset _ (hnodup r)]
    have hchain : (routes r).path.IsChain (fun l₁ l₂ ↦ indHead l₁ = indTail l₂) :=
      (routes r).chain.imp fun _ _ heq ↦ by simp [indHead, indTail, heq]
    rw [list_chain_telescope indTail indHead (routes r).path (routes r).nonempty hchain]
    simp [indTail, indHead, (routes r).start_eq (routes r).nonempty,
      (routes r).end_eq (routes r).nonempty]
  have hL :
      (∑ l : L, indTail l * y l) - (∑ l : L, indHead l * y l) =
        ∑ r : R, z r * (∑ l : L, linkRouteIncidence routes l r * (indTail l - indHead l)) := by
    rw [← hFz, ← Finset.sum_sub_distrib]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hR :
      (∑ i : D, (if (odPairs i).origin = v then (1 : ℝ) else 0) * d i) -
        (∑ i : D, (if (odPairs i).destination = v then (1 : ℝ) else 0) * d i) =
      ∑ r : R, z r *
        ((if (odPairs (routes r).od).origin = v then (1 : ℝ) else 0) -
          (if (odPairs (routes r).od).destination = v then (1 : ℝ) else 0)) := by
    have hcollapse : ∀ (g : D → ℝ),
        (∑ i : D, g i * (routeODIncidence routes).mulVec z i) = ∑ r : R, z r * g (routes r).od := by
      intro g
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single (routes r).od]
      · simp [routeODIncidence_apply, mul_comm]
      · intro i _ hi
        simp [routeODIncidence_apply, Ne.symm hi]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [← hHz, hcollapse, hcollapse, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hroute r]

end NetworkModel

/-! ### 2. Bureau of Public Roads (BPR) Link Cost Function -/

section BPRCost

/-- The Bureau of Public Roads (BPR) link cost kernel:
$$\phi(b, w, c; x) = b + w \left(\frac{x}{c}\right)^4.$$ -/
noncomputable def bprLinkCost (b w c x : ℝ) : ℝ :=
  b + w * (x / c) ^ 4

lemma bprLinkCost_def (b w c x : ℝ) :
    bprLinkCost b w c x = b + w * (x / c) ^ 4 := rfl

/-- Total link travel cost `y ↦ y * φ(f + y)` appearing as each summand in the system-optimal
routing objective. -/
noncomputable def bprLinkTotalCost (b w c f y : ℝ) : ℝ :=
  y * bprLinkCost b w c (f + y)

lemma bprLinkTotalCost_def (b w c f y : ℝ) :
    bprLinkTotalCost b w c f y = y * bprLinkCost b w c (f + y) := rfl

/-- The BPR link cost function is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_bprLinkCost (b w c : ℝ) :
    ContDiff ℝ 1 (fun x ↦ bprLinkCost b w c x) := by
  unfold bprLinkCost
  fun_prop

/-- The total BPR link cost `y ↦ y * φ(f + y)` is continuous on `ℝ`. -/
theorem continuous_bprLinkTotalCost (b w c f : ℝ) :
    Continuous (fun y ↦ bprLinkTotalCost b w c f y) := by
  unfold bprLinkTotalCost bprLinkCost
  fun_prop

/-- Explicit derivative of the BPR link cost kernel. -/
theorem hasDerivAt_bprLinkCost (b w c x : ℝ) :
    HasDerivAt (fun t ↦ bprLinkCost b w c t) (4 * w * (x / c) ^ 3 / c) x := by
  unfold bprLinkCost
  have h1 : HasDerivAt (fun t : ℝ ↦ t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have h2 : HasDerivAt (fun t : ℝ ↦ (t / c) ^ 4) (4 * (x / c) ^ 3 * (1 / c)) x := by
    have hp := HasDerivAt.pow h1 4
    have hfun : ((fun t : ℝ ↦ t / c) ^ 4) = fun t : ℝ ↦ (t / c) ^ 4 := rfl
    rw [hfun] at hp
    simpa [Nat.cast_ofNat] using hp
  have h3 := (hasDerivAt_const x b).add (h2.const_mul w)
  have hfun : ((fun _ : ℝ ↦ b) + fun t : ℝ ↦ w * (t / c) ^ 4) =
      fun t : ℝ ↦ b + w * (t / c) ^ 4 := rfl
  rw [hfun] at h3
  convert h3 using 1
  ring

/-- The BPR link cost kernel is nonnegative whenever `b ≥ 0` and `w ≥ 0`. -/
theorem bprLinkCost_nonneg {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (c x : ℝ) :
    0 ≤ bprLinkCost b w c x := by
  unfold bprLinkCost
  have h4 : 0 ≤ (x / c) ^ 4 := by positivity
  nlinarith

/-- On `[0, ∞)`, the BPR link cost kernel is monotone nondecreasing when `w ≥ 0` and `c > 0`. -/
theorem monotoneOn_bprLinkCost {b w c : ℝ} (hw : 0 ≤ w) (hc : 0 < c) :
    MonotoneOn (fun x ↦ bprLinkCost b w c x) (Ici 0) := by
  intro x hx y hy hxy
  unfold bprLinkCost
  have hdiv : x / c ≤ y / c := div_le_div_of_nonneg_right hxy hc.le
  have h0 : 0 ≤ x / c := div_nonneg hx hc.le
  have hpow : (x / c) ^ 4 ≤ (y / c) ^ 4 := pow_le_pow_left₀ h0 hdiv 4
  nlinarith

/-- On `[0, ∞)`, the BPR link cost kernel is strictly increasing when `w > 0` and `c > 0`. -/
theorem strictMonoOn_bprLinkCost {b w c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    StrictMonoOn (fun x ↦ bprLinkCost b w c x) (Ici 0) := by
  intro x hx y hy hxy
  unfold bprLinkCost
  have hdiv : x / c < y / c := div_lt_div_of_pos_right hxy hc
  have h0 : 0 ≤ x / c := div_nonneg hx hc.le
  have hpow : (x / c) ^ 4 < (y / c) ^ 4 := pow_lt_pow_left₀ hdiv h0 (by norm_num)
  nlinarith

private lemma hasDerivAt_mul_add_pow_four (a y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (a + t) ^ 4) ((a + y) ^ 4 + 4 * y * (a + y) ^ 3) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + t) 1 y := by
    have h := (hasDerivAt_const y a).add (hasDerivAt_id y)
    have hfun : ((fun _ : ℝ ↦ a) + id) = fun t : ℝ ↦ a + t := rfl
    rw [hfun, zero_add] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ ↦ (a + t) ^ 4) (4 * (a + y) ^ 3) y := by
    have hp := HasDerivAt.pow h1 4
    have hfun : ((fun t : ℝ ↦ a + t) ^ 4) = fun t : ℝ ↦ (a + t) ^ 4 := rfl
    rw [hfun] at hp
    simpa [Nat.cast_ofNat] using hp
  have h3 := (hasDerivAt_id y).mul h2
  have hfun : (id * fun t : ℝ ↦ (a + t) ^ 4) = fun t : ℝ ↦ t * (a + t) ^ 4 := rfl
  rw [hfun] at h3
  convert h3 using 1
  simp only [id_eq]
  ring

private lemma hasDerivAt_deriv_mul_add_pow_four (a y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a + t) ^ 4 + 4 * t * (a + t) ^ 3)
      (4 * (a + y) ^ 2 * (5 * y + 2 * a)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + t) 1 y := by
    have h := (hasDerivAt_const y a).add (hasDerivAt_id y)
    have hfun : ((fun _ : ℝ ↦ a) + id) = fun t : ℝ ↦ a + t := rfl
    rw [hfun, zero_add] at h
    exact h
  have h4 : HasDerivAt (fun t : ℝ ↦ (a + t) ^ 4) (4 * (a + y) ^ 3) y := by
    have hp := HasDerivAt.pow h1 4
    have hfun : ((fun t : ℝ ↦ a + t) ^ 4) = fun t : ℝ ↦ (a + t) ^ 4 := rfl
    rw [hfun] at hp
    simpa [Nat.cast_ofNat] using hp
  have h3 : HasDerivAt (fun t : ℝ ↦ (a + t) ^ 3) (3 * (a + y) ^ 2) y := by
    have hp := HasDerivAt.pow h1 3
    have hfun : ((fun t : ℝ ↦ a + t) ^ 3) = fun t : ℝ ↦ (a + t) ^ 3 := rfl
    rw [hfun] at hp
    simpa [Nat.cast_ofNat] using hp
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 y := by
    simpa using (hasDerivAt_id y).const_mul (4 : ℝ)
  have hmul := hlin.mul h3
  have hfun_m : ((fun t : ℝ ↦ 4 * t) * fun t : ℝ ↦ (a + t) ^ 3) =
      fun t : ℝ ↦ 4 * t * (a + t) ^ 3 := rfl
  rw [hfun_m] at hmul
  have hsum := h4.add hmul
  have hfun_s : ((fun t : ℝ ↦ (a + t) ^ 4) + fun t : ℝ ↦ 4 * t * (a + t) ^ 3) =
      fun t : ℝ ↦ (a + t) ^ 4 + 4 * t * (a + t) ^ 3 := rfl
  rw [hfun_s] at hsum
  convert hsum using 1
  ring

private lemma strictConvexOn_mul_add_pow_four {a : ℝ} (ha : 0 ≤ a) :
    StrictConvexOn ℝ (Ici 0) (fun y : ℝ ↦ y * (a + y) ^ 4) := by
  have hderiv : deriv (fun t : ℝ ↦ t * (a + t) ^ 4) =
      fun y ↦ (a + y) ^ 4 + 4 * y * (a + y) ^ 3 :=
    funext fun y ↦ (hasDerivAt_mul_add_pow_four a y).deriv
  have hcont_f : Continuous (fun y : ℝ ↦ y * (a + y) ^ 4) := by fun_prop
  have hcont_d : Continuous (fun y : ℝ ↦ (a + y) ^ 4 + 4 * y * (a + y) ^ 3) := by fun_prop
  have hstrict : StrictMonoOn (deriv fun t : ℝ ↦ t * (a + t) ^ 4) (interior (Ici 0)) := by
    rw [hderiv, interior_Ici]
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont_d.continuousOn ?_
    intro y hy
    rw [interior_Ioi, mem_Ioi] at hy
    rw [(hasDerivAt_deriv_mul_add_pow_four a y).deriv]
    have hpos1 : 0 < a + y := by linarith
    have hpos2 : 0 < 5 * y + 2 * a := by linarith
    positivity
  exact hstrict.strictConvexOn_of_deriv (convex_Ici 0) hcont_f.continuousOn

private lemma strictConvexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : StrictConvexOn ℝ s f) :
    StrictConvexOn ℝ s (fun y ↦ c * f y) := by
  refine ⟨hf.1, fun x hx y hy hxy a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hlt := hf.2 hx hy hxy ha₁ ha₂ hsum
  have hmul := mul_lt_mul_of_pos_left hlt hc
  simp only [smul_eq_mul] at hmul ⊢
  linarith

/-- On `[0, ∞)`, the total BPR link cost `y ↦ y * φ(f + y)` is strictly convex whenever
`w > 0`, `c > 0`, and `f ≥ 0`. -/
theorem strictConvexOn_bprLinkTotalCost {b w c f : ℝ} (hw : 0 < w) (hc : 0 < c) (hf : 0 ≤ f) :
    StrictConvexOn ℝ (Ici 0) (fun y ↦ bprLinkTotalCost b w c f y) := by
  have heq : (fun y : ℝ ↦ bprLinkTotalCost b w c f y) =
      fun y ↦ b * y + (w / c ^ 4) * (y * (f + y) ^ 4) := by
    funext y
    unfold bprLinkTotalCost bprLinkCost
    rw [div_pow]
    ring
  rw [heq]
  have hlin : ConvexOn ℝ (Ici 0) (fun y : ℝ ↦ b * y) :=
    ⟨convex_Ici 0, fun x _ y _ a₁ a₂ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hsc : StrictConvexOn ℝ (Ici 0) (fun y : ℝ ↦ (w / c ^ 4) * (y * (f + y) ^ 4)) :=
    strictConvexOn_const_mul (by positivity : (0 : ℝ) < w / c ^ 4)
      (strictConvexOn_mul_add_pow_four hf)
  exact hlin.add_strictConvexOn hsc

/-- On `[0, ∞)`, the total BPR link cost `y ↦ y * φ(f + y)` is convex whenever
`w ≥ 0`, `c > 0`, and `f ≥ 0`. -/
theorem convexOn_bprLinkTotalCost {b w c f : ℝ} (hw : 0 ≤ w) (hc : 0 < c) (hf : 0 ≤ f) :
    ConvexOn ℝ (Ici 0) (fun y ↦ bprLinkTotalCost b w c f y) := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · have heq : (fun y : ℝ ↦ bprLinkTotalCost b 0 c f y) = fun y ↦ b * y := by
      funext y; unfold bprLinkTotalCost bprLinkCost; ring
    rw [heq]
    exact ⟨convex_Ici 0, fun x _ y _ a₁ a₂ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  · exact (strictConvexOn_bprLinkTotalCost hw_pos hc hf).convexOn

end BPRCost

/-! ### 3. System-Optimal Traffic Routing Problem -/

section FeasiblePolytope

variable {V L D R : Type*} [Fintype R] [DecidableEq D]

/-- The feasible set of route flow vectors `z ∈ ℝ^{n_r}` for problem `\label{opt: routing}`:
nonnegative route flows `z ≥ 0` satisfying OD demand conservation `H z = d`. -/
def FeasibleRouteFlow {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) : Set (R → ℝ) :=
  {z | (routeODIncidence routes).mulVec z = d ∧ ∀ r, 0 ≤ z r}

lemma feasibleRouteFlow_def {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) :
    FeasibleRouteFlow routes d =
      {z | (routeODIncidence routes).mulVec z = d ∧ ∀ r, 0 ≤ z r} := rfl

@[simp, grind =]
lemma mem_feasibleRouteFlow_iff {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) (z : R → ℝ) :
    z ∈ FeasibleRouteFlow routes d ↔
      (routeODIncidence routes).mulVec z = d ∧ ∀ r, 0 ≤ z r := Iff.rfl

/-- The feasible route flow polytope is convex. -/
theorem convex_feasibleRouteFlow {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) :
    Convex ℝ (FeasibleRouteFlow routes d) := by
  intro z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hsum
  refine ⟨?_, fun r ↦ add_nonneg (mul_nonneg ha₁ (hz₁.2 r)) (mul_nonneg ha₂ (hz₂.2 r))⟩
  ext i
  have h1 := congr_fun hz₁.1 i
  have h2 := congr_fun hz₂.1 i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  calc
    ∑ j : R, routeODIncidence routes i j * (a₁ * z₁ j + a₂ * z₂ j)
        = a₁ * (∑ j : R, routeODIncidence routes i j * z₁ j) +
            a₂ * (∑ j : R, routeODIncidence routes i j * z₂ j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = a₁ * d i + a₂ * d i := by rw [h1, h2]
    _ = (a₁ + a₂) * d i := by ring
    _ = d i := by rw [hsum, one_mul]

/-- The feasible route flow polytope is closed in `R → ℝ`. -/
theorem isClosed_feasibleRouteFlow {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) :
    IsClosed (FeasibleRouteFlow routes d) := by
  have heq : FeasibleRouteFlow routes d =
      (⋂ i : D, {z : R → ℝ | (routeODIncidence routes).mulVec z i = d i}) ∩
        (⋂ r : R, {z : R → ℝ | 0 ≤ z r}) := by
    ext z
    simp only [mem_feasibleRouteFlow_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq, funext_iff]
  rw [heq]
  refine (isClosed_iInter fun i ↦ ?_).inter (isClosed_iInter fun r ↦ ?_)
  · have hcont : Continuous (fun z : R → ℝ ↦ (routeODIncidence routes).mulVec z i) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact isClosed_eq hcont continuous_const
  · exact isClosed_le continuous_const (continuous_apply r)

/-- The feasible route flow polytope is compact: it is a closed subset of the compact box
`∏ r, [0, d (routes r).od]`. -/
theorem isCompact_feasibleRouteFlow {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) :
    IsCompact (FeasibleRouteFlow routes d) := by
  have hbox : IsCompact (Set.pi Set.univ fun r : R ↦ Set.Icc (0 : ℝ) (d (routes r).od)) :=
    isCompact_univ_pi fun r ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_feasibleRouteFlow routes d) ?_
  intro z hz r _
  exact ⟨hz.2 r, routeFlow_le_demand_of_incidence routes hz.1 hz.2 r⟩

end FeasiblePolytope

section SystemOptimalRouting

/-- The system-optimal routing objective:
$$\sum_{j=1}^{n_l} y_j \, \phi_j(f_j + y_j).$$ -/
noncomputable def systemOptimalObjective {L : Type*} [Fintype L] (b w c f y : L → ℝ) : ℝ :=
  ∑ j : L, bprLinkTotalCost (b j) (w j) (c j) (f j) (y j)

lemma systemOptimalObjective_def {L : Type*} [Fintype L] (b w c f y : L → ℝ) :
    systemOptimalObjective b w c f y =
      ∑ j : L, bprLinkTotalCost (b j) (w j) (c j) (f j) (y j) := rfl

variable {V L D R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq D]

/-- A pair `(y, z)` is a system-optimal flow solution to `\label{opt: routing}` if `z` is a
feasible route flow, `y = F z`, and `(y, z)` minimizes `systemOptimalObjective b w c f` over all
feasible flows. -/
def IsSystemOptimalFlow {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) (b w c f : L → ℝ)
    (y : L → ℝ) (z : R → ℝ) : Prop :=
  z ∈ FeasibleRouteFlow routes d ∧
    y = (linkRouteIncidence routes).mulVec z ∧
    ∀ z' ∈ FeasibleRouteFlow routes d,
      systemOptimalObjective b w c f y ≤
        systemOptimalObjective b w c f ((linkRouteIncidence routes).mulVec z')

lemma isSystemOptimalFlow_def {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) (b w c f : L → ℝ)
    (y : L → ℝ) (z : R → ℝ) :
    IsSystemOptimalFlow routes d b w c f y z =
      (z ∈ FeasibleRouteFlow routes d ∧
        y = (linkRouteIncidence routes).mulVec z ∧
        ∀ z' ∈ FeasibleRouteFlow routes d,
          systemOptimalObjective b w c f y ≤
            systemOptimalObjective b w c f ((linkRouteIncidence routes).mulVec z')) := rfl

/-- Existence of a system-optimal traffic flow whenever the feasible flow
polytope is nonempty. -/
theorem exists_isSystemOptimalFlow {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) (b w c f : L → ℝ)
    (hne : (FeasibleRouteFlow routes d).Nonempty) :
    ∃ y z, IsSystemOptimalFlow routes d b w c f y z := by
  have hcont : Continuous
      (fun z : R → ℝ ↦ systemOptimalObjective b w c f ((linkRouteIncidence routes).mulVec z)) := by
    unfold systemOptimalObjective
    have hmul : ∀ j : L, Continuous (fun z : R → ℝ ↦ (linkRouteIncidence routes).mulVec z j) := by
      intro j; simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hterm : ∀ j : L, Continuous
        (fun z : R → ℝ ↦
          bprLinkTotalCost (b j) (w j) (c j) (f j) ((linkRouteIncidence routes).mulVec z j)) :=
      fun j ↦ (continuous_bprLinkTotalCost (b j) (w j) (c j) (f j)).comp (hmul j)
    fun_prop
  obtain ⟨z, hz_mem, hz_min⟩ :=
    (isCompact_feasibleRouteFlow routes d).exists_isMinOn hne hcont.continuousOn
  exact ⟨(linkRouteIncidence routes).mulVec z, z, hz_mem, rfl, fun z' hz' ↦ hz_min hz'⟩

/-- Uniqueness of the optimal link flow vector `y` in `\label{opt: routing}` when `w > 0`, `c > 0`,
and `f ≥ 0`. -/
theorem unique_linkFlow_of_isSystemOptimalFlow {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (d : D → ℝ)
    (b w c f : L → ℝ) (hw : ∀ j, 0 < w j) (hc : ∀ j, 0 < c j) (hf : ∀ j, 0 ≤ f j)
    {y₁ y₂ : L → ℝ} {z₁ z₂ : R → ℝ}
    (h1 : IsSystemOptimalFlow routes d b w c f y₁ z₁)
    (h2 : IsSystemOptimalFlow routes d b w c f y₂ z₂) :
    y₁ = y₂ := by
  by_contra hne
  have hne_j : ∃ j₀ : L, y₁ j₀ ≠ y₂ j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne_j
  set zMid : R → ℝ := (2⁻¹ : ℝ) • z₁ + (2⁻¹ : ℝ) • z₂
  have hzMid : zMid ∈ FeasibleRouteFlow routes d :=
    convex_feasibleRouteFlow routes d h1.1 h2.1 (by norm_num) (by norm_num) (by norm_num)
  have hyMid : (linkRouteIncidence routes).mulVec zMid = (2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂ := by
    rw [h1.2.1, h2.2.1]
    ext j
    simp only [zMid, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hy1_nn : ∀ j, 0 ≤ y₁ j := by
    rw [h1.2.1]; exact linkFlow_nonneg_of_routeFlow_nonneg routes h1.1.2
  have hy2_nn : ∀ j, 0 ≤ y₂ j := by
    rw [h2.2.1]; exact linkFlow_nonneg_of_routeFlow_nonneg routes h2.1.2
  have hle_j : ∀ j ∈ (Finset.univ : Finset L),
      bprLinkTotalCost (b j) (w j) (c j) (f j) (((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂) j) ≤
      2⁻¹ * bprLinkTotalCost (b j) (w j) (c j) (f j) (y₁ j) +
        2⁻¹ * bprLinkTotalCost (b j) (w j) (c j) (f j) (y₂ j) := by
    intro j _
    have hstep := (strictConvexOn_bprLinkTotalCost (b := b j) (hw j) (hc j) (hf j)).convexOn.2
      (hy1_nn j) (hy2_nn j) (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (by norm_num)
    simpa [smul_eq_mul] using hstep
  have hlt_j0 :
      bprLinkTotalCost (b j₀) (w j₀) (c j₀) (f j₀) (((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂) j₀) <
      2⁻¹ * bprLinkTotalCost (b j₀) (w j₀) (c j₀) (f j₀) (y₁ j₀) +
        2⁻¹ * bprLinkTotalCost (b j₀) (w j₀) (c j₀) (f j₀) (y₂ j₀) := by
    have hstep := (strictConvexOn_bprLinkTotalCost (b := b j₀) (hw j₀) (hc j₀) (hf j₀)).2
      (hy1_nn j₀) (hy2_nn j₀) hj₀ (show (0 : ℝ) < 2⁻¹ by norm_num)
      (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
    simpa [smul_eq_mul] using hstep
  have hstrict :
      systemOptimalObjective b w c f ((linkRouteIncidence routes).mulVec zMid) <
        2⁻¹ * systemOptimalObjective b w c f y₁ + 2⁻¹ * systemOptimalObjective b w c f y₂ := by
    rw [hyMid]
    unfold systemOptimalObjective
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum hle_j ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩
  have h1le := h1.2.2 zMid hzMid
  have h2le := h2.2.2 zMid hzMid
  linarith

/-- The attacked ambient traffic flow `f̂ = f + a` (`routing/routing.tex:67`). -/
def attackedAmbientFlow {L : Type*} (f a : L → ℝ) : L → ℝ := f + a

lemma attackedAmbientFlow_def {L : Type*} (f a : L → ℝ) :
    attackedAmbientFlow f a = f + a := rfl

@[simp]
lemma attackedAmbientFlow_apply {L : Type*} (f a : L → ℝ) (j : L) :
    attackedAmbientFlow f a j = f j + a j := rfl

/-- Data-poisoning diversion (`routing/routing.tex:71`): on a 2-node, 2-parallel-link network
with symmetric BPR costs, solving `\label{opt: routing}` with `f̂ = f + a` instead of the true
ambient flow `f` strictly diverts traffic away from the attacked link (`yHat 0 < y 0`). -/
theorem exists_attack_diverts_systemOptimalFlow :
    ∃ (links : Fin 2 → DirectedLink (Fin 2))
      (odPairs : Fin 1 → ODPair (Fin 2))
      (routes : Fin 2 → Route links odPairs)
      (d : Fin 1 → ℝ) (b w c f a : Fin 2 → ℝ),
      (∀ i, 0 < d i) ∧ (∀ j, 0 < w j) ∧ (∀ j, 0 < c j) ∧ (∀ j, 0 ≤ f j) ∧
      ∀ {y yHat : Fin 2 → ℝ} {z zHat : Fin 2 → ℝ},
        IsSystemOptimalFlow routes d b w c f y z →
        IsSystemOptimalFlow routes d b w c (attackedAmbientFlow f a) yHat zHat →
        yHat 0 < y 0 := by
  let l0 : DirectedLink (Fin 2) := ⟨0, 1, by decide⟩
  let l1 : DirectedLink (Fin 2) := ⟨0, 1, by decide⟩
  let links : Fin 2 → DirectedLink (Fin 2) := ![l0, l1]
  let od0 : ODPair (Fin 2) := ⟨0, 1, by decide⟩
  let odPairs : Fin 1 → ODPair (Fin 2) := ![od0]
  let r0 : Route links odPairs :=
    { od := 0, path := [0], nonempty := by decide,
      start_eq := fun _ ↦ rfl, end_eq := fun _ ↦ rfl, chain := by simp }
  let r1 : Route links odPairs :=
    { od := 0, path := [1], nonempty := by decide,
      start_eq := fun _ ↦ rfl, end_eq := fun _ ↦ rfl, chain := by simp }
  let routes : Fin 2 → Route links odPairs := ![r0, r1]
  let d : Fin 1 → ℝ := fun _ ↦ 2
  let b : Fin 2 → ℝ := fun _ ↦ 0
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → ℝ := fun _ ↦ 0
  let a : Fin 2 → ℝ := ![2, 0]
  refine ⟨links, odPairs, routes, d, b, w, c, f, a,
    fun _ ↦ by norm_num [d], fun _ ↦ by norm_num [w], fun _ ↦ by norm_num [c],
    fun _ ↦ by norm_num [f], ?_⟩
  intro y yHat z zHat hopt hoptHat
  have hfeas_eq : ∀ u : Fin 2 → ℝ, u ∈ FeasibleRouteFlow routes d →
      u 0 + u 1 = 2 ∧ 0 ≤ u 0 ∧ 0 ≤ u 1 := by
    intro u hu
    have h0 := congr_fun hu.1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, routeODIncidence_apply, routes, r0, r1,
      d, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
    exact ⟨h0, hu.2 0, hu.2 1⟩
  have hF_eq : ∀ u : Fin 2 → ℝ, (linkRouteIncidence routes).mulVec u = u := by
    intro u
    ext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linkRouteIncidence_apply, routes, r0, r1]
  have hy_feas := hfeas_eq z hopt.1
  have hy_eq : y = z := by rw [hopt.2.1, hF_eq]
  have hyHat_feas := hfeas_eq zHat hoptHat.1
  have hyHat_eq : yHat = zHat := by rw [hoptHat.2.1, hF_eq]
  have hz_split_mem : (![1, 1] : Fin 2 → ℝ) ∈ FeasibleRouteFlow routes d := by
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, routeODIncidence_apply, routes, r0, r1, d]
      norm_num
    · intro r; fin_cases r <;> norm_num
  have hy0_eq : y 0 = 1 := by
    have hle := hopt.2.2 (![1, 1] : Fin 2 → ℝ) hz_split_mem
    rw [hF_eq] at hle
    simp only [systemOptimalObjective, bprLinkTotalCost, bprLinkCost, Fin.sum_univ_two, b, w, c, f,
      div_one, zero_add, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    rw [hy_eq] at hle
    have hy1 : z 1 = 2 - z 0 := by linarith [hy_feas.1]
    rw [hy1] at hle
    have hid : z 0 * (z 0) ^ 4 + (2 - z 0) * (2 - z 0) ^ 4 =
        2 + 10 * (z 0 - 1) ^ 2 * ((z 0 - 1) ^ 2 + 2) := by ring
    rw [hid] at hle
    have hsq1 : 0 ≤ (z 0 - 1) ^ 2 := sq_nonneg _
    have hpos2 : 0 < (z 0 - 1) ^ 2 + 2 := by linarith
    have hprod : 10 * (z 0 - 1) ^ 2 * ((z 0 - 1) ^ 2 + 2) ≤ 0 := by
      have : (1 : ℝ) * 1 ^ 4 + 1 * 1 ^ 4 = 2 := by norm_num
      linarith
    have hzero : (z 0 - 1) ^ 2 = 0 := by nlinarith
    rw [hy_eq]
    linarith [sq_eq_zero_iff.mp hzero]
  rw [hy0_eq]
  by_contra hge
  push Not at hge
  rw [hyHat_eq] at hge
  have hz_half_mem : (![(1 / 2 : ℝ), 3 / 2] : Fin 2 → ℝ) ∈ FeasibleRouteFlow routes d := by
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, routeODIncidence_apply, routes, r0, r1, d]
      norm_num
    · intro r; fin_cases r <;> norm_num
  have hleHat := hoptHat.2.2 (![(1 / 2 : ℝ), 3 / 2] : Fin 2 → ℝ) hz_half_mem
  rw [hF_eq] at hleHat
  simp only [systemOptimalObjective, bprLinkTotalCost, bprLinkCost, attackedAmbientFlow,
    Pi.add_apply, Fin.sum_univ_two, b, w, c, f, a, div_one, zero_add, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hleHat
  rw [hyHat_eq] at hleHat
  have hlb0 : (81 : ℝ) ≤ zHat 0 * (2 + zHat 0) ^ 4 := by
    have hp : (3 : ℝ) ^ 4 ≤ (2 + zHat 0) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    nlinarith [hyHat_feas.2.1]
  have hlb1 : (0 : ℝ) ≤ zHat 1 * (zHat 1) ^ 4 := by
    have : 0 ≤ zHat 1 := hyHat_feas.2.2
    positivity
  norm_num at hleHat
  linarith

end SystemOptimalRouting

/-! ### 4. Expected BPR Cost Under Gaussian Attacks and Best-Response Routing -/

section BestResponseGaussian

/-- Closed-form expected BPR link cost:
$$\psi_j^i(y_j) = b_j + \frac{w_j}{c_j^4} \Bigl(3(\sigma_j^i)^4 + (y_j + \hat{f}_j - \mu_j^i)^4
  + 6(y_j + \hat{f}_j - \mu_j^i)^2 (\sigma_j^i)^2\Bigr).$$ -/
noncomputable def expectedBprLinkCost (b w c fHat μ σ y : ℝ) : ℝ :=
  b + w / c ^ 4 * (3 * σ ^ 4 + (y + fHat - μ) ^ 4) +
    6 * w / c ^ 4 * (y + fHat - μ) ^ 2 * σ ^ 2

lemma expectedBprLinkCost_def (b w c fHat μ σ y : ℝ) :
    expectedBprLinkCost b w c fHat μ σ y =
      b + w / c ^ 4 * (3 * σ ^ 4 + (y + fHat - μ) ^ 4) +
        6 * w / c ^ 4 * (y + fHat - μ) ^ 2 * σ ^ 2 := rfl

/-- Total expected link cost `y ↦ y * ψ(y)` appearing in `\label{opt: best response 2}`. -/
noncomputable def expectedBprLinkTotalCost (b w c fHat μ σ y : ℝ) : ℝ :=
  y * expectedBprLinkCost b w c fHat μ σ y

lemma expectedBprLinkTotalCost_def (b w c fHat μ σ y : ℝ) :
    expectedBprLinkTotalCost b w c fHat μ σ y =
      y * expectedBprLinkCost b w c fHat μ σ y := rfl

/-- Exact expectation identity: for
$a \sim \mathcal{N}(\mu, \sigma^2)$ (modeled by `gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩`),
$$\mathbb{E}[\phi(y + \hat{f} - a)] = \psi(y).$$ -/
theorem integral_bprLinkCost_gaussianReal (b w c fHat μ σ y : ℝ) :
    ∫ a, bprLinkCost b w c (y + fHat - a) ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      expectedBprLinkCost b w c fHat μ σ y := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set δ : ℝ := y + fHat - μ
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hint_pow : ∀ k : ℕ, Integrable (fun a : ℝ ↦ (a - μ) ^ k) (gaussianReal μ v) := by
    intro k
    have hmap : (gaussianReal μ v).map (fun a : ℝ ↦ a - μ) = gaussianReal 0 v := by
      simpa using gaussianReal_map_sub_const (μ := μ) (v := v) μ
    have h0 : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) :=
      TauCeti.integrable_pow_gaussianReal 0 v k
    rw [← hmap] at h0
    exact (integrable_map_measure h0.aestronglyMeasurable (by fun_prop)).mp h0
  have h1 : ∫ a, (a - μ) ^ 1 ∂gaussianReal μ v = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ v 0
    simpa [centralMoment, integral_id_gaussianReal] using h
  have h2 : ∫ a, (a - μ) ^ 2 ∂gaussianReal μ v = σ ^ 2 := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v 1
    simpa [hv_coe, Nat.doubleFactorial] using h
  have h3 : ∫ a, (a - μ) ^ 3 ∂gaussianReal μ v = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ v 1
    simpa [centralMoment, integral_id_gaussianReal] using h
  have h4 : ∫ a, (a - μ) ^ 4 ∂gaussianReal μ v = 3 * σ ^ 4 := by
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal μ v
    have hsq : ((v : ℝ)) ^ 2 = σ ^ 4 := by rw [hv_coe]; ring
    rw [hsq] at h
    exact h
  have hexpand : ∀ a : ℝ, (y + fHat - a) ^ 4 =
      (((δ ^ 4 - 4 * δ ^ 3 * (a - μ) ^ 1) + 6 * δ ^ 2 * (a - μ) ^ 2) -
        4 * δ * (a - μ) ^ 3) + (a - μ) ^ 4 := by
    intro a
    dsimp only [δ]
    ring
  have hint0 : Integrable (fun _ : ℝ ↦ δ ^ 4) (gaussianReal μ v) := integrable_const _
  have hint1 : Integrable (fun a : ℝ ↦ 4 * δ ^ 3 * (a - μ) ^ 1) (gaussianReal μ v) :=
    (hint_pow 1).const_mul _
  have hint2 : Integrable (fun a : ℝ ↦ 6 * δ ^ 2 * (a - μ) ^ 2) (gaussianReal μ v) :=
    (hint_pow 2).const_mul _
  have hint3 : Integrable (fun a : ℝ ↦ 4 * δ * (a - μ) ^ 3) (gaussianReal μ v) :=
    (hint_pow 3).const_mul _
  have hint4 : Integrable (fun a : ℝ ↦ (a - μ) ^ 4) (gaussianReal μ v) := hint_pow 4
  have hint01 : Integrable (fun a : ℝ ↦ δ ^ 4 - 4 * δ ^ 3 * (a - μ) ^ 1) (gaussianReal μ v) :=
    hint0.sub hint1
  have hint012 : Integrable
      (fun a : ℝ ↦ (δ ^ 4 - 4 * δ ^ 3 * (a - μ) ^ 1) + 6 * δ ^ 2 * (a - μ) ^ 2)
      (gaussianReal μ v) := hint01.add hint2
  have hint0123 : Integrable
      (fun a : ℝ ↦ ((δ ^ 4 - 4 * δ ^ 3 * (a - μ) ^ 1) + 6 * δ ^ 2 * (a - μ) ^ 2) -
        4 * δ * (a - μ) ^ 3) (gaussianReal μ v) := hint012.sub hint3
  have hint_all : Integrable (fun a : ℝ ↦ (y + fHat - a) ^ 4) (gaussianReal μ v) := by
    simp_rw [hexpand]
    exact hint0123.add hint4
  have hmom4 : ∫ a, (y + fHat - a) ^ 4 ∂gaussianReal μ v =
      δ ^ 4 + 6 * δ ^ 2 * σ ^ 2 + 3 * σ ^ 4 := by
    simp_rw [hexpand]
    rw [integral_add hint0123 hint4,
      integral_sub hint012 hint3,
      integral_add hint01 hint2,
      integral_sub hint0 hint1,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      h1, h2, h3, h4]
    ring
  have hrew : (fun a : ℝ ↦ bprLinkCost b w c (y + fHat - a)) =
      fun a ↦ b + (w / c ^ 4) * (y + fHat - a) ^ 4 := by
    funext a
    unfold bprLinkCost
    rw [div_pow]
    ring
  rw [hrew, integral_add (integrable_const b) (hint_all.const_mul (w / c ^ 4)),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, hmom4]
  unfold expectedBprLinkCost
  dsimp only [δ]
  ring

private lemma hasDerivAt_mul_add_sq (a y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (a + t) ^ 2) ((a + y) ^ 2 + 2 * y * (a + y)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + t) 1 y := by
    have h := (hasDerivAt_const y a).add (hasDerivAt_id y)
    have hfun : ((fun _ : ℝ ↦ a) + id) = fun t : ℝ ↦ a + t := rfl
    rw [hfun, zero_add] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ ↦ (a + t) ^ 2) (2 * (a + y)) y := by
    have hp := HasDerivAt.pow h1 2
    have hfun : ((fun t : ℝ ↦ a + t) ^ 2) = fun t : ℝ ↦ (a + t) ^ 2 := rfl
    rw [hfun] at hp
    simpa [Nat.cast_ofNat] using hp
  have h3 := (hasDerivAt_id y).mul h2
  have hfun : (id * fun t : ℝ ↦ (a + t) ^ 2) = fun t : ℝ ↦ t * (a + t) ^ 2 := rfl
  rw [hfun] at h3
  convert h3 using 1
  simp only [id_eq]
  ring

private lemma convexOn_mul_add_sq {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ (Ici 0) (fun y : ℝ ↦ y * (a + y) ^ 2) := by
  have hderiv : deriv (fun t : ℝ ↦ t * (a + t) ^ 2) = fun y ↦ (a + y) ^ 2 + 2 * y * (a + y) :=
    funext fun y ↦ (hasDerivAt_mul_add_sq a y).deriv
  have hcont_f : Continuous (fun y : ℝ ↦ y * (a + y) ^ 2) := by fun_prop
  have hmono : MonotoneOn (deriv fun t : ℝ ↦ t * (a + t) ^ 2) (interior (Ici 0)) := by
    rw [hderiv, interior_Ici]
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := le_of_lt hx
    have hy0 : 0 ≤ y := le_of_lt hy
    nlinarith
  exact hmono.convexOn_of_deriv (convex_Ici 0) hcont_f.continuousOn
    (fun x _ ↦ (hasDerivAt_mul_add_sq a x).differentiableAt.differentiableWithinAt)

/-- Under Assumption `\label{asp: Gaussian attack}` (`μ ≤ fHat`), `w > 0`, and `c > 0`, the total
expected link cost `y ↦ y * ψ(y)` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_expectedBprLinkTotalCost {b w c fHat μ σ : ℝ}
    (hw : 0 < w) (hc : 0 < c) (hμ : μ ≤ fHat) :
    StrictConvexOn ℝ (Ici 0) (fun y ↦ expectedBprLinkTotalCost b w c fHat μ σ y) := by
  set a : ℝ := fHat - μ
  have ha : 0 ≤ a := sub_nonneg.mpr hμ
  have heq : (fun y : ℝ ↦ expectedBprLinkTotalCost b w c fHat μ σ y) =
      fun y ↦ ((b + 3 * w / c ^ 4 * σ ^ 4) * y +
        (6 * w / c ^ 4 * σ ^ 2) * (y * (a + y) ^ 2)) +
        (w / c ^ 4) * (y * (a + y) ^ 4) := by
    funext y
    unfold expectedBprLinkTotalCost expectedBprLinkCost
    dsimp only [a]
    ring
  rw [heq]
  have hlin : ConvexOn ℝ (Ici 0) (fun y : ℝ ↦ (b + 3 * w / c ^ 4 * σ ^ 4) * y) :=
    ⟨convex_Ici 0, fun x _ y _ a₁ a₂ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hquad : ConvexOn ℝ (Ici 0) (fun y : ℝ ↦ (6 * w / c ^ 4 * σ ^ 2) * (y * (a + y) ^ 2)) :=
    (convexOn_mul_add_sq ha).smul (by positivity : (0 : ℝ) ≤ 6 * w / c ^ 4 * σ ^ 2)
  have hquart : StrictConvexOn ℝ (Ici 0) (fun y : ℝ ↦ (w / c ^ 4) * (y * (a + y) ^ 4)) :=
    strictConvexOn_const_mul (by positivity : (0 : ℝ) < w / c ^ 4)
      (strictConvexOn_mul_add_pow_four ha)
  exact (hlin.add hquad).add_strictConvexOn hquart

/-- Continuity of `y ↦ y * ψ(y)` on `ℝ`. -/
theorem continuous_expectedBprLinkTotalCost (b w c fHat μ σ : ℝ) :
    Continuous (fun y ↦ expectedBprLinkTotalCost b w c fHat μ σ y) := by
  unfold expectedBprLinkTotalCost expectedBprLinkCost
  fun_prop

section BestResponseObjective

variable {L : Type*} [Fintype L]

/-- Stochastic best-response objective:
$$\sum_{j=1}^{n_l} y_j \, \mathbb{E}_{a_j \sim \mathcal{N}(\mu_j, \sigma_j^2)}
  [\phi_j(y_j + \hat{f}_j - a_j)].$$ -/
noncomputable def expectedBestResponseObjective
    (b w c fHat μ σ y : L → ℝ) : ℝ :=
  ∑ j : L, y j *
    ∫ a, bprLinkCost (b j) (w j) (c j) (y j + fHat j - a)
      ∂gaussianReal (μ j) ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩

/-- Deterministic reformulated best-response objective:
$$\sum_{j=1}^{n_l} y_j \, \psi_j(y_j).$$ -/
noncomputable def deterministicBestResponseObjective (b w c fHat μ σ y : L → ℝ) : ℝ :=
  ∑ j : L, expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j) (y j)

lemma deterministicBestResponseObjective_def (b w c fHat μ σ y : L → ℝ) :
    deterministicBestResponseObjective b w c fHat μ σ y =
      ∑ j : L, expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j) (y j) := rfl

/-- Exact equivalence between the stochastic best-response objective
and its deterministic closed-form polynomial objective. -/
theorem expectedBestResponseObjective_eq_deterministic (b w c fHat μ σ y : L → ℝ) :
    expectedBestResponseObjective b w c fHat μ σ y =
      deterministicBestResponseObjective b w c fHat μ σ y := by
  unfold expectedBestResponseObjective deterministicBestResponseObjective expectedBprLinkTotalCost
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_bprLinkCost_gaussianReal]

end BestResponseObjective

section BestResponseOptimization

variable {V L D R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq D]

/-- A pair `(y, z)` is a best-response flow for attack parameters `(μ, σ)` if it solves
optimization problem `\label{opt: best response}` (equivalently `\label{opt: best response 2}`). -/
def IsBestResponseFlow {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) (b w c fHat μ σ : L → ℝ)
    (y : L → ℝ) (z : R → ℝ) : Prop :=
  z ∈ FeasibleRouteFlow routes d ∧
    y = (linkRouteIncidence routes).mulVec z ∧
    ∀ z' ∈ FeasibleRouteFlow routes d,
      expectedBestResponseObjective b w c fHat μ σ y ≤
        expectedBestResponseObjective b w c fHat μ σ ((linkRouteIncidence routes).mulVec z')

/-- Problem `\label{opt: best response}` and problem `\label{opt: best response 2}` have the exact
same set of optimal solutions `(y, z)`. -/
theorem isBestResponseFlow_iff_deterministic {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (d : D → ℝ)
    (b w c fHat μ σ : L → ℝ) (y : L → ℝ) (z : R → ℝ) :
    IsBestResponseFlow routes d b w c fHat μ σ y z ↔
      z ∈ FeasibleRouteFlow routes d ∧
        y = (linkRouteIncidence routes).mulVec z ∧
        ∀ z' ∈ FeasibleRouteFlow routes d,
          deterministicBestResponseObjective b w c fHat μ σ y ≤
            deterministicBestResponseObjective b w c fHat μ σ
              ((linkRouteIncidence routes).mulVec z') := by
  simp only [IsBestResponseFlow, expectedBestResponseObjective_eq_deterministic]

/-- Existence of a best-response flow whenever the feasible route
flow polytope is nonempty. -/
theorem exists_isBestResponseFlow {links : L → DirectedLink V} {odPairs : D → ODPair V}
    (routes : R → Route links odPairs) (d : D → ℝ) (b w c fHat μ σ : L → ℝ)
    (hne : (FeasibleRouteFlow routes d).Nonempty) :
    ∃ y z, IsBestResponseFlow routes d b w c fHat μ σ y z := by
  have hcont : Continuous
      (fun z : R → ℝ ↦
        deterministicBestResponseObjective b w c fHat μ σ
          ((linkRouteIncidence routes).mulVec z)) := by
    unfold deterministicBestResponseObjective
    have hmul : ∀ j : L, Continuous (fun z : R → ℝ ↦ (linkRouteIncidence routes).mulVec z j) := by
      intro j; simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hterm : ∀ j : L, Continuous
        (fun z : R → ℝ ↦
          expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j)
            ((linkRouteIncidence routes).mulVec z j)) :=
      fun j ↦ (continuous_expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j)).comp
        (hmul j)
    fun_prop
  obtain ⟨z, hz_mem, hz_min⟩ :=
    (isCompact_feasibleRouteFlow routes d).exists_isMinOn hne hcont.continuousOn
  refine ⟨(linkRouteIncidence routes).mulVec z, z,
    (isBestResponseFlow_iff_deterministic routes d b w c fHat μ σ _ _).mpr
      ⟨hz_mem, rfl, fun z' hz' ↦ hz_min hz'⟩⟩

/-- Strict convexity of the best-response objective on the nonnegative orthant implies uniqueness
of the optimal link flow vector `y` under Assumption `\label{asp: Gaussian attack}`
(`μ_j ≤ fHat_j`), `w_j > 0`, and `c_j > 0`. -/
theorem unique_linkFlow_of_isBestResponseFlow {links : L → DirectedLink V}
    {odPairs : D → ODPair V} (routes : R → Route links odPairs) (d : D → ℝ)
    (b w c fHat μ σ : L → ℝ)
    (hw : ∀ j, 0 < w j) (hc : ∀ j, 0 < c j) (hμ : ∀ j, μ j ≤ fHat j)
    {y₁ y₂ : L → ℝ} {z₁ z₂ : R → ℝ}
    (h1 : IsBestResponseFlow routes d b w c fHat μ σ y₁ z₁)
    (h2 : IsBestResponseFlow routes d b w c fHat μ σ y₂ z₂) :
    y₁ = y₂ := by
  rw [isBestResponseFlow_iff_deterministic] at h1 h2
  by_contra hne
  have hne_j : ∃ j₀ : L, y₁ j₀ ≠ y₂ j₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hne_j
  set zMid : R → ℝ := (2⁻¹ : ℝ) • z₁ + (2⁻¹ : ℝ) • z₂
  have hzMid : zMid ∈ FeasibleRouteFlow routes d :=
    convex_feasibleRouteFlow routes d h1.1 h2.1 (by norm_num) (by norm_num) (by norm_num)
  have hyMid : (linkRouteIncidence routes).mulVec zMid = (2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂ := by
    rw [h1.2.1, h2.2.1]
    ext j
    simp only [zMid, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hy1_nn : ∀ j, 0 ≤ y₁ j := by
    rw [h1.2.1]
    exact linkFlow_nonneg_of_routeFlow_nonneg routes h1.1.2
  have hy2_nn : ∀ j, 0 ≤ y₂ j := by
    rw [h2.2.1]
    exact linkFlow_nonneg_of_routeFlow_nonneg routes h2.1.2
  have hle_j : ∀ j ∈ (Finset.univ : Finset L),
      expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j)
        (((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂) j) ≤
      2⁻¹ * expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j) (y₁ j) +
        2⁻¹ * expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j) (y₂ j) := by
    intro j _
    have hcvx := (strictConvexOn_expectedBprLinkTotalCost (b := b j) (hw j) (hc j) (hμ j)
      (σ := σ j)).convexOn
    have hstep := hcvx.2 (hy1_nn j) (hy2_nn j)
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
    simpa [smul_eq_mul] using hstep
  have hlt_j0 :
      expectedBprLinkTotalCost (b j₀) (w j₀) (c j₀) (fHat j₀) (μ j₀) (σ j₀)
        (((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂) j₀) <
      2⁻¹ * expectedBprLinkTotalCost (b j₀) (w j₀) (c j₀) (fHat j₀) (μ j₀) (σ j₀) (y₁ j₀) +
        2⁻¹ * expectedBprLinkTotalCost (b j₀) (w j₀) (c j₀) (fHat j₀) (μ j₀) (σ j₀) (y₂ j₀) := by
    have hsc := strictConvexOn_expectedBprLinkTotalCost (b := b j₀) (hw j₀) (hc j₀) (hμ j₀)
      (σ := σ j₀)
    have hstep := hsc.2 (hy1_nn j₀) (hy2_nn j₀) hj₀
      (show (0 : ℝ) < 2⁻¹ by norm_num) (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
    simpa [smul_eq_mul] using hstep
  have hstrict :
      deterministicBestResponseObjective b w c fHat μ σ ((linkRouteIncidence routes).mulVec zMid) <
        2⁻¹ * deterministicBestResponseObjective b w c fHat μ σ y₁ +
          2⁻¹ * deterministicBestResponseObjective b w c fHat μ σ y₂ := by
    rw [hyMid]
    unfold deterministicBestResponseObjective
    have hsum_rhs :
        2⁻¹ * (∑ j : L, expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j) (y₁ j)) +
          2⁻¹ * (∑ j : L, expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j) (y₂ j)) =
        ∑ j : L,
          (2⁻¹ * expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j) (y₁ j) +
            2⁻¹ * expectedBprLinkTotalCost (b j) (w j) (c j) (fHat j) (μ j) (σ j) (y₂ j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsum_rhs]
    exact Finset.sum_lt_sum hle_j ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩
  have h1le := h1.2.2 zMid hzMid
  have h2le := h2.2.2 zMid hzMid
  linarith

end BestResponseOptimization

end BestResponseGaussian

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete 3-node, 3-link, 2-route network (nodes `0, 1, 2`; direct link `0 → 2` and two-hop path
`0 → 1 → 2`) witnessing joint non-vacuity of system-optimal and best-response routing under a
nontrivial Gaussian attack with positive demand and positive capacities. -/
theorem exists_systemOptimal_and_bestResponse_witness :
    ∃ (links : Fin 3 → DirectedLink (Fin 3))
      (odPairs : Fin 1 → ODPair (Fin 3))
      (routes : Fin 2 → Route links odPairs)
      (d : Fin 1 → ℝ) (b w c f fHat μ σ : Fin 3 → ℝ),
      (∀ i, 0 < d i) ∧ (∀ j, 0 < w j) ∧ (∀ j, 0 < c j) ∧
      (∀ j, 0 < σ j) ∧ (∀ j, μ j ≤ fHat j) ∧
      (∃ y z, IsSystemOptimalFlow routes d b w c f y z) ∧
      (∃ y z, IsBestResponseFlow routes d b w c fHat μ σ y z) := by
  let l0 : DirectedLink (Fin 3) := ⟨0, 2, by decide⟩
  let l1 : DirectedLink (Fin 3) := ⟨0, 1, by decide⟩
  let l2 : DirectedLink (Fin 3) := ⟨1, 2, by decide⟩
  let links : Fin 3 → DirectedLink (Fin 3) := ![l0, l1, l2]
  let od0 : ODPair (Fin 3) := ⟨0, 2, by decide⟩
  let odPairs : Fin 1 → ODPair (Fin 3) := ![od0]
  let r0 : Route links odPairs :=
    { od := 0
      path := [0]
      nonempty := by decide
      start_eq := fun _ ↦ rfl
      end_eq := fun _ ↦ rfl
      chain := by simp }
  let r1 : Route links odPairs :=
    { od := 0
      path := [1, 2]
      nonempty := by decide
      start_eq := fun _ ↦ rfl
      end_eq := fun _ ↦ rfl
      chain := by simp [links, l1, l2] }
  let routes : Fin 2 → Route links odPairs := ![r0, r1]
  let d : Fin 1 → ℝ := fun _ ↦ 2
  let b : Fin 3 → ℝ := fun _ ↦ 1
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let c : Fin 3 → ℝ := fun _ ↦ 2
  let f : Fin 3 → ℝ := fun _ ↦ 1
  let fHat : Fin 3 → ℝ := ![3, 1, 1]
  let μ : Fin 3 → ℝ := ![2, 0, 0]
  let σ : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 5
  have hne : (FeasibleRouteFlow routes d).Nonempty := by
    refine ⟨![1, 1], ?_, ?_⟩
    · ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, routeODIncidence_apply, routes, r0, r1, d]
      norm_num
    · intro r
      fin_cases r <;> norm_num
  refine ⟨links, odPairs, routes, d, b, w, c, f, fHat, μ, σ,
    fun _ ↦ by norm_num [d], fun _ ↦ by norm_num [w], fun _ ↦ by norm_num [c],
    fun _ ↦ by norm_num [σ], ?_,
    exists_isSystemOptimalFlow routes d b w c f hne,
    exists_isBestResponseFlow routes d b w c fHat μ σ hne⟩
  intro j
  fin_cases j <;> norm_num [μ, fHat]

end Witness

end Papers.arxiv_2404_02876
