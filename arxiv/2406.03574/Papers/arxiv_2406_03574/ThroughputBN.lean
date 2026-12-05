module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03574.Switching
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Throughput Maximization Embedding and Buchbinder–Naor Primal-Dual Routing

This module formalizes Section 3.1.3 / Equation (5) (`arXiv_applications.tex:90–103`) on
`RoutingGraph V` together with a self-contained constructive `2`-competitive,
`max(1, 2 ln(1 + |E_act|))`-feasible (`<= max(1, 4 ln(1 + |V|))`) online primal-dual routing
algorithm `ThroughputMaxInstance.bnThroughputSol` under standard Lean axioms.

## Source correspondence

* Section 3.1.3, Equation (5) (`arXiv_applications.tex:90–103`):
  `ThroughputMaxInstance.rawReqLoad`, `ThroughputMaxInstance.rawEdgeLoad`,
  `ThroughputMaxInstance.totalThroughput`, `ThroughputMaxInstance.IsThroughputVFeasible`,
  `ThroughputMaxInstance.IsThroughputFeasible`, `ThroughputMaxInstance.rawOpt`,
  `ThroughputMaxInstance.toPackingProblem`,
  `ThroughputMaxInstance.isFeasible_toPackingProblem_iff`.
* Unconditional Buchbinder–Naor primal-dual subroutine:
  `ThroughputMaxInstance.bnThroughputSol`, `ThroughputMaxInstance.bnThroughputRawSol`,
  `ThroughputMaxInstance.throughputBeta`, `ThroughputMaxInstance.throughputBeta_le_vertex_log`,
  `ThroughputMaxInstance.bnThroughputSol_isCompetitiveFeasible`.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

namespace ThroughputMaxInstance

variable {V : Type*} {n : ℕ}

/-! ### Raw Graph Path-Flow Formulation (Equation (5)) -/

/-- Total bandwidth allocated to request `j` across all simple `s_j`-`t_j` paths in `T.G`. -/
noncomputable def rawReqLoad [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) (j : Fin n) : ℝ :=
  let _inst := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
  ∑ p : T.G.Path (T.requests j).1 (T.requests j).2, x j p

/-- Total flow passing through edge `e` across all requests and simple `s_j`-`t_j` paths. -/
noncomputable def rawEdgeLoad [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) (e : T.G.Edge) : ℝ :=
  ∑ j : Fin n,
    let _inst := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
    ∑ p : T.G.Path (T.requests j).1 (T.requests j).2,
      @ite ℝ (T.G.memEdge e p) (Classical.propDecidable _) (x j p) 0

/-- Total throughput objective `sum_j sum_{P in P_j} x_{j, P}` (Equation (5)). -/
noncomputable def totalThroughput [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) : ℝ :=
  ∑ j : Fin n, T.rawReqLoad x j

theorem rawReqLoad_def [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) (j : Fin n) :
    T.rawReqLoad x j =
      let _inst := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
      ∑ p : T.G.Path (T.requests j).1 (T.requests j).2, x j p := by
  unfold rawReqLoad
  rfl

theorem rawReqLoad_eq_sum [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) (j : Fin n)
    [Fintype (T.G.Path (T.requests j).1 (T.requests j).2)] :
    T.rawReqLoad x j = ∑ p : T.G.Path (T.requests j).1 (T.requests j).2, x j p := by
  unfold rawReqLoad
  convert rfl

@[simp]
theorem rawReqLoad_zero [Finite V] (T : ThroughputMaxInstance V n) (j : Fin n) :
    T.rawReqLoad 0 j = 0 := by
  simp [rawReqLoad]

theorem rawEdgeLoad_def [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) (e : T.G.Edge) :
    T.rawEdgeLoad x e =
      ∑ j : Fin n,
        let _inst := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
        ∑ p : T.G.Path (T.requests j).1 (T.requests j).2,
          @ite ℝ (T.G.memEdge e p) (Classical.propDecidable _) (x j p) 0 := by
  unfold rawEdgeLoad
  rfl

theorem rawEdgeLoad_eq_sum [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) (e : T.G.Edge)
    [∀ j, Fintype (T.G.Path (T.requests j).1 (T.requests j).2)] :
    T.rawEdgeLoad x e =
      ∑ j : Fin n, ∑ p : T.G.Path (T.requests j).1 (T.requests j).2,
        @ite ℝ (T.G.memEdge e p) (Classical.propDecidable _) (x j p) 0 := by
  unfold rawEdgeLoad
  refine sum_congr rfl fun j _ => ?_
  convert rfl

@[simp]
theorem rawEdgeLoad_zero [Finite V] (T : ThroughputMaxInstance V n) (e : T.G.Edge) :
    T.rawEdgeLoad 0 e = 0 := by
  simp [rawEdgeLoad]

theorem totalThroughput_def [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) :
    T.totalThroughput x = ∑ j : Fin n, T.rawReqLoad x j := by
  unfold totalThroughput
  rfl

@[simp]
theorem totalThroughput_zero [Finite V] (T : ThroughputMaxInstance V n) :
    T.totalThroughput 0 = 0 := by
  simp [totalThroughput]

/-- Raw `β`-feasibility for Equation (5) on all paths and edges of `T.G` (including zero-capacity
edges): `x_{j, P} >= 0`, `sum_P x_{j, P} <= β`, and `sum_{j, P : e in P} x_{j, P} <= β c(e)`. -/
def IsThroughputVFeasible [Finite V] (T : ThroughputMaxInstance V n) (β : ℝ)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) : Prop :=
  (∀ j p, 0 ≤ x j p) ∧
    (∀ j, T.rawReqLoad x j ≤ β) ∧
    (∀ e, T.rawEdgeLoad x e ≤ β * T.c e)

theorem isThroughputVFeasible_iff [Finite V] (T : ThroughputMaxInstance V n) (β : ℝ)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) :
    T.IsThroughputVFeasible β x ↔
      (∀ j p, 0 ≤ x j p) ∧
        (∀ j, T.rawReqLoad x j ≤ β) ∧
        (∀ e, T.rawEdgeLoad x e ≤ β * T.c e) := by
  unfold IsThroughputVFeasible
  exact Iff.rfl

theorem IsThroughputVFeasible.mk' [Finite V] {T : ThroughputMaxInstance V n} {β : ℝ}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx0 : ∀ j p, 0 ≤ x j p) (hreq : ∀ j, T.rawReqLoad x j ≤ β)
    (hedge : ∀ e, T.rawEdgeLoad x e ≤ β * T.c e) : T.IsThroughputVFeasible β x :=
  ⟨hx0, hreq, hedge⟩

theorem IsThroughputVFeasible.nonneg [Finite V] {T : ThroughputMaxInstance V n} {β : ℝ}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx : T.IsThroughputVFeasible β x) (j : Fin n)
    (p : T.G.Path (T.requests j).1 (T.requests j).2) : 0 ≤ x j p :=
  hx.1 j p

theorem IsThroughputVFeasible.rawReqLoad_le [Finite V] {T : ThroughputMaxInstance V n} {β : ℝ}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx : T.IsThroughputVFeasible β x) (j : Fin n) : T.rawReqLoad x j ≤ β :=
  hx.2.1 j

theorem IsThroughputVFeasible.rawEdgeLoad_le [Finite V] {T : ThroughputMaxInstance V n} {β : ℝ}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx : T.IsThroughputVFeasible β x) (e : T.G.Edge) : T.rawEdgeLoad x e ≤ β * T.c e :=
  hx.2.2 e

/-- Raw `1`-feasibility for Equation (5). -/
def IsThroughputFeasible [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) : Prop :=
  T.IsThroughputVFeasible 1 x

theorem isThroughputFeasible_def [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) :
    T.IsThroughputFeasible x ↔ T.IsThroughputVFeasible 1 x := by
  unfold IsThroughputFeasible
  exact Iff.rfl

theorem isThroughputFeasible_iff [Finite V] (T : ThroughputMaxInstance V n)
    (x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ) :
    T.IsThroughputFeasible x ↔
      (∀ j p, 0 ≤ x j p) ∧
        (∀ j, T.rawReqLoad x j ≤ 1) ∧
        (∀ e, T.rawEdgeLoad x e ≤ T.c e) := by
  simp only [IsThroughputFeasible, IsThroughputVFeasible, one_mul]

theorem IsThroughputFeasible.to_isThroughputVFeasible [Finite V] {T : ThroughputMaxInstance V n}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx : T.IsThroughputFeasible x) : T.IsThroughputVFeasible 1 x :=
  hx

theorem IsThroughputFeasible.mk' [Finite V] {T : ThroughputMaxInstance V n}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx0 : ∀ j p, 0 ≤ x j p) (hreq : ∀ j, T.rawReqLoad x j ≤ 1)
    (hedge : ∀ e, T.rawEdgeLoad x e ≤ T.c e) : T.IsThroughputFeasible x :=
  (T.isThroughputFeasible_iff x).mpr ⟨hx0, hreq, hedge⟩

theorem IsThroughputFeasible.nonneg [Finite V] {T : ThroughputMaxInstance V n}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx : T.IsThroughputFeasible x) (j : Fin n)
    (p : T.G.Path (T.requests j).1 (T.requests j).2) : 0 ≤ x j p :=
  hx.1 j p

theorem IsThroughputFeasible.rawReqLoad_le [Finite V] {T : ThroughputMaxInstance V n}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx : T.IsThroughputFeasible x) (j : Fin n) : T.rawReqLoad x j ≤ 1 :=
  hx.2.1 j

theorem IsThroughputFeasible.rawEdgeLoad_le [Finite V] {T : ThroughputMaxInstance V n}
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx : T.IsThroughputFeasible x) (e : T.G.Edge) : T.rawEdgeLoad x e ≤ T.c e :=
  (T.isThroughputFeasible_iff x).mp hx |>.2.2 e

/-- Offline optimal throughput of raw feasible flows on `T.G`. -/
noncomputable def rawOpt [Finite V] (T : ThroughputMaxInstance V n) : ℝ :=
  sSup { r : ℝ | ∃ x, T.IsThroughputFeasible x ∧ T.totalThroughput x = r }

theorem rawOpt_def [Finite V] (T : ThroughputMaxInstance V n) :
    T.rawOpt = sSup { r : ℝ | ∃ x, T.IsThroughputFeasible x ∧ T.totalThroughput x = r } := by
  unfold rawOpt
  rfl

/-! ### Active Edges, Active Paths, and Canonical Packing LP Embedding -/

/-- Edges with strictly positive capacity `0 < c(e)`. -/
abbrev ActiveEdge (G : RoutingGraph V) (c : G.Edge → ℝ) : Type _ :=
  { e : G.Edge // 0 < c e }

/-- Simple `s`-`t` paths whose edges all have strictly positive capacity `0 < c(e)`. -/
abbrev ActivePath (G : RoutingGraph V) (c : G.Edge → ℝ) (s t : V) : Type _ :=
  { p : G.Path s t // ∀ e : G.Edge, G.memEdge e p → 0 < c e }

instance instFiniteActiveEdge [Finite V] (G : RoutingGraph V) (c : G.Edge → ℝ) :
    Finite (ActiveEdge G c) :=
  Subtype.finite

instance instFiniteActivePath [Finite V] (G : RoutingGraph V) (c : G.Edge → ℝ) (s t : V) :
    Finite (ActivePath G c s t) :=
  Subtype.finite

/-- Number of strictly positive-capacity edges in `(G, c)`. -/
noncomputable def activeEdgeCard (G : RoutingGraph V) (c : G.Edge → ℝ) : ℕ :=
  Nat.card (ActiveEdge G c)

/-- Number of active simple `st.1`-`st.2` paths in `(G, c)`. -/
noncomputable def activePathCard (G : RoutingGraph V) (c : G.Edge → ℝ)
    (st : V × V) : ℕ :=
  Nat.card (ActivePath G c st.1 st.2)

/-- Canonical `Fin` indexing of active edges depending solely on `(G, c)`. -/
noncomputable def activeEdgeEquiv [Finite V] (G : RoutingGraph V) (c : G.Edge → ℝ) :
    ActiveEdge G c ≃ Fin (activeEdgeCard G c) :=
  Finite.equivFin (ActiveEdge G c)

/-- Canonical `Fin` indexing of active paths for a pair `st`, depending solely on `(G, c, st)`. -/
noncomputable def activePathEquiv [Finite V] (G : RoutingGraph V) (c : G.Edge → ℝ)
    (st : V × V) : ActivePath G c st.1 st.2 ≃ Fin (activePathCard G c st) :=
  Finite.equivFin (ActivePath G c st.1 st.2)

/-- Active edge capacity `c(e) > 0` for indexed active edge `eIdx`. -/
noncomputable def edgeCap [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) : ℝ :=
  T.c ((activeEdgeEquiv T.G T.c).symm eIdx).1

theorem edgeCap_def [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) :
    T.edgeCap eIdx = T.c ((activeEdgeEquiv T.G T.c).symm eIdx).1 := by
  unfold edgeCap
  rfl

theorem edgeCap_congr_req [Finite V] {G : RoutingGraph V} {c : G.Edge → ℝ} {hc : ∀ e, 0 ≤ c e}
    {n₁ n₂ : ℕ} (req₁ : Fin n₁ → V × V) (req₂ : Fin n₂ → V × V)
    (eIdx : Fin (activeEdgeCard G c)) :
    ({ G := G, c := c, c_nonneg := hc, requests := req₁ } :
        ThroughputMaxInstance V n₁).edgeCap eIdx =
      ({ G := G, c := c, c_nonneg := hc, requests := req₂ } :
        ThroughputMaxInstance V n₂).edgeCap eIdx := by
  unfold edgeCap
  rfl

theorem edgeCap_pos [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) : 0 < T.edgeCap eIdx :=
  ((activeEdgeEquiv T.G T.c).symm eIdx).2

theorem edgeCap_nonneg [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) : 0 ≤ T.edgeCap eIdx :=
  le_of_lt (T.edgeCap_pos eIdx)

/-- Underlying active edge lying in the path corresponding to packed variable column `col`. -/
def memActiveEdge [Finite V] (T : ThroughputMaxInstance V n)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)))
    (eIdx : Fin (activeEdgeCard T.G T.c)) : Prop :=
  let jk := finSigmaFinEquiv.symm col
  let p := (activePathEquiv T.G T.c (T.requests jk.1)).symm jk.2
  let e := (activeEdgeEquiv T.G T.c).symm eIdx
  T.G.memEdge e.1 p.1

theorem memActiveEdge_iff [Finite V] (T : ThroughputMaxInstance V n)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)))
    (eIdx : Fin (activeEdgeCard T.G T.c)) :
    T.memActiveEdge col eIdx ↔
      T.G.memEdge ((activeEdgeEquiv T.G T.c).symm eIdx).1
        ((activePathEquiv T.G T.c (T.requests (finSigmaFinEquiv.symm col).1)).symm
          (finSigmaFinEquiv.symm col).2).1 := by
  unfold memActiveEdge
  exact Iff.rfl

theorem memActiveEdge_finSigmaFinEquiv [Finite V] (T : ThroughputMaxInstance V n)
    (j : Fin n) (k : Fin (activePathCard T.G T.c (T.requests j)))
    (eIdx : Fin (activeEdgeCard T.G T.c)) :
    T.memActiveEdge (finSigmaFinEquiv ⟨j, k⟩) eIdx ↔
      T.G.memEdge ((activeEdgeEquiv T.G T.c).symm eIdx).1
        ((activePathEquiv T.G T.c (T.requests j)).symm k).1 := by
  unfold memActiveEdge
  rw [Equiv.symm_apply_apply]

/-- Constraint matrix of online throughput maximization with `n + activeEdgeCard` rows
(`Sum.inl j` for unit request bandwidth, `Sum.inr eIdx` for positive-capacity edges) and
`∑ j, activePathCard T.G T.c (T.requests j)` columns ordered by arriving request `j`. -/
noncomputable def constraintMatrix [Finite V] (T : ThroughputMaxInstance V n) :
    Matrix (Fin (n + activeEdgeCard T.G T.c))
      (Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) ℝ :=
  have := Classical.propDecidable
  fun row col =>
    match finSumFinEquiv.symm row with
    | Sum.inl j => if (finSigmaFinEquiv.symm col).1 = j then 1 else 0
    | Sum.inr eIdx => if T.memActiveEdge col eIdx then 1 else 0

/-- Positive capacity vector: `1` for request rows and `T.edgeCap eIdx > 0` for active edges. -/
noncomputable def capacityVec [Finite V] (T : ThroughputMaxInstance V n) :
    Fin (n + activeEdgeCard T.G T.c) → ℝ :=
  fun row =>
    match finSumFinEquiv.symm row with
    | Sum.inl _ => 1
    | Sum.inr eIdx => T.edgeCap eIdx

theorem constraintMatrix_inl [Finite V] (T : ThroughputMaxInstance V n)
    (j : Fin n) (col : Fin (∑ j' : Fin n, activePathCard T.G T.c (T.requests j'))) :
    T.constraintMatrix (finSumFinEquiv (Sum.inl j)) col =
      if (finSigmaFinEquiv.symm col).1 = j then 1 else 0 := by
  dsimp only [constraintMatrix]
  rw [Equiv.symm_apply_apply]
  dsimp only
  split_ifs <;> rfl

theorem constraintMatrix_inr_eq_ite [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c))
    (col : Fin (∑ j' : Fin n, activePathCard T.G T.c (T.requests j')))
    [Decidable (T.memActiveEdge col eIdx)] :
    T.constraintMatrix (finSumFinEquiv (Sum.inr eIdx)) col =
      if T.memActiveEdge col eIdx then 1 else 0 := by
  dsimp only [constraintMatrix]
  rw [Equiv.symm_apply_apply]
  dsimp only
  split_ifs <;> simp_all

theorem capacityVec_inl [Finite V] (T : ThroughputMaxInstance V n) (j : Fin n) :
    T.capacityVec (finSumFinEquiv (Sum.inl j)) = 1 := by
  dsimp only [capacityVec]
  rw [Equiv.symm_apply_apply]

theorem capacityVec_inr [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) :
    T.capacityVec (finSumFinEquiv (Sum.inr eIdx)) = T.edgeCap eIdx := by
  dsimp only [capacityVec]
  rw [Equiv.symm_apply_apply]

theorem constraintMatrix_nonneg [Finite V] (T : ThroughputMaxInstance V n)
    (row : Fin (n + activeEdgeCard T.G T.c))
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) :
    0 ≤ T.constraintMatrix row col := by
  classical
  dsimp [constraintMatrix]
  cases finSumFinEquiv.symm row with
  | inl j => dsimp only; split_ifs <;> norm_num
  | inr eIdx => dsimp only; split_ifs <;> norm_num

theorem capacityVec_pos [Finite V] (T : ThroughputMaxInstance V n)
    (row : Fin (n + activeEdgeCard T.G T.c)) : 0 < T.capacityVec row := by
  dsimp [capacityVec]
  cases finSumFinEquiv.symm row with
  | inl _ => exact zero_lt_one
  | inr eIdx => exact T.edgeCap_pos eIdx

/-- Canonical embedding of `T : ThroughputMaxInstance V n` as a `PackingProblem`. -/
noncomputable def toPackingProblem [Finite V] (T : ThroughputMaxInstance V n) :
    PackingProblem (n + activeEdgeCard T.G T.c)
      (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) :=
  packingLPProblem T.constraintMatrix T.capacityVec T.constraintMatrix_nonneg T.capacityVec_pos

@[simp]
theorem toPackingProblem_A [Finite V] (T : ThroughputMaxInstance V n) :
    T.toPackingProblem.A = T.constraintMatrix := by
  unfold toPackingProblem
  exact packingLPProblem_A _ _ _ _

@[simp]
theorem toPackingProblem_b [Finite V] (T : ThroughputMaxInstance V n) :
    T.toPackingProblem.b = T.capacityVec := by
  unfold toPackingProblem
  exact packingLPProblem_b _ _ _ _

@[simp]
theorem toPackingProblem_f [Finite V] (T : ThroughputMaxInstance V n) :
    T.toPackingProblem.f =
      linearPackingObj (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) := by
  unfold toPackingProblem
  exact packingLPProblem_f _ _ _ _

theorem hasPositiveColEntry_constraintMatrix [Finite V] (T : ThroughputMaxInstance V n) :
    HasPositiveColEntry T.constraintMatrix := by
  rw [hasPositiveColEntry_def]
  intro col
  refine ⟨finSumFinEquiv (Sum.inl (finSigmaFinEquiv.symm col).1), ?_⟩
  simp [constraintMatrix]

/-- Total active flow allocated to request `j`. -/
noncomputable def reqLoad (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) (j : Fin n) : ℝ :=
  ∑ k : Fin (activePathCard T.G T.c (T.requests j)), x (finSigmaFinEquiv ⟨j, k⟩)

theorem reqLoad_def (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) (j : Fin n) :
    T.reqLoad x j =
      ∑ k : Fin (activePathCard T.G T.c (T.requests j)), x (finSigmaFinEquiv ⟨j, k⟩) := by
  unfold reqLoad
  rfl

/-- Total active flow routed across indexed active edge `eIdx`. -/
noncomputable def edgeLoad [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (eIdx : Fin (activeEdgeCard T.G T.c)) : ℝ :=
  have := Classical.propDecidable
  ∑ col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)),
    if T.memActiveEdge col eIdx then x col else 0

theorem edgeLoad_eq_sum [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (eIdx : Fin (activeEdgeCard T.G T.c))
    [∀ col, Decidable (T.memActiveEdge col eIdx)] :
    T.edgeLoad x eIdx =
      ∑ col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)),
        if T.memActiveEdge col eIdx then x col else 0 := by
  unfold edgeLoad
  refine sum_congr rfl fun col _ => ?_
  split_ifs <;> simp_all

theorem reqLoad_eq_sum_univ (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) (j : Fin n) :
    T.reqLoad x j =
      ∑ col : Fin (∑ j' : Fin n, activePathCard T.G T.c (T.requests j')),
        if (finSigmaFinEquiv.symm col).1 = j then x col else 0 := by
  unfold reqLoad
  symm
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  simp only [Equiv.symm_apply_apply]
  have hinner : ∀ j' : Fin n,
      (∑ k : Fin (activePathCard T.G T.c (T.requests j')),
        if j' = j then x (finSigmaFinEquiv ⟨j', k⟩) else 0) =
      if j' = j then
        ∑ k : Fin (activePathCard T.G T.c (T.requests j')), x (finSigmaFinEquiv ⟨j', k⟩)
      else 0 := by
    intro j'
    split_ifs <;> simp
  simp_rw [hinner]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]

theorem mulVec_constraintMatrix_inl [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) (j : Fin n) :
    (T.constraintMatrix *ᵥ x) (finSumFinEquiv (Sum.inl j)) = T.reqLoad x j := by
  classical
  rw [T.reqLoad_eq_sum_univ]
  change (∑ col : _, T.constraintMatrix (finSumFinEquiv (Sum.inl j)) col * x col) = _
  refine sum_congr rfl fun col _ => ?_
  dsimp only [constraintMatrix]
  rw [Equiv.symm_apply_apply]
  dsimp only
  split_ifs <;> ring

theorem mulVec_constraintMatrix_inr [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (eIdx : Fin (activeEdgeCard T.G T.c)) :
    (T.constraintMatrix *ᵥ x) (finSumFinEquiv (Sum.inr eIdx)) = T.edgeLoad x eIdx := by
  classical
  unfold edgeLoad
  change (∑ col : _, T.constraintMatrix (finSumFinEquiv (Sum.inr eIdx)) col * x col) = _
  refine sum_congr rfl fun col _ => ?_
  dsimp only [constraintMatrix]
  rw [Equiv.symm_apply_apply]
  dsimp only
  split_ifs <;> ring

theorem isVFeasible_toPackingProblem_iff [Finite V] (T : ThroughputMaxInstance V n)
    (β : ℝ) (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) :
    T.toPackingProblem.IsVFeasible β x ↔
      0 ≤ x ∧
        (∀ j : Fin n, T.reqLoad x j ≤ β) ∧
        (∀ eIdx : Fin (activeEdgeCard T.G T.c), T.edgeLoad x eIdx ≤ β * T.edgeCap eIdx) := by
  rw [PackingProblem.isVFeasible_iff, toPackingProblem_A, toPackingProblem_b]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun j => ?_, fun eIdx => ?_⟩, ?_⟩
  · have hj := h (finSumFinEquiv (Sum.inl j))
    rw [T.mulVec_constraintMatrix_inl] at hj
    simpa [capacityVec] using hj
  · have he := h (finSumFinEquiv (Sum.inr eIdx))
    rw [T.mulVec_constraintMatrix_inr] at he
    simpa [capacityVec] using he
  · rintro ⟨hreq, hedge⟩ row
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row
    cases s with
    | inl j =>
      rw [T.mulVec_constraintMatrix_inl]
      simpa [capacityVec] using hreq j
    | inr eIdx =>
      rw [T.mulVec_constraintMatrix_inr]
      simpa [capacityVec] using hedge eIdx

theorem isFeasible_toPackingProblem_iff [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) :
    T.toPackingProblem.IsFeasible x ↔
      0 ≤ x ∧
        (∀ j : Fin n, T.reqLoad x j ≤ 1) ∧
        (∀ eIdx : Fin (activeEdgeCard T.G T.c), T.edgeLoad x eIdx ≤ T.edgeCap eIdx) := by
  rw [PackingProblem.isFeasible_def, T.isVFeasible_toPackingProblem_iff 1 x]
  simp only [one_mul]

/-! ### Exact Correspondence Between Raw Graph Flows and Active Packing LP Vectors -/

/-- Extend a packed active-path vector `x` by `0` on inactive paths (paths containing a
zero-capacity edge) to a raw graph flow on all simple `s_j`-`t_j` paths. -/
noncomputable def extendActiveFlow [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (j : Fin n) (p : T.G.Path (T.requests j).1 (T.requests j).2) : ℝ :=
  have := Classical.propDecidable
  if hp : ∀ e, T.G.memEdge e p → 0 < T.c e then
    x (finSigmaFinEquiv ⟨j, activePathEquiv T.G T.c (T.requests j) ⟨p, hp⟩⟩)
  else 0

/-- Restrict a raw graph flow `y` to the active-path variables indexed in `T.toPackingProblem`. -/
noncomputable def restrictActiveFlow [Finite V] (T : ThroughputMaxInstance V n)
    (y : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) : ℝ :=
  let jk := finSigmaFinEquiv.symm col
  let p := (activePathEquiv T.G T.c (T.requests jk.1)).symm jk.2
  y jk.1 p.1

theorem extendActiveFlow_of_active [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (j : Fin n) (p : T.G.Path (T.requests j).1 (T.requests j).2)
    (hp : ∀ e, T.G.memEdge e p → 0 < T.c e) :
    T.extendActiveFlow x j p =
      x (finSigmaFinEquiv ⟨j, activePathEquiv T.G T.c (T.requests j) ⟨p, hp⟩⟩) := by
  unfold extendActiveFlow
  dsimp only
  split_ifs
  rfl

theorem extendActiveFlow_of_not_active [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (j : Fin n) (p : T.G.Path (T.requests j).1 (T.requests j).2)
    (hp : ¬ ∀ e, T.G.memEdge e p → 0 < T.c e) :
    T.extendActiveFlow x j p = 0 := by
  unfold extendActiveFlow
  dsimp only
  split_ifs
  rfl

theorem restrictActiveFlow_apply [Finite V] (T : ThroughputMaxInstance V n)
    (y : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) :
    T.restrictActiveFlow y col =
      y (finSigmaFinEquiv.symm col).1
        ((activePathEquiv T.G T.c (T.requests (finSigmaFinEquiv.symm col).1)).symm
          (finSigmaFinEquiv.symm col).2).1 := by
  unfold restrictActiveFlow
  rfl

theorem restrictActiveFlow_nonneg [Finite V] (T : ThroughputMaxInstance V n)
    {y : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hy : ∀ j p, 0 ≤ y j p) : 0 ≤ T.restrictActiveFlow y := fun _ => hy _ _

/-! ### Unconditional Constructive Buchbinder–Naor Primal-Dual Routing Algorithm -/

/-- Exponential dual weight on active edge `eIdx` with cumulative load `L`:
`y_e(L) = (exp(L / (2 c(e))) - 1) / (|E_act| * c(e))` (or `0` when `|E_act| = 0`). -/
noncomputable def throughputEdgeDual [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) (L : ℝ) : ℝ :=
  (Real.exp (L / (2 * T.edgeCap eIdx)) - 1) /
    (((activeEdgeCard T.G T.c : ℕ) : ℝ) * T.edgeCap eIdx)

@[simp, grind =]
theorem throughputEdgeDual_zero [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) :
    T.throughputEdgeDual eIdx 0 = 0 := by
  simp [throughputEdgeDual]

theorem throughputEdgeDual_def [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) (L : ℝ) :
    T.throughputEdgeDual eIdx L =
      (Real.exp (L / (2 * T.edgeCap eIdx)) - 1) /
        (((activeEdgeCard T.G T.c : ℕ) : ℝ) * T.edgeCap eIdx) := by
  unfold throughputEdgeDual
  rfl

theorem throughputEdgeDual_congr_req [Finite V] {G : RoutingGraph V} {c : G.Edge → ℝ}
    {hc : ∀ e, 0 ≤ c e} {n₁ n₂ : ℕ} (req₁ : Fin n₁ → V × V) (req₂ : Fin n₂ → V × V)
    (eIdx : Fin (activeEdgeCard G c)) (L : ℝ) :
    ({ G := G, c := c, c_nonneg := hc, requests := req₁ } :
        ThroughputMaxInstance V n₁).throughputEdgeDual eIdx L =
      ({ G := G, c := c, c_nonneg := hc, requests := req₂ } :
        ThroughputMaxInstance V n₂).throughputEdgeDual eIdx L := by
  unfold throughputEdgeDual edgeCap
  rfl

theorem throughputEdgeDual_nonneg [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ T.throughputEdgeDual eIdx L := by
  unfold throughputEdgeDual
  have h1 : 0 ≤ L / (2 * T.edgeCap eIdx) :=
    div_nonneg hL (mul_nonneg zero_le_two (T.edgeCap_nonneg eIdx))
  have h2 : 1 ≤ Real.exp (L / (2 * T.edgeCap eIdx)) := Real.one_le_exp h1
  exact div_nonneg (sub_nonneg.mpr h2)
    (mul_nonneg (Nat.cast_nonneg _) (T.edgeCap_nonneg eIdx))

theorem throughputEdgeDual_mono [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    T.throughputEdgeDual eIdx L₁ ≤ T.throughputEdgeDual eIdx L₂ := by
  unfold throughputEdgeDual
  have hce : 0 ≤ 2 * T.edgeCap eIdx := mul_nonneg zero_le_two (T.edgeCap_nonneg eIdx)
  have hdiv : L₁ / (2 * T.edgeCap eIdx) ≤ L₂ / (2 * T.edgeCap eIdx) :=
    div_le_div_of_nonneg_right hL hce
  have hexp :
      Real.exp (L₁ / (2 * T.edgeCap eIdx)) - 1 ≤ Real.exp (L₂ / (2 * T.edgeCap eIdx)) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr hdiv) 1
  exact div_le_div_of_nonneg_right hexp
    (mul_nonneg (Nat.cast_nonneg _) (T.edgeCap_nonneg eIdx))

/-- Dual cost `sum_{e in P} c(e) * y_e(L_e + t)` of routing additional flow `t` along column
`col` when active edge loads are `L`. -/
noncomputable def throughputPathDualCost [Finite V] (T : ThroughputMaxInstance V n)
    (L : Fin (activeEdgeCard T.G T.c) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) (t : ℝ) : ℝ :=
  have := Classical.propDecidable
  ∑ eIdx ∈ univ.filter (fun eIdx => T.memActiveEdge col eIdx),
    T.edgeCap eIdx * T.throughputEdgeDual eIdx (L eIdx + t)

theorem throughputPathDualCost_eq_sum [Finite V] (T : ThroughputMaxInstance V n)
    (L : Fin (activeEdgeCard T.G T.c) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) (t : ℝ)
    [DecidablePred (fun eIdx => T.memActiveEdge col eIdx)] :
    T.throughputPathDualCost L col t =
      ∑ eIdx ∈ univ.filter (fun eIdx => T.memActiveEdge col eIdx),
        T.edgeCap eIdx * T.throughputEdgeDual eIdx (L eIdx + t) := by
  unfold throughputPathDualCost
  refine sum_congr ?_ fun _ _ => rfl
  ext eIdx
  simp only [mem_filter, mem_univ, true_and]

private theorem continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem continuous_throughputPathDualCost [Finite V] (T : ThroughputMaxInstance V n)
    (L : Fin (activeEdgeCard T.G T.c) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) :
    Continuous (T.throughputPathDualCost L col) := by
  classical
  unfold throughputPathDualCost throughputEdgeDual
  refine continuous_sum_finset _ _ fun eIdx _ => ?_
  refine continuous_const.mul (Continuous.div_const ?_ _)
  refine (Real.continuous_exp.comp ?_).sub continuous_const
  exact (continuous_const.add continuous_id).div_const _

theorem exists_throughputPathDualCost_eq_one [Finite V] (T : ThroughputMaxInstance V n)
    (L : Fin (activeEdgeCard T.G T.c) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)))
    {R : ℝ} (hR : 0 ≤ R)
    (h0 : T.throughputPathDualCost L col 0 ≤ 1)
    (h1 : 1 ≤ T.throughputPathDualCost L col R) :
    ∃ t, (0 ≤ t ∧ t ≤ R) ∧ T.throughputPathDualCost L col t = 1 := by
  have hmem :
      (1 : ℝ) ∈ Set.Icc (T.throughputPathDualCost L col 0) (T.throughputPathDualCost L col R) :=
    ⟨h0, h1⟩
  exact intermediate_value_Icc hR (T.continuous_throughputPathDualCost L col).continuousOn hmem

/-- Single-step flow allocation for column `col` in the constructive Buchbinder–Naor algorithm. -/
noncomputable def bnStepAlloc [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) : ℝ :=
  have := Classical.propDecidable
  let R := 1 - T.reqLoad x (finSigmaFinEquiv.symm col).1
  let g := T.throughputPathDualCost (T.edgeLoad x) col
  if h : 0 < R ∧ g 0 < 1 then
    if _hR : g R ≤ 1 then R
    else
      Classical.choose (T.exists_throughputPathDualCost_eq_one (T.edgeLoad x) col
        (le_of_lt h.1) (le_of_lt h.2) (le_of_not_ge _hR))
  else 0

theorem bnStepAlloc_def [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) :
    T.bnStepAlloc x col =
      have := Classical.propDecidable
      let R := 1 - T.reqLoad x (finSigmaFinEquiv.symm col).1
      let g := T.throughputPathDualCost (T.edgeLoad x) col
      if h : 0 < R ∧ g 0 < 1 then
        if _hR : g R ≤ 1 then R
        else
          Classical.choose (T.exists_throughputPathDualCost_eq_one (T.edgeLoad x) col
            (le_of_lt h.1) (le_of_lt h.2) (le_of_not_ge _hR))
      else 0 := by
  unfold bnStepAlloc
  rfl

theorem bnStepAlloc_spec [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)))
    (hR_nonneg : 0 ≤ 1 - T.reqLoad x (finSigmaFinEquiv.symm col).1) :
    let R := 1 - T.reqLoad x (finSigmaFinEquiv.symm col).1
    let g := T.throughputPathDualCost (T.edgeLoad x) col
    let t := T.bnStepAlloc x col
    (0 ≤ t ∧ t ≤ R) ∧ (0 < t → g t ≤ 1) ∧ (t = R ∨ 1 ≤ g t) := by
  classical
  dsimp only [bnStepAlloc]
  split_ifs with h hR
  · exact ⟨⟨le_of_lt h.1, le_rfl⟩, fun _ => hR, Or.inl rfl⟩
  · have hspec := Classical.choose_spec
      (T.exists_throughputPathDualCost_eq_one (T.edgeLoad x) col
        (le_of_lt h.1) (le_of_lt h.2) (le_of_not_ge hR))
    exact ⟨hspec.1, fun _ => le_of_eq hspec.2, Or.inr (le_of_eq hspec.2.symm)⟩
  · refine ⟨⟨le_rfl, hR_nonneg⟩, fun hlt => (lt_irrefl (0 : ℝ) hlt).elim, ?_⟩
    by_cases hR0 : 0 < 1 - T.reqLoad x (finSigmaFinEquiv.symm col).1
    · exact Or.inr (le_of_not_gt fun hg => h ⟨hR0, hg⟩)
    · exact Or.inl (le_antisymm (le_of_not_gt hR0) hR_nonneg).symm

/-- Sequential prefix state of the Buchbinder–Naor throughput algorithm after processing the first
`s` active-path columns. -/
noncomputable def bnPrefixSol [Finite V] (T : ThroughputMaxInstance V n) :
    ℕ → (Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
  | 0 => 0
  | s + 1 =>
    if h : s < ∑ j : Fin n, activePathCard T.G T.c (T.requests j) then
      let col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) := ⟨s, h⟩
      Function.update (T.bnPrefixSol s) col (T.bnStepAlloc (T.bnPrefixSol s) col)
    else
      T.bnPrefixSol s

/-- Constructive Buchbinder–Naor online primal-dual solution on `T.toPackingProblem`. -/
noncomputable def bnThroughputSol [Finite V] (T : ThroughputMaxInstance V n) :
    Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ :=
  T.bnPrefixSol (∑ j : Fin n, activePathCard T.G T.c (T.requests j))

/-- Raw graph-flow lift of `T.bnThroughputSol`, extended by `0` on zero-capacity paths. -/
noncomputable def bnThroughputRawSol [Finite V] (T : ThroughputMaxInstance V n) :
    ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ :=
  T.extendActiveFlow T.bnThroughputSol

theorem bnPrefixSol_zero [Finite V] (T : ThroughputMaxInstance V n) :
    T.bnPrefixSol 0 = 0 := by
  unfold bnPrefixSol
  rfl

theorem bnPrefixSol_succ_of_lt [Finite V] (T : ThroughputMaxInstance V n) {s : ℕ}
    (hs : s < ∑ j : Fin n, activePathCard T.G T.c (T.requests j)) :
    T.bnPrefixSol (s + 1) =
      Function.update (T.bnPrefixSol s) ⟨s, hs⟩ (T.bnStepAlloc (T.bnPrefixSol s) ⟨s, hs⟩) := by
  dsimp only [bnPrefixSol]
  simp only [hs, ↓reduceDIte]

theorem bnPrefixSol_succ_of_not_lt [Finite V] (T : ThroughputMaxInstance V n) {s : ℕ}
    (hs : ¬ s < ∑ j : Fin n, activePathCard T.G T.c (T.requests j)) :
    T.bnPrefixSol (s + 1) = T.bnPrefixSol s := by
  dsimp only [bnPrefixSol]
  simp only [hs, ↓reduceDIte]

theorem bnThroughputSol_def [Finite V] (T : ThroughputMaxInstance V n) :
    T.bnThroughputSol = T.bnPrefixSol (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) := by
  unfold bnThroughputSol
  rfl

theorem bnThroughputRawSol_apply [Finite V] (T : ThroughputMaxInstance V n)
    (j : Fin n) (p : T.G.Path (T.requests j).1 (T.requests j).2) :
    T.bnThroughputRawSol j p = T.extendActiveFlow T.bnThroughputSol j p := by
  unfold bnThroughputRawSol
  rfl

private theorem sum_mul_update_of_eq_zero {N : ℕ} (f x : Fin N → ℝ) (col : Fin N) (t : ℝ)
    (hx : x col = 0) :
    (∑ c : Fin N, f c * Function.update x col t c) = (∑ c : Fin N, f c * x c) + f col * t := by
  rw [← add_sum_erase univ _ (mem_univ col),
    ← add_sum_erase univ (fun c => f c * x c) (mem_univ col)]
  simp only [Function.update_self, hx, mul_zero, zero_add]
  have hcongr :
      (∑ c ∈ univ.erase col, f c * Function.update x col t c) =
        ∑ c ∈ univ.erase col, f c * x c :=
    sum_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
  rw [hcongr, add_comm]

private theorem reqLoad_update_of_eq_zero (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) (t : ℝ)
    (hx : x col = 0) (j' : Fin n) :
    T.reqLoad (Function.update x col t) j' =
      T.reqLoad x j' + if (finSigmaFinEquiv.symm col).1 = j' then t else 0 := by
  simp only [reqLoad_eq_sum_univ]
  have h := sum_mul_update_of_eq_zero
    (fun c => if (finSigmaFinEquiv.symm c).1 = j' then (1 : ℝ) else 0) x col t hx
  simpa only [ite_mul, one_mul, zero_mul] using h

private theorem edgeLoad_update_of_eq_zero [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))) (t : ℝ)
    (hx : x col = 0) (eIdx : Fin (activeEdgeCard T.G T.c)) :
    T.edgeLoad (Function.update x col t) eIdx =
      T.edgeLoad x eIdx + @ite ℝ (T.memActiveEdge col eIdx) (Classical.propDecidable _) t 0 := by
  classical
  unfold edgeLoad
  have h := sum_mul_update_of_eq_zero
    (fun c => if T.memActiveEdge c eIdx then (1 : ℝ) else 0) x col t hx
  simpa only [ite_mul, one_mul, zero_mul] using h

private theorem linearPackingObj_update_of_eq_zero {N : ℕ}
    (x : Fin N → ℝ) (col : Fin N) (t : ℝ) (hx : x col = 0) :
    linearPackingObj N (Function.update x col t) = linearPackingObj N x + t := by
  rw [linearPackingObj_apply, linearPackingObj_apply]
  have h := sum_mul_update_of_eq_zero (fun _ : Fin N => (1 : ℝ)) x col t hx
  simpa only [one_mul] using h

private theorem throughputEdgeDual_increment_le [Finite V] (T : ThroughputMaxInstance V n)
    (hE : 0 < activeEdgeCard T.G T.c) (eIdx : Fin (activeEdgeCard T.G T.c)) (L t : ℝ) :
    T.edgeCap eIdx * (T.edgeCap eIdx * T.throughputEdgeDual eIdx (L + t)) -
        T.edgeCap eIdx * (T.edgeCap eIdx * T.throughputEdgeDual eIdx L) ≤
      (t / 2) * (T.edgeCap eIdx * T.throughputEdgeDual eIdx (L + t)) +
        t / (2 * ((activeEdgeCard T.G T.c : ℕ) : ℝ)) := by
  have hce : 0 < T.edgeCap eIdx := T.edgeCap_pos eIdx
  have hce_ne : T.edgeCap eIdx ≠ 0 := ne_of_gt hce
  have hE_pos : 0 < ((activeEdgeCard T.G T.c : ℕ) : ℝ) := Nat.cast_pos.mpr hE
  have hE_ne : ((activeEdgeCard T.G T.c : ℕ) : ℝ) ≠ 0 := ne_of_gt hE_pos
  let u : ℝ := L / (2 * T.edgeCap eIdx)
  let v : ℝ := t / (2 * T.edgeCap eIdx)
  have hexp_bound : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
  have hprod : Real.exp (u + v) * Real.exp (-v) = Real.exp u := by
    rw [← Real.exp_add, add_neg_cancel_right]
  have hexp_diff : Real.exp (u + v) - Real.exp u ≤ v * Real.exp (u + v) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_bound (le_of_lt (Real.exp_pos (u + v)))
    calc
      Real.exp (u + v) - Real.exp u
        = Real.exp (u + v) * (1 - Real.exp (-v)) := by rw [mul_sub, mul_one, hprod]
      _ ≤ Real.exp (u + v) * v := hmul
      _ = v * Real.exp (u + v) := mul_comm _ _
  have hdiv_add : (L + t) / (2 * T.edgeCap eIdx) = u + v := add_div L t (2 * T.edgeCap eIdx)
  have hLHS :
      T.edgeCap eIdx * (T.edgeCap eIdx * T.throughputEdgeDual eIdx (L + t)) -
          T.edgeCap eIdx * (T.edgeCap eIdx * T.throughputEdgeDual eIdx L) =
        T.edgeCap eIdx * ((Real.exp (u + v) - Real.exp u) /
          ((activeEdgeCard T.G T.c : ℕ) : ℝ)) := by
    unfold throughputEdgeDual
    rw [hdiv_add]
    change T.edgeCap eIdx * (T.edgeCap eIdx * ((Real.exp (u + v) - 1) /
        (((activeEdgeCard T.G T.c : ℕ) : ℝ) * T.edgeCap eIdx))) -
      T.edgeCap eIdx * (T.edgeCap eIdx * ((Real.exp u - 1) /
        (((activeEdgeCard T.G T.c : ℕ) : ℝ) * T.edgeCap eIdx))) = _
    field_simp
    ring
  have hRHS :
      (t / 2) * (T.edgeCap eIdx * T.throughputEdgeDual eIdx (L + t)) +
          t / (2 * ((activeEdgeCard T.G T.c : ℕ) : ℝ)) =
        T.edgeCap eIdx * ((v * Real.exp (u + v)) / ((activeEdgeCard T.G T.c : ℕ) : ℝ)) := by
    unfold throughputEdgeDual
    rw [hdiv_add]
    dsimp [v]
    field_simp
    ring
  rw [hLHS, hRHS]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hce)
  exact div_le_div_of_nonneg_right hexp_diff (le_of_lt hE_pos)

theorem bnPrefixSol_invariant [Finite V] (T : ThroughputMaxInstance V n) (s : ℕ) :
    (∀ col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)),
      s ≤ col.val → T.bnPrefixSol s col = 0) ∧
    (0 ≤ T.bnPrefixSol s) ∧
    (∀ j : Fin n, T.reqLoad (T.bnPrefixSol s) j ≤ 1) ∧
    (∀ eIdx : Fin (activeEdgeCard T.G T.c),
      T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad (T.bnPrefixSol s) eIdx) ≤ 1) ∧
    ((∑ eIdx : Fin (activeEdgeCard T.G T.c),
      T.edgeCap eIdx *
        (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad (T.bnPrefixSol s) eIdx))) ≤
      linearPackingObj (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) (T.bnPrefixSol s)) ∧
    (∀ col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)), col.val < s →
      T.reqLoad (T.bnPrefixSol s) (finSigmaFinEquiv.symm col).1 = 1 ∨
        1 ≤ T.throughputPathDualCost (T.edgeLoad (T.bnPrefixSol s)) col 0) := by
  classical
  induction s with
  | zero =>
    have hreq0 : ∀ j : Fin n, T.reqLoad 0 j = 0 := fun _ => sum_eq_zero fun _ _ => rfl
    have hedge0 : ∀ eIdx : Fin (activeEdgeCard T.G T.c), T.edgeLoad 0 eIdx = 0 := fun _ =>
      sum_eq_zero fun _ _ => by simp
    refine ⟨fun _ _ => rfl, le_refl 0, fun j => by rw [bnPrefixSol, hreq0 j]; exact zero_le_one,
      fun eIdx => by
        rw [bnPrefixSol, hedge0 eIdx, throughputEdgeDual_zero, mul_zero]; exact zero_le_one,
      by simp only [bnPrefixSol, hedge0, throughputEdgeDual_zero, mul_zero, sum_const_zero,
        linearPackingObj_zero, le_refl],
      fun col hlt => (Nat.not_lt_zero col.val hlt).elim⟩
  | succ s ih =>
    rcases ih with ⟨hzero, hnonneg, hreq, hedge_dual, hpot, hdual⟩
    by_cases hs : s < ∑ j : Fin n, activePathCard T.G T.c (T.requests j)
    · let col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) := ⟨s, hs⟩
      let xPrev := T.bnPrefixSol s
      let t := T.bnStepAlloc xPrev col
      let xNext := Function.update xPrev col t
      have hxNext_eq : T.bnPrefixSol (s + 1) = xNext := by
        simp [bnPrefixSol, hs, col, xPrev, t, xNext]
      rw [hxNext_eq]
      have hxPrev_col : xPrev col = 0 := hzero col (le_refl s)
      have hR_nonneg : 0 ≤ 1 - T.reqLoad xPrev (finSigmaFinEquiv.symm col).1 :=
        sub_nonneg.mpr (hreq _)
      obtain ⟨⟨ht0, htR⟩, hgt_le, hsat⟩ := T.bnStepAlloc_spec xPrev col hR_nonneg
      have hreq_next : ∀ j' : Fin n,
          T.reqLoad xNext j' =
            T.reqLoad xPrev j' + if (finSigmaFinEquiv.symm col).1 = j' then t else 0 :=
        T.reqLoad_update_of_eq_zero xPrev col t hxPrev_col
      have hedge_next : ∀ eIdx : Fin (activeEdgeCard T.G T.c),
          T.edgeLoad xNext eIdx =
            T.edgeLoad xPrev eIdx + if T.memActiveEdge col eIdx then t else 0 :=
        fun eIdx => by
          simpa using T.edgeLoad_update_of_eq_zero xPrev col t hxPrev_col eIdx
      have hedge_Prev_nonneg : ∀ eIdx, 0 ≤ T.edgeLoad xPrev eIdx := fun _ =>
        sum_nonneg fun c _ => by split_ifs; exacts [hnonneg c, le_refl 0]
      have hzero_next : ∀ c : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)),
          s + 1 ≤ c.val → xNext c = 0 := by
        intro c hc
        have hne : c ≠ col := fun h => by
          subst h; exact Nat.not_le_of_gt (Nat.lt_succ_self s) hc
        dsimp only [xNext]
        rw [Function.update_of_ne hne]
        exact hzero c (Nat.le_of_succ_le hc)
      have hnonneg_next : 0 ≤ xNext := by
        intro c; change 0 ≤ xNext c; dsimp only [xNext]
        by_cases hc : c = col
        · subst hc; simpa using ht0
        · rw [Function.update_of_ne hc]; exact hnonneg c
      have hreq_le_next : ∀ j' : Fin n, T.reqLoad xNext j' ≤ 1 := by
        intro j'; rw [hreq_next j']
        split_ifs with hj'
        · subst hj'; linarith
        · linarith [hreq j']
      have hedge_dual_next :
          ∀ eIdx, T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xNext eIdx) ≤ 1 := by
        intro eIdx; rw [hedge_next eIdx]
        split_ifs with he
        · rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
          · change 0 = t at ht_zero
            rw [← ht_zero, add_zero]; exact hedge_dual eIdx
          · refine (single_le_sum
              (f := fun e' =>
                T.edgeCap e' * T.throughputEdgeDual e' (T.edgeLoad xPrev e' + t))
              (fun e' _ => mul_nonneg (T.edgeCap_nonneg e')
                (T.throughputEdgeDual_nonneg e' (add_nonneg (hedge_Prev_nonneg e')
                  (le_of_lt ht_pos))))
              (mem_filter.mpr ⟨mem_univ eIdx, he⟩)).trans (hgt_le ht_pos)
        · rw [add_zero]; exact hedge_dual eIdx
      have hpot_next :
          (∑ eIdx : Fin (activeEdgeCard T.G T.c),
            T.edgeCap eIdx *
              (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xNext eIdx))) ≤
            linearPackingObj (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) xNext := by
        by_cases hE : 0 < activeEdgeCard T.G T.c
        · rw [linearPackingObj_update_of_eq_zero xPrev col t hxPrev_col]
          let S := univ.filter (fun eIdx : Fin (activeEdgeCard T.G T.c) => T.memActiveEdge col eIdx)
          have hdiff_le :
              (∑ eIdx : Fin (activeEdgeCard T.G T.c),
                (T.edgeCap eIdx *
                    (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xNext eIdx)) -
                  T.edgeCap eIdx *
                    (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xPrev eIdx)))) ≤ t := by
            have hfilter :
                (∑ eIdx : Fin (activeEdgeCard T.G T.c),
                  (T.edgeCap eIdx *
                      (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xNext eIdx)) -
                    T.edgeCap eIdx *
                      (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xPrev eIdx)))) =
                ∑ eIdx ∈ S,
                  (T.edgeCap eIdx *
                      (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xPrev eIdx + t)) -
                    T.edgeCap eIdx *
                      (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xPrev eIdx))) := by
              rw [← sum_subset (subset_univ S)]
              · refine sum_congr rfl fun eIdx he => ?_
                have hmem : T.memActiveEdge col eIdx := (mem_filter.mp he).2
                have hedge_e := hedge_next eIdx
                simp only [hmem, ↓reduceIte] at hedge_e; rw [hedge_e]
              · intro eIdx _ he
                have hmem : ¬ T.memActiveEdge col eIdx := fun h =>
                  he (mem_filter.mpr ⟨mem_univ _, h⟩)
                have hedge_e := hedge_next eIdx
                simp only [hmem, ↓reduceIte, add_zero] at hedge_e; rw [hedge_e, sub_self]
            rw [hfilter]
            have hstep_sum :
                (∑ eIdx ∈ S,
                  (T.edgeCap eIdx *
                      (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xPrev eIdx + t)) -
                    T.edgeCap eIdx *
                      (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xPrev eIdx)))) ≤
                ∑ eIdx ∈ S,
                  ((t / 2) *
                      (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad xPrev eIdx + t)) +
                    t / (2 * ((activeEdgeCard T.G T.c : ℕ) : ℝ))) :=
              sum_le_sum fun eIdx _ =>
                T.throughputEdgeDual_increment_le hE eIdx (T.edgeLoad xPrev eIdx) t
            rw [sum_add_distrib, ← mul_sum] at hstep_sum
            change _ ≤ (t / 2) * T.throughputPathDualCost (T.edgeLoad xPrev) col t +
              ∑ _e ∈ S, (t / (2 * ((activeEdgeCard T.G T.c : ℕ) : ℝ))) at hstep_sum
            have hpart1 :
                (t / 2) * T.throughputPathDualCost (T.edgeLoad xPrev) col t ≤ t / 2 := by
              rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
              · change 0 = t at ht_zero; rw [← ht_zero]; simp
              · have hgt1 := hgt_le ht_pos; have ht_pos' : 0 < t := ht_pos; nlinarith
            have hcard_nat : S.card ≤ activeEdgeCard T.G T.c :=
              S.card_le_univ.trans_eq (Fintype.card_fin _)
            have hcard : (S.card : ℝ) ≤ (activeEdgeCard T.G T.c : ℝ) := by exact_mod_cast hcard_nat
            have hE_pos : 0 < (activeEdgeCard T.G T.c : ℝ) := Nat.cast_pos.mpr hE
            have hpart2 :
                (∑ _e ∈ S, (t / (2 * ((activeEdgeCard T.G T.c : ℕ) : ℝ)))) ≤ t / 2 := by
              rw [sum_const, nsmul_eq_mul]
              have hdiv : 0 ≤ t / (2 * ((activeEdgeCard T.G T.c : ℕ) : ℝ)) :=
                div_nonneg ht0 (mul_pos zero_lt_two hE_pos).le
              exact (mul_le_mul_of_nonneg_right hcard hdiv).trans_eq (by field_simp)
            linarith
          rw [sum_sub_distrib] at hdiff_le
          linarith
        · have hE0 : activeEdgeCard T.G T.c = 0 := Nat.eq_zero_of_not_pos hE
          have hempty : (univ : Finset (Fin (activeEdgeCard T.G T.c))) = ∅ := by
            ext i; exact False.elim (Nat.not_lt_zero i.val (hE0 ▸ i.isLt))
          rw [hempty, sum_empty, linearPackingObj_apply]
          exact sum_nonneg fun c _ => hnonneg_next c
      have hdual_next :
          ∀ c : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)), c.val < s + 1 →
            T.reqLoad xNext (finSigmaFinEquiv.symm c).1 = 1 ∨
              1 ≤ T.throughputPathDualCost (T.edgeLoad xNext) c 0 := by
        intro c hc
        have hreq_mono : ∀ j' : Fin n, T.reqLoad xPrev j' ≤ T.reqLoad xNext j' := by
          intro j'; rw [hreq_next j']; split_ifs <;> linarith
        have hedge_mono : ∀ eIdx, T.edgeLoad xPrev eIdx ≤ T.edgeLoad xNext eIdx := by
          intro eIdx; rw [hedge_next eIdx]; split_ifs <;> linarith
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
        · rcases hdual c hlt with hsat_req | hsat_path
          · exact Or.inl (le_antisymm (hreq_le_next _) (hsat_req ▸ hreq_mono _))
          · right
            refine hsat_path.trans
              (sum_le_sum fun eIdx _ => mul_le_mul_of_nonneg_left ?_ (T.edgeCap_nonneg eIdx))
            rw [add_zero, add_zero]
            exact T.throughputEdgeDual_mono eIdx (hedge_mono eIdx)
        · have hc_eq : c = col := Fin.ext heq; subst hc_eq
          rcases hsat with ht_eq_R | hgt1
          · left
            have hreq_jp := hreq_next (finSigmaFinEquiv.symm col).1
            simp only [↓reduceIte] at hreq_jp
            have ht_eq_R' : t = 1 - T.reqLoad xPrev (finSigmaFinEquiv.symm col).1 := ht_eq_R
            linarith
          · right
            have hcost_eq :
                T.throughputPathDualCost (T.edgeLoad xPrev) col t =
                  T.throughputPathDualCost (T.edgeLoad xNext) col 0 := by
              refine sum_congr rfl fun eIdx he => ?_
              have hmem : T.memActiveEdge col eIdx := (mem_filter.mp he).2
              have hedge_e := hedge_next eIdx
              simp only [hmem, ↓reduceIte] at hedge_e
              rw [hedge_e, add_zero]
            rwa [← hcost_eq]
      exact ⟨hzero_next, hnonneg_next, hreq_le_next, hedge_dual_next, hpot_next, hdual_next⟩
    · have hxNext_eq : T.bnPrefixSol (s + 1) = T.bnPrefixSol s := by simp [bnPrefixSol, hs]
      rw [hxNext_eq]
      refine ⟨fun c hc => hzero c (by omega), hnonneg, hreq, hedge_dual, hpot,
        fun c _ => hdual c (lt_of_lt_of_le c.isLt (not_lt.mp hs))⟩

/-- Edge-based logarithmic feasibility factor `β(E) = max(1, 2 ln(1 + E))`. -/
noncomputable def throughputBeta (E : ℕ) : ℝ :=
  max 1 (2 * Real.log (1 + (E : ℝ)))

theorem one_le_throughputBeta (E : ℕ) : 1 ≤ throughputBeta E :=
  le_max_left 1 _

theorem zero_le_throughputBeta (E : ℕ) : 0 ≤ throughputBeta E :=
  zero_le_one.trans (one_le_throughputBeta E)

/-- Vertex-count `O(log |V|)` upper bound on the feasibility violation factor of
`bnThroughputSol` for any directed or undirected graph `G` (`[Fintype V]`):
`throughputBeta (activeEdgeCard G c) <= max(1, 4 ln(1 + |V|))`. -/
theorem throughputBeta_le_vertex_log [Fintype V] (G : RoutingGraph V) (c : G.Edge → ℝ) :
    throughputBeta (activeEdgeCard G c) ≤ max 1 (4 * Real.log (1 + (Fintype.card V : ℝ))) := by
  unfold throughputBeta
  refine max_le_max_left 1 ?_
  have h1 : activeEdgeCard G c ≤ Nat.card G.Edge := Finite.card_subtype_le _
  have hEV : activeEdgeCard G c ≤ Fintype.card V ^ 2 := h1.trans (RoutingGraph.card_edge_le_sq G)
  have hEV_real : (activeEdgeCard G c : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hEV
  have hV_nonneg : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have h1E_pos : 0 < 1 + (activeEdgeCard G c : ℝ) := by positivity
  have hineq : 1 + (activeEdgeCard G c : ℝ) ≤ (1 + (Fintype.card V : ℝ)) ^ 2 := by nlinarith
  have hlog : Real.log (1 + (activeEdgeCard G c : ℝ)) ≤
      Real.log ((1 + (Fintype.card V : ℝ)) ^ 2) :=
    Real.log_le_log h1E_pos hineq
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

theorem bnThroughputSol_reqLoad_le_one [Finite V] (T : ThroughputMaxInstance V n) (j : Fin n) :
    T.reqLoad T.bnThroughputSol j ≤ 1 :=
  (T.bnPrefixSol_invariant _).2.2.1 j

theorem bnThroughputSol_edgeLoad_le [Finite V] (T : ThroughputMaxInstance V n)
    (eIdx : Fin (activeEdgeCard T.G T.c)) :
    T.edgeLoad T.bnThroughputSol eIdx ≤
      2 * Real.log (1 + (activeEdgeCard T.G T.c : ℝ)) * T.edgeCap eIdx := by
  have hE : 0 < activeEdgeCard T.G T.c := Fin.pos eIdx
  have hE_pos : 0 < (activeEdgeCard T.G T.c : ℝ) := Nat.cast_pos.mpr hE
  have hce : 0 < T.edgeCap eIdx := T.edgeCap_pos eIdx
  have hdual :
      T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad T.bnThroughputSol eIdx) ≤ 1 :=
    (T.bnPrefixSol_invariant _).2.2.2.1 eIdx
  unfold throughputEdgeDual at hdual
  have hterm :
      T.edgeCap eIdx *
          ((Real.exp (T.edgeLoad T.bnThroughputSol eIdx / (2 * T.edgeCap eIdx)) - 1) /
            ((activeEdgeCard T.G T.c : ℝ) * T.edgeCap eIdx)) =
        (Real.exp (T.edgeLoad T.bnThroughputSol eIdx / (2 * T.edgeCap eIdx)) - 1) /
          (activeEdgeCard T.G T.c : ℝ) := by
    rw [mul_div_assoc', mul_comm (activeEdgeCard T.G T.c : ℝ) (T.edgeCap eIdx),
      mul_div_mul_left _ (activeEdgeCard T.G T.c : ℝ) (ne_of_gt hce)]
  rw [hterm, div_le_iff₀ hE_pos] at hdual
  have hexp_le :
      Real.exp (T.edgeLoad T.bnThroughputSol eIdx / (2 * T.edgeCap eIdx)) ≤
        1 + (activeEdgeCard T.G T.c : ℝ) := by
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  have h2ce : 0 < 2 * T.edgeCap eIdx := by positivity
  rw [div_le_iff₀ h2ce] at hlog
  linarith

theorem bnThroughputSol_isVFeasible [Finite V] (T : ThroughputMaxInstance V n) :
    T.toPackingProblem.IsVFeasible (throughputBeta (activeEdgeCard T.G T.c)) T.bnThroughputSol := by
  rw [T.isVFeasible_toPackingProblem_iff]
  refine ⟨(T.bnPrefixSol_invariant _).2.1, fun j => ?_, fun eIdx => ?_⟩
  · exact (T.bnThroughputSol_reqLoad_le_one j).trans (le_max_left 1 _)
  · refine (T.bnThroughputSol_edgeLoad_le eIdx).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (T.edgeCap_nonneg eIdx)

theorem f_le_two_mul_f_bnThroughputSol [Finite V] (T : ThroughputMaxInstance V n)
    {xStar : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ}
    (hxStar : T.toPackingProblem.IsFeasible xStar) :
    T.toPackingProblem.f xStar ≤ 2 * T.toPackingProblem.f T.bnThroughputSol := by
  classical
  have hinv := T.bnPrefixSol_invariant (∑ j : Fin n, activePathCard T.G T.c (T.requests j))
  have hx_nonneg : 0 ≤ T.bnThroughputSol := hinv.2.1
  have hpot :
      (∑ eIdx : Fin (activeEdgeCard T.G T.c),
        T.edgeCap eIdx *
          (T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad T.bnThroughputSol eIdx))) ≤
        linearPackingObj (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) T.bnThroughputSol :=
    hinv.2.2.2.2.1
  have hdual := hinv.2.2.2.2.2
  rw [T.isFeasible_toPackingProblem_iff] at hxStar
  rcases hxStar with ⟨hxStar_nonneg, hxStar_req, hxStar_edge⟩
  let z : Fin n → ℝ := fun j => if T.reqLoad T.bnThroughputSol j = 1 then 1 else 0
  let y : Fin (activeEdgeCard T.G T.c) → ℝ := fun eIdx =>
    T.edgeCap eIdx * T.throughputEdgeDual eIdx (T.edgeLoad T.bnThroughputSol eIdx)
  have hz_nonneg : ∀ j : Fin n, 0 ≤ z j := fun j => by dsimp [z]; split_ifs <;> norm_num
  have hy_nonneg : ∀ eIdx, 0 ≤ y eIdx := fun eIdx =>
    mul_nonneg (T.edgeCap_nonneg eIdx) (T.throughputEdgeDual_nonneg eIdx
      (sum_nonneg fun c _ => by split_ifs; exacts [hx_nonneg c, le_refl 0]))
  have hdual_feas :
      ∀ col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)),
        1 ≤ z (finSigmaFinEquiv.symm col).1 +
          ∑ eIdx ∈ univ.filter (fun eIdx => T.memActiveEdge col eIdx), y eIdx := by
    intro col
    rcases hdual col col.isLt with hreq1 | hpath1
    · have hreq1' : T.reqLoad T.bnThroughputSol (finSigmaFinEquiv.symm col).1 = 1 := hreq1
      have hz1 : z (finSigmaFinEquiv.symm col).1 = 1 := by
        simp only [z, hreq1', ↓reduceIte]
      have hsum_nonneg :
          0 ≤ ∑ eIdx ∈ univ.filter (fun eIdx => T.memActiveEdge col eIdx), y eIdx :=
        sum_nonneg fun eIdx _ => hy_nonneg eIdx
      linarith
    · have hpath1' : 1 ≤ T.throughputPathDualCost (T.edgeLoad T.bnThroughputSol) col 0 := hpath1
      have hz0 : 0 ≤ z (finSigmaFinEquiv.symm col).1 := hz_nonneg _
      have hpath_eq :
          T.throughputPathDualCost (T.edgeLoad T.bnThroughputSol) col 0 =
            ∑ eIdx ∈ univ.filter (fun eIdx => T.memActiveEdge col eIdx), y eIdx := by
        unfold throughputPathDualCost
        exact sum_congr rfl fun eIdx _ => by simp [y]
      linarith
  have hz_sum_le :
      (∑ j : Fin n, z j) ≤
        linearPackingObj (∑ j : Fin n, activePathCard T.G T.c (T.requests j))
          T.bnThroughputSol := by
    have hflow_eq :
        linearPackingObj (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) T.bnThroughputSol =
          ∑ j : Fin n, T.reqLoad T.bnThroughputSol j := by
      unfold reqLoad
      rw [linearPackingObj_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    rw [hflow_eq]
    refine sum_le_sum fun j _ => ?_
    dsimp [z]
    split_ifs with h1
    · exact le_of_eq h1.symm
    · exact sum_nonneg fun k _ => hx_nonneg (finSigmaFinEquiv ⟨j, k⟩)
  have hweak :
      linearPackingObj (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) xStar ≤
        (∑ j : Fin n, z j) + ∑ eIdx : Fin (activeEdgeCard T.G T.c), T.edgeCap eIdx * y eIdx := by
    have h1 :
        linearPackingObj (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) xStar ≤
          ∑ col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)),
            xStar col * (z (finSigmaFinEquiv.symm col).1 +
              ∑ eIdx ∈ univ.filter (fun eIdx => T.memActiveEdge col eIdx), y eIdx) := by
      rw [linearPackingObj_apply]
      refine sum_le_sum fun col _ => ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hdual_feas col) (hxStar_nonneg col)
    have hsplit1 :
        (∑ col : _, xStar col * z (finSigmaFinEquiv.symm col).1) =
          ∑ j : Fin n, z j * T.reqLoad xStar j := by
      simp_rw [T.reqLoad_eq_sum_univ, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun col _ => ?_
      have hite : ∀ j : Fin n,
          z j * (if (finSigmaFinEquiv.symm col).1 = j then xStar col else 0) =
            if (finSigmaFinEquiv.symm col).1 = j then xStar col * z j else 0 := by
        intro j; split_ifs <;> ring
      simp_rw [hite]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    have hsplit2 :
        (∑ col : _, xStar col *
            ∑ eIdx ∈ univ.filter (fun eIdx => T.memActiveEdge col eIdx), y eIdx) =
          ∑ eIdx : Fin (activeEdgeCard T.G T.c), y eIdx * T.edgeLoad xStar eIdx := by
      unfold edgeLoad
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun col _ => ?_
      simp_rw [mul_ite, mul_zero, sum_filter]
      refine sum_congr rfl fun eIdx _ => ?_
      by_cases hmem : T.memActiveEdge col eIdx
      · simp [hmem, mul_comm]
      · simp [hmem]
    have hsplit :
        (∑ col : _, xStar col * (z (finSigmaFinEquiv.symm col).1 +
            ∑ eIdx ∈ univ.filter (fun eIdx => T.memActiveEdge col eIdx), y eIdx)) =
          (∑ j : Fin n, z j * T.reqLoad xStar j) +
            ∑ eIdx : Fin (activeEdgeCard T.G T.c), y eIdx * T.edgeLoad xStar eIdx := by
      simp_rw [mul_add, sum_add_distrib, hsplit1, hsplit2]
    have hreq_bound : (∑ j : Fin n, z j * T.reqLoad xStar j) ≤ ∑ j : Fin n, z j := by
      refine sum_le_sum fun j _ => ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hxStar_req j) (hz_nonneg j)
    have hedge_bound :
        (∑ eIdx : _, y eIdx * T.edgeLoad xStar eIdx) ≤ ∑ eIdx : _, T.edgeCap eIdx * y eIdx := by
      refine sum_le_sum fun eIdx _ => ?_
      rw [mul_comm (T.edgeCap eIdx) (y eIdx)]
      exact mul_le_mul_of_nonneg_left (hxStar_edge eIdx) (hy_nonneg eIdx)
    linarith
  rw [toPackingProblem_f]
  linarith

/-- Unconditional `2`-competitiveness and `throughputBeta`-feasibility (`O(log |V|)`) of the
constructive Buchbinder–Naor routing algorithm `T.bnThroughputSol`. -/
theorem bnThroughputSol_isCompetitiveFeasible [Finite V] (T : ThroughputMaxInstance V n) :
    T.toPackingProblem.IsCompetitiveFeasible
      2 (throughputBeta (activeEdgeCard T.G T.c)) T.bnThroughputSol := by
  have hpos : HasPositiveColEntry T.toPackingProblem.A := by
    rw [T.toPackingProblem_A]
    exact T.hasPositiveColEntry_constraintMatrix
  have hbdd : BddAbove (T.toPackingProblem.f '' T.toPackingProblem.feasibleSet) :=
    T.toPackingProblem.bddAbove_image_feasibleSet_of_hasPositiveColEntry hpos
  rw [T.toPackingProblem.isCompetitiveFeasible_iff_of_bddAbove hbdd two_pos
    (zero_le_throughputBeta _)]
  refine ⟨T.bnThroughputSol_isVFeasible, ?_⟩
  have hopt : T.toPackingProblem.opt ≤ 2 * T.toPackingProblem.f T.bnThroughputSol :=
    T.toPackingProblem.opt_le fun xStar hxStar => T.f_le_two_mul_f_bnThroughputSol hxStar
  exact (div_le_iff₀ two_pos).mpr (by linarith)

end ThroughputMaxInstance

end Papers.arxiv_2406_03574
