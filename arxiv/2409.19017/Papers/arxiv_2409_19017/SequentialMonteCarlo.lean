module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Cannon, Daryl DeFord, Moon Duchin,
   "Repetition effects in a Sequential Monte Carlo sampler", arXiv:2409.19017,
   https://arxiv.org/abs/2409.19017v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Probability.Filtering.MixtureCLT
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2409_19017.DescendancyDiagrams
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connected Graph Partitions, SMC Redundancy Bridge, and Weak Central Limit Theorems

This module formalizes the graph-partition state space, spanning-tree and edge-cut weights,
genealogical redundancy bridge, weak central limit theorem for Sequential Monte Carlo (SMC)
(Proposition 3.1 / McCartan–Imai Proposition 4.2), Controlled Repetition Sampler (Example 3.2 and
Proposition A.1), and a concrete $2 \times 3$ grid 3-district witness from
Cannon–DeFord–Duchin (`arXiv:2409.19017v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_19017.ConnectedGraphPartition`: labeled $k$-district connected partitions
  (plans) of a finite graph `G : SimpleGraph V`.
- `Papers.arxiv_2409_19017.ConnectedGraphPartition.relabel`,
  `Papers.arxiv_2409_19017.planRelabelSetoid`,
  `Papers.arxiv_2409_19017.UnlabeledGraphPlan`: district-relabeling equivalence and quotient
  carrier `[\xi]` of unlabeled $k$-district plans.
- `Papers.arxiv_2409_19017.sharedDistricts`,
  `Papers.arxiv_2409_19017.sharedDistrictCount`,
  `Papers.arxiv_2409_19017.ensembleSharedPlans`,
  `Papers.arxiv_2409_19017.diagramSharedPlans_le_ensembleSharedPlans`: shared-district counts
  between plans, ensemble redundancy $G(D, j)$, and genealogical bridge proving that shared
  ancestry at level `k - j` in `DescendancyDiagram S k` forces shared districts across final
  plans.
- `Papers.arxiv_2409_19017.districtSpanningTreeCount`,
  `Papers.arxiv_2409_19017.planSpanningTreeProd`,
  `Papers.arxiv_2409_19017.planEdgeCut`,
  `Papers.arxiv_2409_19017.planEdgeCutSize`,
  `Papers.arxiv_2409_19017.smcIntergenWeight`,
  `Papers.arxiv_2409_19017.smcTargetWeight`: spanning-tree product $\tau(\xi)$, edge-cut size
  $|\partial \xi|$, intergenerational weight $(\tau(\xi))^{\rho - 1} / |\partial \xi|$, and
  target Gibbs-spanning-tree weight $e^{-J(\xi)} \tau(\xi)^\rho$.
- `Papers.arxiv_2409_19017.gridGraph2x3`,
  `Papers.arxiv_2409_19017.grid2x3ColumnsPlan`,
  `Papers.arxiv_2409_19017.grid2x3LPlan`: non-degenerate $2 \times 3$ grid 3-district witness
  with distinct unlabeled plans, positive spanning-tree counts, and positive edge cut.
- `Papers.arxiv_2409_19017.smc_weak_clt_tendstoInDistribution`,
  `Papers.arxiv_2409_19017.smc_weak_clt_probabilityMeasure`: Proposition 3.1 (McCartan–Imai
  Proposition 4.2) weak CLT for weighted SMC approximations on unlabeled graph-partition plans.
- `Papers.arxiv_2409_19017.crsRepeatCount`,
  `Papers.arxiv_2409_19017.crsWeightedEval`,
  `Papers.arxiv_2409_19017.crs_weak_clt_tendstoInDistribution`,
  `Papers.arxiv_2409_19017.crs_weak_clt_probabilityMeasure`,
  `Papers.arxiv_2409_19017.generalized_crs_weak_clt_tendstoInDistribution`: Controlled Repetition
  Sampler (Example 3.2) and Proposition A.1 weak CLT for all $0 < \alpha < 1/2$ and general
  $r(S) / \sqrt{S - r(S)} \to 0$.

## Source correspondence

- `aoas-template.tex` (`arXiv:2409.19017v1`):
  - Section 1 (`lines 166–179`) & Section 1.1 (`\label{Q:Gdj}`, lines 236–245):
    `ConnectedGraphPartition`, `UnlabeledGraphPlan`, `sharedDistrictCount`,
    `ensembleSharedPlans`, `diagramSharedPlans_le_ensembleSharedPlans`.
  - Section 2.3 (`line 536`) & Section 4 (`line 742`): `districtSpanningTreeCount`,
    `planSpanningTreeProd`, `planEdgeCutSize`, `smcIntergenWeight`, `smcTargetWeight`.
  - Section 3, Proposition 3.1 (`\label{prop:smc-conv}`, lines 698–705):
    `smc_weak_clt_tendstoInDistribution`, `smc_weak_clt_probabilityMeasure`.
  - Section 3, Example 3.2 (`lines 711–718`) & Appendix A (`\label{app:CRS}`, lines 779–847):
    `crsRepeatCount`, `crsWeightedEval`, `crs_weak_clt_tendstoInDistribution`,
    `crs_weak_clt_probabilityMeasure`, `generalized_crs_weak_clt_tendstoInDistribution`.

## Formalization Notes

None (in Appendix A, lines 791–838, the text illustrates the proof with $\alpha = 1/3$ and
concludes for general $0 < \alpha < 1/2$ as stated in Proposition A.1).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2409_19017

/-! ### 1. Connected $k$-District Graph Partitions and Unlabeled Plans -/

/-- A labeled $k$-district connected partition (plan) of a graph `G : SimpleGraph V`, assigning
each vertex to a district in `Fin k` such that every district induces a connected subgraph. -/
@[ext]
structure ConnectedGraphPartition {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- District assignment map `V → Fin k`. -/
  part : V → Fin k
  /-- Every district `d : Fin k` induces a nonempty connected subgraph of `G`. -/
  connected : ∀ d : Fin k, (G.induce {v : V | part v = d}).Connected

namespace ConnectedGraphPartition

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Decidable equality on `ConnectedGraphPartition G k` when `V` is finite. -/
instance instDecidableEq [Fintype V] : DecidableEq (ConnectedGraphPartition G k) :=
  Function.Injective.decidableEq fun _ _ h ↦ ConnectedGraphPartition.ext h

/-- Finite enumeration of `ConnectedGraphPartition G k` when `V` is finite. -/
noncomputable instance instFintype [Fintype V] : Fintype (ConnectedGraphPartition G k) := by
  classical
  exact Fintype.ofInjective (fun ξ : ConnectedGraphPartition G k ↦ ξ.part)
    fun _ _ h ↦ ConnectedGraphPartition.ext h

/-- Discrete measurable space structure on `ConnectedGraphPartition G k`. -/
instance instMeasurableSpace : MeasurableSpace (ConnectedGraphPartition G k) := ⊤

/-- Every subset of `ConnectedGraphPartition G k` is measurable. -/
instance instDiscreteMeasurableSpace :
    DiscreteMeasurableSpace (ConnectedGraphPartition G k) := ⟨fun _ ↦ trivial⟩

/-- The finite vertex set of district `d : Fin k` in plan `ξ`. -/
def district [Fintype V] (ξ : ConnectedGraphPartition G k) (d : Fin k) : Finset V :=
  Finset.univ.filter fun v : V ↦ ξ.part v = d

theorem district_def [Fintype V] (ξ : ConnectedGraphPartition G k) (d : Fin k) :
    ξ.district d = Finset.univ.filter fun v : V ↦ ξ.part v = d := rfl

@[simp, grind =]
theorem mem_district_iff [Fintype V] (ξ : ConnectedGraphPartition G k) (d : Fin k) (v : V) :
    v ∈ ξ.district d ↔ ξ.part v = d := by
  simp [district_def]

/-- Every district of a `ConnectedGraphPartition` is nonempty. -/
theorem district_nonempty [Fintype V] (ξ : ConnectedGraphPartition G k) (d : Fin k) :
    (ξ.district d).Nonempty :=
  (ξ.connected d).nonempty.elim fun v ↦ ⟨v.1, (mem_district_iff ξ d v.1).mpr v.2⟩

/-- Distinct districts are pairwise disjoint. -/
theorem disjoint_district [Fintype V] (ξ : ConnectedGraphPartition G k) {d₁ d₂ : Fin k}
    (hne : d₁ ≠ d₂) : Disjoint (ξ.district d₁) (ξ.district d₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_district_iff] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- The districts partition `Finset.univ`. -/
theorem biUnion_district [Fintype V] [DecidableEq V] (ξ : ConnectedGraphPartition G k) :
    Finset.univ.biUnion ξ.district = Finset.univ := by
  ext v; simp [ConnectedGraphPartition.district]

/-- Relabeling the districts of a plan `ξ` by a permutation `σ : Equiv.Perm (Fin k)`. -/
def relabel (σ : Equiv.Perm (Fin k)) (ξ : ConnectedGraphPartition G k) :
    ConnectedGraphPartition G k where
  part v := σ (ξ.part v)
  connected d := by
    let iso : (G.induce {v : V | ξ.part v = σ.symm d}) ≃g
        (G.induce {v : V | σ (ξ.part v) = d}) :=
      { toFun := fun v ↦ ⟨v.1, by
          have hv : ξ.part v.1 = σ.symm d := v.2
          change σ (ξ.part v.1) = d
          rw [hv, Equiv.apply_symm_apply]⟩
        invFun := fun v ↦ ⟨v.1, (Equiv.eq_symm_apply σ).mpr v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact
      { preconnected := fun u v ↦
          ((ξ.connected (σ.symm d)).preconnected (iso.symm u) (iso.symm v)).map iso.toHom
        nonempty := (ξ.connected (σ.symm d)).nonempty.elim fun u₀ ↦ ⟨iso u₀⟩ }

@[simp]
theorem relabel_part (σ : Equiv.Perm (Fin k)) (ξ : ConnectedGraphPartition G k) (v : V) :
    (ξ.relabel σ).part v = σ (ξ.part v) := rfl

@[simp]
theorem relabel_refl (ξ : ConnectedGraphPartition G k) :
    ξ.relabel (Equiv.refl (Fin k)) = ξ := by
  ext v; rfl

theorem relabel_trans (σ₁ σ₂ : Equiv.Perm (Fin k)) (ξ : ConnectedGraphPartition G k) :
    (ξ.relabel σ₁).relabel σ₂ = ξ.relabel (σ₁.trans σ₂) := by
  ext v; rfl

end ConnectedGraphPartition

/-- Equivalence relation on labeled $k$-district plans identifying relabelings by
`Equiv.Perm (Fin k)`. -/
def planRelabelSetoid {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Setoid (ConnectedGraphPartition G k) where
  r ξ₁ ξ₂ := ∃ σ : Equiv.Perm (Fin k), ξ₁.relabel σ = ξ₂
  iseqv :=
    { refl := fun ξ ↦ ⟨Equiv.refl (Fin k), ξ.relabel_refl⟩
      symm := by
        rintro ξ₁ ξ₂ ⟨σ, rfl⟩
        refine ⟨σ.symm, ?_⟩
        ext v; simp
      trans := by
        rintro ξ₁ ξ₂ ξ₃ ⟨σ₁, rfl⟩ ⟨σ₂, rfl⟩
        exact ⟨σ₁.trans σ₂, ξ₁.relabel_trans σ₁ σ₂⟩ }

/-- Unlabeled $k$-district plan `[\xi]`, obtained by quotienting labeled connected partitions by
district relabeling permutations `Equiv.Perm (Fin k)`. -/
abbrev UnlabeledGraphPlan {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ :=
  Quotient (planRelabelSetoid G k)

/-! ### 2. Shared Districts, Ensemble Redundancy $G(D, j)$, and Genealogical Bridge -/

/-- The districts of `ξ₁` that appear identically as districts of `ξ₂`. -/
noncomputable def sharedDistricts {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (ξ₁ ξ₂ : ConnectedGraphPartition G k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun d₁ : Fin k ↦ ∃ d₂ : Fin k, ξ₁.district d₁ = ξ₂.district d₂

/-- Number of districts shared identically between two $k$-district plans `ξ₁` and `ξ₂`. -/
noncomputable def sharedDistrictCount {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (ξ₁ ξ₂ : ConnectedGraphPartition G k) : ℕ :=
  (sharedDistricts ξ₁ ξ₂).card

@[simp]
theorem sharedDistrictCount_self {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (ξ : ConnectedGraphPartition G k) : sharedDistrictCount ξ ξ = k := by
  classical
  have hall : sharedDistricts ξ ξ = Finset.univ := by
    ext d; simp [sharedDistricts]
  simp [sharedDistrictCount, hall]

theorem sharedDistrictCount_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (ξ₁ ξ₂ : ConnectedGraphPartition G k) : sharedDistrictCount ξ₁ ξ₂ ≤ k := by
  simpa [sharedDistrictCount] using (sharedDistricts ξ₁ ξ₂).card_le_univ

/-- Plan-level ensemble redundancy $G(D, j)$: the maximum number of plans in an $S$-sample
`plans : Fin S → ConnectedGraphPartition G k` sharing at least `j` districts with a common plan. -/
noncomputable def ensembleSharedPlans {V : Type*} [Fintype V] {G : SimpleGraph V} {k S : ℕ}
    (plans : Fin S → ConnectedGraphPartition G k) (j : ℕ) : ℕ := by
  classical
  exact Finset.univ.sup fun ξ₀ : ConnectedGraphPartition G k ↦
    (Finset.univ.filter fun u : Fin S ↦ j ≤ sharedDistrictCount ξ₀ (plans u)).card

/-- **Genealogical Redundancy Bridge**: if an $S$-sample of $k$-district plans is generated along a
descendancy diagram `D : DescendancyDiagram S k` so that any two bottom-layer indices sharing the
same level-`(k - j)` ancestor agree on the first `j` districts (`j ≤ k - 1`), then the diagram-level
count `diagramSharedPlans D j` is a lower bound on the plan-level redundancy
`ensembleSharedPlans plans j`. -/
theorem diagramSharedPlans_le_ensembleSharedPlans {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k S : ℕ} (D : DescendancyDiagram S k)
    (plans : Fin S → ConnectedGraphPartition G k) {j : ℕ} (hj : j ≤ k)
    (hgen : ∀ u v : Fin S, ancestorAt D (k - j) u = ancestorAt D (k - j) v →
      ∀ r : Fin j, (plans u).district ⟨r.1, by omega⟩ = (plans v).district ⟨r.1, by omega⟩) :
    diagramSharedPlans D j ≤ ensembleSharedPlans plans j := by
  classical
  rw [diagramSharedPlans_def, maxDescendantCount_def]
  refine Finset.sup_le fun w _ ↦ ?_
  let fiber := Finset.univ.filter fun u : Fin S ↦ ancestorAt D (k - j) u = w
  rcases fiber.eq_empty_or_nonempty with hemp | ⟨u₀, hu₀⟩
  · simp [descendantCount_def, fiber, hemp]
  · have hu₀_anc : ancestorAt D (k - j) u₀ = w := (Finset.mem_filter.mp hu₀).2
    have hsub : fiber ⊆
        Finset.univ.filter (fun u : Fin S ↦ j ≤ sharedDistrictCount (plans u₀) (plans u)) := by
      intro u hu
      have hu_anc : ancestorAt D (k - j) u = w := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmap : Finset.univ.map ⟨fun r : Fin j ↦ (⟨r.1, by omega⟩ : Fin k),
          fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩ ⊆ sharedDistricts (plans u₀) (plans u) := by
        intro d hd
        obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hd
        simp only [sharedDistricts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨r.1, by omega⟩, hgen u₀ u (hu₀_anc.trans hu_anc.symm) r⟩
      have hcard := Finset.card_le_card hmap
      simpa [sharedDistrictCount] using hcard
    have hle_fiber : descendantCount D (k - j) w ≤
        (Finset.univ.filter fun u : Fin S ↦ j ≤ sharedDistrictCount (plans u₀) (plans u)).card :=
      Finset.card_le_card hsub
    refine le_trans hle_fiber ?_
    simpa [ensembleSharedPlans] using Finset.le_sup
      (f := fun ξ₀ : ConnectedGraphPartition G k ↦
        (Finset.univ.filter fun u : Fin S ↦ j ≤ sharedDistrictCount ξ₀ (plans u)).card)
      (Finset.mem_univ (plans u₀))

/-! ### 3. Spanning-Tree Counts, Edge Cuts, and SMC Weights -/

/-- Number of spanning trees $\tau(G[U])$ of the induced subgraph `G.induce U`. -/
noncomputable def districtSpanningTreeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Set V) : ℕ := by
  classical
  exact Fintype.card (G.induce U).SpanningTree

/-- Every connected induced subgraph has at least one spanning tree. -/
theorem one_le_districtSpanningTreeCount {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Set V}
    (hconn : (G.induce U).Connected) : 1 ≤ districtSpanningTreeCount G U := by
  classical
  have _ : Nonempty (G.induce U).SpanningTree := hconn.nonempty_spanningTree
  simpa [districtSpanningTreeCount] using
    Nat.succ_le_of_lt (Fintype.card_pos (α := (G.induce U).SpanningTree))

/-- Product of spanning-tree counts $\tau(\xi) = \prod_{d = 1}^k \tau(G[V_d])$ across the
districts of plan `ξ`. -/
noncomputable def planSpanningTreeProd {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (ξ : ConnectedGraphPartition G k) : ℕ :=
  ∏ d : Fin k, districtSpanningTreeCount G {v : V | ξ.part v = d}

/-- Every connected $k$-district plan has $\tau(\xi) \ge 1$. -/
theorem one_le_planSpanningTreeProd {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (ξ : ConnectedGraphPartition G k) : 1 ≤ planSpanningTreeProd ξ :=
  Finset.one_le_prod fun d _ ↦ one_le_districtSpanningTreeCount G (ξ.connected d)

/-- Edge cut $\partial \xi$ of a plan `ξ`: edges of `G` whose endpoints lie in different
districts. -/
noncomputable def planEdgeCut {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (ξ : ConnectedGraphPartition G k) : Finset (Sym2 V) :=
  let _ := Classical.decPred
    (fun e : Sym2 V ↦ Sym2.lift ⟨fun u v ↦ ξ.part u ≠ ξ.part v, fun _ _ ↦ propext ne_comm⟩ e)
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ ξ.part u ≠ ξ.part v, fun _ _ ↦ propext ne_comm⟩ e

/-- Number of cut edges $|\partial \xi|$ between distinct districts of `ξ`. -/
noncomputable def planEdgeCutSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (ξ : ConnectedGraphPartition G k) : ℕ :=
  (planEdgeCut ξ).card

/-- Intergenerational SMC resampling weight
$w(\xi) = (\tau(\xi))^{\rho - 1} / |\partial \xi|$ (Section 2.3). -/
noncomputable def smcIntergenWeight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (ρ : ℝ) (ξ : ConnectedGraphPartition G k) : ℝ :=
  ((planSpanningTreeProd ξ : ℝ) ^ (ρ - 1)) / (planEdgeCutSize ξ : ℝ)

/-- Target Gibbs-spanning-tree unnormalized weight $\exp(-J(\xi)) \tau(\xi)^\rho$ (Section 4). -/
noncomputable def smcTargetWeight {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (J : ConnectedGraphPartition G k → ℝ) (ρ : ℝ) (ξ : ConnectedGraphPartition G k) : ℝ :=
  Real.exp (-J ξ) * ((planSpanningTreeProd ξ : ℝ) ^ ρ)

/-- Every connected plan has strictly positive target weight `smcTargetWeight J ρ ξ > 0`. -/
theorem smcTargetWeight_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (J : ConnectedGraphPartition G k → ℝ) (ρ : ℝ) (ξ : ConnectedGraphPartition G k) :
    0 < smcTargetWeight J ρ ξ := by
  have htau : (0 : ℝ) < (planSpanningTreeProd ξ : ℝ) := by
    exact_mod_cast one_le_planSpanningTreeProd ξ
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos htau ρ)

/-! ### 4. Concrete Non-Degenerate $2 \times 3$ Grid Witness -/

/-- The $2 \times 3$ grid graph on `Fin 2 × Fin 3`, with edges between horizontally or vertically
adjacent cells. -/
def gridGraph2x3 : SimpleGraph (Fin 2 × Fin 3) where
  Adj a b := (a.1 = b.1 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1)) ∨
    (a.2 = b.2 ∧ (a.1.1 + 1 = b.1.1 ∨ b.1.1 + 1 = a.1.1))
  symm := ⟨fun _ _ hab ↦ by
    rcases hab with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ ha ↦ by
    rcases ha with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

instance instDecidableRelGridGraph2x3Adj : DecidableRel gridGraph2x3.Adj := fun a b ↦ by
  unfold gridGraph2x3; infer_instance

/-- Vertical-column 3-district connected partition of `gridGraph2x3`, where district `j` consists
of the two vertically adjacent cells in column `j`. -/
def grid2x3ColumnsPlan : ConnectedGraphPartition gridGraph2x3 3 where
  part a := a.2
  connected d := by
    refine
      { preconnected := fun u v ↦ ?_
        nonempty := ⟨⟨(0, d), rfl⟩⟩ }
    rcases u with ⟨⟨r₁, c₁⟩, hc₁⟩
    rcases v with ⟨⟨r₂, c₂⟩, hc₂⟩
    dsimp at hc₁ hc₂
    subst hc₁; subst hc₂
    fin_cases r₁ <;> fin_cases r₂
    · exact Reachable.refl _
    · exact Adj.reachable (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact Adj.reachable (Or.inr ⟨rfl, Or.inr rfl⟩)
    · exact Reachable.refl _

/-- L-shaped / horizontal 3-district connected partition of `gridGraph2x3`, grouping
`{(0, 0), (0, 1)}`, `{(0, 2), (1, 2)}`, and `{(1, 0), (1, 1)}`. -/
def grid2x3LPlan : ConnectedGraphPartition gridGraph2x3 3 where
  part a := match a.1.1, a.2.1 with
    | 0, 0 => 0
    | 0, 1 => 0
    | 0, 2 => 1
    | 1, 2 => 1
    | _, _ => 2
  connected d := by
    fin_cases d <;> dsimp
    · refine
        { preconnected := fun u v ↦ ?_
          nonempty := ⟨⟨(0, 0), rfl⟩⟩ }
      rcases u with ⟨⟨r₁, c₁⟩, hu⟩
      rcases v with ⟨⟨r₂, c₂⟩, hv⟩
      fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
        (try (exfalso; revert hu hv; decide))
      · exact Reachable.refl _
      · exact Adj.reachable (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Adj.reachable (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact Reachable.refl _
    · refine
        { preconnected := fun u v ↦ ?_
          nonempty := ⟨⟨(0, 2), rfl⟩⟩ }
      rcases u with ⟨⟨r₁, c₁⟩, hu⟩
      rcases v with ⟨⟨r₂, c₂⟩, hv⟩
      fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
        (try (exfalso; revert hu hv; decide))
      · exact Reachable.refl _
      · exact Adj.reachable (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact Adj.reachable (Or.inr ⟨rfl, Or.inr rfl⟩)
      · exact Reachable.refl _
    · refine
        { preconnected := fun u v ↦ ?_
          nonempty := ⟨⟨(1, 0), rfl⟩⟩ }
      rcases u with ⟨⟨r₁, c₁⟩, hu⟩
      rcases v with ⟨⟨r₂, c₂⟩, hv⟩
      fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
        (try (exfalso; revert hu hv; decide))
      · exact Reachable.refl _
      · exact Adj.reachable (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Adj.reachable (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact Reachable.refl _

/-- The column plan and L-shaped plan on `gridGraph2x3` define distinct unlabeled plans. -/
theorem grid2x3ColumnsPlan_not_relabelling_grid2x3LPlan :
    ¬ planRelabelSetoid gridGraph2x3 3 grid2x3ColumnsPlan grid2x3LPlan := by
  rintro ⟨σ, hσ⟩
  have h00 := congrArg (fun ξ ↦ ξ.part (0, 0)) hσ
  have h10 := congrArg (fun ξ ↦ ξ.part (1, 0)) hσ
  have h01 := congrArg (fun ξ ↦ ξ.part (0, 1)) hσ
  dsimp [ConnectedGraphPartition.relabel, grid2x3ColumnsPlan, grid2x3LPlan] at h00 h10 h01
  have h01_ne : (0 : Fin 3) ≠ (1 : Fin 3) := by decide
  exact h01_ne (σ.injective (h00.trans h01.symm))

/-- The column plan on `gridGraph2x3` has edge-cut size `4` (and hence positive intergenerational
weight `smcIntergenWeight ρ grid2x3ColumnsPlan > 0`). -/
theorem planEdgeCutSize_grid2x3ColumnsPlan :
    planEdgeCutSize grid2x3ColumnsPlan = 4 := by
  classical
  have hcut : planEdgeCut grid2x3ColumnsPlan =
      {s((0, 0), (0, 1)), s((0, 1), (0, 2)), s((1, 0), (1, 1)), s((1, 1), (1, 2))} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rcases a with ⟨r₁, c₁⟩
      rcases b with ⟨r₂, c₂⟩
      fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
        (dsimp [planEdgeCut, grid2x3ColumnsPlan, gridGraph2x3]
         rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.lift_mk]
         decide)
  rw [planEdgeCutSize, hcut]
  decide

/-! ### 5. Weak Central Limit Theorems for SMC and Controlled Repetition Sampler -/

/-- **Proposition 3.1 (`\label{prop:smc-conv}`, McCartan–Imai Proposition 4.2,
`TendstoInDistribution` form)**: for a regular Sequential Monte Carlo Feynman–Kac particle scheme
`(η₀, M, G)` over labeled connected graph partitions `ConnectedGraphPartition G_graph k` and any
observable `h : UnlabeledGraphPlan G_graph k → ℝ` (lifted to labeled plans via
`Quotient.mk (planRelabelSetoid G_graph k)`), the weighted SMC empirical measure
$\pi_S = \widehat{\eta}_t^S = \Psi_{G_t}(\eta_t^S)$ satisfies
$$\sqrt{S}\bigl(\mathbb{E}_{\pi_S}[h([\xi])] - \mathbb{E}_\pi[h([\xi])]\bigr) \xrightarrow{d}
\mathcal{N}(0, V_{\mathrm{SMC}}(h))$$
where $V_{\mathrm{SMC}}(h) = \mathrm{feynmanKacWeightedAsympVarNN}\,\eta_0\,M\,G\,t\,
(h \circ [{-}])$. -/
theorem smc_weak_clt_tendstoInDistribution {V : Type*} {G_graph : SimpleGraph V}
    {k : ℕ} {η₀ : Measure (ConnectedGraphPartition G_graph k)}
    {M : ∀ _ : ℕ, Kernel (ConnectedGraphPartition G_graph k) (ConnectedGraphPartition G_graph k)}
    {G : ∀ _ : ℕ, ConnectedGraphPartition G_graph k → ℝ}
    (hreg : IsRegularFeynmanKac (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G)
    (t : ℕ) {h : UnlabeledGraphPlan G_graph k → ℝ}
    (hh : IsBoundedMeasurable
      (fun ξ : ConnectedGraphPartition G_graph k ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t
        (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))) P') :
    let _ : ∀ S, IsProbabilityMeasure
        (feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G S) :=
      fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw
        (E := fun _ ↦ ConnectedGraphPartition G_graph k) hreg S
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) *
        (measureEval
            (feynmanKacParticleWeighted (fun _ ↦ ConnectedGraphPartition G_graph k) G S t ω)
            (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)) -
          measureEval
            (boltzmannGibbs (G t)
              (feynmanKacFlow (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t))
            (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ))))
      atTop Z
      (fun S ↦ feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G S)
      P' := by
  exact tendstoInDistribution_sqrt_mul_measureEval_feynmanKacParticleWeighted_sub
    (E := fun _ ↦ ConnectedGraphPartition G_graph k) hreg t hh hZ

/-- **Proposition 3.1 (`\label{prop:smc-conv}`, McCartan–Imai Proposition 4.2,
`ProbabilityMeasure ℝ` weak-convergence form)**. -/
theorem smc_weak_clt_probabilityMeasure {V : Type*} {G_graph : SimpleGraph V}
    {k : ℕ} {η₀ : Measure (ConnectedGraphPartition G_graph k)}
    {M : ∀ _ : ℕ, Kernel (ConnectedGraphPartition G_graph k) (ConnectedGraphPartition G_graph k)}
    {G : ∀ _ : ℕ, ConnectedGraphPartition G_graph k → ℝ}
    (hreg : IsRegularFeynmanKac (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G)
    (t : ℕ) {h : UnlabeledGraphPlan G_graph k → ℝ}
    (hh : IsBoundedMeasurable
      (fun ξ : ConnectedGraphPartition G_graph k ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))
    :
    let _ : ∀ S, IsProbabilityMeasure
        (feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G S) :=
      fun S ↦ isProbabilityMeasure_feynmanKacParticleLaw
        (E := fun _ ↦ ConnectedGraphPartition G_graph k) hreg S
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun S ↦ ⟨(feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k)
          η₀ M G S).map
        (fun ω ↦ √((S : ℕ) : ℝ) *
          (measureEval
              (feynmanKacParticleWeighted (fun _ ↦ ConnectedGraphPartition G_graph k) G S t ω)
              (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)) -
            measureEval
              (boltzmannGibbs (G t)
                (feynmanKacFlow (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t))
              (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))),
        (Measure.isProbabilityMeasure_map_iff
          ((smc_weak_clt_tendstoInDistribution hreg t hh
            (HasLaw.id (μ := gaussianReal 0
              (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k)
                η₀ M G t
                (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))))).forall_aemeasurable
            S)).mpr
          (isProbabilityMeasure_feynmanKacParticleLaw
            (E := fun _ ↦ ConnectedGraphPartition G_graph k) hreg S)⟩)
      atTop (𝓝 ⟨gaussianReal 0
        (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t
          (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ))), inferInstance⟩) := by
  exact tendsto_probabilityMeasure_sqrt_mul_measureEval_feynmanKacParticleWeighted_sub
    (E := fun _ ↦ ConnectedGraphPartition G_graph k) hreg t hh

/-- **Example 3.2 (Controlled Repetition Sampler repeat count)**: number of identical copies
$\lceil S^\alpha \rceil$ of a single draw added to a sample of size $S$. -/
noncomputable def crsRepeatCount (α : ℝ) (S : ℕ) : ℕ :=
  ⌈(S : ℝ) ^ α⌉₊

theorem crsRepeatCount_def (α : ℝ) (S : ℕ) : crsRepeatCount α S = ⌈(S : ℝ) ^ α⌉₊ := rfl

/-- **Example 3.2 (Controlled Repetition Sampler expectation)**: convex combination
$\frac{\lceil S^\alpha \rceil}{S} h([\xi_0]) + \frac{S - \lceil S^\alpha \rceil}{S}
\mathbb{E}_{\pi_{S'}}[h([\xi])]$ where $S' = S - \lceil S^\alpha \rceil$. -/
noncomputable def crsWeightedEval (α : ℝ) (S : ℕ) (h₀ hSMC : ℝ) : ℝ :=
  ((crsRepeatCount α S : ℝ) / (S : ℝ)) * h₀ +
    (((S - crsRepeatCount α S : ℕ) : ℝ) / (S : ℝ)) * hSMC

theorem crsWeightedEval_def (α : ℝ) (S : ℕ) (h₀ hSMC : ℝ) :
    crsWeightedEval α S h₀ hSMC =
      ((crsRepeatCount α S : ℝ) / (S : ℝ)) * h₀ +
        (((S - crsRepeatCount α S : ℕ) : ℝ) / (S : ℝ)) * hSMC := rfl

/-- **Proposition A.1 (`\label{app:CRS}`, Weak CLT for Controlled Repetition Sampler,
`TendstoInDistribution` form)**: for any $0 < \alpha < 1/2$, any regular SMC scheme `(η₀, M, G)`,
and any measure-preserving sub-SMC coupling `p S` of size $S' = S - \lceil S^\alpha \rceil$
combined with a repeated draw $\xi_0$ with uniformly bounded $h([\xi_0])$, the Controlled Repetition
Sampler satisfies
$$\sqrt{S}\bigl(\mathbb{E}_{\pi_S^{\mathrm{CRS}}}[h([\xi])] - \mathbb{E}_\pi[h([\xi])]\bigr)
\xrightarrow{d} \mathcal{N}(0, V_\alpha(h))$$
with $V_\alpha(h) = V_{\mathrm{SMC}}(h)$. -/
theorem crs_weak_clt_tendstoInDistribution {V : Type*} {G_graph : SimpleGraph V}
    {k : ℕ} {η₀ : Measure (ConnectedGraphPartition G_graph k)}
    {M : ∀ _ : ℕ, Kernel (ConnectedGraphPartition G_graph k) (ConnectedGraphPartition G_graph k)}
    {G : ∀ _ : ℕ, ConnectedGraphPartition G_graph k → ℝ}
    (hreg : IsRegularFeynmanKac (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G)
    (t : ℕ) {h : UnlabeledGraphPlan G_graph k → ℝ}
    (hh : IsBoundedMeasurable
      (fun ξ : ConnectedGraphPartition G_graph k ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {Ωtilde : ℕ → Type*} [∀ S, MeasurableSpace (Ωtilde S)] {Ptilde : ∀ S, Measure (Ωtilde S)}
    [∀ S, IsProbabilityMeasure (Ptilde S)]
    {p : ∀ S, Ωtilde S →
      FeynmanKacParticleSpace (fun _ ↦ ConnectedGraphPartition G_graph k)
        (S - crsRepeatCount α S)}
    {ξ₀ : ∀ S, Ωtilde S → ConnectedGraphPartition G_graph k} {C : ℝ}
    (hp : ∀ S, MeasurePreserving (p S) (Ptilde S)
      (feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G
        (S - crsRepeatCount α S)))
    (hξ₀_aem : ∀ S,
      AEMeasurable (fun ω ↦ h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω))) (Ptilde S))
    (hξ₀_bdd : ∀ᶠ S in atTop, ∀ ω,
      |h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω))| ≤ C)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t
        (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))) P') :
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) *
        (crsWeightedEval α S (h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω)))
            (measureEval
              (feynmanKacParticleWeighted (fun _ ↦ ConnectedGraphPartition G_graph k) G
                (S - crsRepeatCount α S) t (p S ω))
              (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ))) -
          measureEval
            (boltzmannGibbs (G t)
              (feynmanKacFlow (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t))
            (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ))))
      atTop Z Ptilde P' := by
  have _ : ∀ N, IsProbabilityMeasure
      (feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G N) :=
    fun N ↦ isProbabilityMeasure_feynmanKacParticleLaw
      (E := fun _ ↦ ConnectedGraphPartition G_graph k) hreg N
  have hclt := smc_weak_clt_tendstoInDistribution hreg t hh hZ
  exact tendstoInDistribution_sqrt_mul_ceil_rpow_mixture_sub hα0 hα hclt hp hξ₀_aem hξ₀_bdd

/-- **Proposition A.1 (`\label{app:CRS}`, Weak CLT for Controlled Repetition Sampler,
`ProbabilityMeasure ℝ` weak-convergence form)**. -/
theorem crs_weak_clt_probabilityMeasure {V : Type*} {G_graph : SimpleGraph V}
    {k : ℕ} {η₀ : Measure (ConnectedGraphPartition G_graph k)}
    {M : ∀ _ : ℕ, Kernel (ConnectedGraphPartition G_graph k) (ConnectedGraphPartition G_graph k)}
    {G : ∀ _ : ℕ, ConnectedGraphPartition G_graph k → ℝ}
    (hreg : IsRegularFeynmanKac (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G)
    (t : ℕ) {h : UnlabeledGraphPlan G_graph k → ℝ}
    (hh : IsBoundedMeasurable
      (fun ξ : ConnectedGraphPartition G_graph k ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {Ωtilde : ℕ → Type*} [∀ S, MeasurableSpace (Ωtilde S)] {Ptilde : ∀ S, Measure (Ωtilde S)}
    [∀ S, IsProbabilityMeasure (Ptilde S)]
    {p : ∀ S, Ωtilde S →
      FeynmanKacParticleSpace (fun _ ↦ ConnectedGraphPartition G_graph k)
        (S - crsRepeatCount α S)}
    {ξ₀ : ∀ S, Ωtilde S → ConnectedGraphPartition G_graph k} {C : ℝ}
    (hp : ∀ S, MeasurePreserving (p S) (Ptilde S)
      (feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G
        (S - crsRepeatCount α S)))
    (hξ₀_aem : ∀ S,
      AEMeasurable (fun ω ↦ h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω))) (Ptilde S))
    (hξ₀_bdd : ∀ᶠ S in atTop, ∀ ω,
      |h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω))| ≤ C) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun S ↦ ⟨(Ptilde S).map
        (fun ω ↦ √((S : ℕ) : ℝ) *
          (crsWeightedEval α S (h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω)))
              (measureEval
                (feynmanKacParticleWeighted (fun _ ↦ ConnectedGraphPartition G_graph k) G
                  (S - crsRepeatCount α S) t (p S ω))
                (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ))) -
            measureEval
              (boltzmannGibbs (G t)
                (feynmanKacFlow (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t))
              (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))),
        (Measure.isProbabilityMeasure_map_iff
          ((crs_weak_clt_tendstoInDistribution hreg t hh hα0 hα hp hξ₀_aem hξ₀_bdd
            (HasLaw.id (μ := gaussianReal 0
              (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k)
                η₀ M G t
                (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))))).forall_aemeasurable
            S)).mpr
          inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0
        (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t
          (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ))), inferInstance⟩) := by
  have htd := crs_weak_clt_tendstoInDistribution hreg t hh hα0 hα hp hξ₀_aem hξ₀_bdd
    (HasLaw.id (μ := gaussianReal 0
      (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k)
        η₀ M G t (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))))
  have hlim : (⟨(gaussianReal 0
      (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k)
        η₀ M G t (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))).map (id : ℝ → ℝ),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0
        (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k)
          η₀ M G t (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ))), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [hlim] using htd.tendsto

/-- **General-Rate Controlled Repetition Sampler Weak CLT (Section 3, line 717)**: replacing
$S^\alpha$ by any repetition sequence $r(S)$ satisfying $r(S) < S$ eventually and
$r(S) / \sqrt{S - r(S)} \to 0$ preserves the weak central limit theorem with the same asymptotic
variance $V_{\mathrm{SMC}}(h)$. -/
theorem generalized_crs_weak_clt_tendstoInDistribution {V : Type*}
    {G_graph : SimpleGraph V} {k : ℕ} {η₀ : Measure (ConnectedGraphPartition G_graph k)}
    {M : ∀ _ : ℕ, Kernel (ConnectedGraphPartition G_graph k) (ConnectedGraphPartition G_graph k)}
    {G : ∀ _ : ℕ, ConnectedGraphPartition G_graph k → ℝ}
    (hreg : IsRegularFeynmanKac (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G)
    (t : ℕ) {h : UnlabeledGraphPlan G_graph k → ℝ}
    (hh : IsBoundedMeasurable
      (fun ξ : ConnectedGraphPartition G_graph k ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))
    {r : ℕ → ℕ} (hr_lt : ∀ᶠ S in atTop, r S < S)
    (hr_sub : Tendsto (fun S ↦ (r S : ℝ) / √(((S - r S : ℕ) : ℝ))) atTop (𝓝 0))
    {Ωtilde : ℕ → Type*} [∀ S, MeasurableSpace (Ωtilde S)] {Ptilde : ∀ S, Measure (Ωtilde S)}
    [∀ S, IsProbabilityMeasure (Ptilde S)]
    {p : ∀ S, Ωtilde S →
      FeynmanKacParticleSpace (fun _ ↦ ConnectedGraphPartition G_graph k) (S - r S)}
    {ξ₀ : ∀ S, Ωtilde S → ConnectedGraphPartition G_graph k} {C : ℝ}
    (hp : ∀ S, MeasurePreserving (p S) (Ptilde S)
      (feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G (S - r S)))
    (hξ₀_aem : ∀ S,
      AEMeasurable (fun ω ↦ h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω))) (Ptilde S))
    (hξ₀_bdd : ∀ᶠ S in atTop, ∀ ω,
      |h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω))| ≤ C)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (feynmanKacWeightedAsympVarNN (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t
        (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)))) P') :
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) *
        (((r S : ℝ) / (S : ℝ)) * h (Quotient.mk (planRelabelSetoid G_graph k) (ξ₀ S ω)) +
          (((S - r S : ℕ) : ℝ) / (S : ℝ)) *
            measureEval
              (feynmanKacParticleWeighted (fun _ ↦ ConnectedGraphPartition G_graph k) G
                (S - r S) t (p S ω))
              (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ)) -
          measureEval
            (boltzmannGibbs (G t)
              (feynmanKacFlow (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G t))
            (fun ξ ↦ h (Quotient.mk (planRelabelSetoid G_graph k) ξ))))
      atTop Z Ptilde P' := by
  have _ : ∀ N, IsProbabilityMeasure
      (feynmanKacParticleLaw (E := fun _ ↦ ConnectedGraphPartition G_graph k) η₀ M G N) :=
    fun N ↦ isProbabilityMeasure_feynmanKacParticleLaw
      (E := fun _ ↦ ConnectedGraphPartition G_graph k) hreg N
  have hclt := smc_weak_clt_tendstoInDistribution hreg t hh hZ
  exact tendstoInDistribution_sqrt_mul_mixture_sub hclt hr_lt hr_sub hp hξ₀_aem hξ₀_bdd

end Papers.arxiv_2409_19017
