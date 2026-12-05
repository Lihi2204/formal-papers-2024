module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.LoadBalancing.Basic
public import Cslib.Probability.PMF
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Online Load and Graph Balancing under Random Order

This module formalizes Section 2 (`sec:Prelims`, `main.tex:250-263`) and the offline
tree-orientation observation (`main.tex:368`) of `arXiv:2405.07949` ("Online Load and Graph
Balancing for Random Order Inputs" by Sungjin Im, Ravi Kumar, Shi Li, Aditya Petety, and
Manish Purohit).

## Main definitions

* `Papers.arxiv_2405_07949.UnrelatedInstance`: an unrelated-machine makespan minimization
  instance with processing loads `p_{i,j} ∈ [0, ∞]`, together with `load`, `makespan`,
  `optMakespan`, and a bridge to `Cslib.GameTheory.UnrelatedLoadBalancingGame` for finite-load
  instances.
* `Papers.arxiv_2405_07949.DetOnlineAlg`: a strictly causal deterministic online load-balancing
  algorithm for `n` jobs arriving in random order on machines `M`, with `runAssign`, `runMakespan`,
  and `expectedMakespan`.
* `Papers.arxiv_2405_07949.GraphOrientation`: an orientation of a `SimpleGraph V`, with
  `inDegree`, `maxLoad`, and the reduction `toUnrelatedInstance` showing graph balancing is a
  special case of unrelated-machine makespan minimization.
* `Papers.arxiv_2405_07949.DetGraphAlg`, `RandGraphAlg`: deterministic and randomized online
  graph balancing algorithms receiving unordered edges (`Sym2 V`) sequentially.

## Main results

* `Papers.arxiv_2405_07949.GraphOrientation.makespan_toUnrelatedInstance`: the makespan of an
  orientation under `toUnrelatedInstance` equals its maximum in-degree.
* `Papers.arxiv_2405_07949.exists_tree_orientation_maxLoad_le_one`: every finite tree admits an
  orientation with maximum in-degree at most `1` (`main.tex:368`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_07949

/-! ### Unrelated-machine makespan minimization -/

/-- An instance of makespan minimization on unrelated machines (`main.tex:252`), where
`procTime i j ∈ [0, ∞]` is the processing load of job `j` on machine `i`. -/
@[ext]
structure UnrelatedInstance (M J : Type*) where
  /-- Processing load `p_{i,j} ∈ [0, ∞]` of job `j` on machine `i`. -/
  procTime : M → J → ℝ≥0∞

namespace UnrelatedInstance

variable {M J : Type*}

/-- The total load placed on machine `i` by assignment `σ : J → M` (`main.tex:254`). -/
noncomputable def load [Fintype J] (I : UnrelatedInstance M J) (σ : J → M) (i : M) : ℝ≥0∞ :=
  let _ := Classical.decEq M
  ∑ j ∈ Finset.univ.filter (fun j => σ j = i), I.procTime i j

/-- The makespan `max_{i ∈ M} ∑_{j ∈ σ⁻¹(i)} p_{i,j}` of an assignment `σ` (`main.tex:254`). -/
noncomputable def makespan [Fintype M] [Fintype J] (I : UnrelatedInstance M J)
    (σ : J → M) : ℝ≥0∞ :=
  Finset.univ.sup (I.load σ)

/-- The offline optimal makespan `min_σ makespan(σ)` over all assignments `σ : J → M`. -/
noncomputable def optMakespan [Fintype M] [Fintype J] (I : UnrelatedInstance M J) : ℝ≥0∞ :=
  ⨅ σ : J → M, I.makespan σ

/-- Load of a machine is upper bounded by the makespan. -/
theorem load_le_makespan [Fintype M] [Fintype J] (I : UnrelatedInstance M J)
    (σ : J → M) (i : M) : I.load σ i ≤ I.makespan σ :=
  Finset.le_sup (f := I.load σ) (Finset.mem_univ i)

/-- Explicit sum characterization of machine load. -/
theorem load_eq_sum [Fintype J] [DecidableEq M] (I : UnrelatedInstance M J)
    (σ : J → M) (i : M) :
    I.load σ i = ∑ j : J, if σ j = i then I.procTime i j else 0 := by
  unfold load
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : σ j = i
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Characterization of `makespan σ ≤ B`. -/
theorem makespan_le_iff [Fintype M] [Fintype J] (I : UnrelatedInstance M J)
    (σ : J → M) {B : ℝ≥0∞} : I.makespan σ ≤ B ↔ ∀ i, I.load σ i ≤ B := by
  simp only [makespan, Finset.sup_le_iff, Finset.mem_univ, forall_const]

/-- The optimal makespan is at most the makespan of any assignment `σ`. -/
theorem optMakespan_le [Fintype M] [Fintype J] (I : UnrelatedInstance M J)
    (σ : J → M) : I.optMakespan ≤ I.makespan σ :=
  iInf_le I.makespan σ

/-- On finite nonempty machine and job sets, there exists an assignment attaining `optMakespan`. -/
theorem exists_makespan_eq_optMakespan [Fintype M] [Nonempty M] [Fintype J]
    (I : UnrelatedInstance M J) : ∃ σ : J → M, I.makespan σ = I.optMakespan := by
  classical
  have hne : (Finset.univ : Finset (J → M)).Nonempty := Finset.univ_nonempty
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ I.makespan hne
  refine ⟨σ, le_antisymm ?_ (I.optMakespan_le σ)⟩
  exact le_iInf fun τ => hσ τ (Finset.mem_univ τ)

/-- Every job's assigned processing time is at most the makespan. -/
theorem procTime_le_makespan [Fintype M] [Fintype J] (I : UnrelatedInstance M J)
    (σ : J → M) (j : J) : I.procTime (σ j) j ≤ I.makespan σ := by
  classical
  refine le_trans ?_ (I.load_le_makespan σ (σ j))
  unfold load
  exact Finset.single_le_sum (f := fun j' => I.procTime (σ j) j')
    (fun _ _ => bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)

/-- Bridge to `Cslib.GameTheory.UnrelatedLoadBalancingGame` for finite-load instances. -/
noncomputable def toLoadBalancingGame (I : UnrelatedInstance M J) :
    Cslib.GameTheory.UnrelatedLoadBalancingGame J M where
  procTime j i := (I.procTime i j).toReal
  procTime_nonneg _ _ := ENNReal.toReal_nonneg

/-- When all processing times are finite, `load` agrees with `UnrelatedLoadBalancingGame.load`. -/
theorem load_toReal_eq_game_load [Fintype J] [DecidableEq M] (I : UnrelatedInstance M J)
    (hfin : ∀ i j, I.procTime i j ≠ ⊤) (σ : J → M) (i : M) :
    (I.load σ i).toReal = I.toLoadBalancingGame.load σ i := by
  unfold load Cslib.GameTheory.UnrelatedLoadBalancingGame.load toLoadBalancingGame
  dsimp only
  rw [ENNReal.toReal_sum (fun j _ => hfin i j)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp

/-- When all processing times are finite, `makespan` agrees with
`UnrelatedLoadBalancingGame.makespan`. -/
theorem makespan_toReal_eq_game_makespan [Fintype M] [Nonempty M] [Fintype J] [DecidableEq M]
    (I : UnrelatedInstance M J) (hfin : ∀ i j, I.procTime i j ≠ ⊤) (σ : J → M) :
    (I.makespan σ).toReal = I.toLoadBalancingGame.makespan σ := by
  have hload_fin : ∀ i, I.load σ i ≠ ⊤ := fun i => by
    unfold load
    exact ENNReal.sum_ne_top.mpr fun j _ => hfin i j
  have hm_fin : I.makespan σ ≠ ⊤ := by
    rw [ne_eq, ← top_le_iff]
    intro htop
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (I.load σ)
    exact hload_fin i (by rw [← hi]; exact top_unique htop)
  apply le_antisymm
  · rw [← ENNReal.le_ofReal_iff_toReal_le hm_fin (I.toLoadBalancingGame.makespan_nonneg σ),
      I.makespan_le_iff]
    intro i
    rw [← ENNReal.ofReal_toReal (hload_fin i)]
    exact ENNReal.ofReal_le_ofReal
      ((I.load_toReal_eq_game_load hfin σ i).symm ▸ I.toLoadBalancingGame.load_le_makespan σ i)
  · rw [I.toLoadBalancingGame.makespan_le_iff]
    intro i
    rw [← I.load_toReal_eq_game_load hfin σ i]
    exact ENNReal.toReal_mono hm_fin (I.load_le_makespan σ i)

end UnrelatedInstance

/-! ### Deterministic online load-balancing algorithms in random arrival order -/

/-- A strictly causal deterministic online algorithm for scheduling `n` jobs on machines `M`
(`main.tex:256`). At step `t : Fin n`, given the processing-time columns of the `t + 1` jobs
arrived at steps `0, ..., t`, the algorithm irrevocably outputs a machine in `M`. -/
@[ext]
structure DetOnlineAlg (M : Type*) (n : ℕ) where
  /-- Machine selected for the `t`-th arriving job given the prefix of revealed load columns. -/
  choose : (t : Fin n) → (Fin (t.1 + 1) → (M → ℝ≥0∞)) → M

namespace DetOnlineAlg

variable {M : Type*} {n : ℕ}

/-- The prefix of processing-time columns revealed up to and including step `t` under arrival
permutation `π : Equiv.Perm (Fin n)`. -/
@[expose] def revealedPrefix (I : UnrelatedInstance M (Fin n)) (π : Equiv.Perm (Fin n))
    (t : Fin n) : Fin (t.1 + 1) → (M → ℝ≥0∞) :=
  fun s i => I.procTime i (π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt t.2)⟩)

/-- The machine assigned by `A` at step `t : Fin n` under arrival permutation `π`. -/
@[expose] def stepAssign (A : DetOnlineAlg M n) (I : UnrelatedInstance M (Fin n))
    (π : Equiv.Perm (Fin n)) (t : Fin n) : M :=
  A.choose t (revealedPrefix I π t)

/-- The full job-to-machine assignment induced by running `A` on instance `I` in arrival order `π`.
Job `j` arrives at step `π.symm j`. -/
@[expose] def runAssign (A : DetOnlineAlg M n) (I : UnrelatedInstance M (Fin n))
    (π : Equiv.Perm (Fin n)) : Fin n → M :=
  fun j => A.stepAssign I π (π.symm j)

/-- Characterization of `stepAssign` via `choose` and `revealedPrefix`. -/
theorem stepAssign_eq (A : DetOnlineAlg M n) (I : UnrelatedInstance M (Fin n))
    (π : Equiv.Perm (Fin n)) (t : Fin n) :
    A.stepAssign I π t = A.choose t (revealedPrefix I π t) := rfl

/-- Evaluation of `runAssign` at job `j`. -/
theorem runAssign_apply (A : DetOnlineAlg M n) (I : UnrelatedInstance M (Fin n))
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    A.runAssign I π j = A.stepAssign I π (π.symm j) := rfl

/-- The makespan achieved by `A` on instance `I` under arrival order `π` (`main.tex:256`). -/
noncomputable def runMakespan [Fintype M] (A : DetOnlineAlg M n)
    (I : UnrelatedInstance M (Fin n)) (π : Equiv.Perm (Fin n)) : ℝ≥0∞ :=
  I.makespan (A.runAssign I π)

/-- Expected makespan of `A` on `I` under a uniformly random arrival permutation `π`
(`main.tex:259`), valued in `[0, ∞]` so any infeasible assignment contributes `∞`. -/
noncomputable def expectedMakespan [Fintype M] (A : DetOnlineAlg M n)
    (I : UnrelatedInstance M (Fin n)) : ℝ≥0∞ :=
  (∑ π : Equiv.Perm (Fin n), A.runMakespan I π) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)

/-- Characterization of `runMakespan ≤ B` in terms of per-machine loads. -/
theorem runMakespan_le_iff [Fintype M] (A : DetOnlineAlg M n)
    (I : UnrelatedInstance M (Fin n)) (π : Equiv.Perm (Fin n)) {B : ℝ≥0∞} :
    A.runMakespan I π ≤ B ↔ ∀ i : M, I.load (A.runAssign I π) i ≤ B :=
  I.makespan_le_iff (A.runAssign I π)

/-- Expected makespan expressed as the average of `runMakespan` over all arrival permutations. -/
theorem expectedMakespan_eq_avg [Fintype M] (A : DetOnlineAlg M n)
    (I : UnrelatedInstance M (Fin n)) :
    A.expectedMakespan I =
      (∑ π : Equiv.Perm (Fin n), A.runMakespan I π) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
  rfl

/-- `stepAssign` depends only on the arrival sequence through step `t`. -/
theorem stepAssign_congr (A : DetOnlineAlg M n) (I : UnrelatedInstance M (Fin n))
    {π₁ π₂ : Equiv.Perm (Fin n)} (t : Fin n)
    (h : ∀ s : Fin n, s.1 ≤ t.1 → π₁ s = π₂ s) :
    A.stepAssign I π₁ t = A.stepAssign I π₂ t := by
  unfold stepAssign revealedPrefix
  congr 1
  funext s i
  have hs : s.1 ≤ t.1 := Nat.lt_succ_iff.mp s.2
  rw [h ⟨s.1, Nat.lt_of_le_of_lt hs t.2⟩ hs]

end DetOnlineAlg

/-! ### Graph balancing and tree orientations -/

/-- An orientation of an undirected graph `G : SimpleGraph V` (`main.tex:262`), assigning each
undirected edge `e ∈ G.edgeSet` to one of its two endpoints. -/
@[ext]
structure GraphOrientation {V : Type*} (G : SimpleGraph V) where
  /-- The head vertex towards which edge `e` is oriented. -/
  target : G.edgeSet → V
  /-- Every edge is oriented towards one of its endpoints. -/
  target_mem : ∀ e : G.edgeSet, target e ∈ (e : Sym2 V)

namespace GraphOrientation

variable {V : Type*} {G : SimpleGraph V}

/-- The in-degree (load) of vertex `v` under orientation `o` (`main.tex:262`). -/
noncomputable def inDegree [Fintype G.edgeSet] (o : GraphOrientation G) (v : V) : ℕ :=
  let _ := Classical.decEq V
  (Finset.univ.filter fun e : G.edgeSet => o.target e = v).card

/-- Characterization of `inDegree` as a filtered edge cardinality. -/
theorem inDegree_eq_card_filter [Fintype G.edgeSet] [DecidableEq V]
    (o : GraphOrientation G) (v : V) :
    o.inDegree v = (Finset.univ.filter fun e : G.edgeSet => o.target e = v).card := by
  unfold inDegree
  dsimp only
  congr 1
  ext e
  simp

/-- The maximum in-degree (makespan) of an orientation `o` (`main.tex:262`). -/
noncomputable def maxLoad [Fintype V] [Fintype G.edgeSet] (o : GraphOrientation G) : ℕ :=
  Finset.univ.sup o.inDegree

/-- Every vertex's in-degree is bounded by `maxLoad`. -/
theorem inDegree_le_maxLoad [Fintype V] [Fintype G.edgeSet] (o : GraphOrientation G) (v : V) :
    o.inDegree v ≤ o.maxLoad :=
  Finset.le_sup (f := o.inDegree) (Finset.mem_univ v)

/-- Characterization of `maxLoad o ≤ B`. -/
theorem maxLoad_le_iff [Fintype V] [Fintype G.edgeSet] (o : GraphOrientation G) {B : ℕ} :
    o.maxLoad ≤ B ↔ ∀ v : V, o.inDegree v ≤ B := by
  simp only [maxLoad, Finset.sup_le_iff, Finset.mem_univ, forall_const]

/-- Reduction of graph balancing on `G` to unrelated-machine makespan minimization (`main.tex:262`):
vertices are machines, edges are jobs, and `p_{v, e} = 1` if `v ∈ e` else `∞`. -/
noncomputable def toUnrelatedInstance (G : SimpleGraph V) : UnrelatedInstance V G.edgeSet where
  procTime v e := let _ := Classical.dec (v ∈ (e : Sym2 V)); if v ∈ (e : Sym2 V) then 1 else ⊤

/-- Under `toUnrelatedInstance`, the load of vertex `v` for a valid orientation equals its
in-degree. -/
theorem load_toUnrelatedInstance [Fintype G.edgeSet] (o : GraphOrientation G) (v : V) :
    (toUnrelatedInstance G).load o.target v = (o.inDegree v : ℝ≥0∞) := by
  classical
  unfold UnrelatedInstance.load toUnrelatedInstance inDegree
  dsimp only
  trans ∑ _e ∈ Finset.univ.filter (fun e : G.edgeSet => o.target e = v), (1 : ℝ≥0∞)
  · refine Finset.sum_congr rfl fun e he => ?_
    have htv : o.target e = v := (Finset.mem_filter.mp he).2
    exact ite_eq_left (htv ▸ o.target_mem e)
  · simp

/-- Under `toUnrelatedInstance`, the makespan of an orientation equals its maximum in-degree
(`main.tex:262`). -/
theorem makespan_toUnrelatedInstance [Fintype V] [Fintype G.edgeSet] (o : GraphOrientation G) :
    (toUnrelatedInstance G).makespan o.target = (o.maxLoad : ℝ≥0∞) := by
  apply le_antisymm
  · rw [UnrelatedInstance.makespan_le_iff]
    intro v
    rw [o.load_toUnrelatedInstance v]
    exact Nat.cast_le.mpr (o.inDegree_le_maxLoad v)
  · rcases isEmpty_or_nonempty V with hE | hNE
    · have h0 : o.maxLoad = 0 := by simp [maxLoad]
      rw [h0, Nat.cast_zero]
      exact bot_le
    · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty o.inDegree
      change ((Finset.univ.sup o.inDegree : ℕ) : ℝ≥0∞) ≤ _
      rw [hv, ← o.load_toUnrelatedInstance v]
      exact (toUnrelatedInstance G).load_le_makespan o.target v

end GraphOrientation

private theorem walk_concat_penultimate {V : Type*} {G : SimpleGraph V} {r u v : V}
    (p : G.Walk r u) (huv : G.Adj u v) : (p.concat huv).penultimate = u := by
  induction p with
  | nil => rfl
  | cons _ p' ih =>
    cases p' with
    | nil => rfl
    | cons _ _ => exact ih huv

/-- Every finite tree admits an orientation with maximum load at most `1` (`main.tex:368`),
obtained by rooting the tree at an arbitrary vertex and orienting every edge away from the root. -/
theorem exists_tree_orientation_maxLoad_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hT : G.IsTree) :
    ∃ o : GraphOrientation G, o.maxLoad ≤ 1 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  -- For each `v`, let `pathOf v` be the unique path (as a walk) from `r` to `v`.
  let pathOf : (v : V) → G.Walk r v := fun v => (hT.existsUnique_path r v).choose
  have hpathOf : ∀ v : V, (pathOf v).IsPath := fun v =>
    (hT.existsUnique_path r v).choose_spec.1
  have huniq : ∀ {v : V} {p : G.Walk r v}, p.IsPath → p = pathOf v := fun hp =>
    (hT.existsUnique_path r _).choose_spec.2 _ hp
  -- If `G.Adj u v`, then either `pathOf v` extends `pathOf u` by `u-v` or vice versa.
  have hadj_len : ∀ {u v : V} (huv : G.Adj u v),
      (pathOf v).length = (pathOf u).length + 1 ∨
      (pathOf u).length = (pathOf v).length + 1 := by
    intro u v huv
    by_cases hv : v ∈ (pathOf u).support
    · right
      have htake : (pathOf u).takeUntil v hv = pathOf v :=
        huniq ((hpathOf u).takeUntil hv)
      have hconcat : ((pathOf v).concat huv.symm).IsPath := by
        rw [SimpleGraph.Walk.isPath_concat]
        refine ⟨hpathOf v, fun hu => ?_⟩
        rw [← htake] at hu
        have hdrop := SimpleGraph.Walk.take_spec (pathOf u) hv
        have hlen_lt : ((pathOf u).takeUntil v hv).length < (pathOf u).length := by
          have hle := SimpleGraph.Walk.length_takeUntil_le_length (pathOf u) hv
          have hne : ((pathOf u).takeUntil v hv).length ≠ (pathOf u).length := by
            intro heq
            have hdrop_nil : ((pathOf u).dropUntil v hv).length = 0 := by
              have hsum := congrArg SimpleGraph.Walk.length hdrop
              rw [SimpleGraph.Walk.length_append] at hsum
              omega
            have hvu : v = u := SimpleGraph.Walk.eq_of_length_eq_zero hdrop_nil
            exact huv.ne hvu.symm
          omega
        have heq_p := congrArg SimpleGraph.Walk.length
          (huniq (((hpathOf u).takeUntil hv).takeUntil hu))
        have hle' := SimpleGraph.Walk.length_takeUntil_le_length ((pathOf u).takeUntil v hv) hu
        omega
      have heq := congrArg SimpleGraph.Walk.length (huniq hconcat)
      simpa [SimpleGraph.Walk.length_concat] using heq.symm
    · left
      have hconcat : ((pathOf u).concat huv).IsPath :=
        (SimpleGraph.Walk.isPath_concat huv).mpr ⟨hpathOf u, hv⟩
      have heq := congrArg SimpleGraph.Walk.length (huniq hconcat)
      simpa [SimpleGraph.Walk.length_concat] using heq.symm
  -- Orient each edge `s(u, v)` towards the endpoint with larger path length from `r`.
  have hex_far : ∀ e : G.edgeSet, ∃ v ∈ (e : Sym2 V),
      ∀ u ∈ (e : Sym2 V), u ≠ v → (pathOf u).length + 1 = (pathOf v).length := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he
      rcases hadj_len hab with h | h
      · refine ⟨b, Sym2.mem_mk_right a b, fun u hu hne => ?_⟩
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact h.symm
        · exact absurd rfl hne
      · refine ⟨a, Sym2.mem_mk_left a b, fun u hu hne => ?_⟩
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact absurd rfl hne
        · exact h.symm
  let o : GraphOrientation G := {
    target := fun e => (hex_far e).choose
    target_mem := fun e => (hex_far e).choose_spec.1
  }
  refine ⟨o, o.maxLoad_le_iff.mpr fun v => ?_⟩
  -- Any two edges oriented to `v` must share the penultimate vertex of `pathOf v`.
  unfold GraphOrientation.inDegree
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  have hv₁ : o.target e₁ = v := (Finset.mem_filter.mp he₁).2
  have hv₂ : o.target e₂ = v := (Finset.mem_filter.mp he₂).2
  have hother : ∀ (e : G.edgeSet), o.target e = v →
      ∃ u : V, (e : Sym2 V) = s(u, v) ∧ G.Adj u v ∧
        (pathOf u).length + 1 = (pathOf v).length := by
    intro ⟨e, he⟩ htv
    induction e using Sym2.ind with
    | _ a b =>
      have hch : (hex_far ⟨s(a, b), he⟩).choose = v := htv
      have hspec := (hex_far ⟨s(a, b), he⟩).choose_spec
      rw [hch] at hspec
      have hmem : v ∈ s(a, b) := hspec.1
      rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨b, Sym2.eq_swap, he.symm, ?_⟩
        exact hspec.2 b (Sym2.mem_mk_right _ _) (fun h => he.ne h.symm)
      · refine ⟨a, rfl, he, ?_⟩
        exact hspec.2 a (Sym2.mem_mk_left _ _) (fun h => he.ne h)
  obtain ⟨u₁, he₁_eq, hadj₁, hlen₁⟩ := hother e₁ hv₁
  obtain ⟨u₂, he₂_eq, hadj₂, hlen₂⟩ := hother e₂ hv₂
  have hconcat_eq : ∀ {u : V} (huv : G.Adj u v),
      (pathOf u).length + 1 = (pathOf v).length →
      (pathOf u).concat huv = pathOf v := by
    intro u huv hlen
    have hv_not : v ∉ (pathOf u).support := by
      intro hv_mem
      have heq := congrArg SimpleGraph.Walk.length (huniq ((hpathOf u).takeUntil hv_mem))
      have hle := SimpleGraph.Walk.length_takeUntil_le_length (pathOf u) hv_mem
      omega
    exact huniq ((SimpleGraph.Walk.isPath_concat huv).mpr ⟨hpathOf u, hv_not⟩)
  have h1 := hconcat_eq hadj₁ hlen₁
  have h2 := hconcat_eq hadj₂ hlen₂
  have hu_eq : u₁ = u₂ := by
    have h1' := congrArg SimpleGraph.Walk.penultimate h1
    have h2' := congrArg SimpleGraph.Walk.penultimate h2
    rw [walk_concat_penultimate] at h1'
    rw [walk_concat_penultimate] at h2'
    exact h1'.trans h2'.symm
  exact Subtype.ext (by rw [he₁_eq, he₂_eq, hu_eq])

/-! ### Online graph-balancing algorithms (deterministic and randomized) -/

/-- A strictly causal deterministic online graph-balancing algorithm on vertex IDs `V` receiving
`m` unordered edges sequentially (`main.tex:262`, `main.tex:509`). At step `t : Fin m`, given the
prefix of revealed unordered edges `0, ..., t`, it chooses one of the two endpoints of the `t`-th
edge. -/
@[ext]
structure DetGraphAlg (V : Type*) (m : ℕ) where
  /-- Endpoint selected at step `t` given the prefix of revealed unordered edges `0, ..., t`. -/
  choose : (t : Fin m) → (Fin (t.1 + 1) → Sym2 V) → V
  /-- The selected vertex is always an endpoint of the `t`-th arriving edge. -/
  choose_mem : ∀ (t : Fin m) (hist : Fin (t.1 + 1) → Sym2 V),
    choose t hist ∈ hist ⟨t.1, Nat.lt_succ_self t.1⟩

/-- A randomized online graph-balancing algorithm (`PMF` over deterministic online algorithms),
following the `Cslib.Algorithms.Online.BipartiteMatching.RandAlg` pattern. -/
abbrev RandGraphAlg (V : Type*) (m : ℕ) := PMF (DetGraphAlg V m)

namespace DetGraphAlg

variable {V : Type*} {m : ℕ}

/-- The prefix of vertex-relabeled unordered edges revealed up to step `t` when edges of `G`
(indexed by `eEquiv : Fin m ≃ G.edgeSet`) arrive in permutation order `π` with vertex IDs
permuted by `ψ : Equiv.Perm V`. -/
@[expose] def revealedEdges {G : SimpleGraph V} (eEquiv : Fin m ≃ G.edgeSet)
    (ψ : Equiv.Perm V) (π : Equiv.Perm (Fin m)) (t : Fin m) : Fin (t.1 + 1) → Sym2 V :=
  fun s => Sym2.map ψ (eEquiv (π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt t.2)⟩)).1

/-- The vertex of `G` (pulled back through `ψ.symm`) towards which `A` orients the edge arriving
at step `t`. -/
@[expose] def stepTarget (A : DetGraphAlg V m) {G : SimpleGraph V} (eEquiv : Fin m ≃ G.edgeSet)
    (ψ : Equiv.Perm V) (π : Equiv.Perm (Fin m)) (t : Fin m) : V :=
  ψ.symm (A.choose t (revealedEdges eEquiv ψ π t))

/-- The vertex chosen by `stepTarget` is an endpoint of the `t`-th arriving edge. -/
theorem stepTarget_mem (A : DetGraphAlg V m) {G : SimpleGraph V} (eEquiv : Fin m ≃ G.edgeSet)
    (ψ : Equiv.Perm V) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    A.stepTarget eEquiv ψ π t ∈ (eEquiv (π t)).1 := by
  have hmem := A.choose_mem t (revealedEdges eEquiv ψ π t)
  simp only [revealedEdges, Sym2.mem_map] at hmem
  rcases hmem with ⟨x, hx, hxz⟩
  have hEq : A.stepTarget eEquiv ψ π t = x := by
    unfold stepTarget
    rw [← hxz, Equiv.symm_apply_apply]
  rw [hEq]
  exact hx

/-- The `GraphOrientation G` produced by running deterministic online algorithm `A` on `G` with
edge indexing `eEquiv`, vertex relabeling `ψ`, and edge arrival order `π`. -/
@[expose] def runOrientation (A : DetGraphAlg V m) {G : SimpleGraph V} (eEquiv : Fin m ≃ G.edgeSet)
    (ψ : Equiv.Perm V) (π : Equiv.Perm (Fin m)) : GraphOrientation G where
  target e := A.stepTarget eEquiv ψ π (π.symm (eEquiv.symm e))
  target_mem e := by
    have h := A.stepTarget_mem eEquiv ψ π (π.symm (eEquiv.symm e))
    simpa only [Equiv.apply_symm_apply] using h

/-- Evaluation of `revealedEdges` at index `s`. -/
theorem revealedEdges_apply {G : SimpleGraph V} (eEquiv : Fin m ≃ G.edgeSet)
    (ψ : Equiv.Perm V) (π : Equiv.Perm (Fin m)) (t : Fin m) (s : Fin (t.1 + 1)) :
    revealedEdges eEquiv ψ π t s =
      Sym2.map ψ (eEquiv (π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt t.2)⟩)).1 := rfl

/-- Evaluation of `stepTarget` in terms of `choose` and `revealedEdges`. -/
theorem stepTarget_eq (A : DetGraphAlg V m) {G : SimpleGraph V} (eEquiv : Fin m ≃ G.edgeSet)
    (ψ : Equiv.Perm V) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    A.stepTarget eEquiv ψ π t = ψ.symm (A.choose t (revealedEdges eEquiv ψ π t)) := rfl

/-- Target vertex chosen by `runOrientation` on edge `e`. -/
theorem runOrientation_target (A : DetGraphAlg V m) {G : SimpleGraph V} (eEquiv : Fin m ≃ G.edgeSet)
    (ψ : Equiv.Perm V) (π : Equiv.Perm (Fin m)) (e : G.edgeSet) :
    (A.runOrientation eEquiv ψ π).target e = A.stepTarget eEquiv ψ π (π.symm (eEquiv.symm e)) := rfl

/-- `stepTarget` depends only on the revealed unordered edges through step `t`. -/
theorem stepTarget_congr (A : DetGraphAlg V m) {G : SimpleGraph V} (eEquiv : Fin m ≃ G.edgeSet)
    {ψ₁ ψ₂ : Equiv.Perm V} {π₁ π₂ : Equiv.Perm (Fin m)} (t : Fin m)
    (h : ∀ s : Fin m, s.1 ≤ t.1 →
      Sym2.map ψ₁ (eEquiv (π₁ s)).1 = Sym2.map ψ₂ (eEquiv (π₂ s)).1) :
    ψ₁ (A.stepTarget eEquiv ψ₁ π₁ t) = ψ₂ (A.stepTarget eEquiv ψ₂ π₂ t) := by
  simp only [stepTarget, Equiv.apply_symm_apply]
  congr 1
  funext s
  have hs : s.1 ≤ t.1 := Nat.lt_succ_iff.mp s.2
  exact h ⟨s.1, Nat.lt_of_le_of_lt hs t.2⟩ hs

end DetGraphAlg

end Papers.arxiv_2405_07949
