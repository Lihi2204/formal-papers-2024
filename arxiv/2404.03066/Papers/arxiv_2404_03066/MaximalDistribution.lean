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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Traffic Divergence Theory: Maximal Traffic Distribution

Formalizes maximal traffic distribution, its sign-repaired link-node differential reformulation,
positive-ratio symmetry, connectivity-based localization, and `ε`-approximate neighborhood walk
bounds on `SimpleGraph V` under standard Lean axioms (`arXiv:2404.03066v1`).

## Main declarations

- `relTrafficRate`, `IsMaximallyDistributed`, `IsLocallyMaximallyDistributed`,
  `IsEpsilonDistributed`: relative spatial TD rate together with global, neighbor-local, and
  `ε`-neighborhood distribution predicates and `neighborSet` / `neighborFinset` characterizations.
- `equivSpatialTDRate`, `equivSpatialTDRate_eq_spatialTDRate`, `isMaximallyDistributed_iff_equiv`,
  `linkTD_isMaximallyDistributed_iff_equiv`: equivalent characterization via the sign-repaired
  link-node spatial derivative difference `∂∇_{u,z}/∂∇_z - ∂∇_{u,z}/∂∇_u`.
- `starFiveGraph`, `prop_mtdc_literal_sign_counterexample`: connected five-vertex star-graph
  counterexample with smooth mutual-inverse couplings and `IsPosLinkFlow` witnesses refuting the
  literal un-repaired link-TD difference sign.
- `symm_maximal_distribution`, `symm_maximal_distribution_counterexample_zero`: symmetric relative
  traffic rate around an intermediate node for `γ > 0`, plus a `γ = 0` boundary-regime note.
- `walk_square_eq_of_local`, `isMaximallyDistributed_iff_local_of_adj_or_ne_zero`,
  `isMaximallyDistributed_iff_local_of_connected`, `disconnectedGraph`,
  `disconnected_local_not_global_counterexample`,
  `singleton_zero_local_not_global_counterexample`: localization on nontrivial connected graphs,
  a four-vertex disconnected positive-rate counterexample, and a trivial-graph boundary note.
- `walk_relTrafficRate_bounds_of_epsilon`: multiplicative `(1 - ε) ^ L` and `(1 + ε) ^ L` walk
  bounds under `ε`-approximate neighborhood traffic distribution.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2404.03066v1`, Section 3
`\label{sec:max}`):
- Definition 9: `relTrafficRate`, `IsMaximallyDistributed`,
  `IsLocallyMaximallyDistributed`.
- Proposition 4 & Appendix F: `equivSpatialTDRate`,
  `equivSpatialTDRate_eq_spatialTDRate`, `isMaximallyDistributed_iff_equiv`,
  `linkTD_isMaximallyDistributed_iff_equiv`, `starFiveGraph`,
  `prop_mtdc_literal_sign_counterexample`.
- Lemma 10 & Appendix G: `symm_maximal_distribution`,
  `symm_maximal_distribution_counterexample_zero`.
- Theorem 11 & Appendix H: `walk_square_eq_of_local`,
  `isMaximallyDistributed_iff_local_of_adj_or_ne_zero`,
  `isMaximallyDistributed_iff_local_of_connected`, `disconnectedGraph`,
  `disconnected_local_not_global_counterexample`,
  `singleton_zero_local_not_global_counterexample`.
- Remark 12 & Remark 13: `IsEpsilonDistributed`,
  `isEpsilonDistributed_zero_iff`, `walk_relTrafficRate_bounds_of_epsilon`.

## Formalization Notes

1. **Proposition 4 (`\label{prop:mtdc}`, `paper.tex:291–300`) & Appendix F (`\label{app:mtdc}`,
   `paper.tex:633–640`) — Sign of the Link-Node Derivative Difference**: Rearranging the `n = 1`
   spatial TD dynamics identity `∂∇_{u,z}/∂∇_u - ∂∇_{u,z}/∂∇_z = ∂∇_z/∂∇_u - ∂∇_u/∂∇_z`
   (`paper.tex:228`) for `∂∇_u/∂∇_z` gives `∂∇_z/∂∇_u + (∂∇_{u,z}/∂∇_z - ∂∇_{u,z}/∂∇_u)`, whereas
   Proposition 4 and Appendix F write `∂∇_z/∂∇_u + (∂∇_{u,z}/∂∇_u - ∂∇_{u,z}/∂∇_z)` (which equals
   `2 ∂∇_z/∂∇_u - ∂∇_u/∂∇_z`). `equivSpatialTDRate` and `linkTD_isMaximallyDistributed_iff_equiv`
   use the sign-repaired difference `∂∇_{u,z}/∂∇_z - ∂∇_{u,z}/∂∇_u`, and
   `prop_mtdc_literal_sign_counterexample` refutes the literal `+` formula on `starFiveGraph`
   (`K_{1,4}` on `Fin 5`) with smooth mutual-inverse couplings, `IsPosLinkFlow` witnesses, and
   uniform spatial TD rate `2` (literal ratio `14 / (-1) = -14 ≠ 1` at `(0, 1)`).
2. **Theorem 11 (`\label{thm:loc}`, `paper.tex:315–324`) & Appendix H (`\label{app:loc}`,
   `paper.tex:644–646`) — Connectivity Hypothesis**: Edge-local equality propagates within
   connected components (`isMaximallyDistributed_iff_local_of_connected`), while
   `disconnected_local_not_global_counterexample` exhibits smooth linear couplings on
   `disconnectedGraph` with positive rates `![1, 1, 2, 2]` satisfying local but not global maximal
   distribution. (`singleton_zero_local_not_global_counterexample` and
   `symm_maximal_distribution_counterexample_zero` are Lean boundary-regime notes on vanishing
   denominators under totalized division, not source paper errors.)
-/

public section

namespace Papers.arxiv_2404_03066

open SimpleGraph

section Definitions

variable {V : Type*}

/-- The *relative traffic rate* between nodes `u` and `v` associated with spatial TD rate profile
`square : V → ℝ`, defined as the ratio `square u / square v`. -/
noncomputable def relTrafficRate (square : V → ℝ) (u v : V) : ℝ := square u / square v

/-- Definitional expansion of `relTrafficRate`. -/
theorem relTrafficRate_def (square : V → ℝ) (u v : V) :
    relTrafficRate square u v = square u / square v := by rfl

/-- Applying `relTrafficRate` evaluates `square u / square v`. -/
@[simp, grind =]
theorem relTrafficRate_apply (square : V → ℝ) (u v : V) :
    relTrafficRate square u v = square u / square v := by rfl

/-- A spatial TD rate profile `square : V → ℝ` is *maximally distributed* if every ordered pair
of vertices has relative traffic rate equal to `1`. -/
def IsMaximallyDistributed (square : V → ℝ) : Prop :=
  ∀ u v : V, relTrafficRate square u v = 1

/-- Definitional expansion of `IsMaximallyDistributed`. -/
theorem isMaximallyDistributed_def (square : V → ℝ) :
    IsMaximallyDistributed square = ∀ u v : V, relTrafficRate square u v = 1 := by rfl

/-- Characterization of `IsMaximallyDistributed` in terms of `relTrafficRate`. -/
@[simp, grind =]
theorem isMaximallyDistributed_iff {square : V → ℝ} :
    IsMaximallyDistributed square ↔ ∀ u v : V, relTrafficRate square u v = 1 := by exact Iff.rfl

/-- A spatial TD rate profile `square : V → ℝ` is *locally maximally distributed* on `G` if every
pair of adjacent vertices has relative traffic rate equal to `1`. -/
def IsLocallyMaximallyDistributed (G : SimpleGraph V) (square : V → ℝ) : Prop :=
  ∀ u : V, ∀ v, G.Adj u v → relTrafficRate square u v = 1

/-- Definitional expansion of `IsLocallyMaximallyDistributed`. -/
theorem isLocallyMaximallyDistributed_def (G : SimpleGraph V) (square : V → ℝ) :
    IsLocallyMaximallyDistributed G square =
      ∀ u : V, ∀ v, G.Adj u v → relTrafficRate square u v = 1 := by rfl

/-- Characterization of `IsLocallyMaximallyDistributed` in terms of `G.Adj`. -/
@[simp, grind =]
theorem isLocallyMaximallyDistributed_iff {G : SimpleGraph V} {square : V → ℝ} :
    IsLocallyMaximallyDistributed G square ↔
      ∀ u : V, ∀ v, G.Adj u v → relTrafficRate square u v = 1 := by exact Iff.rfl

/-- Characterization of `IsLocallyMaximallyDistributed` via `G.neighborSet`. -/
theorem isLocallyMaximallyDistributed_iff_neighborSet {G : SimpleGraph V} {square : V → ℝ} :
    IsLocallyMaximallyDistributed G square ↔
      ∀ u : V, ∀ v ∈ G.neighborSet u, relTrafficRate square u v = 1 := by
  simp only [isLocallyMaximallyDistributed_iff, mem_neighborSet]

/-- Characterization of `IsLocallyMaximallyDistributed` on a finite vertex type via
`G.neighborFinset`. -/
theorem isLocallyMaximallyDistributed_iff_neighborFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {square : V → ℝ} :
    IsLocallyMaximallyDistributed G square ↔
      ∀ u : V, ∀ v ∈ G.neighborFinset u, relTrafficRate square u v = 1 := by
  simp only [isLocallyMaximallyDistributed_iff, mem_neighborFinset]

/-- Global maximal traffic distribution implies local maximal traffic distribution on any
graph. -/
theorem IsMaximallyDistributed.isLocallyMaximallyDistributed {G : SimpleGraph V} {square : V → ℝ}
    (h : IsMaximallyDistributed square) : IsLocallyMaximallyDistributed G square := by
  intro u v _; exact h u v

/-- A spatial TD rate profile `square : V → ℝ` is *`ε`-distributed* on `G` if the relative traffic
rate across every edge deviates from `1` by at most `ε`. -/
def IsEpsilonDistributed (G : SimpleGraph V) (square : V → ℝ) (ε : ℝ) : Prop :=
  ∀ u : V, ∀ v, G.Adj u v → |relTrafficRate square u v - 1| ≤ ε

/-- Definitional expansion of `IsEpsilonDistributed`. -/
theorem isEpsilonDistributed_def (G : SimpleGraph V) (square : V → ℝ) (ε : ℝ) :
    IsEpsilonDistributed G square ε =
      ∀ u : V, ∀ v, G.Adj u v → |relTrafficRate square u v - 1| ≤ ε := by rfl

/-- Characterization of `IsEpsilonDistributed` in terms of `G.Adj`. -/
@[simp, grind =]
theorem isEpsilonDistributed_iff {G : SimpleGraph V} {square : V → ℝ} {ε : ℝ} :
    IsEpsilonDistributed G square ε ↔
      ∀ u : V, ∀ v, G.Adj u v → |relTrafficRate square u v - 1| ≤ ε := by exact Iff.rfl

/-- Characterization of `IsEpsilonDistributed` via `G.neighborSet`. -/
theorem isEpsilonDistributed_iff_neighborSet {G : SimpleGraph V} {square : V → ℝ} {ε : ℝ} :
    IsEpsilonDistributed G square ε ↔
      ∀ u : V, ∀ v ∈ G.neighborSet u, |relTrafficRate square u v - 1| ≤ ε := by
  simp only [isEpsilonDistributed_iff, mem_neighborSet]

/-- Characterization of `IsEpsilonDistributed` on a finite vertex type via `G.neighborFinset`. -/
theorem isEpsilonDistributed_iff_neighborFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {square : V → ℝ} {ε : ℝ} :
    IsEpsilonDistributed G square ε ↔
      ∀ u : V, ∀ v ∈ G.neighborFinset u, |relTrafficRate square u v - 1| ≤ ε := by
  simp only [isEpsilonDistributed_iff, mem_neighborFinset]

/-- Zero-radius `ε`-distribution coincides with local maximal traffic distribution. -/
theorem isEpsilonDistributed_zero_iff {G : SimpleGraph V} {square : V → ℝ} :
    IsEpsilonDistributed G square 0 ↔ IsLocallyMaximallyDistributed G square := by
  simp only [isEpsilonDistributed_iff, isLocallyMaximallyDistributed_iff, abs_nonpos_iff,
    sub_eq_zero]

end Definitions

section EquivalentCondition

variable {V : Type*} [Fintype V]

/-- Sign-repaired differential spatial TD rate of node `u` in `G`, summing the reverse node-node
spatial derivative `spatialDeriv (h z u) 1 (x u)` (`∂∇_z/∂∇_u`) plus the sign-repaired link-node
spatial derivative difference
`spatialDeriv (fun s ↦ h u z s + s) 1 (x z) - spatialDeriv (fun s ↦ s + h z u s) 1 (x u)`
(`∂∇_{u,z}/∂∇_z - ∂∇_{u,z}/∂∇_u`) over `z ∈ G.neighborFinset u` so each summand equals
`∂∇_u/∂∇_z`. -/
noncomputable def equivSpatialTDRate (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → ℝ → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  ∑ z ∈ G.neighborFinset u,
    (spatialDeriv (h z u) 1 (x u) +
      (spatialDeriv (fun s ↦ h u z s + s) 1 (x z) -
        spatialDeriv (fun s ↦ s + h z u s) 1 (x u)))

/-- Definitional expansion of `equivSpatialTDRate`. -/
theorem equivSpatialTDRate_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → ℝ → ℝ) (x : V → ℝ) (u : V) :
    equivSpatialTDRate G h x u =
      ∑ z ∈ G.neighborFinset u,
        (spatialDeriv (h z u) 1 (x u) +
          (spatialDeriv (fun s ↦ h u z s + s) 1 (x z) -
            spatialDeriv (fun s ↦ s + h z u s) 1 (x u))) := by rfl

/-- First-order spatial TD dynamics identifies `equivSpatialTDRate G h x u` with the spatial TD
rate `spatialTDRate G (fun a b ↦ spatialDeriv (h a b) 1 (x b)) u` whenever the coupling maps are
`C^1` at the evaluation points. -/
theorem equivSpatialTDRate_eq_spatialTDRate (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → ℝ → ℝ) (x : V → ℝ) (u : V)
    (hh_zu : ∀ z ∈ G.neighborFinset u, ContDiffAt ℝ (1 : ℕ) (h z u) (x u))
    (hh_uz : ∀ z ∈ G.neighborFinset u, ContDiffAt ℝ (1 : ℕ) (h u z) (x z)) :
    equivSpatialTDRate G h x u =
      spatialTDRate G (fun a b ↦ spatialDeriv (h a b) 1 (x b)) u := by
  rw [equivSpatialTDRate_def, spatialTDRate_def]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  linarith [spatialTD_dynamics (n := 1) Nat.one_pos (hh_zu z hz) (hh_uz z hz)]

/-- Equivalence between maximal traffic distribution of the spatial TD rate associated with `C^1`
pairwise couplings `h` and all pairwise ratios of the sign-repaired differential rate
`equivSpatialTDRate G h x` equaling `1`. -/
theorem isMaximallyDistributed_iff_equiv (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → V → ℝ → ℝ) (x : V → ℝ)
    (hh : ∀ u : V, ∀ z ∈ G.neighborFinset u,
      ContDiffAt ℝ (1 : ℕ) (h z u) (x u) ∧ ContDiffAt ℝ (1 : ℕ) (h u z) (x z)) :
    IsMaximallyDistributed (spatialTDRate G (fun a b ↦ spatialDeriv (h a b) 1 (x b))) ↔
      ∀ u v : V, equivSpatialTDRate G h x u / equivSpatialTDRate G h x v = 1 := by
  have heq : ∀ w : V, equivSpatialTDRate G h x w =
      spatialTDRate G (fun a b ↦ spatialDeriv (h a b) 1 (x b)) w := fun w ↦
    equivSpatialTDRate_eq_spatialTDRate G h x w (fun z hz ↦ (hh w z hz).1)
      (fun z hz ↦ (hh w z hz).2)
  simp only [isMaximallyDistributed_iff, relTrafficRate_apply, heq]

/-- Link-flow formulation of the equivalent maximal traffic distribution characterization using
the sign-repaired link-node derivative difference `∂∇_{u,z}/∂∇_z - ∂∇_{u,z}/∂∇_u`: when
parameterized link flows `F u z` realize `(s, h z u s)` as node TDs along each directed edge
`(u, z)`, maximal traffic distribution of `spatialTDRate` is equivalent to all pairwise ratios of
the sign-repaired link-TD differential sums equaling `1`. -/
theorem linkTD_isMaximallyDistributed_iff_equiv [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ → V → V → ℝ) (h : V → V → ℝ → ℝ) (x : V → ℝ)
    (hF : ∀ u z, G.Adj u z → ∀ s, IsLinkFlow G (F u z s))
    (hF_src : ∀ u z, G.Adj u z → ∀ s, nodeTD G (F u z s) u = s)
    (hF_dst : ∀ u z, G.Adj u z → ∀ s, nodeTD G (F u z s) z = h z u s)
    (hh : ∀ u : V, ∀ z ∈ G.neighborFinset u,
      ContDiffAt ℝ (1 : ℕ) (h z u) (x u) ∧ ContDiffAt ℝ (1 : ℕ) (h u z) (x z)) :
    IsMaximallyDistributed (spatialTDRate G (fun a b ↦ spatialDeriv (h a b) 1 (x b))) ↔
      ∀ u v : V,
        (∑ z ∈ G.neighborFinset u,
          (spatialDeriv (h z u) 1 (x u) +
            (spatialDeriv (fun s ↦ linkTD (F z u s) u z) 1 (x z) -
              spatialDeriv (fun s ↦ linkTD (F u z s) u z) 1 (x u)))) /
        (∑ z ∈ G.neighborFinset v,
          (spatialDeriv (h z v) 1 (x v) +
            (spatialDeriv (fun s ↦ linkTD (F z v s) v z) 1 (x z) -
              spatialDeriv (fun s ↦ linkTD (F v z s) v z) 1 (x v)))) = 1 := by
  have hsum : ∀ w : V,
      (∑ z ∈ G.neighborFinset w,
        (spatialDeriv (h z w) 1 (x w) +
          (spatialDeriv (fun s ↦ linkTD (F z w s) w z) 1 (x z) -
            spatialDeriv (fun s ↦ linkTD (F w z s) w z) 1 (x w)))) =
        equivSpatialTDRate G h x w := fun w ↦ by
    rw [equivSpatialTDRate_def]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hadj : G.Adj w z := (mem_neighborFinset G w z).mp hz
    have hdiff := linkTD_spatialTD_dynamics hadj Nat.one_pos (hF w z hadj) (hF z w hadj.symm)
      (hF_src w z hadj) (hF_dst w z hadj) (hF_src z w hadj.symm) (hF_dst z w hadj.symm)
      (hh w z hz).1 (hh w z hz).2
    linarith [spatialTD_dynamics (n := 1) Nat.one_pos (hh w z hz).1 (hh w z hz).2]
  simp only [isMaximallyDistributed_iff_equiv G h x hh, hsum]

/-- Connected five-vertex star graph `K_{1,4}` on `Fin 5` with hub `0` adjacent to leaves
`1, 2, 3, 4`. -/
def starFiveGraph : SimpleGraph (Fin 5) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [Or.inr ⟨h2, h1⟩, Or.inl ⟨h2, h1⟩]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, hne⟩ | ⟨hne, h0⟩ <;> exact hne h0⟩

/-- Adjacency characterization for `starFiveGraph`. -/
theorem starFiveGraph_adj (a b : Fin 5) :
    starFiveGraph.Adj a b ↔ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by exact Iff.rfl

/-- Decidable adjacency instance for `starFiveGraph`. -/
scoped instance instDecidableRelStarFiveGraphAdj : DecidableRel starFiveGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (starFiveGraph_adj a b).symm

/-- `starFiveGraph` is connected. -/
theorem starFiveGraph_connected : starFiveGraph.Connected where
  preconnected u v := by
    have h0 : ∀ w : Fin 5, starFiveGraph.Reachable 0 w := fun w ↦
      if hw : w = 0 then hw ▸ Reachable.rfl else Adj.reachable (Or.inl ⟨rfl, hw⟩)
    exact (h0 u).symm.trans (h0 v)

private noncomputable def starLeafFlow (d : Fin 5 → ℝ) (s : ℝ) (a b : Fin 5) : ℝ :=
  if a = 0 ∧ b ≠ 0 then 10 + 10 * s ^ 2 + (1 / 2) * d b * s
  else if a ≠ 0 ∧ b = 0 then 10 + 10 * s ^ 2 - (1 / 2) * d a * s else 0

private lemma isPosLinkFlow_starLeafFlow {d : Fin 5 → ℝ} (hd : ∀ k, |d k| ≤ 3) (s : ℝ) :
    IsPosLinkFlow starFiveGraph (starLeafFlow d s) := by
  rw [isPosLinkFlow_iff, isLinkFlow_iff]
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [starFiveGraph_adj] at hab; dsimp only [starLeafFlow]
    split_ifs with h1 h2 <;> [exact absurd (Or.inl h1) hab; exact absurd (Or.inr h2) hab; rfl]
  · rw [starFiveGraph_adj] at hab; dsimp only [starLeafFlow]
    rcases hab with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hb⟩ h]
      nlinarith [sq_nonneg s, sq_nonneg (s + d b), (abs_le.mp (hd b)).1, (abs_le.mp (hd b)).2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' : a = 0 ∧ (0 : Fin 5) ≠ 0 ↦ h'.2 rfl),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, rfl⟩ h]
      nlinarith [sq_nonneg s, sq_nonneg (s - d a), (abs_le.mp (hd a)).1, (abs_le.mp (hd a)).2]

private lemma nodeTD_starLeafFlow_zero {d : Fin 5 → ℝ} (hd0 : d 0 = 0)
    (hd : ∀ k, |d k| ≤ 3) (s : ℝ) :
    nodeTD starFiveGraph (starLeafFlow d s) 0 = -(∑ k : Fin 5, d k) * s := by
  rw [(isPosLinkFlow_starLeafFlow hd s).isLinkFlow.nodeTD_eq_univ_sum]
  have hterm : ∀ z : Fin 5, starLeafFlow d s z 0 - starLeafFlow d s 0 z = -(d z * s) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [starLeafFlow, hd0]
    · simp [starLeafFlow, hz]; ring
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring

private lemma nodeTD_starLeafFlow_ne_zero {d : Fin 5 → ℝ} (hd : ∀ j, |d j| ≤ 3)
    {k : Fin 5} (hk : k ≠ 0) (s : ℝ) :
    nodeTD starFiveGraph (starLeafFlow d s) k = d k * s := by
  rw [(isPosLinkFlow_starLeafFlow hd s).isLinkFlow.nodeTD_eq_univ_sum, Finset.sum_eq_single 0]
  · simp [starLeafFlow, hk]; ring
  · intro z _ hz0; simp [starLeafFlow, hk, hz0]
  · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0

private noncomputable def starEdgeProfile (u z k : Fin 5) : ℝ :=
  if u = 0 ∧ z ≠ 0 then if k = z then 2 else if k = (if z = 1 then 2 else 1) then -3 else 0
  else if u ≠ 0 ∧ z = 0 then
    if k = u then 1 else if k = (if u = 1 then 2 else 1) then -(3 / 2) else 0
  else 0

private noncomputable def starSlope (a b : Fin 5) : ℝ :=
  if a = 0 ∧ b ≠ 0 then 1 / 2 else if a ≠ 0 ∧ b = 0 then 2 else 1

/-- Concrete counterexample on the connected five-vertex star graph `starFiveGraph` (`Fin 5`)
refuting the un-repaired `∂∇_{u,z}/∂∇_u - ∂∇_{u,z}/∂∇_z` difference sign in the link-TD
differential ratio: smooth mutual-inverse linear couplings `h` realized by strictly positive link
flows `F u z s` (`IsPosLinkFlow`) give uniform positive spatial TD rate `square = fun _ ↦ 2`
(hence `IsMaximallyDistributed square`), whereas using
`spatialDeriv (fun s ↦ linkTD (F u z s) u z) 1 (x u) -
spatialDeriv (fun s ↦ linkTD (F z u s) u z) 1 (x z)` yields ratio `14 / (-1) = -14 ≠ 1` at
`(0, 1)`. -/
theorem prop_mtdc_literal_sign_counterexample :
    starFiveGraph.Connected ∧
    ∃ (F : Fin 5 → Fin 5 → ℝ → Fin 5 → Fin 5 → ℝ) (h : Fin 5 → Fin 5 → ℝ → ℝ) (x : Fin 5 → ℝ),
      (∀ u z : Fin 5, ∀ s : ℝ, IsPosLinkFlow starFiveGraph (F u z s)) ∧
      (∀ u z : Fin 5, starFiveGraph.Adj u z → ∀ s : ℝ, nodeTD starFiveGraph (F u z s) u = s) ∧
      (∀ u z : Fin 5, starFiveGraph.Adj u z →
        ∀ s : ℝ, nodeTD starFiveGraph (F u z s) z = h z u s) ∧
      (∀ u z : Fin 5, ContDiff ℝ (1 : ℕ) (h u z)) ∧
      (∀ u z : Fin 5, starFiveGraph.Adj u z → ∀ s : ℝ, h u z (h z u s) = s) ∧
      let square := spatialTDRate starFiveGraph (fun a b ↦ spatialDeriv (h a b) 1 (x b))
      (∀ w : Fin 5, square w = 2) ∧
      IsMaximallyDistributed square ∧
      (∑ z ∈ starFiveGraph.neighborFinset 0,
        (spatialDeriv (h z 0) 1 (x 0) +
          (spatialDeriv (fun s ↦ linkTD (F 0 z s) 0 z) 1 (x 0) -
            spatialDeriv (fun s ↦ linkTD (F z 0 s) 0 z) 1 (x z)))) /
      (∑ z ∈ starFiveGraph.neighborFinset 1,
        (spatialDeriv (h z 1) 1 (x 1) +
          (spatialDeriv (fun s ↦ linkTD (F 1 z s) 1 z) 1 (x 1) -
            spatialDeriv (fun s ↦ linkTD (F z 1 s) 1 z) 1 (x z)))) = -14 ∧
      ¬ ∀ u v : Fin 5,
        (∑ z ∈ starFiveGraph.neighborFinset u,
          (spatialDeriv (h z u) 1 (x u) +
            (spatialDeriv (fun s ↦ linkTD (F u z s) u z) 1 (x u) -
              spatialDeriv (fun s ↦ linkTD (F z u s) u z) 1 (x z)))) /
        (∑ z ∈ starFiveGraph.neighborFinset v,
          (spatialDeriv (h z v) 1 (x v) +
            (spatialDeriv (fun s ↦ linkTD (F v z s) v z) 1 (x v) -
              spatialDeriv (fun s ↦ linkTD (F z v s) v z) 1 (x v)))) = 1 := by
  refine ⟨starFiveGraph_connected, ?_⟩
  let F : Fin 5 → Fin 5 → ℝ → Fin 5 → Fin 5 → ℝ :=
    fun u z s ↦ starLeafFlow (starEdgeProfile u z) s
  let h : Fin 5 → Fin 5 → ℝ → ℝ := fun a b s ↦ starSlope a b * s
  let x : Fin 5 → ℝ := fun _ ↦ 0
  have hprof_le : ∀ u z k : Fin 5, |starEdgeProfile u z k| ≤ 3 := fun u z k ↦ by
    dsimp only [starEdgeProfile]; split_ifs <;> norm_num
  have hprof0 : ∀ u z : Fin 5, starEdgeProfile u z 0 = 0 := fun u z ↦ by
    fin_cases u <;> fin_cases z <;> simp [starEdgeProfile]
  have hpos : ∀ u z : Fin 5, ∀ s : ℝ, IsPosLinkFlow starFiveGraph (F u z s) :=
    fun u z s ↦ isPosLinkFlow_starLeafFlow (hprof_le u z) s
  have hsrc : ∀ u z : Fin 5, starFiveGraph.Adj u z →
      ∀ s : ℝ, nodeTD starFiveGraph (F u z s) u = s := fun u z hadj s ↦ by
    rw [starFiveGraph_adj] at hadj; rcases hadj with ⟨rfl, hz⟩ | ⟨hu, rfl⟩
    · dsimp only [F]; rw [nodeTD_starLeafFlow_zero (hprof0 0 z) (hprof_le 0 z) s]
      have hsum : ∑ k : Fin 5, starEdgeProfile 0 z k = -1 := by
        fin_cases z <;> simp_all [starEdgeProfile, Fin.sum_univ_five] <;> norm_num
      rw [hsum]; ring
    · dsimp only [F]; rw [nodeTD_starLeafFlow_ne_zero (hprof_le u 0) hu s]
      simp [starEdgeProfile, hu]
  have hdst : ∀ u z : Fin 5, starFiveGraph.Adj u z →
      ∀ s : ℝ, nodeTD starFiveGraph (F u z s) z = h z u s := fun u z hadj s ↦ by
    rw [starFiveGraph_adj] at hadj; rcases hadj with ⟨rfl, hz⟩ | ⟨hu, rfl⟩
    · dsimp only [F]; rw [nodeTD_starLeafFlow_ne_zero (hprof_le 0 z) hz s]
      simp [starEdgeProfile, h, starSlope, hz]
    · dsimp only [F]; rw [nodeTD_starLeafFlow_zero (hprof0 u 0) (hprof_le u 0) s]
      have hsum : ∑ k : Fin 5, starEdgeProfile u 0 k = -(1 / 2) := by
        fin_cases u <;> simp_all [starEdgeProfile, Fin.sum_univ_five] <;> norm_num
      simp [h, starSlope, hu, hsum]
  have hcd : ∀ u z : Fin 5, ContDiff ℝ (1 : ℕ) (h u z) := fun _ _ ↦ contDiff_const.mul contDiff_id
  have hinv : ∀ u z : Fin 5, starFiveGraph.Adj u z → ∀ s : ℝ, h u z (h z u s) = s := by
    intro u z hadj s; rw [starFiveGraph_adj] at hadj
    rcases hadj with ⟨rfl, hz⟩ | ⟨hu, rfl⟩ <;> simp [h, starSlope, *]
  have hderiv : ∀ a b : Fin 5, spatialDeriv (h a b) 1 0 = starSlope a b := fun a b ↦ by
    have hd := (hasDerivAt_id (0 : ℝ)).const_mul (starSlope a b)
    rw [spatialDeriv_one]; rw [mul_one] at hd; exact hd.deriv
  have hnb0 : starFiveGraph.neighborFinset 0 = {1, 2, 3, 4} := by
    ext z; rw [mem_neighborFinset, starFiveGraph_adj]; fin_cases z <;> simp
  have hnb_ne : ∀ w : Fin 5, w ≠ 0 → starFiveGraph.neighborFinset w = {0} := fun w hw ↦ by
    ext z; rw [mem_neighborFinset, starFiveGraph_adj]; simp [hw]
  have hsq : ∀ w : Fin 5,
      spatialTDRate starFiveGraph (fun a b ↦ spatialDeriv (h a b) 1 (x b)) w = 2 := fun w ↦ by
    rw [spatialTDRate_def]; simp only [x, hderiv]; by_cases hw : w = 0
    · subst hw; rw [hnb0]; simp [starSlope]; norm_num
    · rw [hnb_ne w hw, Finset.sum_singleton]; simp [starSlope, hw]
  let lit : Fin 5 → ℝ := fun w ↦ ∑ z ∈ starFiveGraph.neighborFinset w,
    (spatialDeriv (h z w) 1 (x w) + (spatialDeriv (fun s ↦ linkTD (F w z s) w z) 1 (x w) -
      spatialDeriv (fun s ↦ linkTD (F z w s) w z) 1 (x z)))
  have hlit_term : ∀ w z : Fin 5, starFiveGraph.Adj w z →
      spatialDeriv (h z w) 1 (x w) + (spatialDeriv (fun s ↦ linkTD (F w z s) w z) 1 (x w) -
        spatialDeriv (fun s ↦ linkTD (F z w s) w z) 1 (x z)) =
        2 * starSlope z w - starSlope w z := fun w z hadj ↦ by
    have hdiff := linkTD_spatialTD_dynamics hadj Nat.one_pos
      (fun s ↦ (hpos w z s).isLinkFlow) (fun s ↦ (hpos z w s).isLinkFlow)
      (hsrc w z hadj) (hdst w z hadj) (hsrc z w hadj.symm) (hdst z w hadj.symm)
      ((hcd z w).contDiffAt (x := x w)) ((hcd w z).contDiffAt (x := x z))
    dsimp only [x] at hdiff ⊢; rw [hdiff, hderiv, hderiv]; ring
  have hlit0 : lit 0 = 14 := by
    dsimp only [lit]; rw [Finset.sum_congr rfl fun z hz ↦
      hlit_term 0 z ((mem_neighborFinset starFiveGraph 0 z).mp hz), hnb0]
    simp [starSlope]; norm_num
  have hlit1 : lit 1 = -1 := by
    dsimp only [lit]; rw [Finset.sum_congr rfl fun z hz ↦
      hlit_term 1 z ((mem_neighborFinset starFiveGraph 1 z).mp hz),
      hnb_ne 1 (by decide), Finset.sum_singleton]; simp [starSlope]; norm_num
  refine ⟨F, h, x, hpos, hsrc, hdst, hcd, hinv, hsq, ?_, ?_, ?_⟩
  · rw [isMaximallyDistributed_iff]; intro u v; rw [relTrafficRate_apply, hsq u, hsq v]; norm_num
  · change lit 0 / lit 1 = -14; rw [hlit0, hlit1]; norm_num
  · intro H; have h01 : lit 0 / lit 1 = 1 := H 0 1; rw [hlit0, hlit1] at h01; norm_num at h01

end EquivalentCondition

section Symmetry

/-- If two nodes `u` and `w` have equal positive relative traffic rate `γ > 0` with respect to an
intermediate node `v`, then the end-to-end relative traffic rates between `u` and `w` in both
directions equal `1`. -/
theorem symm_maximal_distribution {V : Type*} {square : V → ℝ} {u v w : V} {γ : ℝ}
    (hγ : 0 < γ) (huv : relTrafficRate square u v = γ) (hwv : relTrafficRate square w v = γ) :
    relTrafficRate square u w = 1 ∧ relTrafficRate square w u = 1 := by
  rw [relTrafficRate_apply] at huv hwv ⊢; rw [relTrafficRate_apply]
  have hv_ne : square v ≠ 0 := fun hv0 ↦ by rw [hv0, div_zero] at huv; exact hγ.ne huv
  have hu : square u = γ * square v := (div_eq_iff hv_ne).mp huv
  have hw : square w = γ * square v := (div_eq_iff hv_ne).mp hwv
  have hw_ne : square w ≠ 0 := hw ▸ mul_ne_zero hγ.ne' hv_ne
  exact ⟨by rw [hu.trans hw.symm, div_self hw_ne], by rw [hu.trans hw.symm, div_self hw_ne]⟩

/-- Boundary-regime sharpness witness for `0 < γ` in `symm_maximal_distribution`: when
`square u = square w = 0` and `square v = 1`, both `relTrafficRate square u v` and
`relTrafficRate square w v` equal `0`, whereas `square w = 0` leaves `relTrafficRate square u w`
with a vanishing denominator so `relTrafficRate square u w ≠ 1` under totalized division. -/
theorem symm_maximal_distribution_counterexample_zero :
    ∃ square : Fin 3 → ℝ, relTrafficRate square 0 1 = 0 ∧ relTrafficRate square 2 1 = 0 ∧
      relTrafficRate square 0 2 ≠ 1 := by
  refine ⟨![0, 1, 0], ?_, ?_, ?_⟩ <;> simp

end Symmetry

section Localization

private lemma eq_and_ne_zero_of_div_eq_one {a b : ℝ} (h : a / b = 1) :
    a = b ∧ a ≠ 0 ∧ b ≠ 0 := by
  have hb : b ≠ 0 := fun hb0 ↦ by rw [hb0, div_zero] at h; exact zero_ne_one h
  have hab : a = b := (div_eq_one_iff_eq hb).mp h
  exact ⟨hab, hab ▸ hb, hb⟩

/-- Along any walk `p : G.Walk u v` of length at least `1`, local maximal traffic distribution
forces `square u = square v` and `square u ≠ 0`. -/
theorem walk_square_eq_of_local {V : Type*} {G : SimpleGraph V} {square : V → ℝ}
    (hloc : IsLocallyMaximallyDistributed G square) :
    ∀ {u v : V} (p : G.Walk u v), 1 ≤ p.length → square u = square v ∧ square u ≠ 0 := by
  intro u v p; induction p with
  | nil => exact fun hlen ↦ absurd hlen (by simp)
  | @cons u w v huw q ih =>
    intro _
    have hedge := eq_and_ne_zero_of_div_eq_one (by simpa using hloc u w huw)
    cases q with
    | nil => exact ⟨hedge.1, hedge.2.1⟩
    | cons _ _ => exact ⟨hedge.1.trans (ih (by simp)).1, hedge.2.1⟩

/-- Generalized localization theorem: on any connected graph `G` in which every vertex either has
at least one neighbor or has nonzero spatial TD rate, global and local maximal traffic
distribution are equivalent. -/
theorem isMaximallyDistributed_iff_local_of_adj_or_ne_zero {V : Type*} {G : SimpleGraph V}
    {square : V → ℝ} (hconn : G.Connected)
    (hsupp : ∀ u : V, (∃ v : V, G.Adj u v) ∨ square u ≠ 0) :
    IsMaximallyDistributed square ↔ IsLocallyMaximallyDistributed G square := by
  refine ⟨IsMaximallyDistributed.isLocallyMaximallyDistributed, fun hloc u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    rcases hsupp u with ⟨w, huw⟩ | hne
    · have hedge := eq_and_ne_zero_of_div_eq_one (by simpa using hloc u w huw)
      rw [relTrafficRate_apply, div_self hedge.2.1]
    · rw [relTrafficRate_apply, div_self hne]
  · obtain ⟨p, _⟩ := hconn.exists_isPath u v
    have hp_len : 1 ≤ p.length := Nat.one_le_iff_ne_zero.mpr
      (Walk.length_eq_zero_iff.not.mpr (Walk.not_nil_of_ne huv))
    have hwalk := walk_square_eq_of_local hloc p hp_len
    rw [relTrafficRate_apply, hwalk.1, div_self (hwalk.1 ▸ hwalk.2)]

/-- Localization theorem on connected nontrivial graphs: when `G` is connected and `V` has at
least two distinct vertices, global maximal traffic distribution is equivalent to local maximal
traffic distribution across edges of `G`. -/
theorem isMaximallyDistributed_iff_local_of_connected {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} {square : V → ℝ} (hconn : G.Connected) :
    IsMaximallyDistributed square ↔ IsLocallyMaximallyDistributed G square := by
  refine isMaximallyDistributed_iff_local_of_adj_or_ne_zero hconn fun u ↦ Or.inl ?_
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨p, _⟩ := hconn.exists_isPath u v
  cases p with
  | nil => exact absurd rfl huv.symm
  | @cons _ w _ huw _ => exact ⟨w, huw⟩

/-- Disconnected four-vertex graph on `Fin 4` consisting of the two disjoint edges `{0, 1}` and
`{2, 3}`. -/
def disconnectedGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Adjacency characterization for `disconnectedGraph`. -/
theorem disconnectedGraph_adj (a b : Fin 4) :
    disconnectedGraph.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
  exact Iff.rfl

/-- Decidable adjacency instance for `disconnectedGraph`. -/
scoped instance instDecidableRelDisconnectedGraphAdj : DecidableRel disconnectedGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (disconnectedGraph_adj a b).symm

/-- Disconnected-network counterexample to unrestricted localization: `disconnectedGraph`
(`Fin 4` with disjoint edges `{0, 1}` and `{2, 3}`) is not connected, and smooth linear couplings
`h` realize the spatial TD rate profile `![1, 1, 2, 2]`, which satisfies
`IsLocallyMaximallyDistributed` across every edge yet fails `IsMaximallyDistributed`
(`relTrafficRate square 0 2 = 1 / 2 ≠ 1`). -/
theorem disconnected_local_not_global_counterexample :
    ¬ disconnectedGraph.Connected ∧
    ∃ (h : Fin 4 → Fin 4 → ℝ → ℝ) (x : Fin 4 → ℝ),
      (∀ u z : Fin 4, ContDiff ℝ (1 : ℕ) (h u z)) ∧
      let square := spatialTDRate disconnectedGraph (fun a b ↦ spatialDeriv (h a b) 1 (x b))
      square = ![1, 1, 2, 2] ∧
      IsLocallyMaximallyDistributed disconnectedGraph square ∧
      ¬ IsMaximallyDistributed square := by
  have hnot_conn : ¬ disconnectedGraph.Connected := fun hconn ↦ by
    obtain ⟨p, _⟩ := hconn.exists_isPath 0 2
    have hreach : ∀ {u v : Fin 4}, disconnectedGraph.Walk u v →
        (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) := by
      intro u v q; induction q with
      | nil => exact id
      | @cons a b _ hab _ ih =>
        intro ha; apply ih; rw [disconnectedGraph_adj] at hab
        rcases ha with rfl | rfl <;> fin_cases b <;> simp_all
    have h2 := hreach p (Or.inl rfl); omega
  let w : Fin 4 → ℝ := ![1, 1, 2, 2]
  let h : Fin 4 → Fin 4 → ℝ → ℝ := fun a _ s ↦ w a * s
  refine ⟨hnot_conn, h, fun _ ↦ 0, fun _ _ ↦ contDiff_const.mul contDiff_id, ?_⟩
  have hderiv : ∀ a b : Fin 4, spatialDeriv (h a b) 1 0 = w a := fun a b ↦ by
    rw [spatialDeriv_one]
    have hd := (hasDerivAt_id (0 : ℝ)).const_mul (w a); rw [mul_one] at hd; exact hd.deriv
  have hnb0 : disconnectedGraph.neighborFinset 0 = {1} := by
    ext z; rw [mem_neighborFinset, disconnectedGraph_adj]; fin_cases z <;> simp
  have hnb1 : disconnectedGraph.neighborFinset 1 = {0} := by
    ext z; rw [mem_neighborFinset, disconnectedGraph_adj]; fin_cases z <;> simp
  have hnb2 : disconnectedGraph.neighborFinset 2 = {3} := by
    ext z; rw [mem_neighborFinset, disconnectedGraph_adj]; fin_cases z <;> simp
  have hnb3 : disconnectedGraph.neighborFinset 3 = {2} := by
    ext z; rw [mem_neighborFinset, disconnectedGraph_adj]; fin_cases z <;> simp
  have hsq : spatialTDRate disconnectedGraph (fun a b ↦ spatialDeriv (h a b) 1 0) = w := by
    funext u; rw [spatialTDRate_def]; simp only [hderiv]
    fin_cases u <;> dsimp <;> [rw [hnb0]; rw [hnb1]; rw [hnb2]; rw [hnb3]] <;> simp [w]
  refine ⟨hsq, ?_, ?_⟩
  · rw [hsq, isLocallyMaximallyDistributed_iff]; intro u v huv; rw [disconnectedGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all [w]
  · rw [hsq, isMaximallyDistributed_iff]; intro hmax; have h02 := hmax 0 2; simp [w] at h02

/-- Trivial-graph boundary-regime witness explaining the `[Nontrivial V]` (or nonzero-rate)
hypothesis in `isMaximallyDistributed_iff_local_of_connected`: on the edgeless single-vertex
graph `⊥ : SimpleGraph (Fin 1)` with zero rate profile, `IsLocallyMaximallyDistributed` holds
vacuously because there are no edges, whereas `relTrafficRate` has a vanishing denominator so
`IsMaximallyDistributed` does not hold under totalized real division. -/
theorem singleton_zero_local_not_global_counterexample :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      IsLocallyMaximallyDistributed (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ (0 : ℝ)) ∧
      ¬ IsMaximallyDistributed (fun _ : Fin 1 ↦ (0 : ℝ)) := by
  refine ⟨Connected.of_subsingleton, fun _ _ huv ↦ False.elim huv, fun hmax ↦ ?_⟩
  have h00 := hmax 0 0; simp at h00

end Localization

section EpsilonDistribution

/-- Under `ε`-approximate neighborhood traffic distribution with `0 ≤ ε < 1` and strictly positive
spatial TD rates `0 < square x`, the end-to-end relative traffic rate along any walk
`p : G.Walk u v` satisfies `(1 - ε) ^ p.length ≤ relTrafficRate square u v` and
`relTrafficRate square u v ≤ (1 + ε) ^ p.length`. -/
theorem walk_relTrafficRate_bounds_of_epsilon {V : Type*} {G : SimpleGraph V} {square : V → ℝ}
    {ε : ℝ} (heps : IsEpsilonDistributed G square ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hpos : ∀ x : V, 0 < square x) {u v : V} (p : G.Walk u v) :
    (1 - ε) ^ p.length ≤ relTrafficRate square u v ∧
      relTrafficRate square u v ≤ (1 + ε) ^ p.length := by
  induction p with
  | @nil u => simp [div_self (hpos u).ne']
  | @cons u w v huw q ih =>
    have habs := (abs_sub_le_iff).mp (by simpa [relTrafficRate_apply] using heps u w huw)
    have hedge : 1 - ε ≤ square u / square w ∧ square u / square w ≤ 1 + ε :=
      ⟨by linarith [habs.2], by linarith [habs.1]⟩
    have htail : (1 - ε) ^ q.length ≤ square w / square v ∧
        square w / square v ≤ (1 + ε) ^ q.length := by simpa only [relTrafficRate_apply] using ih
    rw [Walk.length_cons, pow_succ', pow_succ', relTrafficRate_apply,
      ← div_mul_div_cancel₀ (hpos w).ne']
    exact ⟨mul_le_mul hedge.1 htail.1 (pow_nonneg (by linarith) q.length) (by linarith),
      mul_le_mul hedge.2 htail.2 (div_nonneg (hpos w).le (hpos v).le) (by linarith)⟩

end EpsilonDistribution

end Papers.arxiv_2404_03066
