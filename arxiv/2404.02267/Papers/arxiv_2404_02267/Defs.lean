module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Dirac-type Theorems for
Inhomogenous Random Graphs", arXiv:2404.02267, https://arxiv.org/abs/2404.02267. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Data.Set.Card

/-!
# Definitions and Structural Preliminaries for Inhomogeneous Random Graphs

This module formalizes the core probability-assignment conditions, graph events, and structural
implications from Section 2 of Ghurumuruhan Ganesan, *Dirac-type Theorems for Inhomogenous Random
Graphs* (`arXiv:2404.02267`), stated on the canonical `SimpleGraph` and
`SimpleGraph.inhomogeneousRandomMeasure` carriers:

1. **Hamiltonian paths (`HasHamiltonianPath`)**: existence of a spanning simple path of length
   `|V| - 1` (`SimpleGraph.Walk.IsHamiltonian`), monotonicity with respect to subgraph inclusion,
   and finite length characterization.
2. **Two-sided good edge-probability assignments (`IsGoodProbAssignment`)**: the two-sided degree
   sum condition `c₁ r p ≤ ∑_{v ∈ S} p(u, v) ≤ c₂ r p` for every vertex `u` and subset
   `S ⊆ V \ {u}` of cardinality `r ≥ α |V|`, together with homogeneous and genuinely inhomogeneous
   inhabitation lemmas.
3. **Near-perfect matchings (`IsNearPerfectMatching`, `HasNearPerfectMatching`)**: matchings
   covering every vertex except at most one (matching the paper's Section 2 convention so odd
   vertex counts are included), exact equivalence with `SimpleGraph.Subgraph.IsPerfectMatching`
   when `|V|` is even, derivation from `HasHamiltonianPath` by selecting alternate path edges, and
   a disconnected counterexample on `Fin 4` showing the converse fails.
4. **One-sided nice edge-probability assignments (`IsNiceProbAssignment`)**: the one-sided lower
   bounds `∑_{w ∈ S₁} p(u, w) ≥ d₁ r p` and `∑_{w₁ ∈ S₁, w₂ ∈ S₂} p(u, w₁) p(w₂, v) ≥ d₂ r p²`
   for distinct vertices `u, v` and disjoint subsets `S₁, S₂ ⊆ V \ {u, v}` of size `r ≥ β |V|`.

## Main declarations

- `Papers.arxiv_2404_02267.HasHamiltonianPath`,
  `Papers.arxiv_2404_02267.IsGoodProbAssignment`,
  `Papers.arxiv_2404_02267.IsNearPerfectMatching`,
  `Papers.arxiv_2404_02267.HasNearPerfectMatching`,
  `Papers.arxiv_2404_02267.IsNiceProbAssignment`.
- `Papers.arxiv_2404_02267.HasHamiltonianPath.hasNearPerfectMatching`,
  `Papers.arxiv_2404_02267.hasNearPerfectMatching_iff_exists_isPerfectMatching`,
  `Papers.arxiv_2404_02267.exists_hasNearPerfectMatching_and_not_hasHamiltonianPath`.
- `Papers.arxiv_2404_02267.isGoodProbAssignment_const`,
  `Papers.arxiv_2404_02267.exists_inhomogeneous_isGoodProbAssignment`,
  `Papers.arxiv_2404_02267.isNiceProbAssignment_const`,
  `Papers.arxiv_2404_02267.exists_inhomogeneous_isNiceProbAssignment`.

## Source correspondence

- `long_path_inhom_sub.tex` (`\label{sec_inhom}`, lines 402–427): inhomogeneous random graph law
  `SimpleGraph.inhomogeneousRandomMeasure`, `HasHamiltonianPath`, and `IsGoodProbAssignment`.
- `long_path_inhom_sub.tex` (lines 603–609):
  `IsNearPerfectMatching`, `HasNearPerfectMatching`, `HasHamiltonianPath.hasNearPerfectMatching`,
  `exists_hasNearPerfectMatching_and_not_hasHamiltonianPath`, and `IsNiceProbAssignment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02267

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset

/-! ### 1. Hamiltonian path event -/

section HamiltonianPath

/-- A simple graph `G` on `V` contains a Hamiltonian path if there exist endpoints `u, v : V` and
a walk `P : G.Walk u v` visiting every vertex of `V` exactly once (`P.IsHamiltonian`). -/
def HasHamiltonianPath {V : Type*} (G : SimpleGraph V) : Prop :=
  let _ := Classical.decEq V
  ∃ u v : V, ∃ P : G.Walk u v, P.IsHamiltonian

/-- Definitional unfolding of `HasHamiltonianPath` under any `DecidableEq V` instance. -/
theorem hasHamiltonianPath_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    HasHamiltonianPath G ↔ ∃ u v : V, ∃ P : G.Walk u v, P.IsHamiltonian := by
  unfold HasHamiltonianPath
  refine exists_congr fun u ↦ exists_congr fun v ↦ exists_congr fun P ↦ ?_
  exact (@Walk.isHamiltonian_iff_isPath_and_forall_mem_support V (Classical.decEq V) G u v P).trans
    (@Walk.isHamiltonian_iff_isPath_and_forall_mem_support V _ G u v P).symm

@[simp]
theorem hasHamiltonianPath_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    HasHamiltonianPath G ↔ ∃ u v : V, ∃ P : G.Walk u v, P.IsHamiltonian :=
  hasHamiltonianPath_def G

/-- Containing a Hamiltonian path is monotone under adding edges (`G ≤ H`). -/
theorem HasHamiltonianPath.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : HasHamiltonianPath G) : HasHamiltonianPath H := by
  classical
  rw [hasHamiltonianPath_iff] at hG ⊢
  obtain ⟨u, v, P, hP⟩ := hG
  exact ⟨u, v, P.mapLe hle, hP.mapLe hle⟩

/-- Every simple graph on a nonempty subsingleton vertex type has a trivial length-`0` Hamiltonian
path. -/
theorem hasHamiltonianPath_of_subsingleton {V : Type*} [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : HasHamiltonianPath G := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  rw [hasHamiltonianPath_iff]
  exact ⟨u, u, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩

/-- Equivalent characterization of `HasHamiltonianPath` on a finite vertex type: there exists a
simple path in `G` of maximum possible length `Fintype.card V - 1`. -/
theorem hasHamiltonianPath_iff_exists_isPath_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    HasHamiltonianPath G ↔
      ∃ u v : V, ∃ P : G.Walk u v, P.IsPath ∧ P.length = Fintype.card V - 1 := by
  classical
  rw [hasHamiltonianPath_iff]
  refine exists_congr fun u ↦ exists_congr fun v ↦ exists_congr fun P ↦ ?_
  exact Walk.isHamiltonian_iff_isPath_and_length_eq

end HamiltonianPath

/-! ### 2. Two-sided `(α, c₁, c₂, p)`-good edge-probability assignments -/

section GoodProbAssignment

/-- An edge-probability assignment `prob : Sym2 V → unitInterval` on a finite vertex type `V` is
`(α, c₁, c₂, p)`-good (Equation (2.2) of `arXiv:2404.02267`) if for every vertex `u : V` and every
subset `S ⊆ V \ {u}` of cardinality `S.card ≥ α * Fintype.card V`, the expected degree of `u` into
`S` satisfies `c₁ * S.card * p ≤ ∑ v ∈ S, prob s(u, v) ≤ c₂ * S.card * p`. -/
def IsGoodProbAssignment {V : Type*} [Fintype V] (α c₁ c₂ p : ℝ)
    (prob : Sym2 V → unitInterval) : Prop :=
  ∀ (u : V) (S : Finset V), u ∉ S → α * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    c₁ * (S.card : ℝ) * p ≤ ∑ v ∈ S, (prob s(u, v) : ℝ) ∧
      ∑ v ∈ S, (prob s(u, v) : ℝ) ≤ c₂ * (S.card : ℝ) * p

/-- Definitional unfolding of `IsGoodProbAssignment`. -/
theorem isGoodProbAssignment_def {V : Type*} [Fintype V] (α c₁ c₂ p : ℝ)
    (prob : Sym2 V → unitInterval) :
    IsGoodProbAssignment α c₁ c₂ p prob ↔
      ∀ (u : V) (S : Finset V), u ∉ S → α * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
        c₁ * (S.card : ℝ) * p ≤ ∑ v ∈ S, (prob s(u, v) : ℝ) ∧
          ∑ v ∈ S, (prob s(u, v) : ℝ) ≤ c₂ * (S.card : ℝ) * p :=
  Iff.rfl

@[simp]
theorem isGoodProbAssignment_iff {V : Type*} [Fintype V] {α c₁ c₂ p : ℝ}
    {prob : Sym2 V → unitInterval} :
    IsGoodProbAssignment α c₁ c₂ p prob ↔
      ∀ (u : V) (S : Finset V), u ∉ S → α * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
        c₁ * (S.card : ℝ) * p ≤ ∑ v ∈ S, (prob s(u, v) : ℝ) ∧
          ∑ v ∈ S, (prob s(u, v) : ℝ) ≤ c₂ * (S.card : ℝ) * p :=
  Iff.rfl

/-- Lower bound extracted from `IsGoodProbAssignment`. -/
theorem IsGoodProbAssignment.sum_ge {V : Type*} [Fintype V] {α c₁ c₂ p : ℝ}
    {prob : Sym2 V → unitInterval} (h : IsGoodProbAssignment α c₁ c₂ p prob)
    {u : V} {S : Finset V} (hu : u ∉ S) (hS : α * (Fintype.card V : ℝ) ≤ (S.card : ℝ)) :
    c₁ * (S.card : ℝ) * p ≤ ∑ v ∈ S, (prob s(u, v) : ℝ) :=
  (h u S hu hS).1

/-- Upper bound extracted from `IsGoodProbAssignment`. -/
theorem IsGoodProbAssignment.sum_le {V : Type*} [Fintype V] {α c₁ c₂ p : ℝ}
    {prob : Sym2 V → unitInterval} (h : IsGoodProbAssignment α c₁ c₂ p prob)
    {u : V} {S : Finset V} (hu : u ∉ S) (hS : α * (Fintype.card V : ℝ) ≤ (S.card : ℝ)) :
    ∑ v ∈ S, (prob s(u, v) : ℝ) ≤ c₂ * (S.card : ℝ) * p :=
  (h u S hu hS).2

/-- Every homogeneous edge-probability assignment `fun _ ↦ q` on `V` is `(α, 1, 1, q)`-good for
every `α : ℝ`. -/
theorem isGoodProbAssignment_const (V : Type*) [Fintype V] (α : ℝ) (q : unitInterval) :
    IsGoodProbAssignment (V := V) α 1 1 (q : ℝ) (fun _ ↦ q) := by
  intro u S _ _
  simp [one_mul]

/-- Concrete non-vacuity witness on `Fin n` (`n ≥ 3`): for every `q : unitInterval` with
`0 < (q : ℝ)` and `2 * (q : ℝ) ≤ 1`, there exists a genuinely inhomogeneous (non-constant)
edge-probability assignment on `Fin n` that is `(α, 1, 2, q)`-good for every `α : ℝ`. -/
theorem exists_inhomogeneous_isGoodProbAssignment {n : ℕ} (hn : 3 ≤ n) (α : ℝ)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : 2 * (q : ℝ) ≤ 1) :
    ∃ prob : Sym2 (Fin n) → unitInterval,
      IsGoodProbAssignment α 1 2 (q : ℝ) prob ∧
        ∃ e₁ e₂ : Sym2 (Fin n), ¬ e₁.IsDiag ∧ ¬ e₂.IsDiag ∧ prob e₁ ≠ prob e₂ := by
  let q2 : unitInterval := ⟨2 * (q : ℝ), by linarith [q.2.1], hq1⟩
  let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  let e₁ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨2, by omega⟩)
  let prob : Sym2 (Fin n) → unitInterval := fun e ↦ if e = e₀ then q else q2
  refine ⟨prob, ?_, e₀, e₁, ?_, ?_, ?_⟩
  · intro u S _ _
    constructor
    · calc
        1 * (S.card : ℝ) * (q : ℝ) = ∑ _v ∈ S, (q : ℝ) := by simp [mul_comm]
        _ ≤ ∑ v ∈ S, (prob s(u, v) : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          dsimp only [prob]
          split_ifs
          · exact le_rfl
          · change (q : ℝ) ≤ 2 * (q : ℝ)
            linarith
    · calc
        ∑ v ∈ S, (prob s(u, v) : ℝ) ≤ ∑ _v ∈ S, (2 * (q : ℝ)) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          dsimp only [prob]
          split_ifs
          · linarith
          · exact le_rfl
        _ = 2 * (S.card : ℝ) * (q : ℝ) := by simp [mul_left_comm, mul_comm]
  · simp [e₀, Sym2.mk_isDiag_iff]
  · simp [e₁, Sym2.mk_isDiag_iff]
  · have hne : e₁ ≠ e₀ := by simp [e₀, e₁]
    intro hEq
    have hval := congrArg (fun x : unitInterval ↦ (x : ℝ)) hEq
    simp only [prob, ite_true, hne, ite_false, q2] at hval
    linarith

end GoodProbAssignment

/-! ### 3. Near-perfect matchings and relationship to Hamiltonian paths -/

section NearPerfectMatching

/-- A subgraph `M` of `G` is a near-perfect matching (called a *perfect matching* in Section 2 of
`arXiv:2404.02267`, covering both even and odd vertex counts) if `M` is a matching and at most one
vertex of `V` lies outside `M.support`. -/
def IsNearPerfectMatching {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ (Set.univ \ M.support).ncard ≤ 1

/-- Definitional unfolding of `IsNearPerfectMatching`. -/
theorem isNearPerfectMatching_def {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) :
    IsNearPerfectMatching M ↔ M.IsMatching ∧ (Set.univ \ M.support).ncard ≤ 1 :=
  Iff.rfl

@[simp]
theorem isNearPerfectMatching_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} :
    IsNearPerfectMatching M ↔ M.IsMatching ∧ (Set.univ \ M.support).ncard ≤ 1 :=
  Iff.rfl

/-- `G` contains a near-perfect matching (`E_PER` in `arXiv:2404.02267`). -/
def HasNearPerfectMatching {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ M : G.Subgraph, IsNearPerfectMatching M

/-- Definitional unfolding of `HasNearPerfectMatching`. -/
theorem hasNearPerfectMatching_def {V : Type*} (G : SimpleGraph V) :
    HasNearPerfectMatching G ↔ ∃ M : G.Subgraph, IsNearPerfectMatching M :=
  Iff.rfl

@[simp]
theorem hasNearPerfectMatching_iff {V : Type*} {G : SimpleGraph V} :
    HasNearPerfectMatching G ↔ ∃ M : G.Subgraph, IsNearPerfectMatching M :=
  Iff.rfl

/-- Every spanning perfect matching (`SimpleGraph.Subgraph.IsPerfectMatching`) is a near-perfect
matching. -/
theorem isNearPerfectMatching_of_isPerfectMatching {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : IsNearPerfectMatching M := by
  refine ⟨hM.1, ?_⟩
  rw [hM.1.support_eq_verts, hM.2.verts_eq_univ, Set.sdiff_self, Set.ncard_empty]
  exact Nat.zero_le 1

/-- On a finite vertex type of even cardinality, a subgraph is a near-perfect matching if and only
if it is a spanning perfect matching (`SimpleGraph.Subgraph.IsPerfectMatching`). -/
theorem isNearPerfectMatching_iff_isPerfectMatching_of_even {V : Type*} [Fintype V]
    (heven : Even (Fintype.card V)) {G : SimpleGraph V} {M : G.Subgraph} :
    IsNearPerfectMatching M ↔ M.IsPerfectMatching := by
  refine ⟨fun ⟨hm, hrem⟩ ↦ ⟨hm, ?_⟩, isNearPerfectMatching_of_isPerfectMatching⟩
  classical
  rw [hm.support_eq_verts] at hrem
  have hpart : (Set.univ \ M.verts).ncard + M.verts.ncard = Fintype.card V := by
    have hu := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ M.verts) (Set.toFinite _)
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hu
  have hm_even : Even M.verts.ncard := by
    rw [← Set.coe_toFinset M.verts, Set.ncard_coe_finset]
    exact hm.even_card
  have hzero : (Set.univ \ M.verts).ncard = 0 := by
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hm_even
    omega
  have hempty : Set.univ \ M.verts = ∅ :=
    (Set.ncard_eq_zero (s := Set.univ \ M.verts) (Set.toFinite _)).mp hzero
  intro v
  by_contra hv
  have hmem : v ∈ Set.univ \ M.verts := ⟨Set.mem_univ v, hv⟩
  rw [hempty] at hmem
  exact hmem

/-- On a finite vertex type of even cardinality, `HasNearPerfectMatching G` is equivalent to the
existence of a `SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem hasNearPerfectMatching_iff_exists_isPerfectMatching {V : Type*} [Fintype V]
    (heven : Even (Fintype.card V)) {G : SimpleGraph V} :
    HasNearPerfectMatching G ↔ ∃ M : G.Subgraph, M.IsPerfectMatching :=
  exists_congr fun _ ↦ isNearPerfectMatching_iff_isPerfectMatching_of_even heven

/-- `HasNearPerfectMatching` is monotone under adding edges (`G ≤ H`). -/
theorem HasNearPerfectMatching.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : HasNearPerfectMatching G) : HasNearPerfectMatching H := by
  obtain ⟨M, hm, hrem⟩ := hG
  refine ⟨M.map (Hom.ofLE hle), hm.map_ofLE hle, ?_⟩
  have hverts : (M.map (Hom.ofLE hle)).verts = M.verts := by
    simp [Subgraph.map_verts]
  rw [(hm.map_ofLE hle).support_eq_verts, hverts, ← hm.support_eq_verts]
  exact hrem

/-- Every graph containing a Hamiltonian path contains a near-perfect matching, obtained by
selecting every alternate edge along the Hamiltonian path (Section 2 of `arXiv:2404.02267`,
lines 603–604). -/
theorem HasHamiltonianPath.hasNearPerfectMatching {V : Type*} {G : SimpleGraph V}
    (hG : HasHamiltonianPath G) : HasNearPerfectMatching G := by
  classical
  rw [hasHamiltonianPath_iff] at hG
  obtain ⟨u, v, P, hP⟩ := hG
  let n : ℕ := P.support.length
  let e : Fin n ≃ V := hP.getVertEquiv
  let m : ℕ := n / 2
  let leftIdx : Fin m → Fin n := fun i ↦ ⟨2 * i.1, by omega⟩
  let rightIdx : Fin m → Fin n := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  let s : Set V := Set.range (e ∘ leftIdx)
  let t : Set V := Set.range (e ∘ rightIdx)
  have hleft_inj : Function.Injective (e ∘ leftIdx) :=
    e.injective.comp fun i j hij ↦ by
      have hval : 2 * i.1 = 2 * j.1 := congrArg Fin.val hij
      exact Fin.ext (by omega)
  have hright_inj : Function.Injective (e ∘ rightIdx) :=
    e.injective.comp fun i j hij ↦ by
      have hval : 2 * i.1 + 1 = 2 * j.1 + 1 := congrArg Fin.val hij
      exact Fin.ext (by omega)
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have hEq : leftIdx i = rightIdx j := e.injective hj.symm
    have hval : 2 * i.1 = 2 * j.1 + 1 := congrArg Fin.val hEq
    omega
  let f : s ≃ t :=
    (Equiv.ofInjective (e ∘ leftIdx) hleft_inj).symm.trans
      (Equiv.ofInjective (e ∘ rightIdx) hright_inj)
  have hadj : ∀ x : s, G.Adj x.1 (f x).1 := by
    rintro ⟨_, ⟨i, rfl⟩⟩
    have hsymm :
        (Equiv.ofInjective (e ∘ leftIdx) hleft_inj).symm
          ⟨(e ∘ leftIdx) i, ⟨i, rfl⟩⟩ = i :=
      (Equiv.ofInjective (e ∘ leftIdx) hleft_inj).symm_apply_apply i
    have hf : (f ⟨(e ∘ leftIdx) i, ⟨i, rfl⟩⟩).1 = (e ∘ rightIdx) i := by
      change ((Equiv.ofInjective (e ∘ rightIdx) hright_inj)
        ((Equiv.ofInjective (e ∘ leftIdx) hleft_inj).symm ⟨(e ∘ leftIdx) i, ⟨i, rfl⟩⟩)).1 =
        (e ∘ rightIdx) i
      rw [hsymm, Equiv.ofInjective_apply]
    rw [hf]
    change G.Adj (P.getVert (2 * i.1)) (P.getVert (2 * i.1 + 1))
    have hlt : 2 * i.1 < P.length := by
      have hlen : n = P.length + 1 := Walk.length_support P
      omega
    exact P.adj_getVert_succ hlt
  obtain ⟨M, hMverts, hMmatch⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisj f hadj
  refine ⟨M, hMmatch, ?_⟩
  rw [hMmatch.support_eq_verts, hMverts]
  have hsub : Set.univ \ (s ∪ t) ⊆
      (if hodd : 2 * m < n then {e ⟨2 * m, hodd⟩} else ∅) := by
    intro x hx
    obtain ⟨_, hxnot⟩ := hx
    obtain ⟨k, rfl⟩ := e.surjective x
    by_cases hk : k.1 < 2 * m
    · exfalso
      rcases Nat.even_or_odd k.1 with ⟨i, hi⟩ | ⟨i, hi⟩
      · apply hxnot; left
        refine ⟨⟨i, by omega⟩, ?_⟩
        exact congrArg e (Fin.ext (by dsimp [leftIdx]; omega))
      · apply hxnot; right
        refine ⟨⟨i, by omega⟩, ?_⟩
        exact congrArg e (Fin.ext (by dsimp [rightIdx]; omega))
    · have hk_lt : k.1 < n := k.2
      have hodd : 2 * m < n := by omega
      have hkval : k.1 = 2 * m := by omega
      have hkeq : k = ⟨2 * m, hodd⟩ := Fin.ext hkval
      simp [hodd, hkeq]
  refine (Set.ncard_le_ncard hsub (by split_ifs <;> simp)).trans ?_
  split_ifs <;> simp

/-- The converse of `HasHamiltonianPath.hasNearPerfectMatching` does not hold: on `Fin 4`, two
vertex-disjoint edges form a spanning perfect matching (hence a near-perfect matching), while the
graph is disconnected and therefore admits no Hamiltonian path (Section 2 of `arXiv:2404.02267`,
line 604). -/
theorem exists_hasNearPerfectMatching_and_not_hasHamiltonianPath :
    ∃ G : SimpleGraph (Fin 4),
      (∃ M : G.Subgraph, M.IsPerfectMatching) ∧
        HasNearPerfectMatching G ∧ ¬ HasHamiltonianPath G := by
  let e₁ : Sym2 (Fin 4) := s(0, 1)
  let e₂ : Sym2 (Fin 4) := s(2, 3)
  let G : SimpleGraph (Fin 4) := fromEdgeSet {e₁, e₂}
  have hM : Subgraph.IsPerfectMatching (⊤ : G.Subgraph) := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    fin_cases v
    · refine ⟨1, ?_, ?_⟩
      · simp [G, e₁, e₂]
      · intro y hy; fin_cases y <;> simp [G, e₁, e₂] at hy ⊢
    · refine ⟨0, ?_, ?_⟩
      · simp [G, e₁, e₂]
      · intro y hy; fin_cases y <;> simp [G, e₁, e₂] at hy ⊢
    · refine ⟨3, ?_, ?_⟩
      · simp [G, e₁, e₂]
      · intro y hy; fin_cases y <;> simp [G, e₁, e₂] at hy ⊢
    · refine ⟨2, ?_, ?_⟩
      · simp [G, e₁, e₂]
      · intro y hy; fin_cases y <;> simp [G, e₁, e₂] at hy ⊢
  refine ⟨G, ⟨⊤, hM⟩, ⟨⊤, isNearPerfectMatching_of_isPerfectMatching hM⟩, ?_⟩
  rw [hasHamiltonianPath_iff]
  rintro ⟨u, v, P, hP⟩
  have hconn : G.Connected := hP.connected
  obtain ⟨W⟩ := hconn.preconnected (0 : Fin 4) (2 : Fin 4)
  have hclosed : ∀ x y : Fin 4, G.Adj x y → (x.1 < 2 ↔ y.1 < 2) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [G, e₁, e₂] at hxy ⊢
  have hwalk : ∀ {a b : Fin 4} (Q : G.Walk a b), a.1 < 2 → b.1 < 2 := by
    intro a b Q
    induction Q with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih ((hclosed _ _ hadj).mp ha)
  have h2lt : (2 : Fin 4).1 < 2 := hwalk W (by decide)
  omega

end NearPerfectMatching

/-! ### 4. One-sided `(β, d₁, d₂, p)`-nice edge-probability assignments -/

section NiceProbAssignment

/-- An edge-probability assignment `prob : Sym2 V → unitInterval` on a finite vertex type `V` is
`(β, d₁, d₂, p)`-nice (Equation (2.15) of `arXiv:2404.02267`) if for any two distinct vertices
`u ≠ v` and any two disjoint subsets `S₁, S₂ ⊆ V \ {u, v}` of equal cardinality
`r ≥ β * Fintype.card V`, both one-sided lower bounds hold:
`d₁ * r * p ≤ ∑_{w ∈ S₁} prob(u, w)` and
`d₂ * r * p² ≤ ∑_{w₁ ∈ S₁} ∑_{w₂ ∈ S₂} prob(u, w₁) * prob(w₂, v)`. -/
def IsNiceProbAssignment {V : Type*} [Fintype V] (β d₁ d₂ p : ℝ)
    (prob : Sym2 V → unitInterval) : Prop :=
  ∀ (u v : V), u ≠ v →
    ∀ (S₁ S₂ : Finset V), Disjoint S₁ S₂ →
      u ∉ S₁ → u ∉ S₂ → v ∉ S₁ → v ∉ S₂ →
      S₁.card = S₂.card → β * (Fintype.card V : ℝ) ≤ (S₁.card : ℝ) →
        d₁ * (S₁.card : ℝ) * p ≤ ∑ w ∈ S₁, (prob s(u, w) : ℝ) ∧
          d₂ * (S₁.card : ℝ) * p ^ 2 ≤
            ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, (prob s(u, w₁) : ℝ) * (prob s(w₂, v) : ℝ)

/-- Definitional unfolding of `IsNiceProbAssignment`. -/
theorem isNiceProbAssignment_def {V : Type*} [Fintype V] (β d₁ d₂ p : ℝ)
    (prob : Sym2 V → unitInterval) :
    IsNiceProbAssignment β d₁ d₂ p prob ↔
      ∀ (u v : V), u ≠ v →
        ∀ (S₁ S₂ : Finset V), Disjoint S₁ S₂ →
          u ∉ S₁ → u ∉ S₂ → v ∉ S₁ → v ∉ S₂ →
          S₁.card = S₂.card → β * (Fintype.card V : ℝ) ≤ (S₁.card : ℝ) →
            d₁ * (S₁.card : ℝ) * p ≤ ∑ w ∈ S₁, (prob s(u, w) : ℝ) ∧
              d₂ * (S₁.card : ℝ) * p ^ 2 ≤
                ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, (prob s(u, w₁) : ℝ) * (prob s(w₂, v) : ℝ) :=
  Iff.rfl

@[simp]
theorem isNiceProbAssignment_iff {V : Type*} [Fintype V] {β d₁ d₂ p : ℝ}
    {prob : Sym2 V → unitInterval} :
    IsNiceProbAssignment β d₁ d₂ p prob ↔
      ∀ (u v : V), u ≠ v →
        ∀ (S₁ S₂ : Finset V), Disjoint S₁ S₂ →
          u ∉ S₁ → u ∉ S₂ → v ∉ S₁ → v ∉ S₂ →
          S₁.card = S₂.card → β * (Fintype.card V : ℝ) ≤ (S₁.card : ℝ) →
            d₁ * (S₁.card : ℝ) * p ≤ ∑ w ∈ S₁, (prob s(u, w) : ℝ) ∧
              d₂ * (S₁.card : ℝ) * p ^ 2 ≤
                ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, (prob s(u, w₁) : ℝ) * (prob s(w₂, v) : ℝ) :=
  Iff.rfl

/-- Every homogeneous edge-probability assignment `fun _ ↦ q` on a finite vertex type `V` is
`(β, 1, 1, q)`-nice for every `β > 0`. -/
theorem isNiceProbAssignment_const (V : Type*) [Fintype V] {β : ℝ} (hβ : 0 < β)
    (q : unitInterval) :
    IsNiceProbAssignment (V := V) β 1 1 (q : ℝ) (fun _ ↦ q) := by
  intro u v _ S₁ S₂ _ _ _ _ _ hcard hS₁
  have hVpos : 0 < (Fintype.card V : ℝ) := by
    have : Nonempty V := ⟨u⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hrpos : 0 < (S₁.card : ℝ) := lt_of_lt_of_le (mul_pos hβ hVpos) hS₁
  have hr1 : (1 : ℝ) ≤ (S₁.card : ℝ) := by
    have hnat : 1 ≤ S₁.card := Nat.succ_le_iff.mpr (Nat.cast_pos.mp hrpos)
    exact_mod_cast hnat
  constructor
  · simp [one_mul]
  · simp only [Finset.sum_const, nsmul_eq_mul, ← hcard]
    have hq2 : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg (q : ℝ)
    calc
      1 * (S₁.card : ℝ) * (q : ℝ) ^ 2 = 1 * ((S₁.card : ℝ) * (q : ℝ) ^ 2) := by ring
      _ ≤ (S₁.card : ℝ) * ((S₁.card : ℝ) * (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hr1 (mul_nonneg hrpos.le hq2)
      _ = (S₁.card : ℝ) * ((S₁.card : ℝ) * ((q : ℝ) * (q : ℝ))) := by ring

/-- Concrete non-vacuity witness on `Fin n` (`n ≥ 4`): for every `β > 0` and every
`q : unitInterval` with `0 < (q : ℝ)` and `2 * (q : ℝ) ≤ 1`, there exists a genuinely
inhomogeneous (non-constant) edge-probability assignment on `Fin n` that is `(β, 1, 1, q)`-nice. -/
theorem exists_inhomogeneous_isNiceProbAssignment {n : ℕ} (hn : 4 ≤ n) {β : ℝ} (hβ : 0 < β)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : 2 * (q : ℝ) ≤ 1) :
    ∃ prob : Sym2 (Fin n) → unitInterval,
      IsNiceProbAssignment β 1 1 (q : ℝ) prob ∧
        ∃ e₁ e₂ : Sym2 (Fin n), ¬ e₁.IsDiag ∧ ¬ e₂.IsDiag ∧ prob e₁ ≠ prob e₂ := by
  let q2 : unitInterval := ⟨2 * (q : ℝ), by linarith [q.2.1], hq1⟩
  let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  let e₁ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨2, by omega⟩)
  let prob : Sym2 (Fin n) → unitInterval := fun e ↦ if e = e₀ then q else q2
  have hge : ∀ e : Sym2 (Fin n), (q : ℝ) ≤ (prob e : ℝ) := fun e ↦ by
    dsimp only [prob]
    split_ifs
    · exact le_rfl
    · change (q : ℝ) ≤ 2 * (q : ℝ); linarith
  refine ⟨prob, ?_, e₀, e₁, ?_, ?_, ?_⟩
  · intro u v _ S₁ S₂ _ _ _ _ _ hcard hS₁
    have hrpos : 0 < (S₁.card : ℝ) := by
      have hVpos : 0 < (Fintype.card (Fin n) : ℝ) := by simp; omega
      exact lt_of_lt_of_le (mul_pos hβ hVpos) hS₁
    have hr1 : (1 : ℝ) ≤ (S₁.card : ℝ) := by
      have hnat : 1 ≤ S₁.card := Nat.succ_le_iff.mpr (Nat.cast_pos.mp hrpos)
      exact_mod_cast hnat
    constructor
    · calc
        1 * (S₁.card : ℝ) * (q : ℝ) = ∑ _w ∈ S₁, (q : ℝ) := by simp [mul_comm]
        _ ≤ ∑ w ∈ S₁, (prob s(u, w) : ℝ) := Finset.sum_le_sum fun w _ ↦ hge _
    · calc
        1 * (S₁.card : ℝ) * (q : ℝ) ^ 2 ≤ (S₁.card : ℝ) * (S₂.card : ℝ) * (q : ℝ) ^ 2 := by
          rw [← hcard]
          have hq2 : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg (q : ℝ)
          have hcard2 : 1 * (S₁.card : ℝ) ≤ (S₁.card : ℝ) * (S₁.card : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right hcard2 hq2
        _ = ∑ _w₁ ∈ S₁, ∑ _w₂ ∈ S₂, (q : ℝ) * (q : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, sq, mul_left_comm, mul_comm]
        _ ≤ ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, (prob s(u, w₁) : ℝ) * (prob s(w₂, v) : ℝ) := by
          refine Finset.sum_le_sum fun w₁ _ ↦ Finset.sum_le_sum fun w₂ _ ↦ ?_
          exact mul_le_mul (hge _) (hge _) q.2.1 ((prob s(u, w₁)).2.1)
  · simp [e₀, Sym2.mk_isDiag_iff]
  · simp [e₁, Sym2.mk_isDiag_iff]
  · have hne : e₁ ≠ e₀ := by simp [e₀, e₁]
    intro hEq
    have hval := congrArg (fun x : unitInterval ↦ (x : ℝ)) hEq
    simp only [prob, ite_true, hne, ite_false, q2] at hval
    linarith

end NiceProbAssignment

end Papers.arxiv_2404_02267
