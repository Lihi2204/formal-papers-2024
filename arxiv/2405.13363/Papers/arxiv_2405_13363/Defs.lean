module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Choi, Hojin Chu, Suh-Ryung Kim,
   "Competition-common enemy graphs of degree-bounded digraphs", arXiv:2405.13363,
   https://arxiv.org/abs/2405.13363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Competition
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Domination
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Shared Definitions and APIs for arXiv:2405.13363v1

Component classifications, isomorphism transport, disjoint-sum identities, CCE boundary
neighborhoods, minimal digraphs, cyclic shifts, and common prey/predator selectors for
Choi, Chu, and Kim, *"Competition-common enemy graphs of degree-bounded digraphs"*
(`arXiv:2405.13363v1`), inside `namespace Papers.arxiv_2405_13363`, under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2405_13363
open SimpleGraph PaperLib.Combinatorics.IntervalGraph

section ComponentPredicates
variable {V : Type*}
section
variable {G : SimpleGraph V}

/-- Component `c` is a path component if `c.toSimpleGraph ≃g pathGraph n` (`1 ≤ n`). -/
def IsPathComp (c : G.ConnectedComponent) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g pathGraph n)
lemma isPathComp_def (c : G.ConnectedComponent) : IsPathComp c =
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g pathGraph n)) := by rw [IsPathComp]
theorem isPathComp_iff {c : G.ConnectedComponent} : IsPathComp c ↔
    ∃ n : ℕ, 1 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g pathGraph n) := by rw [IsPathComp]
/-- Every path component has a finite vertex set. -/
theorem IsPathComp.finite {c : G.ConnectedComponent} (hc : IsPathComp c) : Finite c := by
  obtain ⟨_, _, ⟨e⟩⟩ := isPathComp_iff.mp hc; exact Finite.of_equiv _ e.toEquiv.symm
/-- Every path component induces an acyclic subgraph. -/
theorem IsPathComp.isAcyclic {c : G.ConnectedComponent} (hc : IsPathComp c) :
    c.toSimpleGraph.IsAcyclic := let ⟨n, _, ⟨e⟩⟩ := isPathComp_iff.mp hc
  (SimpleGraph.Iso.isAcyclic_iff e).mpr (isAcyclic_pathGraph n)
/-- Every path component induces a tree. -/
theorem IsPathComp.isTree {c : G.ConnectedComponent} (hc : IsPathComp c) :
    c.toSimpleGraph.IsTree := ⟨c.connected_toSimpleGraph, hc.isAcyclic⟩
/-- Every path component induces an interval graph. -/
theorem IsPathComp.isIntervalGraph {c : G.ConnectedComponent} (hc : IsPathComp c) :
    IsIntervalGraph c.toSimpleGraph := let ⟨n, _, ⟨e⟩⟩ := isPathComp_iff.mp hc
  (PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff e).mpr
    (isIntervalGraph_pathGraph n)

/-- Component `c` is a cycle component if `c.toSimpleGraph ≃g cycleGraph n` (`3 ≤ n`). -/
def IsCycleComp (c : G.ConnectedComponent) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g cycleGraph n)
lemma isCycleComp_def (c : G.ConnectedComponent) : IsCycleComp c =
    (∃ n : ℕ, 3 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g cycleGraph n)) := by rw [IsCycleComp]
theorem isCycleComp_iff {c : G.ConnectedComponent} : IsCycleComp c ↔
    ∃ n : ℕ, 3 ≤ n ∧ Nonempty (c.toSimpleGraph ≃g cycleGraph n) := by rw [IsCycleComp]
/-- Every cycle component has a finite vertex set. -/
theorem IsCycleComp.finite {c : G.ConnectedComponent} (hc : IsCycleComp c) : Finite c := by
  obtain ⟨_, _, ⟨e⟩⟩ := isCycleComp_iff.mp hc; exact Finite.of_equiv _ e.toEquiv.symm
/-- No cycle component is acyclic. -/
theorem IsCycleComp.not_isAcyclic {c : G.ConnectedComponent} (hc : IsCycleComp c) :
    ¬ c.toSimpleGraph.IsAcyclic := let ⟨_, hn, ⟨e⟩⟩ := isCycleComp_iff.mp hc
  (SimpleGraph.Iso.isAcyclic_iff e).not.mpr (not_isAcyclic_cycleGraph hn)
/-- No connected component can be simultaneously a path component and a cycle component. -/
theorem isPathComp_not_isCycleComp (c : G.ConnectedComponent) :
    ¬ (IsPathComp c ∧ IsCycleComp c) := fun ⟨hp, hc⟩ ↦ hc.not_isAcyclic hp.isAcyclic

/-- The triangle graph `cycleGraph 3` is an interval graph. -/
theorem isIntervalGraph_cycleGraph_three : IsIntervalGraph (cycleGraph 3) := by
  rw [cycleGraph_eq_top_iff.mpr (by omega)]
  exact isIntervalGraph_top

/-- Component `c` is a triangle component if `c.toSimpleGraph ≃g cycleGraph 3`. -/
def IsTriangleComp (c : G.ConnectedComponent) : Prop := Nonempty (c.toSimpleGraph ≃g cycleGraph 3)
lemma isTriangleComp_def (c : G.ConnectedComponent) :
    IsTriangleComp c = Nonempty (c.toSimpleGraph ≃g cycleGraph 3) := by rw [IsTriangleComp]
theorem isTriangleComp_iff {c : G.ConnectedComponent} :
    IsTriangleComp c ↔ Nonempty (c.toSimpleGraph ≃g cycleGraph 3) := by rw [IsTriangleComp]
/-- Every triangle component is a cycle component. -/
theorem IsTriangleComp.isCycleComp {c : G.ConnectedComponent} (hc : IsTriangleComp c) :
    IsCycleComp c := isCycleComp_iff.mpr ⟨3, le_rfl, isTriangleComp_iff.mp hc⟩
/-- Every triangle component induces an interval graph. -/
theorem IsTriangleComp.isIntervalGraph {c : G.ConnectedComponent} (hc : IsTriangleComp c) :
    IsIntervalGraph c.toSimpleGraph := let ⟨e⟩ := isTriangleComp_iff.mp hc
  (PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff e).mpr
    isIntervalGraph_cycleGraph_three
theorem isCycleComp_and_isIntervalGraph_iff_isTriangleComp {c : G.ConnectedComponent} :
    (IsCycleComp c ∧ IsIntervalGraph c.toSimpleGraph) ↔ IsTriangleComp c := by
  refine ⟨fun ⟨hc, hint⟩ ↦ ?_, fun h ↦ ⟨h.isCycleComp, h.isIntervalGraph⟩⟩
  obtain ⟨n, hn, ⟨e⟩⟩ := isCycleComp_iff.mp hc
  have hle3 : n ≤ 3 := by
    by_contra! h4
    exact not_isIntervalGraph_cycleGraph h4
      ((PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff e).mp hint)
  obtain rfl : n = 3 := Nat.le_antisymm hle3 hn; exact isTriangleComp_iff.mpr ⟨e⟩

/-- Component `c` is trivial (an isolated vertex) if `Subsingleton c`. -/
def IsTrivialComp (c : G.ConnectedComponent) : Prop := Subsingleton c
lemma isTrivialComp_def (c : G.ConnectedComponent) :
    IsTrivialComp c = Subsingleton c := by rw [IsTrivialComp]
theorem isTrivialComp_iff {c : G.ConnectedComponent} :
    IsTrivialComp c ↔ Subsingleton c := by rw [IsTrivialComp]
theorem isTrivialComp_iff_natCard_eq_one {c : G.ConnectedComponent} :
    IsTrivialComp c ↔ Nat.card c = 1 := by
  rw [isTrivialComp_iff, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, ⟨Quot.out c, Quot.out_eq c⟩⟩, fun ⟨h, _⟩ ↦ h⟩
theorem isTrivialComp_iff_iso_pathGraph_one {c : G.ConnectedComponent} :
    IsTrivialComp c ↔ Nonempty (c.toSimpleGraph ≃g pathGraph 1) := by
  rw [isTrivialComp_iff]; refine ⟨fun hsub ↦ ?_, fun ⟨e⟩ ↦ e.toEquiv.subsingleton⟩
  refine ⟨⟨⟨fun _ ↦ 0, fun _ ↦ ⟨Quot.out c, Quot.out_eq c⟩,
    fun _ ↦ @Subsingleton.elim c hsub _ _, fun _ ↦ Subsingleton.elim _ _⟩, fun {u v} ↦ ?_⟩⟩
  obtain rfl : u = v := @Subsingleton.elim c hsub u v; simp
/-- Every trivial component is a path component (of length `0`, i.e. `pathGraph 1`). -/
theorem IsTrivialComp.isPathComp {c : G.ConnectedComponent} (hc : IsTrivialComp c) :
    IsPathComp c := isPathComp_iff.mpr ⟨1, le_rfl, isTrivialComp_iff_iso_pathGraph_one.mp hc⟩
theorem isTrivialComp_iff_isIsolated {c : G.ConnectedComponent} {v : V} (hv : v ∈ c) :
    IsTrivialComp c ↔ G.IsIsolated v := by
  rw [isTrivialComp_iff]; refine ⟨fun h w hadj ↦ hadj.ne (congrArg Subtype.val
    (@Subsingleton.elim c h ⟨v, hv⟩ ⟨w, c.mem_supp_of_adj_mem_supp hv hadj⟩)), fun h ↦ ⟨?_⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩; have hu : ∀ z ∈ c, z = v := fun z hz ↦ by
    rcases c.reachable_of_mem_supp hv hz with ⟨p⟩
    cases p with | nil => rfl | cons hadj _ => exact False.elim (h _ hadj)
  exact Subtype.ext ((hu x hx).trans (hu y hy).symm)
@[simp] theorem isTrivialComp_mk_iff_isIsolated {v : V} :
    IsTrivialComp (G.connectedComponentMk v) ↔ G.IsIsolated v :=
  isTrivialComp_iff_isIsolated ConnectedComponent.connectedComponentMk_mem

/-- Every connected component of `G` is a path component or a cycle component. -/
def PathOrCycleComponents (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, IsPathComp c ∨ IsCycleComp c
lemma pathOrCycleComponents_def (G : SimpleGraph V) : PathOrCycleComponents G =
    ∀ c : G.ConnectedComponent, IsPathComp c ∨ IsCycleComp c := by rw [PathOrCycleComponents]
theorem pathOrCycleComponents_iff : PathOrCycleComponents G ↔
    ∀ c : G.ConnectedComponent, IsPathComp c ∨ IsCycleComp c := by rw [PathOrCycleComponents]

/-- Every connected component of `G` is a path component or a triangle component. -/
def PathOrTriangleComponents (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, IsPathComp c ∨ IsTriangleComp c
lemma pathOrTriangleComponents_def (G : SimpleGraph V) : PathOrTriangleComponents G =
    ∀ c : G.ConnectedComponent, IsPathComp c ∨ IsTriangleComp c := by
  rw [PathOrTriangleComponents]
theorem pathOrTriangleComponents_iff : PathOrTriangleComponents G ↔
    ∀ c : G.ConnectedComponent, IsPathComp c ∨ IsTriangleComp c := by
  rw [PathOrTriangleComponents]
/-- Every graph whose components are paths or triangles also satisfies `PathOrCycleComponents`. -/
theorem PathOrTriangleComponents.pathOrCycleComponents (h : PathOrTriangleComponents G) :
    PathOrCycleComponents G := pathOrCycleComponents_iff.mpr fun c ↦
  (pathOrTriangleComponents_iff.mp h c).elim .inl fun ht ↦ .inr ht.isCycleComp
/-- Every finite graph whose components are paths or triangles is an interval graph. -/
theorem PathOrTriangleComponents.isIntervalGraph [Finite V] (h : PathOrTriangleComponents G) :
    IsIntervalGraph G := isIntervalGraph_iff_forall_connectedComponent.mpr fun c ↦
  (pathOrTriangleComponents_iff.mp h c).elim (·.isIntervalGraph) (·.isIntervalGraph)

/-- Number of connected components of `G`. -/
noncomputable def componentCount (G : SimpleGraph V) : ℕ := Nat.card G.ConnectedComponent
lemma componentCount_def (G : SimpleGraph V) :
    componentCount G = Nat.card G.ConnectedComponent := by rw [componentCount]
/-- Every nonempty finite graph has at least one connected component. -/
theorem componentCount_pos [Finite V] [Nonempty V] : 0 < componentCount G := by
  rw [componentCount_def]; exact Nat.card_pos

/-- Number of path components of `G`. -/
noncomputable def pathCompCount (G : SimpleGraph V) : ℕ :=
  Nat.card {c : G.ConnectedComponent // IsPathComp c}
lemma pathCompCount_def (G : SimpleGraph V) : pathCompCount G =
    Nat.card {c : G.ConnectedComponent // IsPathComp c} := by rw [pathCompCount]

/-- Number of isolated vertices of `G`. -/
noncomputable def isolatedCount (G : SimpleGraph V) : ℕ := Nat.card {v : V // G.IsIsolated v}
lemma isolatedCount_def (G : SimpleGraph V) :
    isolatedCount G = Nat.card {v : V // G.IsIsolated v} := by rw [isolatedCount]

/-- Bijection between trivial connected components and isolated vertices of `G`. -/
noncomputable def trivialCompEquivIsolated (G : SimpleGraph V) :
    {c : G.ConnectedComponent // IsTrivialComp c} ≃ {v : V // G.IsIsolated v} where
  toFun c := ⟨Quot.out c.1, (isTrivialComp_iff_isIsolated (Quot.out_eq c.1)).mp c.2⟩
  invFun v := ⟨G.connectedComponentMk v.1, isTrivialComp_mk_iff_isIsolated.mpr v.2⟩
  left_inv c := Subtype.ext (Quot.out_eq c.1)
  right_inv v := by
    refine Subtype.ext ?_; dsimp
    have ht := isTrivialComp_iff.mp (isTrivialComp_mk_iff_isIsolated.mpr v.2)
    exact congrArg Subtype.val (@Subsingleton.elim _ ht ⟨Quot.out _, Quot.out_eq _⟩
      ⟨v.1, ConnectedComponent.connectedComponentMk_mem⟩)
@[simp] theorem trivialCompEquivIsolated_symm_apply (G : SimpleGraph V)
    (v : {v : V // G.IsIsolated v}) : ((trivialCompEquivIsolated G).symm v).1 =
      G.connectedComponentMk v.1 := by rw [trivialCompEquivIsolated]; rfl
/-- The number of isolated vertices equals the number of trivial connected components. -/
theorem isolatedCount_eq_trivialCompCount (G : SimpleGraph V) :
    isolatedCount G = Nat.card {c : G.ConnectedComponent // IsTrivialComp c} := by
  rw [isolatedCount_def]; exact (Nat.card_congr (trivialCompEquivIsolated G)).symm
/-- Existence of an isolated vertex implies `1 ≤ isolatedCount G`. -/
theorem one_le_isolatedCount_of_exists [Finite V] (h : ∃ v : V, G.IsIsolated v) :
    1 ≤ isolatedCount G := by
  rw [isolatedCount_def]; obtain ⟨v, hv⟩ := h; exact @Nat.card_pos _ ⟨⟨v, hv⟩⟩ _
/-- Existence of two distinct isolated vertices implies `2 ≤ isolatedCount G`. -/
theorem two_le_isolatedCount_of_exists_ne [Finite V] {u v : V} (hne : u ≠ v)
    (hu : G.IsIsolated u) (hv : G.IsIsolated v) : 2 ≤ isolatedCount G := by
  classical
  have : Fintype {x : V // G.IsIsolated x} := Fintype.ofFinite _
  rw [isolatedCount_def, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨⟨u, hu⟩, ⟨v, hv⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- Characterization condition for `⟨2, 2⟩`-CCE graphs. -/
def ValidTwoTwoCCECondition (G : SimpleGraph V) : Prop := PathOrCycleComponents G ∧
  (pathCompCount G = 1 → ∀ c : G.ConnectedComponent, IsPathComp c → IsTrivialComp c)
lemma validTwoTwoCCECondition_def (G : SimpleGraph V) : ValidTwoTwoCCECondition G =
    (PathOrCycleComponents G ∧ (pathCompCount G = 1 → ∀ c : G.ConnectedComponent,
      IsPathComp c → IsTrivialComp c)) := by rw [ValidTwoTwoCCECondition]
theorem validTwoTwoCCECondition_iff : ValidTwoTwoCCECondition G ↔ PathOrCycleComponents G ∧
    (pathCompCount G = 1 → ∀ c : G.ConnectedComponent, IsPathComp c → IsTrivialComp c) := by
  rw [ValidTwoTwoCCECondition]

/-- Characterization condition for interval `⟨2, 2⟩`-CCE graphs. -/
def ValidTwoTwoIntervalCCECondition (G : SimpleGraph V) : Prop := PathOrTriangleComponents G ∧
  (pathCompCount G = 1 → ∀ c : G.ConnectedComponent, IsPathComp c → IsTrivialComp c)
lemma validTwoTwoIntervalCCECondition_def (G : SimpleGraph V) :
    ValidTwoTwoIntervalCCECondition G = (PathOrTriangleComponents G ∧ (pathCompCount G = 1 →
      ∀ c : G.ConnectedComponent, IsPathComp c → IsTrivialComp c)) := by
  rw [ValidTwoTwoIntervalCCECondition]
theorem validTwoTwoIntervalCCECondition_iff : ValidTwoTwoIntervalCCECondition G ↔
    PathOrTriangleComponents G ∧ (pathCompCount G = 1 → ∀ c : G.ConnectedComponent,
      IsPathComp c → IsTrivialComp c) := by rw [ValidTwoTwoIntervalCCECondition]
/-- Every interval `⟨2, 2⟩`-CCE condition implies the general `⟨2, 2⟩`-CCE condition. -/
theorem ValidTwoTwoIntervalCCECondition.validTwoTwoCCECondition
    (h : ValidTwoTwoIntervalCCECondition G) : ValidTwoTwoCCECondition G :=
  let ⟨h1, h2⟩ := validTwoTwoIntervalCCECondition_iff.mp h
  validTwoTwoCCECondition_iff.mpr ⟨h1.pathOrCycleComponents, h2⟩
/-- Every finite graph satisfying `ValidTwoTwoIntervalCCECondition` is an interval graph. -/
theorem ValidTwoTwoIntervalCCECondition.isIntervalGraph [Finite V]
    (h : ValidTwoTwoIntervalCCECondition G) : IsIntervalGraph G :=
  (validTwoTwoIntervalCCECondition_iff.mp h).1.isIntervalGraph
end

private lemma comp_iso_of_preconnected {G : SimpleGraph V} (hG : G.Preconnected)
    (c : G.ConnectedComponent) : Nonempty (c.toSimpleGraph ≃g G) := by
  obtain ⟨w, rfl⟩ := c.exists_rep
  have hm : ∀ v, v ∈ G.connectedComponentMk w := fun v ↦ ConnectedComponent.eq.mpr (hG v w)
  exact ⟨⟨⟨Subtype.val, fun v ↦ ⟨v, hm v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ .rfl⟩⟩
/-- Every component of `pathGraph n` (`1 ≤ n`) is a path component. -/
theorem isPathComp_pathGraph {n : ℕ} (hn : 1 ≤ n) (c : (pathGraph n).ConnectedComponent) :
    IsPathComp c := isPathComp_iff.mpr
  ⟨n, hn, comp_iso_of_preconnected (connected_pathGraph.mpr (by omega)).preconnected c⟩
/-- `pathGraph n` satisfies `PathOrTriangleComponents`. -/
theorem pathOrTriangleComponents_pathGraph (n : ℕ) : PathOrTriangleComponents (pathGraph n) :=
  pathOrTriangleComponents_iff.mpr fun c ↦ if hn : 1 ≤ n then .inl (isPathComp_pathGraph hn c)
    else False.elim <| c.ind fun v ↦ by cases n with | zero => exact v.elim0 | succ _ => omega
/-- `pathGraph n` satisfies `PathOrCycleComponents`. -/
theorem pathOrCycleComponents_pathGraph (n : ℕ) : PathOrCycleComponents (pathGraph n) :=
  (pathOrTriangleComponents_pathGraph n).pathOrCycleComponents
/-- Every component of `cycleGraph n` (`3 ≤ n`) is a cycle component. -/
theorem isCycleComp_cycleGraph {n : ℕ} (hn : 3 ≤ n) (c : (cycleGraph n).ConnectedComponent) :
    IsCycleComp c :=
  isCycleComp_iff.mpr ⟨n, hn, comp_iso_of_preconnected preconnected_cycleGraph c⟩
/-- `cycleGraph n` (`3 ≤ n`) satisfies `PathOrCycleComponents`. -/
theorem pathOrCycleComponents_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    PathOrCycleComponents (cycleGraph n) :=
  pathOrCycleComponents_iff.mpr fun c ↦ .inr (isCycleComp_cycleGraph hn c)
/-- Every component of `⊥` is trivial. -/
theorem isTrivialComp_bot (c : (⊥ : SimpleGraph V).ConnectedComponent) : IsTrivialComp c :=
  c.ind fun _ ↦ isTrivialComp_mk_iff_isIsolated.mpr SimpleGraph.IsIsolated.bot
/-- `⊥` satisfies `PathOrTriangleComponents`. -/
theorem pathOrTriangleComponents_bot : PathOrTriangleComponents (⊥ : SimpleGraph V) :=
  pathOrTriangleComponents_iff.mpr fun c ↦ .inl (isTrivialComp_bot c).isPathComp
/-- `⊥` satisfies `PathOrCycleComponents`. -/
theorem pathOrCycleComponents_bot : PathOrCycleComponents (⊥ : SimpleGraph V) :=
  pathOrTriangleComponents_bot.pathOrCycleComponents
/-- The isolated vertex count of `⊥` is `Nat.card V`. -/
theorem isolatedCount_bot : isolatedCount (⊥ : SimpleGraph V) = Nat.card V := by
  rw [isolatedCount_def]; exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ IsIsolated.bot)
/-- The connected component count of `⊥` is `Nat.card V`. -/
theorem componentCount_bot : componentCount (⊥ : SimpleGraph V) = Nat.card V := by
  rw [componentCount_def]; exact Nat.card_congr ⟨fun c ↦ Quot.out c,
    fun v ↦ (⊥ : SimpleGraph V).connectedComponentMk v, fun c ↦ Quot.out_eq c,
    fun _ ↦ reachable_bot.mp (ConnectedComponent.exact (Quot.out_eq _))⟩
/-- The path component count of `⊥` is `Nat.card V`. -/
theorem pathCompCount_bot : pathCompCount (⊥ : SimpleGraph V) = Nat.card V := by
  rw [pathCompCount_def, ← componentCount_bot (V := V), componentCount_def]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun c ↦ (isTrivialComp_bot c).isPathComp)

section
variable {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
  {cA : GA.ConnectedComponent} {cB : GB.ConnectedComponent}
private lemma isPathComp_congr_iso (e : cA.toSimpleGraph ≃g cB.toSimpleGraph) :
    IsPathComp cA ↔ IsPathComp cB := by
  simp only [isPathComp_iff]; exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
private lemma isCycleComp_congr_iso (e : cA.toSimpleGraph ≃g cB.toSimpleGraph) :
    IsCycleComp cA ↔ IsCycleComp cB := by
  simp only [isCycleComp_iff]; exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
private lemma isTriangleComp_congr_iso (e : cA.toSimpleGraph ≃g cB.toSimpleGraph) :
    IsTriangleComp cA ↔ IsTriangleComp cB := by
  simp only [isTriangleComp_iff]; exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
private lemma isTrivialComp_congr_iso (e : cA.toSimpleGraph ≃g cB.toSimpleGraph) :
    IsTrivialComp cA ↔ IsTrivialComp cB := by simp only [isTrivialComp_iff]; exact
  ⟨fun _ ↦ e.symm.toEquiv.subsingleton, fun _ ↦ e.toEquiv.subsingleton⟩
end
end ComponentPredicates

namespace Iso
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphism induced on a connected component by `φ : G ≃g H`. -/
def connectedComponentToSimpleGraphIso (φ : G ≃g H) (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g (φ.connectedComponentEquiv c).toSimpleGraph where
  toEquiv := ConnectedComponent.isoEquivSupp φ c
  map_rel_iff' := by rintro ⟨_, _⟩ ⟨_, _⟩; exact φ.map_rel_iff
@[simp] theorem connectedComponentToSimpleGraphIso_apply (φ : G ≃g H) (c : G.ConnectedComponent)
    (u : c) : (connectedComponentToSimpleGraphIso φ c u).1 = φ u.1 := by
  rw [connectedComponentToSimpleGraphIso]; rfl
@[simp] theorem connectedComponentToSimpleGraphIso_symm_apply (φ : G ≃g H)
    (c : G.ConnectedComponent) (w : φ.connectedComponentEquiv c) :
    ((connectedComponentToSimpleGraphIso φ c).symm w).1 = φ.symm w.1 := by
  rw [connectedComponentToSimpleGraphIso]; rfl
theorem isPathComp_iff (φ : G ≃g H) (c : G.ConnectedComponent) :
    IsPathComp (φ.connectedComponentEquiv c) ↔ IsPathComp c :=
  (isPathComp_congr_iso (connectedComponentToSimpleGraphIso φ c)).symm
theorem isCycleComp_iff (φ : G ≃g H) (c : G.ConnectedComponent) :
    IsCycleComp (φ.connectedComponentEquiv c) ↔ IsCycleComp c :=
  (isCycleComp_congr_iso (connectedComponentToSimpleGraphIso φ c)).symm
theorem isTriangleComp_iff (φ : G ≃g H) (c : G.ConnectedComponent) :
    IsTriangleComp (φ.connectedComponentEquiv c) ↔ IsTriangleComp c :=
  (isTriangleComp_congr_iso (connectedComponentToSimpleGraphIso φ c)).symm
theorem isTrivialComp_iff (φ : G ≃g H) (c : G.ConnectedComponent) :
    IsTrivialComp (φ.connectedComponentEquiv c) ↔ IsTrivialComp c :=
  (isTrivialComp_congr_iso (connectedComponentToSimpleGraphIso φ c)).symm
@[simp] theorem isIsolated_iff (φ : G ≃g H) (v : V) : H.IsIsolated (φ v) ↔ G.IsIsolated v := by
  refine ⟨fun h u hadj ↦ h (φ u) (φ.map_rel_iff.mpr hadj), fun h w hadj ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; exact h u (φ.map_rel_iff.mp hadj)
private lemma forall_comp_iff (φ : G ≃g H) {P : G.ConnectedComponent → Prop}
    {Q : H.ConnectedComponent → Prop} (hPQ : ∀ c, Q (φ.connectedComponentEquiv c) ↔ P c) :
    (∀ c, P c) ↔ (∀ c', Q c') := ⟨fun h c' ↦ by
    obtain ⟨c, rfl⟩ := φ.connectedComponentEquiv.surjective c'; exact (hPQ c).mpr (h c),
  fun h c ↦ (hPQ c).mp (h (φ.connectedComponentEquiv c))⟩
theorem pathOrCycleComponents_iff (φ : G ≃g H) :
    PathOrCycleComponents G ↔ PathOrCycleComponents H := by
  simp only [Papers.arxiv_2405_13363.pathOrCycleComponents_iff]
  exact forall_comp_iff φ fun c ↦ or_congr (isPathComp_iff φ c) (isCycleComp_iff φ c)
theorem pathOrTriangleComponents_iff (φ : G ≃g H) :
    PathOrTriangleComponents G ↔ PathOrTriangleComponents H := by
  simp only [Papers.arxiv_2405_13363.pathOrTriangleComponents_iff]
  exact forall_comp_iff φ fun c ↦ or_congr (isPathComp_iff φ c) (isTriangleComp_iff φ c)
/-- Graph isomorphism preserves the number of connected components. -/
theorem componentCount_eq (φ : G ≃g H) : componentCount G = componentCount H := by
  rw [componentCount_def, componentCount_def]; exact Nat.card_congr φ.connectedComponentEquiv
/-- Graph isomorphism preserves the number of path components. -/
theorem pathCompCount_eq (φ : G ≃g H) : pathCompCount G = pathCompCount H := by
  rw [pathCompCount_def, pathCompCount_def]; exact Nat.card_congr
    (Equiv.subtypeEquiv φ.connectedComponentEquiv fun c ↦ (isPathComp_iff φ c).symm)
/-- Graph isomorphism preserves the number of isolated vertices. -/
theorem isolatedCount_eq (φ : G ≃g H) : isolatedCount G = isolatedCount H := by
  rw [isolatedCount_def, isolatedCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv φ.toEquiv fun v ↦ (isIsolated_iff φ v).symm)
private lemma uniquePathTrivial_iff (φ : G ≃g H) :
    (pathCompCount G = 1 → ∀ c : G.ConnectedComponent, IsPathComp c → IsTrivialComp c) ↔
      (pathCompCount H = 1 → ∀ c' : H.ConnectedComponent, IsPathComp c' → IsTrivialComp c') := by
  rw [pathCompCount_eq φ]; exact imp_congr_right fun _ ↦
    forall_comp_iff φ fun c ↦ imp_congr (isPathComp_iff φ c) (isTrivialComp_iff φ c)
theorem validTwoTwoCCECondition_iff (φ : G ≃g H) :
    ValidTwoTwoCCECondition G ↔ ValidTwoTwoCCECondition H := by
  simp only [Papers.arxiv_2405_13363.validTwoTwoCCECondition_iff]
  exact and_congr (pathOrCycleComponents_iff φ) (uniquePathTrivial_iff φ)
theorem validTwoTwoIntervalCCECondition_iff (φ : G ≃g H) :
    ValidTwoTwoIntervalCCECondition G ↔ ValidTwoTwoIntervalCCECondition H := by
  simp only [Papers.arxiv_2405_13363.validTwoTwoIntervalCCECondition_iff]
  exact and_congr (pathOrTriangleComponents_iff φ) (uniquePathTrivial_iff φ)
end Iso

section SumComponents
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
private def sumReachRel (G : SimpleGraph V) (H : SimpleGraph W) : V ⊕ W → V ⊕ W → Prop
  | .inl u, .inl v => G.Reachable u v | .inr u, .inr v => H.Reachable u v | _, _ => False
private lemma sumReachRel_of_reachable {x y : V ⊕ W} (h : (G ⊕g H).Reachable x y) :
    sumReachRel G H x y := by
  obtain ⟨p⟩ := h; induction p with
  | @nil u => cases u <;> exact .refl _
  | @cons a b c hab _ ih =>
    cases a <;> cases b
    · cases c with | inl _ => exact (sum_adj_inl.mp hab).reachable.trans ih | inr _ => exact ih
    · exact (not_adj_sum_inl_inr _ _ hab).elim
    · exact (not_adj_sum_inl_inr _ _ hab.symm).elim
    · cases c with | inl _ => exact ih | inr _ => exact (sum_adj_inr.mp hab).reachable.trans ih
theorem reachable_sum_inl_iff {v v' : V} : (G ⊕g H).Reachable (.inl v) (.inl v') ↔
    G.Reachable v v' := ⟨fun h ↦ sumReachRel_of_reachable h, fun h ↦ h.map Embedding.sumInl.toHom⟩
theorem reachable_sum_inr_iff {w w' : W} : (G ⊕g H).Reachable (.inr w) (.inr w') ↔
    H.Reachable w w' := ⟨fun h ↦ sumReachRel_of_reachable h, fun h ↦ h.map Embedding.sumInr.toHom⟩

/-- Bijection `(G ⊕g H).ConnectedComponent ≃ G.ConnectedComponent ⊕ H.ConnectedComponent`. -/
def sumConnectedComponentEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).ConnectedComponent ≃ G.ConnectedComponent ⊕ H.ConnectedComponent where
  toFun := ConnectedComponent.lift
    (Sum.elim (fun v ↦ .inl (G.connectedComponentMk v)) (fun w ↦ .inr (H.connectedComponentMk w)))
    fun x y p _ ↦ match x, y, sumReachRel_of_reachable p.reachable with
      | .inl _, .inl _, h => congrArg Sum.inl (ConnectedComponent.sound h)
      | .inr _, .inr _, h => congrArg Sum.inr (ConnectedComponent.sound h)
  invFun := Sum.elim (ConnectedComponent.map Embedding.sumInl.toHom)
    (ConnectedComponent.map Embedding.sumInr.toHom)
  left_inv c := c.ind fun x ↦ by cases x <;> rfl
  right_inv := by rintro (c | c) <;> exact c.ind fun _ ↦ rfl
@[simp] theorem sumConnectedComponentEquiv_mk_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) : sumConnectedComponentEquiv G H ((G ⊕g H).connectedComponentMk (.inl v)) =
      .inl (G.connectedComponentMk v) := by rw [sumConnectedComponentEquiv]; rfl
@[simp] theorem sumConnectedComponentEquiv_mk_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) : sumConnectedComponentEquiv G H ((G ⊕g H).connectedComponentMk (.inr w)) =
      .inr (H.connectedComponentMk w) := by rw [sumConnectedComponentEquiv]; rfl
@[simp] theorem sumConnectedComponentEquiv_symm_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (c : G.ConnectedComponent) : (sumConnectedComponentEquiv G H).symm (.inl c) =
      c.map Embedding.sumInl.toHom := by rw [sumConnectedComponentEquiv]; rfl
@[simp] theorem sumConnectedComponentEquiv_symm_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (c : H.ConnectedComponent) : (sumConnectedComponentEquiv G H).symm (.inr c) =
      c.map Embedding.sumInr.toHom := by rw [sumConnectedComponentEquiv]; rfl

private lemma mem_map_sumInl_inl_iff {c : G.ConnectedComponent} {x : V} :
    .inl x ∈ c.map (Embedding.sumInl (G := G) (H := H)).toHom ↔ x ∈ c := c.ind fun _ ↦
  ConnectedComponent.eq.trans (reachable_sum_inl_iff.trans ConnectedComponent.eq.symm)
private lemma notMem_map_sumInl_inr {c : G.ConnectedComponent} {w : W} :
    .inr w ∉ c.map (Embedding.sumInl (G := G) (H := H)).toHom :=
  c.ind fun _ h ↦ sumReachRel_of_reachable (ConnectedComponent.exact h)
private lemma mem_map_sumInr_inr_iff {c : H.ConnectedComponent} {x : W} :
    .inr x ∈ c.map (Embedding.sumInr (G := G) (H := H)).toHom ↔ x ∈ c := c.ind fun _ ↦
  ConnectedComponent.eq.trans (reachable_sum_inr_iff.trans ConnectedComponent.eq.symm)
private lemma notMem_map_sumInr_inl {c : H.ConnectedComponent} {v : V} :
    .inl v ∉ c.map (Embedding.sumInr (G := G) (H := H)).toHom :=
  c.ind fun _ h ↦ sumReachRel_of_reachable (ConnectedComponent.exact h)

/-- Graph isomorphism between `c.toSimpleGraph` and `c.map Embedding.sumInl.toHom`. -/
def sumConnectedComponentToSimpleGraphIsoLeft (G : SimpleGraph V) (H : SimpleGraph W)
    (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g (c.map (Embedding.sumInl (G := G) (H := H)).toHom).toSimpleGraph where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨.inl x, mem_map_sumInl_inl_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ match y with
        | .inl x => ⟨x, mem_map_sumInl_inl_iff.mp hy⟩
        | .inr _ => False.elim (notMem_map_sumInl_inr hy)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨y, hy⟩ ↦ by
        cases y with | inl _ => rfl | inr _ => exact False.elim (notMem_map_sumInl_inr hy) }
  map_rel_iff' := by rintro ⟨_, _⟩ ⟨_, _⟩; exact sum_adj_inl (G := G) (H := H)
/-- Graph isomorphism between `c.toSimpleGraph` and `c.map Embedding.sumInr.toHom`. -/
def sumConnectedComponentToSimpleGraphIsoRight (G : SimpleGraph V) (H : SimpleGraph W)
    (c : H.ConnectedComponent) :
    c.toSimpleGraph ≃g (c.map (Embedding.sumInr (G := G) (H := H)).toHom).toSimpleGraph where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨.inr x, mem_map_sumInr_inr_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ match y with
        | .inl _ => False.elim (notMem_map_sumInr_inl hy)
        | .inr x => ⟨x, mem_map_sumInr_inr_iff.mp hy⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨y, hy⟩ ↦ by
        cases y with | inl _ => exact False.elim (notMem_map_sumInr_inl hy) | inr _ => rfl }
  map_rel_iff' := by rintro ⟨_, _⟩ ⟨_, _⟩; exact sum_adj_inr (G := G) (H := H)
@[simp] theorem sumConnectedComponentToSimpleGraphIsoLeft_apply (G : SimpleGraph V)
    (H : SimpleGraph W) (c : G.ConnectedComponent) (x : c) :
    (sumConnectedComponentToSimpleGraphIsoLeft G H c x).1 = .inl x.1 := by
  rw [sumConnectedComponentToSimpleGraphIsoLeft]; rfl
@[simp] theorem sumConnectedComponentToSimpleGraphIsoRight_apply (G : SimpleGraph V)
    (H : SimpleGraph W) (c : H.ConnectedComponent) (x : c) :
    (sumConnectedComponentToSimpleGraphIsoRight G H c x).1 = .inr x.1 := by
  rw [sumConnectedComponentToSimpleGraphIsoRight]; rfl

@[simp] theorem isPathComp_map_sumInl (c : G.ConnectedComponent) :
    IsPathComp (c.map (Embedding.sumInl (G := G) (H := H)).toHom) ↔ IsPathComp c :=
  (isPathComp_congr_iso (sumConnectedComponentToSimpleGraphIsoLeft G H c)).symm
@[simp] theorem isPathComp_map_sumInr (c : H.ConnectedComponent) :
    IsPathComp (c.map (Embedding.sumInr (G := G) (H := H)).toHom) ↔ IsPathComp c :=
  (isPathComp_congr_iso (sumConnectedComponentToSimpleGraphIsoRight G H c)).symm
@[simp] theorem isCycleComp_map_sumInl (c : G.ConnectedComponent) :
    IsCycleComp (c.map (Embedding.sumInl (G := G) (H := H)).toHom) ↔ IsCycleComp c :=
  (isCycleComp_congr_iso (sumConnectedComponentToSimpleGraphIsoLeft G H c)).symm
@[simp] theorem isCycleComp_map_sumInr (c : H.ConnectedComponent) :
    IsCycleComp (c.map (Embedding.sumInr (G := G) (H := H)).toHom) ↔ IsCycleComp c :=
  (isCycleComp_congr_iso (sumConnectedComponentToSimpleGraphIsoRight G H c)).symm
@[simp] theorem isTriangleComp_map_sumInl (c : G.ConnectedComponent) :
    IsTriangleComp (c.map (Embedding.sumInl (G := G) (H := H)).toHom) ↔ IsTriangleComp c :=
  (isTriangleComp_congr_iso (sumConnectedComponentToSimpleGraphIsoLeft G H c)).symm
@[simp] theorem isTriangleComp_map_sumInr (c : H.ConnectedComponent) :
    IsTriangleComp (c.map (Embedding.sumInr (G := G) (H := H)).toHom) ↔ IsTriangleComp c :=
  (isTriangleComp_congr_iso (sumConnectedComponentToSimpleGraphIsoRight G H c)).symm
@[simp] theorem isTrivialComp_map_sumInl (c : G.ConnectedComponent) :
    IsTrivialComp (c.map (Embedding.sumInl (G := G) (H := H)).toHom) ↔ IsTrivialComp c :=
  (isTrivialComp_congr_iso (sumConnectedComponentToSimpleGraphIsoLeft G H c)).symm
@[simp] theorem isTrivialComp_map_sumInr (c : H.ConnectedComponent) :
    IsTrivialComp (c.map (Embedding.sumInr (G := G) (H := H)).toHom) ↔ IsTrivialComp c :=
  (isTrivialComp_congr_iso (sumConnectedComponentToSimpleGraphIsoRight G H c)).symm

@[simp] theorem isIsolated_sum_inl {v : V} : (G ⊕g H).IsIsolated (.inl v) ↔ G.IsIsolated v :=
  ⟨fun h u ha ↦ h (.inl u) (sum_adj_inl.mpr ha), fun h x ha ↦ by cases x with
    | inl u => exact h u (sum_adj_inl.mp ha) | inr w => exact not_adj_sum_inl_inr v w ha⟩
@[simp] theorem isIsolated_sum_inr {w : W} : (G ⊕g H).IsIsolated (.inr w) ↔ H.IsIsolated w :=
  ⟨fun h u ha ↦ h (.inr u) (sum_adj_inr.mpr ha), fun h x ha ↦ by cases x with
    | inl v => exact not_adj_sum_inl_inr v w ha.symm | inr u => exact h u (sum_adj_inr.mp ha)⟩

private lemma natCard_sum_subtype {α β : Type*} [Finite α] [Finite β] (P : α ⊕ β → Prop) :
    Nat.card {x : α ⊕ β // P x} =
      Nat.card {a : α // P (.inl a)} + Nat.card {b : β // P (.inr b)} := by
  let e : {x : α ⊕ β // P x} ≃ {a : α // P (.inl a)} ⊕ {b : β // P (.inr b)} :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with | .inl a => .inl ⟨a, hx⟩ | .inr b => .inr ⟨b, hx⟩
      invFun := Sum.elim (fun ⟨a, ha⟩ ↦ ⟨.inl a, ha⟩) (fun ⟨b, hb⟩ ↦ ⟨.inr b, hb⟩)
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl }
  exact (Nat.card_congr e).trans Nat.card_sum
/-- Connected component count is additive under disjoint graph sums. -/
theorem componentCount_sum [Finite V] [Finite W] :
    componentCount (G ⊕g H) = componentCount G + componentCount H := by
  rw [componentCount_def, componentCount_def, componentCount_def,
    Nat.card_congr (sumConnectedComponentEquiv G H), Nat.card_sum]
/-- Path component count is additive under disjoint graph sums. -/
theorem pathCompCount_sum [Finite V] [Finite W] :
    pathCompCount (G ⊕g H) = pathCompCount G + pathCompCount H := by
  rw [pathCompCount_def, pathCompCount_def, pathCompCount_def, Nat.card_congr
    (Equiv.subtypeEquiv (q := fun x ↦ IsPathComp ((sumConnectedComponentEquiv G H).symm x))
      (sumConnectedComponentEquiv G H) fun _ ↦ by simp), natCard_sum_subtype]
  simp
/-- Isolated vertex count is additive under disjoint graph sums. -/
theorem isolatedCount_sum [Finite V] [Finite W] :
    isolatedCount (G ⊕g H) = isolatedCount G + isolatedCount H := by
  rw [isolatedCount_def, isolatedCount_def, isolatedCount_def, natCard_sum_subtype]; simp
theorem pathOrCycleComponents_sum_iff :
    PathOrCycleComponents (G ⊕g H) ↔ PathOrCycleComponents G ∧ PathOrCycleComponents H := by
  simp only [pathOrCycleComponents_iff]
  refine ⟨fun h ↦ ⟨fun c₁ ↦ by simpa using h (c₁.map Embedding.sumInl.toHom),
    fun c₂ ↦ by simpa using h (c₂.map Embedding.sumInr.toHom)⟩, fun ⟨h₁, h₂⟩ c ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (sumConnectedComponentEquiv G H).symm.surjective c
  cases y with | inl c₁ => simpa using h₁ c₁ | inr c₂ => simpa using h₂ c₂
theorem pathOrTriangleComponents_sum_iff : PathOrTriangleComponents (G ⊕g H) ↔
    PathOrTriangleComponents G ∧ PathOrTriangleComponents H := by
  simp only [pathOrTriangleComponents_iff]
  refine ⟨fun h ↦ ⟨fun c₁ ↦ by simpa using h (c₁.map Embedding.sumInl.toHom),
    fun c₂ ↦ by simpa using h (c₂.map Embedding.sumInr.toHom)⟩, fun ⟨h₁, h₂⟩ c ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (sumConnectedComponentEquiv G H).symm.surjective c
  cases y with | inl c₁ => simpa using h₁ c₁ | inr c₂ => simpa using h₂ c₂
end SumComponents

section DigraphBoundariesAndMinimal
variable {V : Type*}
/-- External out-neighborhood `N^+(X) = {v ∉ X | ∃ x ∈ X, D.Adj x v}`. -/
def outBoundary (D : Digraph V) (X : Set V) : Set V := {v : V | v ∉ X ∧ ∃ x ∈ X, D.Adj x v}
lemma outBoundary_def (D : Digraph V) (X : Set V) :
    outBoundary D X = {v : V | v ∉ X ∧ ∃ x ∈ X, D.Adj x v} := by rw [outBoundary]
@[simp, grind =] theorem mem_outBoundary_iff {D : Digraph V} {X : Set V} {v : V} :
    v ∈ outBoundary D X ↔ v ∉ X ∧ ∃ x ∈ X, D.Adj x v := by rw [outBoundary]; rfl
/-- External in-neighborhood `N^-(X) = {v ∉ X | ∃ x ∈ X, D.Adj v x}`. -/
def inBoundary (D : Digraph V) (X : Set V) : Set V := {v : V | v ∉ X ∧ ∃ x ∈ X, D.Adj v x}
lemma inBoundary_def (D : Digraph V) (X : Set V) :
    inBoundary D X = {v : V | v ∉ X ∧ ∃ x ∈ X, D.Adj v x} := by rw [inBoundary]
@[simp, grind =] theorem mem_inBoundary_iff {D : Digraph V} {X : Set V} {v : V} :
    v ∈ inBoundary D X ↔ v ∉ X ∧ ∃ x ∈ X, D.Adj v x := by rw [inBoundary]; rfl
@[simp] theorem outBoundary_reverse (D : Digraph V) (X : Set V) :
    outBoundary D.reverse X = inBoundary D X := by ext; simp
@[simp] theorem inBoundary_reverse (D : Digraph V) (X : Set V) :
    inBoundary D.reverse X = outBoundary D X := by ext; simp
@[simp] theorem outBoundary_empty (D : Digraph V) : outBoundary D ∅ = ∅ := by ext; simp
@[simp] theorem inBoundary_empty (D : Digraph V) : inBoundary D ∅ = ∅ := by ext; simp
/-- `X` is disjoint from its external out-neighborhood `outBoundary D X`. -/
theorem disjoint_outBoundary (D : Digraph V) (X : Set V) : Disjoint X (outBoundary D X) :=
  Set.disjoint_left.mpr fun _ hx hmem ↦ (mem_outBoundary_iff.mp hmem).1 hx
/-- `X` is disjoint from its external in-neighborhood `inBoundary D X`. -/
theorem disjoint_inBoundary (D : Digraph V) (X : Set V) : Disjoint X (inBoundary D X) :=
  Set.disjoint_left.mpr fun _ hx hmem ↦ (mem_inBoundary_iff.mp hmem).1 hx

/-- Minimal `(2, 2)`-digraph realizing `G` as its CCE graph. -/
def IsMinimalBoundedCCE (G : SimpleGraph V) (D : Digraph V) : Prop :=
  D.IsAcyclicDegreeBounded 2 2 ∧ D.cceGraph = G ∧ ∀ D' : Digraph V, D' < D → D'.cceGraph ≠ G
section
variable {G : SimpleGraph V} {D : Digraph V}
lemma isMinimalBoundedCCE_def (G : SimpleGraph V) (D : Digraph V) : IsMinimalBoundedCCE G D =
    (D.IsAcyclicDegreeBounded 2 2 ∧ D.cceGraph = G ∧ ∀ D',
      D' < D → D'.cceGraph ≠ G) := by rw [IsMinimalBoundedCCE]
theorem isMinimalBoundedCCE_iff : IsMinimalBoundedCCE G D ↔ D.IsAcyclicDegreeBounded 2 2 ∧
    D.cceGraph = G ∧ ∀ D', D' < D → D'.cceGraph ≠ G := by rw [IsMinimalBoundedCCE]
/-- A minimal `(2, 2)`-digraph for `G` is acyclic and `(2, 2)`-degree-bounded. -/
theorem IsMinimalBoundedCCE.isAcyclicDegreeBounded (h : IsMinimalBoundedCCE G D) :
    D.IsAcyclicDegreeBounded 2 2 := (isMinimalBoundedCCE_iff.mp h).1
/-- A minimal `(2, 2)`-digraph for `G` realizes `G` as its CCE graph. -/
theorem IsMinimalBoundedCCE.cceGraph_eq (h : IsMinimalBoundedCCE G D) : D.cceGraph = G :=
  (isMinimalBoundedCCE_iff.mp h).2.1
/-- If `G` admits a minimal `(2, 2)`-digraph, then `G` is a `(2, 2)`-CCE graph. -/
theorem IsMinimalBoundedCCE.isAcyclicCCEGraph (h : IsMinimalBoundedCCE G D) :
    G.IsAcyclicCCEGraph 2 2 :=
  isAcyclicCCEGraph_iff.mpr ⟨D, h.isAcyclicDegreeBounded, h.cceGraph_eq⟩
/-- No strict subdigraph of a minimal `(2, 2)`-digraph for `G` has CCE graph equal to `G`. -/
theorem IsMinimalBoundedCCE.ne_of_lt {D' : Digraph V} (h : IsMinimalBoundedCCE G D)
    (hlt : D' < D) : D'.cceGraph ≠ G := (isMinimalBoundedCCE_iff.mp h).2.2 D' hlt
@[simp] theorem isMinimalBoundedCCE_reverse_iff :
    IsMinimalBoundedCCE G D.reverse ↔ IsMinimalBoundedCCE G D := by
  simp only [isMinimalBoundedCCE_iff, Digraph.isAcyclicDegreeBounded_reverse_iff,
    Digraph.cceGraph_reverse]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h D' hlt ↦ by
    simpa [Digraph.cceGraph_reverse] using
      h D'.reverse ((Digraph.reverseOrderIso V).lt_iff_lt.mpr hlt), fun h D' hlt ↦ by
    simpa [Digraph.cceGraph_reverse] using
      h D'.reverse (by simpa using (Digraph.reverseOrderIso V).lt_iff_lt.mpr hlt)⟩
end
end DigraphBoundariesAndMinimal

section CyclicShiftAndCommonNeighbors
variable {V : Type*}

/-- Cyclic `t`-shift digraph on `Fin m`. -/
def cyclicShiftDigraph (m t : ℕ) : Digraph (Fin m) where
  Adj i j := j.val = (i.val + t) % m ∨ j.val = (i.val + t + 1) % m
lemma cyclicShiftDigraph_def (m t : ℕ) : cyclicShiftDigraph m t =
    { Adj := fun i j ↦ j.val = (i.val + t) % m ∨ j.val = (i.val + t + 1) % m } := by
  rw [cyclicShiftDigraph]
@[simp, grind =] theorem cyclicShiftDigraph_adj (m t : ℕ) (i j : Fin m) :
    (cyclicShiftDigraph m t).Adj i j ↔
      j.val = (i.val + t) % m ∨ j.val = (i.val + t + 1) % m := by rw [cyclicShiftDigraph]

private lemma fin_one_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
theorem cyclicShiftDigraph_adj_iff_fin {m : ℕ} [NeZero m] (t : ℕ) (i j : Fin m) :
    (cyclicShiftDigraph m t).Adj i j ↔
      j = i + ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩ ∨
        j = i + ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩ + 1 := by
  rw [cyclicShiftDigraph_adj]; rcases eq_or_ne m 1 with rfl | hne
  · obtain rfl : i = 0 := Subsingleton.elim _ _; obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [Fin.ext_iff]
  · have h1m : (1 : ℕ) < m := Nat.lt_of_le_of_ne (NeZero.pos m) hne.symm
    simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt h1m, Nat.add_mod_mod, Nat.mod_add_mod]
/-- Out-neighborhood of a vertex in the cyclic `t`-shift digraph on `Fin m`. -/
theorem cyclicShiftDigraph_outNeighborSet {m : ℕ} [NeZero m] (t : ℕ) (i : Fin m) :
    (cyclicShiftDigraph m t).outNeighborSet i =
      {i + ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩,
       i + ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩ + 1} := by
  ext; simp only [Digraph.mem_outNeighborSet_iff, cyclicShiftDigraph_adj_iff_fin,
    Set.mem_insert_iff, Set.mem_singleton_iff]
/-- In-neighborhood of a vertex in the cyclic `t`-shift digraph on `Fin m`. -/
theorem cyclicShiftDigraph_inNeighborSet {m : ℕ} [NeZero m] (t : ℕ) (i : Fin m) :
    (cyclicShiftDigraph m t).inNeighborSet i =
      {i - ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩ - 1,
       i - ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩} := by
  ext; simp only [Digraph.mem_inNeighborSet_iff, cyclicShiftDigraph_adj_iff_fin,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
  refine or_congr (by rw [eq_sub_iff_add_eq, eq_comm]) (by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm, eq_comm])
/-- The cyclic `t`-shift digraph on `Fin m` is loopless when `1 ≤ t` and `t + 2 ≤ m`. -/
theorem cyclicShiftDigraph_isLoopless {m t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t + 2 ≤ m) :
    (cyclicShiftDigraph m t).IsLoopless := by
  have hmod : ∀ a < m, ∀ k < m, (a + k) % m = a → k = 0 := fun a ha k hk h ↦ by
    by_cases hlt : a + k < m
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  intro i hadj; rw [cyclicShiftDigraph_adj] at hadj; rcases hadj with h | h
  · have := hmod i.val i.isLt t (by omega) h.symm; omega
  · rw [add_assoc] at h; have := hmod i.val i.isLt (t + 1) (by omega) h.symm; omega
/-- The cyclic `t`-shift digraph on `Fin m` is `⟨2, 2⟩`-degree-bounded for `1 ≤ t`,
`t + 2 ≤ m`. -/
theorem cyclicShiftDigraph_isDegreeBounded {m t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t + 2 ≤ m) :
    (cyclicShiftDigraph m t).IsDegreeBounded 2 2 := by
  have : NeZero m := ⟨by omega⟩; rw [Digraph.isDegreeBounded_iff]
  refine ⟨cyclicShiftDigraph_isLoopless ht₁ ht₂, fun i ↦ ⟨Set.toFinite _, ?_, Set.toFinite _, ?_⟩⟩
  · rw [cyclicShiftDigraph_inNeighborSet]; exact (Set.ncard_insert_le _ _).trans (by simp)
  · rw [cyclicShiftDigraph_outNeighborSet]; exact (Set.ncard_insert_le _ _).trans (by simp)
/-- The CCE graph of `cyclicShiftDigraph m t` is `cycleGraph m` for `3 ≤ m`. -/
theorem cyclicShiftDigraph_cceGraph_eq {m : ℕ} (hm : 3 ≤ m) (t : ℕ) :
    (cyclicShiftDigraph m t).cceGraph = cycleGraph m := by
  have : NeZero m := ⟨by omega⟩; have h10 := fin_one_ne_zero (m := m) (by omega)
  let s : Fin m := ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩
  ext i j; simp only [Digraph.cceGraph_adj, cyclicShiftDigraph_adj_iff_fin]
  refine ⟨fun ⟨hne, ⟨x, hix, hjx⟩, _⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · rcases hix with rfl | rfl <;> rcases hjx with hj | hj
    · exact absurd (add_right_cancel hj) hne
    · rw [show i = j + 1 from add_right_cancel (by rw [add_right_comm] at hj; exact hj)]
      exact (TauCeti.cycleGraph_adj_add_one hm j).symm
    · rw [show j = i + 1 from (add_right_cancel (by rw [add_right_comm] at hj; exact hj)).symm]
      exact TauCeti.cycleGraph_adj_add_one hm i
    · exact absurd (add_right_cancel (add_right_cancel hj)) hne
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · refine ⟨fun h ↦ h10 (by simpa using h.symm),
        ⟨i + s + 1, .inr rfl, .inl (by rw [add_right_comm])⟩,
        ⟨i - s, .inl (sub_add_cancel i s).symm, .inr (by rw [sub_add_cancel, add_comm])⟩⟩
    · refine ⟨fun h ↦ h10 (by simpa using h),
        ⟨j + s + 1, .inl (by rw [add_right_comm]), .inr rfl⟩,
        ⟨j - s, .inr (by rw [sub_add_cancel, add_comm]), .inl (sub_add_cancel j s).symm⟩⟩
/-- Every `cycleGraph m` (`t + 2 ≤ m`, `1 ≤ t`) is a `⟨2, 2⟩`-CCE graph via
`cyclicShiftDigraph m t`. -/
theorem cyclicShiftDigraph_isBoundedCCE {m t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t + 2 ≤ m) :
    (cycleGraph m).IsBoundedCCEGraph 2 2 := by
  rw [isBoundedCCEGraph_iff]; exact ⟨cyclicShiftDigraph m t,
    cyclicShiftDigraph_isDegreeBounded ht₁ ht₂, cyclicShiftDigraph_cceGraph_eq (by omega) t⟩

/-- Set of common out-neighbors (common prey) of `u` and `v` in `D`. -/
def commonPreys (D : Digraph V) (u v : V) : Set V := D.outNeighborSet u ∩ D.outNeighborSet v
lemma commonPreys_def (D : Digraph V) (u v : V) :
    commonPreys D u v = D.outNeighborSet u ∩ D.outNeighborSet v := by rw [commonPreys]
@[simp, grind =] theorem mem_commonPreys_iff {D : Digraph V} {u v x : V} :
    x ∈ commonPreys D u v ↔ D.Adj u x ∧ D.Adj v x := by rw [commonPreys]; rfl
/-- Common preys are symmetric in `u` and `v`. -/
theorem commonPreys_comm (D : Digraph V) (u v : V) :
    commonPreys D u v = commonPreys D v u := by rw [commonPreys, commonPreys, Set.inter_comm]
/-- Set of common in-neighbors (common predators) of `u` and `v` in `D`. -/
def commonPreds (D : Digraph V) (u v : V) : Set V := D.inNeighborSet u ∩ D.inNeighborSet v
lemma commonPreds_def (D : Digraph V) (u v : V) :
    commonPreds D u v = D.inNeighborSet u ∩ D.inNeighborSet v := by rw [commonPreds]
@[simp, grind =] theorem mem_commonPreds_iff {D : Digraph V} {u v y : V} :
    y ∈ commonPreds D u v ↔ D.Adj y u ∧ D.Adj y v := by rw [commonPreds]; rfl
/-- Common predators are symmetric in `u` and `v`. -/
theorem commonPreds_comm (D : Digraph V) (u v : V) :
    commonPreds D u v = commonPreds D v u := by rw [commonPreds, commonPreds, Set.inter_comm]
@[simp] theorem commonPreys_reverse (D : Digraph V) (u v : V) :
    commonPreys D.reverse u v = commonPreds D u v := by ext; simp
@[simp] theorem commonPreds_reverse (D : Digraph V) (u v : V) :
    commonPreds D.reverse u v = commonPreys D u v := by ext; simp
/-- Adjacency in `D.cceGraph` expressed via nonempty `commonPreys` and `commonPreds`. -/
theorem cceGraph_adj_iff_commonPreys_commonPreds (D : Digraph V) (u v : V) :
    D.cceGraph.Adj u v ↔ u ≠ v ∧ (commonPreys D u v).Nonempty ∧ (commonPreds D u v).Nonempty := by
  simp only [Digraph.cceGraph_adj, Set.Nonempty, mem_commonPreys_iff, mem_commonPreds_iff]

/-- Canonical common prey selector via `Classical.epsilon`. -/
noncomputable def uniqueCommonPrey (D : Digraph V) (u v : V) : V :=
  @Classical.epsilon V ⟨u⟩ (fun x ↦ x ∈ commonPreys D u v)
/-- Canonical common predator selector via `Classical.epsilon`. -/
noncomputable def uniqueCommonPred (D : Digraph V) (u v : V) : V :=
  @Classical.epsilon V ⟨u⟩ (fun y ↦ y ∈ commonPreds D u v)
section
variable {D : Digraph V} {u v : V}
lemma uniqueCommonPrey_def (D : Digraph V) (u v : V) : uniqueCommonPrey D u v =
    @Classical.epsilon V ⟨u⟩ (fun x ↦ x ∈ commonPreys D u v) := by rw [uniqueCommonPrey]
/-- When `u` and `v` share a common prey, `uniqueCommonPrey D u v` lies in `commonPreys D u v`. -/
theorem uniqueCommonPrey_mem (h : (commonPreys D u v).Nonempty) :
    uniqueCommonPrey D u v ∈ commonPreys D u v := by
  rw [uniqueCommonPrey_def]; exact Classical.epsilon_spec h
/-- When `u` and `v` have a unique common prey `x`, `uniqueCommonPrey D u v = x`. -/
theorem uniqueCommonPrey_eq (h : ∃! x, D.Adj u x ∧ D.Adj v x) {x : V}
    (hx : D.Adj u x ∧ D.Adj v x) : uniqueCommonPrey D u v = x :=
  h.unique (mem_commonPreys_iff.mp (uniqueCommonPrey_mem ⟨x, mem_commonPreys_iff.mpr hx⟩)) hx
lemma uniqueCommonPred_def (D : Digraph V) (u v : V) : uniqueCommonPred D u v =
    @Classical.epsilon V ⟨u⟩ (fun y ↦ y ∈ commonPreds D u v) := by rw [uniqueCommonPred]
/-- When `u` and `v` share a common predator, `uniqueCommonPred D u v` lies in
`commonPreds D u v`. -/
theorem uniqueCommonPred_mem (h : (commonPreds D u v).Nonempty) :
    uniqueCommonPred D u v ∈ commonPreds D u v := by
  rw [uniqueCommonPred_def]; exact Classical.epsilon_spec h
/-- When `u` and `v` have a unique common predator `y`, `uniqueCommonPred D u v = y`. -/
theorem uniqueCommonPred_eq (h : ∃! y, D.Adj y u ∧ D.Adj y v) {y : V}
    (hy : D.Adj y u ∧ D.Adj y v) : uniqueCommonPred D u v = y :=
  h.unique (mem_commonPreds_iff.mp (uniqueCommonPred_mem ⟨y, mem_commonPreds_iff.mpr hy⟩)) hy
@[simp] theorem uniqueCommonPrey_reverse (D : Digraph V) (u v : V) :
    uniqueCommonPrey D.reverse u v = uniqueCommonPred D u v := by
  rw [uniqueCommonPrey_def, uniqueCommonPred_def, commonPreys_reverse]
@[simp] theorem uniqueCommonPred_reverse (D : Digraph V) (u v : V) :
    uniqueCommonPred D.reverse u v = uniqueCommonPrey D u v := by
  rw [uniqueCommonPred_def, uniqueCommonPrey_def, commonPreds_reverse]
end
end CyclicShiftAndCommonNeighbors

end Papers.arxiv_2405_13363
