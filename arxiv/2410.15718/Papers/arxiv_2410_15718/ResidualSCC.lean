module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhang Lu, "Note about network
   decomposition by maximum flow", arXiv:2410.15718, https://arxiv.org/abs/2410.15718. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15718.Defs
import TauCeti.Combinatorics.Network.CycleAdjustment

/-!
# Residual Strongly Connected Components and Fivefold Vertex-Set Classification

This module formalizes the residual strongly connected component family $\mathcal{B}_f$, its
invariance across all maximum flows (`Lemma \ref{Defn:B}`), and the fivefold classification of
vertex sets (`Definition \ref{Defn:vertex-set}`) from Section 3 of Tianhang Lu, "Note about
network decomposition by maximum flow" (`arXiv:2410.15718v1`):

* `residualSCCFamily f` ($\mathcal{B}_f$) and its basic partition properties (nonemptiness,
  pairwise disjointness, `Set.univ` union, unique component membership, and characterization via
  mutual positive residual reachability).
* Invariance of positive residual reachability
  (`positiveReachable_residualCapacity_iff_of_isMaximum`) and of the residual SCC family
  (`residualSCCFamily_eq_of_isMaximum`, `Lemma \ref{Defn:B}`) across all maximum `s`–`t` flows,
  defining the canonical family `maxFlowSCCFamily` ($\mathcal{B}$).
* Entering essential edges `enteringEssentialEdges` and the fivefold vertex-set classification
  (`IsStartVertexSet`, `IsEndVertexSet`, `IsTransferVertexSet`, `IsDirectVertexSet`,
  `IsRemovableVertexSet`), together with exhaustion and pairwise mutual exclusivity for
  `B ∈ maxFlowSCCFamily cap hcap s t` when `s ≠ t`.

## Main declarations

* `Papers.arxiv_2410_15718.residualSCCFamily`
* `Papers.arxiv_2410_15718.positiveReachable_residualCapacity_iff_of_isMaximum`
* `Papers.arxiv_2410_15718.residualSCCFamily_eq_of_isMaximum`
* `Papers.arxiv_2410_15718.maxFlowSCCFamily`
* `Papers.arxiv_2410_15718.enteringEssentialEdges`
* `Papers.arxiv_2410_15718.IsStartVertexSet`, `Papers.arxiv_2410_15718.IsEndVertexSet`,
  `Papers.arxiv_2410_15718.IsTransferVertexSet`, `Papers.arxiv_2410_15718.IsDirectVertexSet`,
  `Papers.arxiv_2410_15718.IsRemovableVertexSet`
* `Papers.arxiv_2410_15718.mem_maxFlowSCCFamily_classification`,
  `Papers.arxiv_2410_15718.mem_maxFlowSCCFamily_classification_exclusive`

## Source correspondence

Tianhang Lu, "Note about network decomposition by maximum flow", `arXiv:2410.15718v1`:
* Definition `\ref{Defn:SCC}` and Lemma `\ref{Defn:B}` (lines 212–235):
  `residualSCCFamily`, `positiveReachable_residualCapacity_iff_of_isMaximum`,
  `residualSCCFamily_eq_of_isMaximum`, `maxFlowSCCFamily`.
* Definition `\ref{Defn:vertex-set}` (lines 271–280): `enteringEssentialEdges`,
  `IsStartVertexSet`, `IsEndVertexSet`, `IsTransferVertexSet`, `IsDirectVertexSet`,
  `IsRemovableVertexSet`, `mem_maxFlowSCCFamily_classification`,
  `mem_maxFlowSCCFamily_classification_exclusive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_15718

open Finset TauCeti

universe u v w

/-! ### Residual Strongly Connected Components and Invariance -/

section ResidualSCC

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

section Family

variable [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommGroup K] [Preorder K]
  {cap : Assignment Q K} {s t : V}

/-- The family `ℬ_f` of vertex sets of strongly connected components of the positive residual
network of `f`. -/
def residualSCCFamily (f : Flow cap s t) : Set (Set V) :=
  Set.range fun C : f.ResidualComponent ↦ {v : V | f.residualComponent v = C}

theorem residualSCCFamily_def (f : Flow cap s t) :
    residualSCCFamily f =
      Set.range fun C : f.ResidualComponent ↦ {v : V | f.residualComponent v = C} := rfl

/-- Membership in `residualSCCFamily f` as the fiber of a vertex's residual component. -/
theorem mem_residualSCCFamily_iff (f : Flow cap s t) (B : Set V) :
    B ∈ residualSCCFamily f ↔
      ∃ u : V, B = {v : V | f.residualComponent v = f.residualComponent u} :=
  ⟨fun ⟨C, hC⟩ ↦ let ⟨u, hu⟩ := BoundedFlow.residualComponent_surjective C; ⟨u, hu ▸ hC.symm⟩,
    fun ⟨u, hu⟩ ↦ ⟨f.residualComponent u, hu.symm⟩⟩

/-- Every vertex set in `residualSCCFamily f` is nonempty. -/
theorem nonempty_of_mem_residualSCCFamily {f : Flow cap s t} {B : Set V}
    (hB : B ∈ residualSCCFamily f) : B.Nonempty := by
  obtain ⟨u, rfl⟩ := (mem_residualSCCFamily_iff f B).1 hB; exact ⟨u, rfl⟩

/-- Distinct members of `residualSCCFamily f` are pairwise disjoint. -/
theorem pairwise_disjoint_residualSCCFamily (f : Flow cap s t) :
    (residualSCCFamily f).Pairwise Disjoint := by
  rintro B₁ hB₁ B₂ hB₂ hne
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨u₁, rfl⟩ := (mem_residualSCCFamily_iff f B₁).1 hB₁
  obtain ⟨u₂, rfl⟩ := (mem_residualSCCFamily_iff f B₂).1 hB₂
  apply hne; ext w
  simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
  rw [← hv₁, ← hv₂]

/-- The union of `residualSCCFamily f` is all of `V`. -/
theorem sUnion_residualSCCFamily (f : Flow cap s t) : ⋃₀ residualSCCFamily f = Set.univ := by
  ext v
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  exact ⟨{w : V | f.residualComponent w = f.residualComponent v},
    (mem_residualSCCFamily_iff f _).2 ⟨v, rfl⟩, rfl⟩

/-- Every vertex belongs to a unique component in `residualSCCFamily f`. -/
theorem existsUnique_mem_residualSCCFamily (f : Flow cap s t) (v : V) :
    ∃! B ∈ residualSCCFamily f, v ∈ B := by
  refine ⟨{w : V | f.residualComponent w = f.residualComponent v},
    ⟨(mem_residualSCCFamily_iff f _).2 ⟨v, rfl⟩, rfl⟩, ?_⟩
  rintro B ⟨hB, hvB⟩
  obtain ⟨u, rfl⟩ := (mem_residualSCCFamily_iff f B).1 hB
  ext w
  have hvu : f.residualComponent v = f.residualComponent u := hvB
  simp [hvu]

/-- Two vertices lie in the same `B ∈ residualSCCFamily f` iff each is positively reachable from the
other in the residual network of `f`. -/
theorem mem_and_mem_iff_of_mem_residualSCCFamily {f : Flow cap s t} {B : Set V}
    (hB : B ∈ residualSCCFamily f) {u v : V} (hu : u ∈ B) :
    v ∈ B ↔ PositiveReachable (residualCapacity 0 cap f.toFun) u v ∧
      PositiveReachable (residualCapacity 0 cap f.toFun) v u := by
  obtain ⟨w, rfl⟩ := (mem_residualSCCFamily_iff f B).1 hB
  have huw : f.residualComponent u = f.residualComponent w := hu
  simp only [Set.mem_ofPred_eq, ← huw]
  rw [eq_comm]
  exact BoundedFlow.residualComponent_eq_residualComponent

end Family

section Invariance

variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

private def reverseResidualWalk {u : V} :
    ∀ {v : V}, ArrowWalk (ResidualHom Q) u v → ArrowWalk (ResidualHom Q) v u
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil u
  | _, @Quiver.Path.cons _ .(_) _ _ v p a =>
      ((ArrowWalk.nil v).cons a.swap).comp (reverseResidualWalk p)

private theorem mem_arrows_reverseResidualWalk {u v x y : V}
    {p : ArrowWalk (ResidualHom Q) u v} {d : ResidualHom Q x y}
    (hd : ⟨x, y, d⟩ ∈ (reverseResidualWalk p).arrows) :
    ⟨y, x, d.swap⟩ ∈ p.arrows := by
  induction p with
  | nil => simp [reverseResidualWalk] at hd
  | @cons w z p a ih =>
    change ArrowWalk (ResidualHom Q) u w at p
    change ResidualHom Q w z at a
    have hcomp : (reverseResidualWalk (p.cons a)).arrows =
        [⟨z, w, a.swap⟩] ++ (reverseResidualWalk p).arrows := by
      simp [reverseResidualWalk]
    rw [hcomp, List.mem_append, List.mem_singleton] at hd
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    rcases hd with hd | hd
    · obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 hd
      obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hd)
      obtain rfl := eq_of_heq hd
      simp
    · exact Or.inl (ih hd)

private theorem positiveReachable_of_cycleUpdate_step
    {cap f : Assignment Q K} (_hf : f ∈ Set.Icc 0 cap)
    {c : WeightedClosedWalk (ResidualHom Q) K} (hc : c.walk.IsCycle) (hcw : 0 < c.weight)
    (hmem : c.assignment ∈ Set.Icc 0 (residualCapacity 0 cap f))
    {u v : V} (huv : PositiveReachable (residualCapacity 0 cap f) u v) :
    PositiveReachable (residualCapacity 0 cap (residualUpdate f c.assignment)) u v := by
  rw [positiveReachable_iff_reflTransGen] at huv
  induction huv with
  | refl => exact .refl _ _
  | @tail y z _ hyz ih =>
    obtain ⟨a, ha⟩ := hyz
    refine ih.trans ?_
    by_cases ha' : 0 < residualCapacity 0 cap (residualUpdate f c.assignment) a
    · exact .single a ha'
    · have hle : residualCapacity 0 cap (residualUpdate f c.assignment) a ≤ 0 := not_lt.1 ha'
      rw [residualCapacity_residualUpdate] at hle
      have hpos_a : 0 < c.assignment a := by
        by_contra hna
        have hpos_res : 0 < residualCapacity 0 cap f a - c.assignment a + c.assignment a.swap :=
          add_pos_of_pos_of_nonneg (sub_pos.2 ((not_lt.1 hna).trans_lt ha)) (hmem.1 z y a.swap)
        exact hle.not_gt hpos_res
      have ha_mem : ⟨y, z, a⟩ ∈ c.walk.arrows := by
        by_contra hnm
        have hz : c.assignment a = 0 := by
          rw [WeightedClosedWalk.assignment_def]
          exact walkAssignment_eq_zero_of_notMem c.walk c.weight hnm
        exact hpos_a.ne' hz
      obtain ⟨p₁, p₂, hp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha_mem
      refine positiveReachable_def.2 ⟨reverseResidualWalk (p₂.comp p₁), fun b hd ↦ ?_⟩
      rcases b with ⟨x', y', d⟩
      have hd_q : ⟨y', x', d.swap⟩ ∈ (p₂.comp p₁).arrows := mem_arrows_reverseResidualWalk hd
      have hd_c : ⟨y', x', d.swap⟩ ∈ c.walk.arrows := by
        rw [hp, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp]
        rw [ArrowWalk.arrows_comp, List.mem_append] at hd_q
        rcases hd_q with hm | hm <;> simp [hm]
      have hswap_eq : c.assignment d.swap = c.weight := by
        rw [WeightedClosedWalk.assignment_def]
        exact walkAssignment_eq_of_mem hc.nodup_arrows c.weight hd_c
      change 0 < residualCapacity 0 cap (residualUpdate f c.assignment) d
      rw [residualCapacity_residualUpdate, hswap_eq]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (hmem.2 x' y' d)) hcw

variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Positive residual reachability is invariant across all maximum `s`–`t` flows. -/
theorem positiveReachable_residualCapacity_iff_of_isMaximum
    {cap : Assignment Q K} {s t : V} {f₁ f₂ : Flow cap s t}
    (hf₁ : f₁.IsMaximum) (hf₂ : f₂.IsMaximum) {u v : V} :
    PositiveReachable (residualCapacity 0 cap f₁.toFun) u v ↔
      PositiveReachable (residualCapacity 0 cap f₂.toFun) u v := by
  suffices h : ∀ {g₁ g₂ : Flow cap s t}, g₁.IsMaximum → g₂.IsMaximum →
      ∀ {x y : V}, PositiveReachable (residualCapacity 0 cap g₁.toFun) x y →
        PositiveReachable (residualCapacity 0 cap g₂.toFun) x y from
    ⟨h hf₁ hf₂, h hf₂ hf₁⟩
  intro g₁ g₂ hg₁ hg₂ x y hxy
  classical
  have hex : ∀ w : V, excessAt g₁.toFun w = excessAt g₂.toFun w := by
    intro w
    have h1 := congrFun g₁.toBoundedFlow.excessAt_eq_single_sub_single w
    have h2 := congrFun g₂.toBoundedFlow.excessAt_eq_single_sub_single w
    rw [h1, h2, isMaximum_flow_val_eq hg₁ hg₂]
  obtain ⟨D, -⟩ := exists_pathCycleDecomposition ⊤ (residualDifference_nonneg g₁.toFun g₂.toFun)
    fun _ _ _ ↦ AddSubgroup.mem_top _
  have hr : residualDifference g₁.toFun g₂.toFun ≤ residualCapacity 0 cap g₁.toFun :=
    (residualDifference_mem_Icc g₁.mem_Icc g₂.mem_Icc).2
  have hstep : ∀ k : ℕ, k ≤ D.cycles.length →
      PositiveReachable (residualCapacity 0 cap (D.cycleUpdate g₁.toFun k)) x y := by
    intro k hk
    induction k with
    | zero => simpa using hxy
    | succ k ih =>
      have hklt : k < D.cycles.length := hk
      rw [D.cycleUpdate_succ g₁.toFun hklt]
      exact positiveReachable_of_cycleUpdate_step (D.cycleUpdate_mem_Icc hr k)
        (D.isCycle_walk _ (List.getElem_mem hklt))
        (D.weight_pos_of_mem_cycles _ (List.getElem_mem hklt))
        (D.assignment_mem_Icc_residualCapacity_cycleUpdate hr hklt) (ih hklt.le)
  simpa [D.cycleUpdate_length_residualDifference hex] using hstep D.cycles.length le_rfl

/-- **Lemma 3.2 (`\label{Defn:B}`, Residual SCC Invariance).** The strongly connected components
of the positive residual network are the same for all maximum `s`–`t` flows. -/
theorem residualSCCFamily_eq_of_isMaximum
    {cap : Assignment Q K} {s t : V} {f₁ f₂ : Flow cap s t}
    (hf₁ : f₁.IsMaximum) (hf₂ : f₂.IsMaximum) :
    residualSCCFamily f₁ = residualSCCFamily f₂ := by
  have hcomp : ∀ u v : V,
      f₁.residualComponent u = f₁.residualComponent v ↔
        f₂.residualComponent u = f₂.residualComponent v := by
    intro u v
    rw [BoundedFlow.residualComponent_eq_residualComponent,
      BoundedFlow.residualComponent_eq_residualComponent,
      positiveReachable_residualCapacity_iff_of_isMaximum hf₁ hf₂,
      positiveReachable_residualCapacity_iff_of_isMaximum hf₁ hf₂]
  ext B
  rw [mem_residualSCCFamily_iff, mem_residualSCCFamily_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ Set.ext fun v ↦ hcomp v u⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ Set.ext fun v ↦ (hcomp v u).symm⟩⟩

/-- The canonical family `ℬ` of strongly connected components of the positive residual network for
nonnegative capacities `cap`. -/
noncomputable def maxFlowSCCFamily (cap : Assignment Q K) (hcap : 0 ≤ cap) (s t : V) :
    Set (Set V) :=
  residualSCCFamily (Classical.choose (Flow.exists_isMaximum hcap (s := s) (t := t)))

theorem maxFlowSCCFamily_def (cap : Assignment Q K) (hcap : 0 ≤ cap) (s t : V) :
    maxFlowSCCFamily cap hcap s t =
      residualSCCFamily (Classical.choose (Flow.exists_isMaximum hcap (s := s) (t := t))) := rfl

/-- `maxFlowSCCFamily cap hcap s t` equals `residualSCCFamily f` for any maximum `s`–`t` flow `f`.
-/
theorem maxFlowSCCFamily_eq_residualSCCFamily {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {s t : V} {f : Flow cap s t} (hf : f.IsMaximum) :
    maxFlowSCCFamily cap hcap s t = residualSCCFamily f :=
  residualSCCFamily_eq_of_isMaximum
    (Classical.choose_spec (Flow.exists_isMaximum hcap (s := s) (t := t))) hf

/-- Membership in `maxFlowSCCFamily` characterized via any maximum flow `f`. -/
theorem mem_maxFlowSCCFamily_iff {cap : Assignment Q K} (hcap : 0 ≤ cap) {s t : V}
    {f : Flow cap s t} (hf : f.IsMaximum) {B : Set V} :
    B ∈ maxFlowSCCFamily cap hcap s t ↔ B ∈ residualSCCFamily f := by
  rw [maxFlowSCCFamily_eq_residualSCCFamily hcap hf]

/-- Every vertex set in `maxFlowSCCFamily cap hcap s t` is nonempty. -/
theorem nonempty_of_mem_maxFlowSCCFamily {cap : Assignment Q K} (hcap : 0 ≤ cap) {s t : V}
    {B : Set V} (hB : B ∈ maxFlowSCCFamily cap hcap s t) : B.Nonempty :=
  nonempty_of_mem_residualSCCFamily hB

/-- Distinct members of `maxFlowSCCFamily cap hcap s t` are pairwise disjoint. -/
theorem pairwise_disjoint_maxFlowSCCFamily (cap : Assignment Q K) (hcap : 0 ≤ cap) (s t : V) :
    (maxFlowSCCFamily cap hcap s t).Pairwise Disjoint :=
  pairwise_disjoint_residualSCCFamily _

/-- The union of `maxFlowSCCFamily cap hcap s t` is all of `V`. -/
theorem sUnion_maxFlowSCCFamily (cap : Assignment Q K) (hcap : 0 ≤ cap) (s t : V) :
    ⋃₀ maxFlowSCCFamily cap hcap s t = Set.univ :=
  sUnion_residualSCCFamily _

/-- Every vertex belongs to a unique component in `maxFlowSCCFamily cap hcap s t`. -/
theorem existsUnique_mem_maxFlowSCCFamily (cap : Assignment Q K) (hcap : 0 ≤ cap)
    (s t v : V) : ∃! B ∈ maxFlowSCCFamily cap hcap s t, v ∈ B :=
  existsUnique_mem_residualSCCFamily _ v

/-- For distinct terminals `s ≠ t`, no component in `maxFlowSCCFamily` contains both `s` and `t`.
-/
theorem mem_maxFlowSCCFamily_not_both_terminals {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {s t : V} (hst : s ≠ t) {B : Set V} (hB : B ∈ maxFlowSCCFamily cap hcap s t) :
    ¬ (s ∈ B ∧ t ∈ B) := by
  rintro ⟨hs, ht⟩
  let f := Classical.choose (Flow.exists_isMaximum hcap (s := s) (t := t))
  have hf : f.IsMaximum := Classical.choose_spec (Flow.exists_isMaximum hcap (s := s) (t := t))
  have hreach : PositiveReachable (residualCapacity 0 cap f.toFun) s t :=
    ((mem_and_mem_iff_of_mem_residualSCCFamily hB hs).1 ht).1
  exact ((Flow.isMaximum_toBoundedFlow f).2 hf).not_positiveReachable hst hreach

end Invariance

end ResidualSCC

/-! ### Vertex-Set Classification (Definition 3.4) -/

section VertexSetClassification

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- `B` is a *start vertex set* if `s ∈ B`. -/
def IsStartVertexSet (s : V) (B : Set V) : Prop := s ∈ B

theorem isStartVertexSet_def (s : V) (B : Set V) : IsStartVertexSet s B = (s ∈ B) := rfl

@[simp, grind =]
theorem isStartVertexSet_iff {s : V} {B : Set V} : IsStartVertexSet s B ↔ s ∈ B := Iff.rfl

/-- `B` is an *end vertex set* if `t ∈ B`. -/
def IsEndVertexSet (t : V) (B : Set V) : Prop := t ∈ B

theorem isEndVertexSet_def (t : V) (B : Set V) : IsEndVertexSet t B = (t ∈ B) := rfl

@[simp, grind =]
theorem isEndVertexSet_iff {t : V} {B : Set V} : IsEndVertexSet t B ↔ t ∈ B := Iff.rfl

variable [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommGroup K]

section Preorder

variable [Preorder K]

/-- The finite set of essential edges entering a vertex set `B : Set V`. -/
noncomputable def enteringEssentialEdges (cap : Assignment Q K) (s t : V) (B : Set V) :
    Finset (Σ u v : V, Q u v) := by
  classical
  exact Finset.univ.filter fun e ↦ e.1 ∉ B ∧ e.2.1 ∈ B ∧ IsEssentialEdge cap s t e.2.2

@[simp, grind =]
theorem mem_enteringEssentialEdges_iff {cap : Assignment Q K} {s t : V} {B : Set V}
    {e : Σ u v : V, Q u v} :
    e ∈ enteringEssentialEdges cap s t B ↔
      e.1 ∉ B ∧ e.2.1 ∈ B ∧ IsEssentialEdge cap s t e.2.2 := by
  classical
  simp [enteringEssentialEdges]

/-- Coercion of `enteringEssentialEdges` to a set of bundled edges. -/
theorem coe_enteringEssentialEdges (cap : Assignment Q K) (s t : V) (B : Set V) :
    (enteringEssentialEdges cap s t B : Set (Σ u v : V, Q u v)) =
      {e | e.1 ∉ B ∧ e.2.1 ∈ B ∧ IsEssentialEdge cap s t e.2.2} := by
  ext e; simp

/-- `B` is a *transfer vertex set* if `s, t ∉ B` and more than one essential edge enters `B`. -/
def IsTransferVertexSet (cap : Assignment Q K) (s t : V) (B : Set V) : Prop :=
  s ∉ B ∧ t ∉ B ∧ 1 < (enteringEssentialEdges cap s t B).card

theorem isTransferVertexSet_def (cap : Assignment Q K) (s t : V) (B : Set V) :
    IsTransferVertexSet cap s t B =
      (s ∉ B ∧ t ∉ B ∧ 1 < (enteringEssentialEdges cap s t B).card) := rfl

@[simp, grind =]
theorem isTransferVertexSet_iff {cap : Assignment Q K} {s t : V} {B : Set V} :
    IsTransferVertexSet cap s t B ↔
      s ∉ B ∧ t ∉ B ∧ 1 < (enteringEssentialEdges cap s t B).card := Iff.rfl

/-- `B` is a *direct vertex set* if `s, t ∉ B` and exactly one essential edge enters `B`. -/
def IsDirectVertexSet (cap : Assignment Q K) (s t : V) (B : Set V) : Prop :=
  s ∉ B ∧ t ∉ B ∧ (enteringEssentialEdges cap s t B).card = 1

theorem isDirectVertexSet_def (cap : Assignment Q K) (s t : V) (B : Set V) :
    IsDirectVertexSet cap s t B =
      (s ∉ B ∧ t ∉ B ∧ (enteringEssentialEdges cap s t B).card = 1) := rfl

@[simp, grind =]
theorem isDirectVertexSet_iff {cap : Assignment Q K} {s t : V} {B : Set V} :
    IsDirectVertexSet cap s t B ↔
      s ∉ B ∧ t ∉ B ∧ (enteringEssentialEdges cap s t B).card = 1 := Iff.rfl

/-- `B` is a *removable vertex set* if `s, t ∉ B` and no essential edge enters `B`. -/
def IsRemovableVertexSet (cap : Assignment Q K) (s t : V) (B : Set V) : Prop :=
  s ∉ B ∧ t ∉ B ∧ (enteringEssentialEdges cap s t B).card = 0

theorem isRemovableVertexSet_def (cap : Assignment Q K) (s t : V) (B : Set V) :
    IsRemovableVertexSet cap s t B =
      (s ∉ B ∧ t ∉ B ∧ (enteringEssentialEdges cap s t B).card = 0) := rfl

@[simp, grind =]
theorem isRemovableVertexSet_iff {cap : Assignment Q K} {s t : V} {B : Set V} :
    IsRemovableVertexSet cap s t B ↔
      s ∉ B ∧ t ∉ B ∧ (enteringEssentialEdges cap s t B).card = 0 := Iff.rfl

/-- `B` is a removable vertex set iff `s, t ∉ B` and no essential edge enters `B`. -/
theorem isRemovableVertexSet_iff_forall_notMem_essentialEdges
    {cap : Assignment Q K} {s t : V} {B : Set V} :
    IsRemovableVertexSet cap s t B ↔
      s ∉ B ∧ t ∉ B ∧ ∀ ⦃u v : V⦄ (e : Q u v), u ∉ B → v ∈ B → ¬ IsEssentialEdge cap s t e := by
  rw [isRemovableVertexSet_iff, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_enteringEssentialEdges_iff, not_and]
  exact ⟨fun ⟨hs, ht, h⟩ ↦ ⟨hs, ht, fun u v e hu hv ↦ h ⟨u, v, e⟩ hu hv⟩,
    fun ⟨hs, ht, h⟩ ↦ ⟨hs, ht, fun e he1 he2 ↦ h e.2.2 he1 he2⟩⟩

/-- Exhaustion of the fivefold classification for any vertex set `B : Set V`. -/
theorem mem_maxFlowSCCFamily_classification (cap : Assignment Q K) (s t : V) (B : Set V) :
    IsStartVertexSet s B ∨ IsEndVertexSet t B ∨ IsTransferVertexSet cap s t B ∨
      IsDirectVertexSet cap s t B ∨ IsRemovableVertexSet cap s t B := by
  by_cases hs : s ∈ B
  · exact Or.inl hs
  by_cases ht : t ∈ B
  · exact Or.inr (Or.inl ht)
  rcases Nat.lt_trichotomy (enteringEssentialEdges cap s t B).card 1 with h0 | h1 | hgt
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, ht, Nat.lt_one_iff.1 h0⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, ht, h1⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨hs, ht, hgt⟩))

end Preorder

/-- Mutual exclusivity of the five vertex-set classes for `B ∈ maxFlowSCCFamily cap hcap s t`
when `s ≠ t`. -/
theorem mem_maxFlowSCCFamily_classification_exclusive
    [LinearOrder K] [IsOrderedAddMonoid K]
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t)
    {B : Set V} (hB : B ∈ maxFlowSCCFamily cap hcap s t) :
    ¬ (IsStartVertexSet s B ∧ IsEndVertexSet t B) ∧
    ¬ (IsStartVertexSet s B ∧ IsTransferVertexSet cap s t B) ∧
    ¬ (IsStartVertexSet s B ∧ IsDirectVertexSet cap s t B) ∧
    ¬ (IsStartVertexSet s B ∧ IsRemovableVertexSet cap s t B) ∧
    ¬ (IsEndVertexSet t B ∧ IsTransferVertexSet cap s t B) ∧
    ¬ (IsEndVertexSet t B ∧ IsDirectVertexSet cap s t B) ∧
    ¬ (IsEndVertexSet t B ∧ IsRemovableVertexSet cap s t B) ∧
    ¬ (IsTransferVertexSet cap s t B ∧ IsDirectVertexSet cap s t B) ∧
    ¬ (IsTransferVertexSet cap s t B ∧ IsRemovableVertexSet cap s t B) ∧
    ¬ (IsDirectVertexSet cap s t B ∧ IsRemovableVertexSet cap s t B) := by
  refine ⟨mem_maxFlowSCCFamily_not_both_terminals hcap hst hB,
    fun ⟨hs, h⟩ ↦ h.1 hs, fun ⟨hs, h⟩ ↦ h.1 hs, fun ⟨hs, h⟩ ↦ h.1 hs,
    fun ⟨ht, h⟩ ↦ h.2.1 ht, fun ⟨ht, h⟩ ↦ h.2.1 ht, fun ⟨ht, h⟩ ↦ h.2.1 ht,
    fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩ <;>
    · simp only [isTransferVertexSet_iff, isDirectVertexSet_iff, isRemovableVertexSet_iff] at h1 h2
      omega

end VertexSetClassification

end Papers.arxiv_2410_15718
