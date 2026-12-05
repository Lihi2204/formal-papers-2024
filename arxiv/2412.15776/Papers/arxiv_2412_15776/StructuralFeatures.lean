module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Gabriel González, Praful
   Gagrani, "Identifying Self-Amplifying Hypergraph Structures through Mathematical
   Optimization", arXiv:2412.15776 (v2), https://arxiv.org/abs/2412.15776. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15776.OptimalSubhypergraphs

import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact

/-!
# Node-Role Classification and Structural Feature Constraints in Optimal Subhypergraphs

Formalizes Section 4.3 of Blanco, González, and Gagrani (`arXiv:2412.15776v2`) under standard
Lean axioms.

## Main declarations
- Node-role classification: `IsSourceNode`, `IsSinkNode`, `IsNonAmplifyingNode`, `sourceNodes`,
  `sinkNodes`, `nonAmplifyingNodes`, `drainRoleNodes`, `complementPlusNodes`,
  `complementPlusNodes_eq_sinkNodes_iff`, `exists_counterexample_complementPlus_not_sink`.
- Activated-node and fixed feature encodings: `IsActivatedNodeEncoding`,
  `activatedNodes_eq_selectedSubhypergraph_nodes`, `IsFixedSourceFeature`, `IsFixedSinkFeature`,
  `IsLiteralNonAmplifyingFeature`, `netFlow_eq_zero_of_isLiteralNonAmplifyingFeature_unitMult`,
  `exists_counterexample_literal_nonAmplifyingFeature`, `IsRepairedNonAmplifyingFeature`,
  `isNonAmplifyingNode_of_isRepairedNonAmplifyingFeature`,
  `exists_isRepairedNonAmplifyingFeature_iff`, `featureMINLPDomain`,
  `isCompact_featureMINLPDomain`, `exists_isMaxOn_featureMINLPDomain`,
  `exists_featureMINLPDomain_gt_one`.

## Source correspondence
- `arXiv:2412.15776v2`, Section 4.3 (incorporating additional node-role and structural feature
  constraints into the MINLP model; see `README.md` `Formalization Notes` for details on the
  $\mathcal{N}^+$ partition characterization and the repaired non-amplifying feature constraint).
-/

public section
open Set
open scoped ENNReal Finset

namespace Papers.arxiv_2412_15776

section NodeRoleClassification
variable {V A : Type*}

/-- Combinatorial source (food) node predicate on `H'.nodes \ M`. -/
def IsSourceNode (H' : MultiDirectedHypergraph V A) (M : Finset V) (v : V) : Prop :=
  v ∈ H'.nodes ∧ v ∉ M ∧ (∀ a ∈ H'.arcs, H'.outMult v a = 0) ∧ ∃ a ∈ H'.arcs, 0 < H'.inMult v a
theorem isSourceNode_def (H' : MultiDirectedHypergraph V A) (M) : IsSourceNode H' M = fun v ↦
    v ∈ H'.nodes ∧ v ∉ M ∧ (∀ a ∈ H'.arcs, H'.outMult v a = 0) ∧
      ∃ a ∈ H'.arcs, 0 < H'.inMult v a := by rfl
@[simp, grind =] theorem isSourceNode_iff {H' : MultiDirectedHypergraph V A} {M v} :
    IsSourceNode H' M v ↔ v ∈ H'.nodes ∧ v ∉ M ∧ (∀ a ∈ H'.arcs, H'.outMult v a = 0) ∧
      ∃ a ∈ H'.arcs, 0 < H'.inMult v a := by rfl
/-- Combinatorial sink (waste) node predicate on `H'.nodes \ M`. -/
def IsSinkNode (H' : MultiDirectedHypergraph V A) (M : Finset V) (v : V) : Prop :=
  v ∈ H'.nodes ∧ v ∉ M ∧ (∀ a ∈ H'.arcs, H'.inMult v a = 0) ∧ ∃ a ∈ H'.arcs, 0 < H'.outMult v a
theorem isSinkNode_def (H' : MultiDirectedHypergraph V A) (M) : IsSinkNode H' M = fun v ↦
    v ∈ H'.nodes ∧ v ∉ M ∧ (∀ a ∈ H'.arcs, H'.inMult v a = 0) ∧
      ∃ a ∈ H'.arcs, 0 < H'.outMult v a := by rfl
@[simp, grind =] theorem isSinkNode_iff {H' : MultiDirectedHypergraph V A} {M v} :
    IsSinkNode H' M v ↔ v ∈ H'.nodes ∧ v ∉ M ∧ (∀ a ∈ H'.arcs, H'.inMult v a = 0) ∧
      ∃ a ∈ H'.arcs, 0 < H'.outMult v a := by rfl
/-- Non-amplifying (non-core) node predicate on `H'.nodes \ M` under intensity `x`. -/
def IsNonAmplifyingNode (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ) (v : V) :
    Prop :=
  v ∈ H'.nodes ∧ v ∉ M ∧ (∃ a₁ ∈ H'.arcs, 0 < H'.inMult v a₁) ∧
    (∃ a₂ ∈ H'.arcs, 0 < H'.outMult v a₂) ∧ H'.netFlow x v < 0
theorem isNonAmplifyingNode_def (H' : MultiDirectedHypergraph V A) (M x) :
    IsNonAmplifyingNode H' M x =
      fun v ↦ v ∈ H'.nodes ∧ v ∉ M ∧ (∃ a₁ ∈ H'.arcs, 0 < H'.inMult v a₁) ∧
        (∃ a₂ ∈ H'.arcs, 0 < H'.outMult v a₂) ∧ H'.netFlow x v < 0 := by rfl
@[simp, grind =] theorem isNonAmplifyingNode_iff {H' : MultiDirectedHypergraph V A} {M x v} :
    IsNonAmplifyingNode H' M x v ↔ v ∈ H'.nodes ∧ v ∉ M ∧ (∃ a₁ ∈ H'.arcs, 0 < H'.inMult v a₁) ∧
      (∃ a₂ ∈ H'.arcs, 0 < H'.outMult v a₂) ∧ H'.netFlow x v < 0 := by rfl
/-- Finite set of source (food) nodes of `H'` relative to `M`. -/
noncomputable def sourceNodes (H' : MultiDirectedHypergraph V A) (M : Finset V) : Finset V :=
  @Finset.filter V (IsSourceNode H' M) (Classical.decPred _) H'.nodes
theorem sourceNodes_def (H' : MultiDirectedHypergraph V A) (M) :
    sourceNodes H' M = @Finset.filter V (IsSourceNode H' M) (Classical.decPred _) H'.nodes := by rfl
@[simp, grind =] theorem mem_sourceNodes_iff {H' : MultiDirectedHypergraph V A} {M v} :
    v ∈ sourceNodes H' M ↔ IsSourceNode H' M v := by
  rw [sourceNodes_def, @Finset.mem_filter V _ (Classical.decPred _) _ v]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isSourceNode_iff.mp h).1, h⟩⟩
/-- Finite set of sink (waste) nodes of `H'` relative to `M`. -/
noncomputable def sinkNodes (H' : MultiDirectedHypergraph V A) (M : Finset V) : Finset V :=
  @Finset.filter V (IsSinkNode H' M) (Classical.decPred _) H'.nodes
theorem sinkNodes_def (H' : MultiDirectedHypergraph V A) (M) :
    sinkNodes H' M = @Finset.filter V (IsSinkNode H' M) (Classical.decPred _) H'.nodes := by rfl
@[simp, grind =] theorem mem_sinkNodes_iff {H' : MultiDirectedHypergraph V A} {M v} :
    v ∈ sinkNodes H' M ↔ IsSinkNode H' M v := by
  rw [sinkNodes_def, @Finset.mem_filter V _ (Classical.decPred _) _ v]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isSinkNode_iff.mp h).1, h⟩⟩
/-- Finite set of non-amplifying (non-core) nodes of `H'` relative to `M` under `x`. -/
noncomputable def nonAmplifyingNodes (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ) :
    Finset V := @Finset.filter V (IsNonAmplifyingNode H' M x) (Classical.decPred _) H'.nodes
theorem nonAmplifyingNodes_def (H' : MultiDirectedHypergraph V A) (M x) :
    nonAmplifyingNodes H' M x =
      @Finset.filter V (IsNonAmplifyingNode H' M x) (Classical.decPred _) H'.nodes := by rfl
@[simp, grind =] theorem mem_nonAmplifyingNodes_iff {H' : MultiDirectedHypergraph V A} {M x v} :
    v ∈ nonAmplifyingNodes H' M x ↔ IsNonAmplifyingNode H' M x v := by
  rw [nonAmplifyingNodes_def, @Finset.mem_filter V _ (Classical.decPred _) _ v]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isNonAmplifyingNode_iff.mp h).1, h⟩⟩
/-- Combined drain-role node set consisting of source and non-amplifying nodes of `(H', M, x)`. -/
noncomputable def drainRoleNodes (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ) :
    Finset V := @Finset.filter V (fun v ↦ IsSourceNode H' M v ∨ IsNonAmplifyingNode H' M x v)
    (Classical.decPred _) H'.nodes
theorem drainRoleNodes_def (H' : MultiDirectedHypergraph V A) (M x) : drainRoleNodes H' M x =
    @Finset.filter V (fun v ↦ IsSourceNode H' M v ∨ IsNonAmplifyingNode H' M x v)
      (Classical.decPred _) H'.nodes := by rfl
@[simp, grind =] theorem mem_drainRoleNodes_iff {H' : MultiDirectedHypergraph V A} {M x v} :
    v ∈ drainRoleNodes H' M x ↔ IsSourceNode H' M v ∨ IsNonAmplifyingNode H' M x v := by
  rw [drainRoleNodes_def, @Finset.mem_filter V _ (Classical.decPred _) _ v]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun hs ↦ (isSourceNode_iff.mp hs).1)
    fun hn ↦ (isNonAmplifyingNode_iff.mp hn).1, h⟩⟩
/-- Residual node set complementing `M` and `drainRoleNodes` inside `H'.nodes`. -/
noncomputable def complementPlusNodes (H' : MultiDirectedHypergraph V A) (M : Finset V)
    (x : A → ℝ) : Finset V := @Finset.filter V
    (fun v ↦ v ∉ M ∧ ¬ (IsSourceNode H' M v ∨ IsNonAmplifyingNode H' M x v))
    (Classical.decPred _) H'.nodes
theorem complementPlusNodes_def (H' : MultiDirectedHypergraph V A) (M x) :
    complementPlusNodes H' M x =
      @Finset.filter V (fun v ↦ v ∉ M ∧ ¬ (IsSourceNode H' M v ∨ IsNonAmplifyingNode H' M x v))
        (Classical.decPred _) H'.nodes := by rfl
@[simp, grind =] theorem mem_complementPlusNodes_iff {H' : MultiDirectedHypergraph V A} {M x v} :
    v ∈ complementPlusNodes H' M x ↔
      v ∈ H'.nodes ∧ v ∉ M ∧ ¬ (IsSourceNode H' M v ∨ IsNonAmplifyingNode H' M x v) := by
  rw [complementPlusNodes_def, @Finset.mem_filter V _ (Classical.decPred _) _ v]
/-- Mutual disjointness among `M`, `sourceNodes`, `sinkNodes`, and `nonAmplifyingNodes`. -/
theorem pairwiseDisjoint_nodeRoles (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ) :
    Disjoint M (sourceNodes H' M) ∧ Disjoint M (sinkNodes H' M) ∧
      Disjoint M (nonAmplifyingNodes H' M x) ∧ Disjoint (sourceNodes H' M) (sinkNodes H' M) ∧
      Disjoint (sourceNodes H' M) (nonAmplifyingNodes H' M x) ∧
      Disjoint (sinkNodes H' M) (nonAmplifyingNodes H' M x) := by
  simp only [Finset.disjoint_left, mem_sourceNodes_iff, mem_sinkNodes_iff,
    mem_nonAmplifyingNodes_iff, isSourceNode_iff, isSinkNode_iff, isNonAmplifyingNode_iff]
  exact ⟨fun _ hm h ↦ h.2.1 hm, fun _ hm h ↦ h.2.1 hm, fun _ hm h ↦ h.2.1 hm,
    fun _ hs ⟨_, _, _, a, ha, hp⟩ ↦ (hs.2.2.1 a ha ▸ hp).false,
    fun _ hs ⟨_, _, _, ⟨a, ha, hp⟩, _⟩ ↦ (hs.2.2.1 a ha ▸ hp).false,
    fun _ hk ⟨_, _, ⟨a, ha, hp⟩, _⟩ ↦ (hk.2.2.1 a ha ▸ hp).false⟩
/-- Every source node of `(H', M)` is a drain node under any positive intensity on `H'.arcs`. -/
theorem IsSourceNode.isDrainNode {H' : MultiDirectedHypergraph V A} {M : Finset V} {v : V}
    (hs : IsSourceNode H' M v) {x : A → ℝ} (hx : ∀ a ∈ H'.arcs, 0 < x a) : IsDrainNode H' x v := by
  rcases isSourceNode_iff.mp hs with ⟨_, _, hout0, a₀, ha₀, hin_pos⟩
  rw [isDrainNode_iff, H'.netFlow_eq_outFlow_sub_inFlow, H'.outFlow_def, H'.inFlow_def]
  have ho : ∑ a ∈ H'.arcs, (H'.outMult v a : ℝ) * x a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by simp [hout0 a ha]
  linarith [Finset.sum_pos' (fun a ha ↦ mul_nonneg (Nat.cast_nonneg (H'.inMult v a)) (hx a ha).le)
    ⟨a₀, ha₀, mul_pos (Nat.cast_pos.mpr hin_pos) (hx a₀ ha₀)⟩]
/-- Every non-amplifying node of `(H', M, x)` is a drain node under `x`. -/
theorem IsNonAmplifyingNode.isDrainNode {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {x : A → ℝ} {v : V} (hn : IsNonAmplifyingNode H' M x v) : IsDrainNode H' x v :=
  isDrainNode_iff.mpr (isNonAmplifyingNode_iff.mp hn).2.2.2.2
/-- Every node in `drainRoleNodes H' M x` is a drain node under positive intensity on `H'.arcs`. -/
theorem isDrainNode_of_mem_drainRoleNodes {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {x : A → ℝ} (hx : ∀ a ∈ H'.arcs, 0 < x a) {v : V} (hv : v ∈ drainRoleNodes H' M x) :
    IsDrainNode H' x v :=
  (mem_drainRoleNodes_iff.mp hv).elim (fun hs ↦ hs.isDrainNode hx) fun hn ↦ hn.isDrainNode
/-- Every sink node of `(H', M)` is an amplifying node under positive intensity on `H'.arcs`. -/
theorem IsSinkNode.isAmplifyingNode {H' : MultiDirectedHypergraph V A} {M : Finset V} {v : V}
    (hk : IsSinkNode H' M v) {x : A → ℝ} (hx : ∀ a ∈ H'.arcs, 0 < x a) :
    IsAmplifyingNode H' x v := by
  have hs : IsSourceNode H'.reverse M v := by simpa [isSourceNode_iff, isSinkNode_iff] using hk
  simpa [isAmplifyingNode_iff] using isDrainNode_iff.mp (hs.isDrainNode (by simpa using hx))
/-- Every sink node belongs to the residual node set `complementPlusNodes H' M x`. -/
theorem sinkNodes_subset_complementPlusNodes (H' : MultiDirectedHypergraph V A) (M : Finset V)
    (x : A → ℝ) : sinkNodes H' M ⊆ complementPlusNodes H' M x := fun v hv ↦ by
  rcases isSinkNode_iff.mp (mem_sinkNodes_iff.mp hv) with ⟨hvn, hvM, hin0, _⟩
  refine mem_complementPlusNodes_iff.mpr ⟨hvn, hvM, fun h ↦ h.elim (fun hs ↦ ?_) fun hn ↦ ?_⟩
  · rcases (isSourceNode_iff.mp hs).2.2.2 with ⟨a, ha, hp⟩; exact (hin0 a ha ▸ hp).false
  · rcases (isNonAmplifyingNode_iff.mp hn).2.2.1 with ⟨a, ha, hp⟩; exact (hin0 a ha ▸ hp).false
/-- Partition of `H'.nodes` into `M ∩ H'.nodes`, `drainRoleNodes`, and `complementPlusNodes`. -/
theorem mem_nodes_iff_role_partition (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ)
    (v : V) : v ∈ H'.nodes ↔
      (v ∈ M ∧ v ∈ H'.nodes) ∨ v ∈ drainRoleNodes H' M x ∨ v ∈ complementPlusNodes H' M x := by
  rw [mem_drainRoleNodes_iff, mem_complementPlusNodes_iff]
  refine ⟨fun hvn ↦ ?_, fun h ↦ h.elim (fun hM ↦ hM.2) fun h' ↦ h'.elim
    (fun hdr ↦ hdr.elim (fun hs ↦ (isSourceNode_iff.mp hs).1)
      fun hn ↦ (isNonAmplifyingNode_iff.mp hn).1) fun hc ↦ hc.1⟩
  by_cases hvM : v ∈ M
  · exact Or.inl ⟨hvM, hvn⟩
  · exact (em (IsSourceNode H' M v ∨ IsNonAmplifyingNode H' M x v)).elim
      (fun hdr ↦ Or.inr (Or.inl hdr)) fun hdr ↦ Or.inr (Or.inr ⟨hvn, hvM, hdr⟩)
private lemma selectedSubhypergraph_nodes_incident (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    ∀ v ∈ (selectedSubhypergraph H x).nodes, ∃ a ∈ (selectedSubhypergraph H x).arcs,
      0 < (selectedSubhypergraph H x).inMult v a ∨
        0 < (selectedSubhypergraph H x).outMult v a := fun v hv ↦ by
  rw [selectedSubhypergraph_def, H.mem_induceArcs_nodes_iff] at hv; rcases hv with ⟨a, _, has, hva⟩
  have ha' : a ∈ (selectedSubhypergraph H x).arcs := (selectedSubhypergraph_arcs H x).symm ▸ has
  rw [H.mem_arcNodes_iff, ← H.inMult_pos_iff, ← H.outMult_pos_iff,
    ← (selectedSubhypergraph_le H x).inMult_eq ha' v,
    ← (selectedSubhypergraph_le H x).outMult_eq ha' v] at hva; exact ⟨a, ha', hva⟩
/-- Criterion for `complementPlusNodes H' M x = sinkNodes H' M` on an incident subhypergraph. -/
theorem complementPlusNodes_eq_sinkNodes_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {x : A → ℝ} (hinc : ∀ v ∈ H'.nodes, ∃ a ∈ H'.arcs, 0 < H'.inMult v a ∨ 0 < H'.outMult v a) :
    complementPlusNodes H' M x = sinkNodes H' M ↔ ∀ v ∈ H'.nodes, v ∉ M →
      (∃ a₁ ∈ H'.arcs, 0 < H'.inMult v a₁) → (∃ a₂ ∈ H'.arcs, 0 < H'.outMult v a₂) →
      H'.netFlow x v < 0 := by
  refine ⟨fun heq v hvn hvM ⟨a₁, ha₁, hp₁⟩ ⟨a₂, ha₂, hp₂⟩ ↦ ?_, fun hbidir ↦
    Finset.Subset.antisymm (fun v hv ↦ ?_) (sinkNodes_subset_complementPlusNodes H' M x)⟩
  · by_contra hnn
    have hc := mem_complementPlusNodes_iff.mpr ⟨hvn, hvM, fun h ↦ h.elim
      (fun hs ↦ ((isSourceNode_iff.mp hs).2.2.1 a₂ ha₂ ▸ hp₂).false)
      fun hn ↦ hnn (isNonAmplifyingNode_iff.mp hn).2.2.2.2⟩
    rw [heq, mem_sinkNodes_iff, isSinkNode_iff] at hc; exact (hc.2.2.1 a₁ ha₁ ▸ hp₁).false
  · rcases mem_complementPlusNodes_iff.mp hv with ⟨hvn, hvM, hnot⟩
    have hin0 : ∀ a ∈ H'.arcs, H'.inMult v a = 0 := fun a ha ↦ by
      by_contra hne; have hp := Nat.pos_of_ne_zero hne
      by_cases hout : ∃ a₂ ∈ H'.arcs, 0 < H'.outMult v a₂
      · exact hnot (Or.inr (isNonAmplifyingNode_iff.mpr
          ⟨hvn, hvM, ⟨a, ha, hp⟩, hout, hbidir v hvn hvM ⟨a, ha, hp⟩ hout⟩))
      · push Not at hout; exact hnot (Or.inl (isSourceNode_iff.mpr
          ⟨hvn, hvM, fun b hb ↦ Nat.eq_zero_of_le_zero (hout b hb), a, ha, hp⟩))
    exact (hinc v hvn).elim fun a ⟨ha, hp⟩ ↦ hp.elim (fun hi ↦ False.elim ((hin0 a ha ▸ hi).false))
      fun ho ↦ mem_sinkNodes_iff.mpr (isSinkNode_iff.mpr ⟨hvn, hvM, hin0, a, ha, ho⟩)
private def catalystHypergraph : MultiDirectedHypergraph (Fin 2) (Fin 1) where
  nodes := Finset.univ; arcs := Finset.univ; src | 0 => {0, 1}; tgt | 0 => {0, 0, 1}
  src_ne_zero a _ := by rw [Subsingleton.elim a 0]; simp
  tgt_ne_zero a _ := by rw [Subsingleton.elim a 0]; simp
  src_subset_nodes _ _ _ _ := Finset.mem_univ _; tgt_subset_nodes _ _ _ _ := Finset.mem_univ _
  src_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))
  tgt_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))
private lemma catalystHypergraph_mult (v : Fin 2) : catalystHypergraph.inMult v 0 = 1 ∧
    catalystHypergraph.outMult v 0 = if v = 0 then 2 else 1 := by
  rw [MultiDirectedHypergraph.inMult_def, MultiDirectedHypergraph.outMult_def,
    Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance]; fin_cases v <;> decide
/-- Genuine-carrier counterexample to unconditional equality `complementPlusNodes = sinkNodes`. -/
theorem exists_counterexample_complementPlus_not_sink :
    ∃ (H' : MultiDirectedHypergraph (Fin 2) (Fin 1)) (M : Finset (Fin 2)) (x : Fin 1 → ℝ)
      (v : Fin 2),
      M.Nonempty ∧ M ⊂ H'.nodes ∧ IsSelfAmplifying H' H' M ∧ x ∈ posIntensitySet H' ∧
      1 < ampFactor H' M x ∧ v ∈ H'.nodes ∧ v ∉ M ∧ (∃ a₁ ∈ H'.arcs, 0 < H'.inMult v a₁) ∧
      (∃ a₂ ∈ H'.arcs, 0 < H'.outMult v a₂) ∧ 0 ≤ H'.netFlow x v ∧
      v ∈ complementPlusNodes H' M x ∧ v ∉ sinkNodes H' M := by
  let x : Fin 1 → ℝ := fun _ ↦ 1; have harcs : catalystHypergraph.arcs = Finset.univ := rfl
  have hm0 := catalystHypergraph_mult 0; have hm1 := catalystHypergraph_mult 1
  have hx_pos : x ∈ posIntensitySet catalystHypergraph :=
    mem_posIntensitySet_iff.mpr fun _ _ ↦ zero_lt_one
  have hflow0 : catalystHypergraph.inFlow x 0 = 1 ∧ catalystHypergraph.outFlow x 0 = 2 := by
    simp [MultiDirectedHypergraph.inFlow_def, MultiDirectedHypergraph.outFlow_def, harcs,
      hm0.1, hm0.2, x]
  have hnet0 : catalystHypergraph.netFlow x 0 = 1 := by
    rw [catalystHypergraph.netFlow_eq_outFlow_sub_inFlow, hflow0.1, hflow0.2]; norm_num
  have hnet1 : catalystHypergraph.netFlow x 1 = 0 := by
    rw [catalystHypergraph.netFlow_eq_outFlow_sub_inFlow]
    simp [MultiDirectedHypergraph.inFlow_def, MultiDirectedHypergraph.outFlow_def, harcs,
      hm1.1, hm1.2, x]
  have hSA : IsSelfAmplifying catalystHypergraph catalystHypergraph {0} :=
    isSelfAmplifying_iff.mpr ⟨le_rfl, isSelfSufficient_iff.mpr ⟨Finset.subset_univ _,
      isArcSelfSufficient_iff.mpr fun a _ ↦ by rw [Subsingleton.elim a 0]; exact
        ⟨⟨0, by simp, by simp [catalystHypergraph]⟩, ⟨0, by simp, by simp [catalystHypergraph]⟩⟩,
      isEntitySelfSufficient_iff.mpr fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact
        ⟨⟨0, Finset.mem_univ 0, by simp [hm0.2]⟩, ⟨0, Finset.mem_univ 0, by simp [hm0.1]⟩⟩⟩,
      isNetPosRealizable_iff.mpr ⟨x, mem_posIntensitySet_iff.mp hx_pos, fun u hu ↦ by
        rw [Finset.mem_singleton.mp hu, hnet0]; exact zero_lt_one⟩⟩
  refine ⟨catalystHypergraph, {0}, x, 1, ⟨0, Finset.mem_singleton_self 0⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
      have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := heq.symm ▸ Finset.mem_univ 1; simp at h1⟩,
    hSA, hx_pos, ?_, Finset.mem_univ 1, by simp, ⟨0, Finset.mem_univ 0, by simp [hm1.1]⟩,
    ⟨0, Finset.mem_univ 0, by simp [hm1.2]⟩, by linarith,
    mem_complementPlusNodes_iff.mpr ⟨Finset.mem_univ 1, by simp, fun h ↦ h.elim
      (fun hs ↦ by simpa [hm1.2] using (isSourceNode_iff.mp hs).2.2.1 0 (Finset.mem_univ 0))
      (fun hn ↦ by linarith [(isNonAmplifyingNode_iff.mp hn).2.2.2.2])⟩,
    fun hk ↦ by
      simpa [hm1.1] using (isSinkNode_iff.mp (mem_sinkNodes_iff.mp hk)).2.2.1 0 (Finset.mem_univ 0)⟩
  rw [ampFactor_apply, Finset.inf_singleton, nodeAmpRatio_apply, hflow0.1, hflow0.2,
    ENNReal.ofReal_one, div_one, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
end NodeRoleClassification

section ActivatedNodeEncoding
variable {V A : Type*}

/-- Activated-node binary encoding constraints linking `t` to `x` and `y` with box bound `Δ`. -/
def IsActivatedNodeEncoding (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ)
    (y t : V → ℝ) : Prop :=
  IsBinaryNodeVec H t ∧
    (∀ a ∈ H.arcs, ∀ v ∈ H.nodes, (0 < H.outMult v a ∨ 0 < H.inMult v a) → x a ≤ Δ * t v) ∧
    (∀ v ∈ H.nodes, t v ≤ ∑ a ∈ H.arcs, if 0 < H.outMult v a ∨ 0 < H.inMult v a then x a else 0) ∧
    ∀ v ∈ H.nodes, y v ≤ t v
theorem isActivatedNodeEncoding_def (H : MultiDirectedHypergraph V A) (Δ x y t) :
    IsActivatedNodeEncoding H Δ x y t = (IsBinaryNodeVec H t ∧
      (∀ a ∈ H.arcs, ∀ v ∈ H.nodes, (0 < H.outMult v a ∨ 0 < H.inMult v a) → x a ≤ Δ * t v) ∧
      (∀ v ∈ H.nodes,
        t v ≤ ∑ a ∈ H.arcs, if 0 < H.outMult v a ∨ 0 < H.inMult v a then x a else 0) ∧
      ∀ v ∈ H.nodes, y v ≤ t v) := by rfl
@[simp, grind =] theorem isActivatedNodeEncoding_iff {H : MultiDirectedHypergraph V A} {Δ x y t} :
    IsActivatedNodeEncoding H Δ x y t ↔ IsBinaryNodeVec H t ∧
      (∀ a ∈ H.arcs, ∀ v ∈ H.nodes, (0 < H.outMult v a ∨ 0 < H.inMult v a) → x a ≤ Δ * t v) ∧
      (∀ v ∈ H.nodes,
        t v ≤ ∑ a ∈ H.arcs, if 0 < H.outMult v a ∨ 0 < H.inMult v a then x a else 0) ∧
      ∀ v ∈ H.nodes, y v ≤ t v := by rfl
private lemma exists_arc_of_ite_sum_pos {H : MultiDirectedHypergraph V A} {x : A → ℝ}
    (hx : ∀ a ∈ H.arcs, 0 ≤ x a) {p : A → Prop} [DecidablePred p]
    (hpos : 0 < ∑ a ∈ H.arcs, if p a then x a else 0) : ∃ a ∈ H.arcs, p a ∧ 0 < x a := by
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  by_cases hp : p a
  · exact ⟨a, ha, hp, lt_of_le_of_ne (hx a ha) (Ne.symm (by simpa [hp] using hne))⟩
  · simp [hp] at hne
/-- Under nonnegative intensities, `selectedNodes H t = (selectedSubhypergraph H x).nodes`. -/
theorem activatedNodes_eq_selectedSubhypergraph_nodes {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {x : A → ℝ} {y t : V → ℝ} (hx : ∀ a ∈ H.arcs, 0 ≤ x a)
    (ht : IsActivatedNodeEncoding H Δ x y t) :
    selectedNodes H t = (selectedSubhypergraph H x).nodes ∧
      selectedNodes H y ⊆ selectedNodes H t := by
  rcases isActivatedNodeEncoding_iff.mp ht with ⟨ht_bin, hup, hlow, hyt⟩
  refine ⟨Finset.ext fun v ↦ ?_, fun v hv ↦ ?_⟩
  · rw [mem_selectedNodes_iff, selectedSubhypergraph_def, H.mem_induceArcs_nodes_iff]
    refine ⟨fun ⟨hvn, htv⟩ ↦ ?_, fun ⟨a, ha, has, hva⟩ ↦ ?_⟩
    · obtain ⟨a, ha, hmult, hxa⟩ := exists_arc_of_ite_sum_pos hx
        (lt_of_lt_of_le zero_lt_one (htv ▸ hlow v hvn))
      exact ⟨a, ha, mem_selectedArcs_iff.mpr ⟨ha, hxa⟩, H.mem_arcNodes_iff.mpr (hmult.elim
        (fun ho ↦ Or.inr (H.outMult_pos_iff.mp ho)) fun hi ↦ Or.inl (H.inMult_pos_iff.mp hi))⟩
    · have hvn := H.arcNodes_subset_nodes a hva; have hxa := (mem_selectedArcs_iff.mp has).2
      have hle := hup a ha v hvn ((H.mem_arcNodes_iff.mp hva).elim
        (fun hi ↦ Or.inr (H.inMult_pos_iff.mpr hi)) fun ho ↦ Or.inl (H.outMult_pos_iff.mpr ho))
      exact ⟨hvn, ((isBinaryNodeVec_iff.mp ht_bin).2 v hvn).resolve_left
        fun h0 ↦ by rw [h0, mul_zero] at hle; linarith⟩
  · rcases mem_selectedNodes_iff.mp hv with ⟨hvn, hyv⟩; have hle := hyv ▸ hyt v hvn
    exact mem_selectedNodes_iff.mpr
      ⟨hvn, ((isBinaryNodeVec_iff.mp ht_bin).2 v hvn).resolve_left fun h0 ↦ by linarith⟩
/-- Constructibility of `IsActivatedNodeEncoding` via the active-subhypergraph node indicator. -/
theorem isActivatedNodeEncoding_indicator {H : MultiDirectedHypergraph V A} {Δ : ℝ} {x : A → ℝ}
    {y : V → ℝ} (hdom : (x, y) ∈ minlpDomain H Δ) (hinc : ∀ v ∈ (selectedSubhypergraph H x).nodes,
      1 ≤ ∑ a ∈ H.arcs, if 0 < H.outMult v a ∨ 0 < H.inMult v a then x a else 0) :
    IsActivatedNodeEncoding H Δ x y
      (fun v ↦ @ite ℝ (v ∈ (selectedSubhypergraph H x).nodes) (Classical.dec _) 1 0) := by
  classical
  have hS : IsMINLPStructural H Δ x y := mem_minlpDomain_iff.mp hdom
  obtain ⟨_, ⟨a₀, ha₀⟩, hSS, _⟩ := isSelfSufficient_of_isMINLPStructural hS
  rcases isMINLPStructural_iff.mp hS with ⟨_, hx_box, hy_bin, _⟩
  have hΔ_nn : 0 ≤ Δ :=
    (mem_selectedArcs_iff.mp ha₀).2.le.trans (hx_box a₀ (mem_selectedArcs_iff.mp ha₀).1).2
  have ht_eq (v) : @ite ℝ (v ∈ (selectedSubhypergraph H x).nodes) (Classical.dec _) 1 0 =
      if v ∈ (selectedSubhypergraph H x).nodes then 1 else 0 := by
    rw [Subsingleton.elim (Classical.dec _) inferInstance]
  refine isActivatedNodeEncoding_iff.mpr ⟨isBinaryNodeVec_iff.mpr ⟨fun v hvn ↦ ?_,
    fun v _ ↦ by rw [ht_eq]; split_ifs <;> simp⟩, fun a ha v _ hmult ↦ ?_, fun v _ ↦ ?_,
    fun v hvn ↦ ?_⟩
  · rw [ht_eq]
    exact ite_eq_right_iff.mpr fun hv ↦ False.elim (hvn ((selectedSubhypergraph_le H x).1 hv))
  · rw [ht_eq]; by_cases hxa : 0 < x a
    · have hv : v ∈ (selectedSubhypergraph H x).nodes := by
        rw [selectedSubhypergraph_def, H.mem_induceArcs_nodes_iff]
        exact ⟨a, ha, mem_selectedArcs_iff.mpr ⟨ha, hxa⟩, H.mem_arcNodes_iff.mpr (hmult.elim
          (fun ho ↦ Or.inr (H.outMult_pos_iff.mp ho)) fun hi ↦ Or.inl (H.inMult_pos_iff.mp hi))⟩
      simp [hv, (hx_box a ha).2]
    · rw [le_antisymm (not_lt.mp hxa) (hx_box a ha).1]; split_ifs <;> linarith
  · rw [ht_eq]; split_ifs with hv
    · exact hinc v hv
    · exact Finset.sum_nonneg fun a ha ↦ by split_ifs <;> [exact (hx_box a ha).1; exact le_rfl]
  · rw [ht_eq]; rcases (isBinaryNodeVec_iff.mp hy_bin).2 v hvn with hy0 | hy1
    · rw [hy0]; split_ifs <;> norm_num
    · simp [hy1, hSS.subset_nodes (mem_selectedNodes_iff.mpr ⟨hvn, hy1⟩)]
end ActivatedNodeEncoding

section FeatureConstraintsAndRepairs
variable {V A : Type*}

/-- Linear feature constraints designating `F` as active source (food) nodes. -/
def IsFixedSourceFeature (H : MultiDirectedHypergraph V A) (F : Finset V) (x : A → ℝ) (t : V → ℝ) :
    Prop := (∀ v ∈ F, v ∈ H.nodes ∧ t v = 1) ∧ ∀ a ∈ H.arcs, (∃ v ∈ F, 0 < H.outMult v a) → x a = 0
theorem isFixedSourceFeature_def (H : MultiDirectedHypergraph V A) (F x t) :
    IsFixedSourceFeature H F x t = ((∀ v ∈ F, v ∈ H.nodes ∧ t v = 1) ∧
      ∀ a ∈ H.arcs, (∃ v ∈ F, 0 < H.outMult v a) → x a = 0) :=
  by rfl
@[simp, grind =] theorem isFixedSourceFeature_iff {H : MultiDirectedHypergraph V A} {F x t} :
    IsFixedSourceFeature H F x t ↔ (∀ v ∈ F, v ∈ H.nodes ∧ t v = 1) ∧
      ∀ a ∈ H.arcs, (∃ v ∈ F, 0 < H.outMult v a) → x a = 0 := by rfl
/-- Linear feature constraints designating `W` as active sink (waste) nodes. -/
def IsFixedSinkFeature (H : MultiDirectedHypergraph V A) (W : Finset V) (x : A → ℝ)
    (t : V → ℝ) : Prop :=
  (∀ v ∈ W, v ∈ H.nodes ∧ t v = 1) ∧ ∀ a ∈ H.arcs, (∃ v ∈ W, 0 < H.inMult v a) → x a = 0
theorem isFixedSinkFeature_def (H : MultiDirectedHypergraph V A) (W x t) :
    IsFixedSinkFeature H W x t = ((∀ v ∈ W, v ∈ H.nodes ∧ t v = 1) ∧
      ∀ a ∈ H.arcs, (∃ v ∈ W, 0 < H.inMult v a) → x a = 0) :=
  by rfl
@[simp, grind =] theorem isFixedSinkFeature_iff {H : MultiDirectedHypergraph V A} {W x t} :
    IsFixedSinkFeature H W x t ↔ (∀ v ∈ W, v ∈ H.nodes ∧ t v = 1) ∧
      ∀ a ∈ H.arcs, (∃ v ∈ W, 0 < H.inMult v a) → x a = 0 := by rfl
/-- Literal source-printed non-amplifying feature constraints on `B`. -/
def IsLiteralNonAmplifyingFeature (H : MultiDirectedHypergraph V A) (B : Finset V) (x : A → ℝ)
    (t : V → ℝ) : Prop := (∀ v ∈ B, v ∈ H.nodes ∧ t v = 1) ∧ (∀ a ∈ H.arcs, (∃ v ∈ B,
    (0 < H.outMult v a ∧ H.inMult v a = 0) ∨ (0 < H.inMult v a ∧ H.outMult v a = 0)) → x a = 0) ∧
    ∀ v ∈ B, H.netFlow x v ≤ 0
theorem isLiteralNonAmplifyingFeature_def (H : MultiDirectedHypergraph V A) (B x t) :
    IsLiteralNonAmplifyingFeature H B x t = ((∀ v ∈ B, v ∈ H.nodes ∧ t v = 1) ∧ (∀ a ∈ H.arcs,
      (∃ v ∈ B, (0 < H.outMult v a ∧ H.inMult v a = 0) ∨
        (0 < H.inMult v a ∧ H.outMult v a = 0)) → x a = 0) ∧ ∀ v ∈ B, H.netFlow x v ≤ 0) := by rfl
@[simp, grind =] theorem isLiteralNonAmplifyingFeature_iff {H : MultiDirectedHypergraph V A}
    {B x t} :
    IsLiteralNonAmplifyingFeature H B x t ↔ (∀ v ∈ B, v ∈ H.nodes ∧ t v = 1) ∧ (∀ a ∈ H.arcs,
      (∃ v ∈ B, (0 < H.outMult v a ∧ H.inMult v a = 0) ∨
        (0 < H.inMult v a ∧ H.outMult v a = 0)) → x a = 0) ∧ ∀ v ∈ B, H.netFlow x v ≤ 0 := by rfl
/-- Repaired linear non-amplifying feature constraints with margin `0 < ε`. -/
def IsRepairedNonAmplifyingFeature (H : MultiDirectedHypergraph V A) (B : Finset V) (ε : ℝ)
    (x : A → ℝ) (y t : V → ℝ) : Prop :=
  0 < ε ∧ ∀ v ∈ B, v ∈ H.nodes ∧ t v = 1 ∧ y v = 0 ∧
    ε ≤ (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0) ∧
    ε ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) ∧ H.netFlow x v ≤ -ε
theorem isRepairedNonAmplifyingFeature_def (H : MultiDirectedHypergraph V A) (B ε x y t) :
    IsRepairedNonAmplifyingFeature H B ε x y t = (0 < ε ∧ ∀ v ∈ B, v ∈ H.nodes ∧ t v = 1 ∧ y v = 0 ∧
      ε ≤ (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0) ∧
      ε ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) ∧ H.netFlow x v ≤ -ε) := by rfl
@[simp, grind =] theorem isRepairedNonAmplifyingFeature_iff {H : MultiDirectedHypergraph V A}
    {B ε x y t} : IsRepairedNonAmplifyingFeature H B ε x y t ↔ 0 < ε ∧ ∀ v ∈ B, v ∈ H.nodes ∧
      t v = 1 ∧ y v = 0 ∧ ε ≤ (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0) ∧
      ε ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) ∧ H.netFlow x v ≤ -ε := by rfl
private lemma selectedSubhypergraph_netFlow_eq {H : MultiDirectedHypergraph V A} {x : A → ℝ}
    (hx : ∀ a ∈ H.arcs, 0 ≤ x a) (v : V) :
    (selectedSubhypergraph H x).netFlow x v = H.netFlow x v := by
  have harcs : (selectedSubhypergraph H x).arcs ⊆ H.arcs :=
    selectedSubhypergraph_arcs H x ▸ selectedArcs_subset_arcs H x
  have hzero (a) (ha : a ∈ H.arcs) (hna : a ∉ (selectedSubhypergraph H x).arcs) : x a = 0 :=
    le_antisymm (not_lt.mp fun hp ↦ hna (mem_selectedSubhypergraph_arcs_iff.mpr ⟨ha, hp⟩)) (hx a ha)
  rw [(selectedSubhypergraph H x).netFlow_def, H.netFlow_def,
    ← Finset.sum_subset harcs fun a ha hna ↦ by simp [hzero a ha hna]]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(selectedSubhypergraph_le H x).netMult_eq ha]
private lemma fixedRole_aux {H : MultiDirectedHypergraph V A} {Δ : ℝ} {S : Finset V} {x : A → ℝ}
    {y t : V → ℝ} {m : V → A → ℕ} (hS : IsMINLPStructural H Δ x y)
    (ht : IsActivatedNodeEncoding H Δ x y t)
    (heq : ∀ v ∈ H.nodes, y v ≤ ∑ a ∈ H.arcs, if 0 < m v a then x a else 0)
    (hact : ∀ v ∈ S, v ∈ H.nodes ∧ t v = 1)
    (hzero : ∀ a ∈ H.arcs, (∃ v ∈ S, 0 < m v a) → x a = 0) {v : V} (hv : v ∈ S) :
    v ∈ (selectedSubhypergraph H x).nodes ∧ y v = 0 ∧ v ∉ selectedNodes H y ∧
      ∀ a ∈ (selectedSubhypergraph H x).arcs, m v a = 0 := by
  rcases isMINLPStructural_iff.mp hS with ⟨_, hx_box, hy_bin, _⟩; rcases hact v hv with ⟨hvn, htv⟩
  have hsum0 : (∑ a ∈ H.arcs, if 0 < m v a then x a else 0) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by split_ifs with hp <;> [exact hzero a ha ⟨v, hv, hp⟩; rfl]
  have hyv := le_antisymm (by linarith [heq v hvn]) (hy_bin.nonneg v)
  exact ⟨(activatedNodes_eq_selectedSubhypergraph_nodes (fun a ha ↦ (hx_box a ha).1) ht).1 ▸
      mem_selectedNodes_iff.mpr ⟨hvn, htv⟩, hyv,
    fun hm ↦ by linarith [(mem_selectedNodes_iff.mp hm).2], fun a ha ↦ by
      rcases mem_selectedSubhypergraph_arcs_iff.mp ha with ⟨haH, hxa⟩
      by_contra hne; linarith [hzero a haH ⟨v, hv, Nat.pos_of_ne_zero hne⟩]⟩
/-- Soundness of `IsFixedSourceFeature`: every `v ∈ F` has `y v = 0` and is a source/drain node. -/
theorem isSourceNode_of_isFixedSourceFeature {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {F : Finset V} {x : A → ℝ} {y t : V → ℝ} (hS : IsMINLPStructural H Δ x y)
    (ht : IsActivatedNodeEncoding H Δ x y t) (hF : IsFixedSourceFeature H F x t) :
    ∀ v ∈ F, y v = 0 ∧ IsSourceNode (selectedSubhypergraph H x) (selectedNodes H y) v ∧
      IsDrainNode (selectedSubhypergraph H x) x v := fun v hv ↦ by
  rcases isFixedSourceFeature_iff.mp hF with ⟨hF_act, hF_zero⟩
  have heq := (isMINLPStructural_iff.mp hS).2.2.2.2.2.1
  rcases fixedRole_aux hS ht (fun u hu ↦ (isLinearEq4_iff.mp heq u hu).1) hF_act hF_zero hv with
    ⟨hv_sel, hyv, hv_not_M, houtH0⟩
  have hout0 (a) (ha) : (selectedSubhypergraph H x).outMult v a = 0 :=
    ((selectedSubhypergraph_le H x).outMult_eq ha v).trans (houtH0 a ha)
  rcases selectedSubhypergraph_nodes_incident H x v hv_sel with ⟨a, ha, hp_in | hp_out⟩
  · have hsrc : IsSourceNode (selectedSubhypergraph H x) (selectedNodes H y) v :=
      isSourceNode_iff.mpr ⟨hv_sel, hv_not_M, hout0, a, ha, hp_in⟩
    exact ⟨hyv, hsrc, hsrc.isDrainNode fun b hb ↦ (mem_selectedSubhypergraph_arcs_iff.mp hb).2⟩
  · exact False.elim ((hout0 a ha ▸ hp_out).false)
/-- Soundness of `IsFixedSinkFeature`: every `v ∈ W` has `y v = 0` and is a sink/amplifying node. -/
theorem isSinkNode_of_isFixedSinkFeature {H : MultiDirectedHypergraph V A} {Δ : ℝ} {W : Finset V}
    {x : A → ℝ} {y t : V → ℝ} (hS : IsMINLPStructural H Δ x y)
    (ht : IsActivatedNodeEncoding H Δ x y t) (hW : IsFixedSinkFeature H W x t) :
    ∀ v ∈ W, y v = 0 ∧ IsSinkNode (selectedSubhypergraph H x) (selectedNodes H y) v ∧
      IsAmplifyingNode (selectedSubhypergraph H x) x v := fun v hv ↦ by
  rcases isFixedSinkFeature_iff.mp hW with ⟨hW_act, hW_zero⟩
  have heq := (isMINLPStructural_iff.mp hS).2.2.2.2.2.1
  rcases fixedRole_aux hS ht (fun u hu ↦ (isLinearEq4_iff.mp heq u hu).2) hW_act hW_zero hv with
    ⟨hv_sel, hyv, hv_not_M, hinH0⟩
  have hin0 (a) (ha) : (selectedSubhypergraph H x).inMult v a = 0 :=
    ((selectedSubhypergraph_le H x).inMult_eq ha v).trans (hinH0 a ha)
  rcases selectedSubhypergraph_nodes_incident H x v hv_sel with ⟨a, ha, hp_in | hp_out⟩
  · exact False.elim ((hin0 a ha ▸ hp_in).false)
  · have hsnk : IsSinkNode (selectedSubhypergraph H x) (selectedNodes H y) v :=
      isSinkNode_iff.mpr ⟨hv_sel, hv_not_M, hin0, a, ha, hp_out⟩
    exact ⟨hyv, hsnk, hsnk.isAmplifyingNode fun b hb ↦ (mem_selectedSubhypergraph_arcs_iff.mp hb).2⟩
/-- Unit-multiplicity zero-net-flow obstruction for `IsLiteralNonAmplifyingFeature`. -/
theorem netFlow_eq_zero_of_isLiteralNonAmplifyingFeature_unitMult {H : MultiDirectedHypergraph V A}
    {B : Finset V} {x : A → ℝ} {t : V → ℝ} {v : V} (hv : v ∈ B)
    (hunit : ∀ a ∈ H.arcs, H.inMult v a ≤ 1 ∧ H.outMult v a ≤ 1)
    (hlit : IsLiteralNonAmplifyingFeature H B x t) :
    H.netFlow x v = 0 ∧ (selectedSubhypergraph H x).netFlow x v = 0 ∧
      ∀ M : Finset V, ¬ IsNonAmplifyingNode (selectedSubhypergraph H x) M x v := by
  rcases isLiteralNonAmplifyingFeature_iff.mp hlit with ⟨_, hzero, _⟩
  have hterm (a) (ha : a ∈ H.arcs) : (H.netMult v a : ℝ) * x a = 0 := by
    rcases hunit a ha with ⟨hi_le, ho_le⟩; by_cases heq : H.outMult v a = H.inMult v a
    · simp [H.netMult_def, heq]
    · by_cases hi0 : H.inMult v a = 0
      · simp [hzero a ha ⟨v, hv, Or.inl ⟨by omega, hi0⟩⟩]
      · simp [hzero a ha ⟨v, hv, Or.inr ⟨by omega, by omega⟩⟩]
  have hnetH : H.netFlow x v = 0 := by rw [H.netFlow_def]; exact Finset.sum_eq_zero hterm
  have hnetS : (selectedSubhypergraph H x).netFlow x v = 0 := by
    rw [(selectedSubhypergraph H x).netFlow_def]; exact Finset.sum_eq_zero fun a ha ↦
      (selectedSubhypergraph_le H x).netMult_eq ha v ▸
        hterm a (mem_selectedSubhypergraph_arcs_iff.mp ha).1
  exact ⟨hnetH, hnetS, fun M hn ↦ by linarith [(isNonAmplifyingNode_iff.mp hn).2.2.2.2, hnetS]⟩
/-- Soundness of `IsRepairedNonAmplifyingFeature` under nonnegative arc intensities. -/
theorem isNonAmplifyingNode_of_isRepairedNonAmplifyingFeature {H : MultiDirectedHypergraph V A}
    {B : Finset V} {ε : ℝ} {x : A → ℝ} {y t : V → ℝ} (hx : ∀ a ∈ H.arcs, 0 ≤ x a)
    (hB : IsRepairedNonAmplifyingFeature H B ε x y t) : ∀ v ∈ B, v ∈ selectedNodes H t ∧
      IsNonAmplifyingNode (selectedSubhypergraph H x) (selectedNodes H y) x v := by
  rcases isRepairedNonAmplifyingFeature_iff.mp hB with ⟨hε, hB_all⟩
  intro v hv; rcases hB_all v hv with ⟨hvn, htv, hyv, hin_ge, hout_ge, hnet_le⟩
  obtain ⟨a₁, ha₁, hin₁, hxa₁⟩ := exists_arc_of_ite_sum_pos hx (lt_of_lt_of_le hε hin_ge)
  obtain ⟨a₂, ha₂, hout₂, hxa₂⟩ := exists_arc_of_ite_sum_pos hx (lt_of_lt_of_le hε hout_ge)
  have ha₁_s := mem_selectedSubhypergraph_arcs_iff.mpr ⟨ha₁, hxa₁⟩
  have ha₂_s := mem_selectedSubhypergraph_arcs_iff.mpr ⟨ha₂, hxa₂⟩
  have hsub := selectedSubhypergraph_le H x
  exact ⟨mem_selectedNodes_iff.mpr ⟨hvn, htv⟩, isNonAmplifyingNode_iff.mpr
    ⟨(selectedSubhypergraph H x).mem_nodes_of_mem_src
        (MultiDirectedHypergraph.inMult_pos_iff.mp ((hsub.inMult_eq ha₁_s v).symm ▸ hin₁)),
      fun hm ↦ by linarith [(mem_selectedNodes_iff.mp hm).2],
      ⟨a₁, ha₁_s, (hsub.inMult_eq ha₁_s v).symm ▸ hin₁⟩,
      ⟨a₂, ha₂_s, (hsub.outMult_eq ha₂_s v).symm ▸ hout₂⟩,
      by rw [selectedSubhypergraph_netFlow_eq hx v]; linarith⟩⟩
/-- Exact soundness and completeness of `IsRepairedNonAmplifyingFeature`. -/
theorem exists_isRepairedNonAmplifyingFeature_iff {H : MultiDirectedHypergraph V A} {B : Finset V}
    {x : A → ℝ} {y t : V → ℝ} (hx : ∀ a ∈ H.arcs, 0 ≤ x a) (hy : IsBinaryNodeVec H y) :
    (∃ ε, IsRepairedNonAmplifyingFeature H B ε x y t) ↔ ∀ v ∈ B, t v = 1 ∧
      IsNonAmplifyingNode (selectedSubhypergraph H x) (selectedNodes H y) x v := by
  refine ⟨fun ⟨ε, hB⟩ v hv ↦ ⟨(mem_selectedNodes_iff.mp
      (isNonAmplifyingNode_of_isRepairedNonAmplifyingFeature hx hB v hv).1).2,
     (isNonAmplifyingNode_of_isRepairedNonAmplifyingFeature hx hB v hv).2⟩, fun hrole ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · exact ⟨1, isRepairedNonAmplifyingFeature_iff.mpr
      ⟨zero_lt_one, fun _ hv ↦ False.elim (Finset.notMem_empty _ hv)⟩⟩
  · let score (v : V) : ℝ := min (min (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0)
        (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0)) (-H.netFlow x v)
    have hpos (v) (hv : v ∈ B) : 0 < score v := by
      rcases isNonAmplifyingNode_iff.mp (hrole v hv).2 with
        ⟨_, _, ⟨a₁, ha₁, hi₁⟩, ⟨a₂, ha₂, ho₂⟩, hnet⟩
      rcases mem_selectedSubhypergraph_arcs_iff.mp ha₁ with ⟨ha₁_H, hxa₁⟩
      rcases mem_selectedSubhypergraph_arcs_iff.mp ha₂ with ⟨ha₂_H, hxa₂⟩
      rw [(selectedSubhypergraph_le H x).inMult_eq ha₁] at hi₁
      rw [(selectedSubhypergraph_le H x).outMult_eq ha₂] at ho₂
      rw [selectedSubhypergraph_netFlow_eq hx v] at hnet
      have hle₁ := Finset.single_le_sum (f := fun a ↦ if 0 < H.inMult v a then x a else 0)
        (fun a ha ↦ by split_ifs <;> [exact hx a ha; exact le_rfl]) ha₁_H
      have hle₂ := Finset.single_le_sum (f := fun a ↦ if 0 < H.outMult v a then x a else 0)
        (fun a ha ↦ by split_ifs <;> [exact hx a ha; exact le_rfl]) ha₂_H
      exact lt_min (lt_min (lt_of_lt_of_le hxa₁ (by simpa [hi₁] using hle₁))
        (lt_of_lt_of_le hxa₂ (by simpa [ho₂] using hle₂))) (by linarith)
    refine ⟨B.inf' hB_ne score, isRepairedNonAmplifyingFeature_iff.mpr
      ⟨(Finset.lt_inf'_iff hB_ne).mpr hpos, fun v hv ↦ ?_⟩⟩
    rcases isNonAmplifyingNode_iff.mp (hrole v hv).2 with ⟨hv_sel, hv_not_M, _⟩
    have hvn := (selectedSubhypergraph_le H x).1 hv_sel; have hε_le := Finset.inf'_le score hv
    exact ⟨hvn, (hrole v hv).1, ((isBinaryNodeVec_iff.mp hy).2 v hvn).resolve_right
        fun hy1 ↦ hv_not_M (mem_selectedNodes_iff.mpr ⟨hvn, hy1⟩),
      hε_le.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hε_le.trans ((min_le_left _ _).trans (min_le_right _ _)),
      by linarith [hε_le.trans (min_le_right _ _)]⟩
/-- Combined `(F, W, B)` feature-constrained MINLP feasible set over `(x, y, t)`. -/
def featureMINLPDomain (H : MultiDirectedHypergraph V A) (Δ : ℝ) (F W B : Finset V) (ε : ℝ) :
    Set ((A → ℝ) × (V → ℝ) × (V → ℝ)) :=
  {q | IsMINLPStructural H Δ q.1 q.2.1 ∧ IsActivatedNodeEncoding H Δ q.1 q.2.1 q.2.2 ∧
    IsFixedSourceFeature H F q.1 q.2.2 ∧ IsFixedSinkFeature H W q.1 q.2.2 ∧
    IsRepairedNonAmplifyingFeature H B ε q.1 q.2.1 q.2.2}
theorem featureMINLPDomain_def (H : MultiDirectedHypergraph V A) (Δ F W B ε) :
    featureMINLPDomain H Δ F W B ε = {q | IsMINLPStructural H Δ q.1 q.2.1 ∧
      IsActivatedNodeEncoding H Δ q.1 q.2.1 q.2.2 ∧ IsFixedSourceFeature H F q.1 q.2.2 ∧
      IsFixedSinkFeature H W q.1 q.2.2 ∧
      IsRepairedNonAmplifyingFeature H B ε q.1 q.2.1 q.2.2} := by rfl
@[simp, grind =] theorem mem_featureMINLPDomain_iff {H : MultiDirectedHypergraph V A} {Δ F W B ε}
    {q : (A → ℝ) × (V → ℝ) × (V → ℝ)} : q ∈ featureMINLPDomain H Δ F W B ε ↔
      IsMINLPStructural H Δ q.1 q.2.1 ∧ IsActivatedNodeEncoding H Δ q.1 q.2.1 q.2.2 ∧
        IsFixedSourceFeature H F q.1 q.2.2 ∧ IsFixedSinkFeature H W q.1 q.2.2 ∧
        IsRepairedNonAmplifyingFeature H B ε q.1 q.2.1 q.2.2 := by rfl
private abbrev FeaturePt (V A : Type*) := (A → ℝ) × (V → ℝ) × (V → ℝ)
private lemma continuous_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : α ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i u hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i u)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma isClosed_forall_imp {ι α : Type*} [TopologicalSpace α] {p : ι → Prop}
    {Q : ι → α → Prop} (hQ : ∀ i, p i → IsClosed {x | Q i x}) : IsClosed {x | ∀ i, p i → Q i x} :=
  (show {x | ∀ i, p i → Q i x} = ⋂ i, ⋂ (_ : p i), {x | Q i x} by ext x; simp) ▸
    isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ hQ i hi
private lemma isClosed_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsClosed {x | P x}) (hQ : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} := hP.inter hQ
private lemma isClosed_imp_const {α : Type*} [TopologicalSpace α] (p : Prop) {Q : α → Prop}
    (hQ : IsClosed {x | Q x}) : IsClosed {x | p → Q x} := by
  by_cases hp : p <;> simp [hp, hQ, isClosed_univ]
/-- Compactness of `featureMINLPDomain H Δ F W B ε` without finiteness assumptions on `V` or `A`. -/
theorem isCompact_featureMINLPDomain (H : MultiDirectedHypergraph V A) (Δ : ℝ) (F W B : Finset V)
    (ε : ℝ) : IsCompact (featureMINLPDomain H Δ F W B ε) := by
  classical
  let tBox : Set (V → ℝ) := Set.pi Set.univ fun v ↦ if v ∈ H.nodes then ({0, 1} : Set ℝ) else {0}
  have htBox : IsCompact tBox := isCompact_univ_pi fun v ↦ by
    split_ifs <;> [exact isCompact_singleton.insert 0; exact isCompact_singleton]
  let emb := Homeomorph.prodAssoc (A → ℝ) (V → ℝ) (V → ℝ)
  have hsub : featureMINLPDomain H Δ F W B ε ⊆ emb '' (minlpDomain H Δ ×ˢ tBox) := by
    rintro ⟨x, y, t⟩ hq; rcases mem_featureMINLPDomain_iff.mp hq with ⟨hS, ht, _, _, _⟩
    rcases isBinaryNodeVec_iff.mp (isActivatedNodeEncoding_iff.mp ht).1 with ⟨ht0, ht01⟩
    exact ⟨((x, y), t), ⟨mem_minlpDomain_iff.mpr hS, fun v _ ↦ by
      dsimp only; split_ifs with hv <;> [exact ht01 v hv; exact ht0 v hv]⟩, rfl⟩
  refine (((isCompact_minlpDomain H Δ).prod htBox).image emb.continuous).of_isClosed_subset ?_ hsub
  have cx (a : A) : Continuous (fun q : FeaturePt V A ↦ q.1 a) :=
    (continuous_apply a).comp continuous_fst
  have cy (v : V) : Continuous (fun q : FeaturePt V A ↦ q.2.1 v) :=
    (continuous_apply v).comp (continuous_fst.comp continuous_snd)
  have ct (v : V) : Continuous (fun q : FeaturePt V A ↦ q.2.2 v) :=
    (continuous_apply v).comp (continuous_snd.comp continuous_snd)
  have cSum (p : A → Prop) [DecidablePred p] :
      Continuous (fun q : FeaturePt V A ↦ ∑ a ∈ H.arcs, if p a then q.1 a else 0) :=
    continuous_finset_sum _ fun a _ ↦ by split_ifs <;> [exact cx a; exact continuous_const]
  have hcl_S : IsClosed {q : FeaturePt V A | IsMINLPStructural H Δ q.1 q.2.1} :=
    (show {q : FeaturePt V A | IsMINLPStructural H Δ q.1 q.2.1} =
      (fun q ↦ (q.1, q.2.1)) ⁻¹' minlpDomain H Δ by ext q; simp) ▸
      (isCompact_minlpDomain H Δ).isClosed.preimage
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hcl_role (S : Finset V) (p : A → Prop) : IsClosed {q : FeaturePt V A |
      (∀ v ∈ S, v ∈ H.nodes ∧ q.2.2 v = 1) ∧ ∀ a ∈ H.arcs, p a → q.1 a = 0} :=
    isClosed_and (isClosed_forall_imp fun v _ ↦ isClosed_and isClosed_const
      (isClosed_eq (ct v) continuous_const))
      (isClosed_forall_imp fun a _ ↦ isClosed_imp_const _ (isClosed_eq (cx a) continuous_const))
  rw [featureMINLPDomain_def]
  simp only [isActivatedNodeEncoding_iff, isBinaryNodeVec_iff, isFixedSourceFeature_iff,
    isFixedSinkFeature_iff, isRepairedNonAmplifyingFeature_iff, H.netFlow_def]
  exact isClosed_and hcl_S <| isClosed_and (isClosed_and
      (isClosed_and (isClosed_forall_imp fun v _ ↦ isClosed_eq (ct v) continuous_const)
        (isClosed_forall_imp fun v _ ↦ (isClosed_eq (ct v) continuous_const).union
          (isClosed_eq (ct v) continuous_const))) <|
      isClosed_and (isClosed_forall_imp fun a _ ↦ isClosed_forall_imp fun v _ ↦
        isClosed_imp_const _ (isClosed_le (cx a) (continuous_const.mul (ct v)))) <|
      isClosed_and (isClosed_forall_imp fun v _ ↦ isClosed_le (ct v) (cSum _))
        (isClosed_forall_imp fun v _ ↦ isClosed_le (cy v) (ct v))) <|
    isClosed_and (hcl_role F _) <| isClosed_and (hcl_role W _) <|
    isClosed_and isClosed_const (isClosed_forall_imp fun v _ ↦ isClosed_and isClosed_const <|
      isClosed_and (isClosed_eq (ct v) continuous_const) <|
      isClosed_and (isClosed_eq (cy v) continuous_const) <|
      isClosed_and (isClosed_le continuous_const (cSum _)) <|
      isClosed_and (isClosed_le continuous_const (cSum _))
        (isClosed_le (continuous_finset_sum _ fun a _ ↦ continuous_const.mul (cx a))
          continuous_const))
/-- Global maximum attainment of `jointAmpObj` on any nonempty `featureMINLPDomain H Δ F W B ε`. -/
theorem exists_isMaxOn_featureMINLPDomain {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {F W B : Finset V} {ε : ℝ} (hne : (featureMINLPDomain H Δ F W B ε).Nonempty) :
    ∃ q ∈ featureMINLPDomain H Δ F W B ε,
      IsMaxOn (fun r ↦ jointAmpObj H (r.1, r.2.1)) (featureMINLPDomain H Δ F W B ε) q := by
  classical
  set D := featureMINLPDomain H Δ F W B ε; let yOf (M : Finset V) (v) : ℝ := if v ∈ M then 1 else 0
  let fib (M : Finset V) : Set (FeaturePt V A) := {q ∈ D | q.2.1 = yOf M}
  have hy_eq (q) (hq : q ∈ D) : q ∈ fib (selectedNodes H q.2.1) := ⟨hq, funext fun v ↦ by
    have hy_bin := (isMINLPStructural_iff.mp (mem_featureMINLPDomain_iff.mp hq).1).2.2.1
    by_cases hv : v ∈ selectedNodes H q.2.1
    · simp [yOf, hv, (mem_selectedNodes_iff.mp hv).2]
    · simp only [yOf, hv, ↓reduceIte]; by_cases hvn : v ∈ H.nodes
      · exact ((isBinaryNodeVec_iff.mp hy_bin).2 v hvn).resolve_right
          fun h1 ↦ hv (mem_selectedNodes_iff.mpr ⟨hvn, h1⟩)
      · exact (isBinaryNodeVec_iff.mp hy_bin).1 v hvn⟩
  let K := H.nodes.powerset.filter fun M ↦ (fib M).Nonempty
  let mkK (q) (hq : q ∈ D) : K := ⟨selectedNodes H q.2.1, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (selectedNodes_subset_nodes H q.2.1), ⟨q, hy_eq q hq⟩⟩⟩
  have : Nonempty K := let ⟨q, hq⟩ := hne; ⟨mkK q hq⟩
  choose qBest hqBest_mem hqBest_max using fun m : K ↦
    (isCompact_featureMINLPDomain H Δ F W B ε).inter_right
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
      |>.exists_isMaxOn (Finset.mem_filter.mp m.2).2
      ((continuousOn_jointAmpObj_fiber H Δ (yOf m.1)).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun q hq ↦ ⟨mem_minlpDomain_iff.mpr (mem_featureMINLPDomain_iff.mp hq.1).1, hq.2⟩)
  obtain ⟨mStar, _, hmStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset K)
    (fun m ↦ jointAmpObj H ((qBest m).1, (qBest m).2.1)) Finset.univ_nonempty
  exact ⟨qBest mStar, (hqBest_mem mStar).1, isMaxOn_iff.mpr fun r hr ↦
    (isMaxOn_iff.mp (hqBest_max (mkK r hr)) r (hy_eq r hr)).trans
      (hmStar_max (mkK r hr) (Finset.mem_univ _))⟩
private def cofactorHypergraph : MultiDirectedHypergraph (Fin 5) (Fin 2) where
  nodes := Finset.univ; arcs := Finset.univ
  src | 0 => {0, 2, 4, 4} | 1 => {1, 2}; tgt | 0 => {1, 1} | 1 => {0, 0, 3, 4}
  src_ne_zero a _ := (by fin_cases a <;> simp); tgt_ne_zero a _ := by fin_cases a <;> simp
  src_subset_nodes _ _ _ _ := Finset.mem_univ _; tgt_subset_nodes _ _ _ _ := Finset.mem_univ _
  src_eq_zero_of_notMem _ h := (h (Finset.mem_univ _)).elim
  tgt_eq_zero_of_notMem _ h := (h (Finset.mem_univ _)).elim
private def cfIn : Fin 5 → Fin 2 → ℕ | 0, 0 | 1, 1 | 2, 0 | 2, 1 => 1 | 4, 0 => 2 | _, _ => 0
private def cfOut : Fin 5 → Fin 2 → ℕ | 0, 1 | 1, 0 => 2 | 3, 1 | 4, 1 => 1 | _, _ => 0
private lemma cofactorHypergraph_mult (v : Fin 5) (a : Fin 2) :
    cofactorHypergraph.inMult v a = cfIn v a ∧ cofactorHypergraph.outMult v a = cfOut v a := by
  rw [MultiDirectedHypergraph.inMult_def, MultiDirectedHypergraph.outMult_def,
    Subsingleton.elim (Classical.decEq (Fin 5)) inferInstance]; fin_cases a <;> fin_cases v <;>
    decide
private abbrev cfX : Fin 2 → ℝ := ![1, 1]
private abbrev cfY : Fin 5 → ℝ := ![1, 1, 0, 0, 0]
private abbrev cfT : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
private lemma cofactorHypergraph_feature_mem :
    (cfX, cfY, cfT) ∈ featureMINLPDomain cofactorHypergraph 2 {2} {3} {4} 1 ∧
      IsMINLPFeasible cofactorHypergraph 2 cfX cfY 2 ∧
      1 < jointAmpObj cofactorHypergraph (cfX, cfY) := by
  have hci (v) (a) : cofactorHypergraph.inMult v a = cfIn v a := (cofactorHypergraph_mult v a).1
  have hco (v) (a) : cofactorHypergraph.outMult v a = cfOut v a := (cofactorHypergraph_mult v a).2
  have hnodes : cofactorHypergraph.nodes = Finset.univ := rfl
  have harcs : cofactorHypergraph.arcs = Finset.univ := rfl
  have hmem : (cfX, cfY, cfT) ∈ featureMINLPDomain cofactorHypergraph 2 {2} {3} {4} 1 := by
    simp only [mem_featureMINLPDomain_iff, isMINLPStructural_iff, isBinaryNodeVec_iff,
      isLinearEq4_iff, isLinearEq5_iff, isActivatedNodeEncoding_iff, isFixedSourceFeature_iff,
      isFixedSinkFeature_iff, isRepairedNonAmplifyingFeature_iff, hnodes, harcs, Finset.mem_univ,
      not_true_eq_false, IsEmpty.forall_iff, forall_true_left, MultiDirectedHypergraph.inFlow_def,
      MultiDirectedHypergraph.netFlow_def, MultiDirectedHypergraph.netMult_def, hci, hco,
      Fin.sum_univ_two, Fin.sum_univ_five, Finset.mem_singleton, forall_eq]
    exact ⟨⟨fun _ ↦ trivial, fun a ↦ by fin_cases a <;> norm_num,
      ⟨fun _ ↦ trivial, fun v ↦ by fin_cases v <;> norm_num⟩, by norm_num,
      fun v ↦ by fin_cases v <;> norm_num [cfIn], fun v ↦ by fin_cases v <;> norm_num [cfOut, cfIn],
      fun a ↦ by fin_cases a <;> norm_num [cfOut, cfIn], by norm_num⟩,
      ⟨⟨fun _ ↦ trivial, fun v ↦ by fin_cases v <;> norm_num⟩,
      fun a v _ ↦ by fin_cases a <;> fin_cases v <;> norm_num,
      fun v ↦ by fin_cases v <;> norm_num [cfOut, cfIn], fun v ↦ by fin_cases v <;> norm_num⟩,
      ⟨⟨trivial, by norm_num⟩, fun a h ↦ by fin_cases a <;> simp [cfOut] at h⟩,
      ⟨⟨trivial, by norm_num⟩, fun a h ↦ by fin_cases a <;> simp [cfIn] at h⟩,
      ⟨by norm_num, by norm_num [cfIn, cfOut]⟩⟩
  have hS := (mem_featureMINLPDomain_iff.mp hmem).1
  refine ⟨hmem, isMINLPFeasible_iff.mpr ⟨hS, by norm_num, fun v _ ↦ by
    fin_cases v <;> norm_num [MultiDirectedHypergraph.inFlow_def,
      MultiDirectedHypergraph.outFlow_def, harcs, hci, hco, Fin.sum_univ_two, cfIn, cfOut]⟩, ?_⟩
  have hM_ne : (selectedNodes cofactorHypergraph cfY).Nonempty :=
    ⟨0, mem_selectedNodes_iff.mpr ⟨Finset.mem_univ 0, by norm_num⟩⟩
  rw [jointAmpObj_apply, ampFactorReal_apply,
    Optimization.Fractional.lt_genFracObj_iff_forall_mem hM_ne]
  intro v hv; rcases mem_selectedNodes_iff.mp hv with ⟨_, hyv⟩
  have hv01 : v = 0 ∨ v = 1 := by fin_cases v <;> simp [cfY] at hyv ⊢
  rcases hv01 with rfl | rfl <;> simp [MultiDirectedHypergraph.outFlow_def,
    MultiDirectedHypergraph.inFlow_def, harcs, hci, hco, Fin.sum_univ_two, cfIn, cfOut]
/-- Metabolic cofactor-cycle counterexample to `IsLiteralNonAmplifyingFeature`. -/
theorem exists_counterexample_literal_nonAmplifyingFeature :
    ∃ (H : MultiDirectedHypergraph (Fin 5) (Fin 2)) (x : Fin 2 → ℝ) (y : Fin 5 → ℝ) (b : Fin 5),
      (x, y) ∈ minlpDomain H 2 ∧ 1 < jointAmpObj H (x, y) ∧
        IsSelfAmplifying H (selectedSubhypergraph H x) (selectedNodes H y) ∧
        IsNonAmplifyingNode (selectedSubhypergraph H x) (selectedNodes H y) x b ∧
        ∀ (Δ : ℝ) (x' : Fin 2 → ℝ) (y' t' : Fin 5 → ℝ),
          ¬ (IsActivatedNodeEncoding H Δ x' y' t' ∧ IsLiteralNonAmplifyingFeature H {b} x' t') := by
  obtain ⟨hmem, hfeas, hgt⟩ := cofactorHypergraph_feature_mem
  rcases mem_featureMINLPDomain_iff.mp hmem with ⟨hS, _, _, _, hB⟩
  have hx_nn (a) (ha) : 0 ≤ cfX a := ((isMINLPStructural_iff.mp hS).2.1 a ha).1
  refine ⟨cofactorHypergraph, cfX, cfY, 4, mem_minlpDomain_iff.mpr hS, hgt,
    (isSelfAmplifying_of_isMINLPFeasible_gt_one hfeas).2 (by norm_num),
    (isNonAmplifyingNode_of_isRepairedNonAmplifyingFeature hx_nn hB 4
      (Finset.mem_singleton_self 4)).2, fun Δ x' y' t' ⟨hact, hlit⟩ ↦ ?_⟩
  rcases isActivatedNodeEncoding_iff.mp hact with ⟨_, _, hlow, _⟩
  rcases isLiteralNonAmplifyingFeature_iff.mp hlit with ⟨hb_act, hzero, _⟩
  have hm0 := cofactorHypergraph_mult 4 0; have hm1 := cofactorHypergraph_mult 4 1
  have hx0 := hzero 0 (Finset.mem_univ 0) ⟨4, Finset.mem_singleton_self 4,
    Or.inr ⟨by simp [hm0.1, cfIn], by simp [hm0.2, cfOut]⟩⟩
  have hx1 := hzero 1 (Finset.mem_univ 1) ⟨4, Finset.mem_singleton_self 4,
    Or.inl ⟨by simp [hm1.2, cfOut], by simp [hm1.1, cfIn]⟩⟩
  have hle := hlow 4 (Finset.mem_univ 4)
  rw [(hb_act 4 (Finset.mem_singleton_self 4)).2,
    show cofactorHypergraph.arcs = Finset.univ from rfl, Fin.sum_univ_two, hx0, hx1] at hle
  simp only [ite_self, add_zero] at hle; linarith
/-- Joint non-vacuity of the combined `(F, W, B)` feature-constrained MINLP. -/
theorem exists_featureMINLPDomain_gt_one :
    ∃ (H : MultiDirectedHypergraph (Fin 5) (Fin 2)) (Δ : ℝ) (F W B : Finset (Fin 5)) (ε : ℝ)
      (q : (Fin 2 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ)), F.Nonempty ∧ W.Nonempty ∧ B.Nonempty ∧
        q ∈ featureMINLPDomain H Δ F W B ε ∧ 1 < jointAmpObj H (q.1, q.2.1) :=
  ⟨cofactorHypergraph, 2, {2}, {3}, {4}, 1, (cfX, cfY, cfT), ⟨2, Finset.mem_singleton_self 2⟩,
    ⟨3, Finset.mem_singleton_self 3⟩, ⟨4, Finset.mem_singleton_self 4⟩,
    cofactorHypergraph_feature_mem.1, cofactorHypergraph_feature_mem.2.2⟩
end FeatureConstraintsAndRepairs

end Papers.arxiv_2412_15776
