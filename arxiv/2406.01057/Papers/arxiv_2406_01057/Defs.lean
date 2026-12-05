module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Minimal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Foundations and Decision Problems for Knapsack Vertex Cover, Set Cover, and Hitting Set

Foundational definitions and APIs for Dey, Hota, Kolay, and Singh, *Knapsack with Vertex Cover,
Set Cover, and Hitting Set* (`arXiv:2406.01057`, Sections 2–4 of
`main.tex`).

## Main definitions

* **Vertex cover minimality and optimality**: `IsMinimalVertexCover`, `IsMinVertexCover`.
* **Knapsack vertex cover predicates and optimization functionals**: `IsBoundedVertexCover`,
  `IsVCKnapsackSol`, `IsVCKBudgetSol`, `IsMinVCKSol`, `IsMinimalVCKSol`, `IsVCKTVFeasible`,
  `IsVCKBWFeasible`, `IsMinimalVCKTVFeasible`, `IsMinimalVCKBWFeasible`, `vcktvOpt`, `vckbwOpt`,
  `minimalVCKTVOpt`, `minimalVCKBWOpt`.
* **Set Cover and $d$-Hitting Set knapsack problems**: `IsSetCover`, `IsSetCoverKTVFeasible`,
  `IsSetCoverKBWFeasible`, `setCoverOpt`, `setCoverKTVOpt`, `setCoverKBWOpt`, `IsHittingSet`,
  `IsBoundedRankFamily`, `IsHittingSetKTVFeasible`, `IsHittingSetKBWFeasible`,
  `hittingSetKTVOpt`, `hittingSetKBWOpt`, `dualFamily`, `edgeFamily`.
* **Complexity carriers, binary/unary encodings, and decision languages**: `VCKnapsackInst`,
  `VCKBudgetInst`, `encVCKnapsack`, `encVCKnapsackUnary`, `encVCKBudget`, `encVCKBudgetUnary`,
  `VCKnapsack`, `VCKBudget`, `MinVCKnapsack`, `MinimalVCKnapsack`, `MinimalVCKnapsackTree`.

## Main results

* **Minimality & duality**: `isMinimalVertexCover_iff_exists_adj_notMem`,
  `isMinimalVertexCover_compl_iff`, `isMinVertexCover_iff_forall_card_le`,
  `isSetCover_iff_dual_isHittingSet`, `isVertexCover_iff_isHittingSet_edges`.
* **Non-vacuity and separation witnesses**: separation of minimum, minimal, and general vertex
  covers on `pathGraph 3`, plus positive and negative instances for all decision languages and
  set-cover/hitting-set knapsack variants.
-/

public section

namespace Papers.arxiv_2406_01057

open Turing.MultiTapeTM

private lemma sInf_image_le_of_finite {α : Type*} (P : α → Prop) (hfin : {a : α | P a}.Finite)
    (f : α → ℝ) {a : α} (ha : P a) : sInf {x : ℝ | ∃ b, P b ∧ f b = x} ≤ f a :=
  csInf_le (hfin.image f).bddBelow ⟨a, ha, rfl⟩

private lemma le_sInf_image_of_nonempty {α : Type*} (P : α → Prop) (f : α → ℝ)
    (hfeas : ∃ a, P a) {c : ℝ} (hc : ∀ a, P a → c ≤ f a) :
    c ≤ sInf {x : ℝ | ∃ b, P b ∧ f b = x} :=
  let ⟨a, ha⟩ := hfeas; le_csInf ⟨f a, a, ha, rfl⟩ fun _ ⟨b, hb, hbx⟩ ↦ hbx ▸ hc b hb

private lemma sInf_image_mem_of_finite {α : Type*} (P : α → Prop) (hfin : {a : α | P a}.Finite)
    (f : α → ℝ) (hfeas : ∃ a, P a) :
    sInf {x : ℝ | ∃ b, P b ∧ f b = x} ∈ {x : ℝ | ∃ b, P b ∧ f b = x} :=
  let ⟨a, ha⟩ := hfeas; Set.Nonempty.csInf_mem ⟨f a, a, ha, rfl⟩ (hfin.image f)

private lemma le_sSup_image_of_finite {α : Type*} (P : α → Prop) (hfin : {a : α | P a}.Finite)
    (f : α → ℝ) {a : α} (ha : P a) : f a ≤ sSup {x : ℝ | ∃ b, P b ∧ f b = x} :=
  le_csSup (hfin.image f).bddAbove ⟨a, ha, rfl⟩

private lemma sSup_image_le_of_nonempty {α : Type*} (P : α → Prop) (f : α → ℝ)
    (hfeas : ∃ a, P a) {c : ℝ} (hc : ∀ a, P a → f a ≤ c) :
    sSup {x : ℝ | ∃ b, P b ∧ f b = x} ≤ c :=
  let ⟨a, ha⟩ := hfeas; csSup_le ⟨f a, a, ha, rfl⟩ fun _ ⟨b, hb, hbx⟩ ↦ hbx ▸ hc b hb

private lemma sSup_image_mem_of_finite {α : Type*} (P : α → Prop) (hfin : {a : α | P a}.Finite)
    (f : α → ℝ) (hfeas : ∃ a, P a) :
    sSup {x : ℝ | ∃ b, P b ∧ f b = x} ∈ {x : ℝ | ∃ b, P b ∧ f b = x} :=
  let ⟨a, ha⟩ := hfeas; Set.Nonempty.csSup_mem ⟨f a, a, ha, rfl⟩ (hfin.image f)

/-! ### Section 1: Vertex Cover Minimality and Minimum Cardinality -/

section VertexCoverMinimality

variable {V : Type*}

/-- Inclusion-minimal vertex covers of a simple graph `G`. -/
@[expose] def IsMinimalVertexCover (G : SimpleGraph V) (C : Set V) : Prop :=
  Minimal G.IsVertexCover C

/-- Unfolding `IsMinimalVertexCover` into cover and inclusion-minimality. -/
theorem isMinimalVertexCover_iff {G : SimpleGraph V} {C : Set V} :
    IsMinimalVertexCover G C ↔
      G.IsVertexCover C ∧ ∀ ⦃D : Set V⦄, G.IsVertexCover D → D ⊆ C → C ⊆ D :=
  Iff.rfl

/-- Every minimal vertex cover is a vertex cover. -/
theorem IsMinimalVertexCover.isVertexCover {G : SimpleGraph V} {C : Set V}
    (hC : IsMinimalVertexCover G C) : G.IsVertexCover C := hC.1

private lemma isVertexCover_sdiff_singleton_of_forall_adj {G : SimpleGraph V} {C : Set V}
    (hC : G.IsVertexCover C) {v : V} (h : ∀ w, G.Adj v w → w ∈ C) :
    G.IsVertexCover (C \ {v}) := by
  intro x y hxy
  rcases hC hxy with hx | hy
  · by_cases hxv : x = v
    · exact Or.inr ⟨h y (hxv ▸ hxy), fun hyx ↦ hxy.ne (hxv.trans hyx.symm)⟩
    · exact Or.inl ⟨hx, hxv⟩
  · by_cases hyv : y = v
    · exact Or.inl ⟨h x (hyv ▸ hxy.symm), fun hxy' ↦ hxy.ne (hxy'.trans hyv.symm)⟩
    · exact Or.inr ⟨hy, hyv⟩

/-- Private-neighbor characterization of minimal vertex covers: `IsMinimalVertexCover G C` holds
iff `C` is a vertex cover and every `v ∈ C` has at least one neighbor outside `C`. -/
theorem isMinimalVertexCover_iff_exists_adj_notMem {G : SimpleGraph V} {C : Set V} :
    IsMinimalVertexCover G C ↔ G.IsVertexCover C ∧ ∀ v ∈ C, ∃ w, G.Adj v w ∧ w ∉ C := by
  rw [isMinimalVertexCover_iff]
  refine and_congr_right fun hC ↦ ⟨fun hmin v hv ↦ ?_, fun hpriv D hD hDC v hv ↦ ?_⟩
  · by_contra hno; push Not at hno
    exact (hmin (isVertexCover_sdiff_singleton_of_forall_adj hC hno) Set.sdiff_subset hv).2 rfl
  · obtain ⟨w, hvw, hwC⟩ := hpriv v hv
    exact (hD hvw).resolve_right fun hwD ↦ hwC (hDC hwD)

/-- Single-vertex deletion characterization of minimal vertex covers. -/
theorem isMinimalVertexCover_iff_forall_sdiff_not_isVertexCover {G : SimpleGraph V} {C : Set V} :
    IsMinimalVertexCover G C ↔ G.IsVertexCover C ∧ ∀ v ∈ C, ¬ G.IsVertexCover (C \ {v}) := by
  rw [isMinimalVertexCover_iff_exists_adj_notMem]
  refine and_congr_right fun hC ↦ forall₂_congr fun v _ ↦ ⟨?_, fun hnot ↦ ?_⟩
  · rintro ⟨w, hvw, hwC⟩ hdiff
    rcases hdiff hvw with ⟨_, hvv⟩ | ⟨hw, _⟩ <;> [exact hvv rfl; exact hwC hw]
  · by_contra hno; push Not at hno
    exact hnot (isVertexCover_sdiff_singleton_of_forall_adj hC hno)

/-- Every finite vertex cover `C` of `G` contains a minimal vertex cover `M ⊆ C`. -/
theorem exists_isMinimalVertexCover_subset_of_finite {G : SimpleGraph V} {C : Set V}
    (hC : G.IsVertexCover C) (hfin : C.Finite) : ∃ M ⊆ C, IsMinimalVertexCover G M := by
  let S : Set (Set V) := {D : Set V | D ⊆ C ∧ G.IsVertexCover D}
  have hSfin : S.Finite := hfin.powerset.subset fun _ hD ↦ hD.1
  obtain ⟨M, hM⟩ := hSfin.exists_minimal ⟨C, Set.Subset.rfl, hC⟩
  exact ⟨M, hM.prop.1, isMinimalVertexCover_iff.mpr
    ⟨hM.prop.2, fun D hD hDM ↦ hM.le_of_le ⟨hDM.trans hM.prop.1, hD⟩ hDM⟩⟩

/-- On a finite vertex type `V`, every vertex cover `C` contains a minimal vertex cover `M ⊆ C`. -/
theorem exists_isMinimalVertexCover_subset [Finite V] {G : SimpleGraph V} {C : Set V}
    (hC : G.IsVertexCover C) : ∃ M ⊆ C, IsMinimalVertexCover G M :=
  exists_isMinimalVertexCover_subset_of_finite hC (Set.toFinite C)

/-- Every finite vertex cover `U : Finset V` contains a finite minimal vertex cover `M ⊆ U`. -/
theorem exists_finset_isMinimalVertexCover_subset {G : SimpleGraph V} {U : Finset V}
    (hU : G.IsVertexCover (U : Set V)) : ∃ M ⊆ U, IsMinimalVertexCover G (M : Set V) := by
  obtain ⟨M, hMU, hM⟩ := exists_isMinimalVertexCover_subset_of_finite hU U.finite_toSet
  have hMfin : M.Finite := U.finite_toSet.subset hMU
  exact ⟨hMfin.toFinset, fun x hx ↦ Finset.mem_coe.mp (hMU (hMfin.mem_toFinset.mp hx)),
    by simpa using hM⟩

/-- Complement equivalence between minimal vertex covers and maximal independent sets. -/
theorem isMinimalVertexCover_compl_iff {G : SimpleGraph V} {s : Set V} :
    IsMinimalVertexCover G sᶜ ↔ Maximal G.IsIndepSet s := by
  rw [isMinimalVertexCover_iff, SimpleGraph.isVertexCover_compl]
  refine ⟨fun ⟨hs, hmin⟩ ↦ ⟨hs, fun t ht hst ↦ ?_⟩, fun ⟨hs, hmax⟩ ↦ ⟨hs, fun D hD hDs ↦ ?_⟩⟩
  · exact Set.compl_subset_compl.mp
      (hmin (SimpleGraph.isVertexCover_compl.mpr ht) (Set.compl_subset_compl.mpr hst))
  · exact Set.compl_subset_comm.mp
      (hmax (SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr hD) (Set.subset_compl_comm.mp hDs))

/-- A vertex subset `C : Set V` is a *minimum vertex cover* of `G` if `C` is a vertex cover of
extended cardinality `G.vertexCoverNum`. -/
@[expose] def IsMinVertexCover (G : SimpleGraph V) (C : Set V) : Prop :=
  G.IsVertexCover C ∧ C.encard = G.vertexCoverNum

/-- Characterization of `IsMinVertexCover`. -/
theorem isMinVertexCover_iff {G : SimpleGraph V} {C : Set V} :
    IsMinVertexCover G C ↔ G.IsVertexCover C ∧ C.encard = G.vertexCoverNum := Iff.rfl

/-- Every minimum vertex cover of `G` is a vertex cover of `G`. -/
theorem IsMinVertexCover.isVertexCover {G : SimpleGraph V} {C : Set V}
    (hC : IsMinVertexCover G C) : G.IsVertexCover C := hC.1

/-- Every minimum vertex cover of `G` has extended cardinality `G.vertexCoverNum`. -/
theorem IsMinVertexCover.encard_eq {G : SimpleGraph V} {C : Set V}
    (hC : IsMinVertexCover G C) : C.encard = G.vertexCoverNum := hC.2

/-- Every finite minimum vertex cover of `G` is a minimal vertex cover of `G`. -/
theorem IsMinVertexCover.isMinimalVertexCover {G : SimpleGraph V} {C : Set V}
    (hC : IsMinVertexCover G C) (hfin : C.Finite) : IsMinimalVertexCover G C := by
  rw [isMinimalVertexCover_iff]
  refine ⟨hC.isVertexCover, fun D hD hDC ↦ ?_⟩
  by_contra hnot
  have hlt : D.encard < C.encard :=
    (hfin.subset hDC).encard_lt_encard (hDC.ssubset_of_not_subset hnot)
  rw [hC.encard_eq] at hlt
  exact not_lt_of_ge hD.vertexCoverNum_le hlt

/-- On a finite vertex type `V`, every minimum vertex cover of `G` is minimal. -/
theorem IsMinVertexCover.isMinimalVertexCover_of_finite [Finite V] {G : SimpleGraph V}
    {C : Set V} (hC : IsMinVertexCover G C) : IsMinimalVertexCover G C :=
  hC.isMinimalVertexCover (Set.toFinite C)

/-- Cardinality comparison characterization of `IsMinVertexCover` in `ℕ∞`. -/
theorem isMinVertexCover_iff_forall_encard_le {G : SimpleGraph V} {C : Set V} :
    IsMinVertexCover G C ↔
      G.IsVertexCover C ∧ ∀ D : Set V, G.IsVertexCover D → C.encard ≤ D.encard := by
  rw [isMinVertexCover_iff]
  refine and_congr_right fun hC ↦ ⟨fun heq D hD ↦ heq ▸ hD.vertexCoverNum_le, fun hle ↦ ?_⟩
  refine le_antisymm ?_ hC.vertexCoverNum_le
  obtain ⟨D, hDcard, hD⟩ := G.vertexCoverNum_exists
  exact (hle D hD).trans_eq hDcard

/-- `Finset` cardinality characterization of `IsMinVertexCover`. -/
theorem isMinVertexCover_iff_forall_card_le {G : SimpleGraph V} {C : Finset V} :
    IsMinVertexCover G (C : Set V) ↔
      G.IsVertexCover (C : Set V) ∧
        ∀ D : Finset V, G.IsVertexCover (D : Set V) → C.card ≤ D.card := by
  rw [isMinVertexCover_iff_forall_encard_le]
  refine and_congr_right fun _ ↦ ⟨fun h D hD ↦ by simpa using h (D : Set V) hD, fun h D hD ↦ ?_⟩
  by_cases hfin : D.Finite
  · rw [← Set.Finite.coe_toFinset hfin, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (h hfin.toFinset (by simpa using hD))
  · rw [Set.Infinite.encard_eq hfin]; exact le_top

/-- On a finite vertex type `V`, every simple graph `G` admits a finite minimum vertex cover. -/
theorem exists_isMinVertexCover_finset [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset V, IsMinVertexCover G (C : Set V) := by
  obtain ⟨C, hCcard, hC⟩ := G.vertexCoverNum_exists
  exact ⟨(Set.toFinite C).toFinset, by simpa [isMinVertexCover_iff] using And.intro hC hCcard⟩

end VertexCoverMinimality

/-! ### Section 2: Knapsack Vertex Cover Predicates and Optimization Functionals -/

section BoundedVertexCover

variable {V : Type*}

/-- A finite vertex subset `U : Finset V` is a *bounded vertex cover* of size at most `k` if `U`
is a vertex cover of `G` and `U.card ≤ k`. -/
@[expose] def IsBoundedVertexCover (G : SimpleGraph V) (k : ℕ) (U : Finset V) : Prop :=
  G.IsVertexCover (U : Set V) ∧ U.card ≤ k

/-- Characterization of `IsBoundedVertexCover`. -/
theorem isBoundedVertexCover_iff {G : SimpleGraph V} {k : ℕ} {U : Finset V} :
    IsBoundedVertexCover G k U ↔ G.IsVertexCover (U : Set V) ∧ U.card ≤ k := Iff.rfl

/-- Monotonicity of `IsBoundedVertexCover` in the cardinality bound `k`. -/
theorem IsBoundedVertexCover.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} {U : Finset V}
    (hk : k₁ ≤ k₂) (hU : IsBoundedVertexCover G k₁ U) : IsBoundedVertexCover G k₂ U :=
  ⟨hU.1, hU.2.trans hk⟩

end BoundedVertexCover

section VCKnapsack

variable {V R : Type*} [AddCommMonoid R] [LE R]

/-- Feasibility predicate for *Vertex Cover Knapsack*. -/
@[expose] def IsVCKnapsackSol (G : SimpleGraph V) (w α : V → R) (s d : R) (U : Finset V) : Prop :=
  G.IsVertexCover (U : Set V) ∧ ∑ u ∈ U, w u ≤ s ∧ d ≤ ∑ u ∈ U, α u

/-- Characterization of `IsVCKnapsackSol`. -/
theorem isVCKnapsackSol_iff {G : SimpleGraph V} {w α : V → R} {s d : R} {U : Finset V} :
    IsVCKnapsackSol G w α s d U ↔
      G.IsVertexCover (U : Set V) ∧ ∑ u ∈ U, w u ≤ s ∧ d ≤ ∑ u ∈ U, α u := Iff.rfl

/-- Feasibility predicate for *Vertex Cover Knapsack with Budget*. -/
@[expose] def IsVCKBudgetSol (G : SimpleGraph V) (w α : V → R) (s d : R) (k : ℕ)
    (U : Finset V) : Prop :=
  G.IsVertexCover (U : Set V) ∧ U.card ≤ k ∧ ∑ u ∈ U, w u ≤ s ∧ d ≤ ∑ u ∈ U, α u

/-- Characterization of `IsVCKBudgetSol`. -/
theorem isVCKBudgetSol_iff {G : SimpleGraph V} {w α : V → R} {s d : R} {k : ℕ} {U : Finset V} :
    IsVCKBudgetSol G w α s d k U ↔
      G.IsVertexCover (U : Set V) ∧ U.card ≤ k ∧ ∑ u ∈ U, w u ≤ s ∧ d ≤ ∑ u ∈ U, α u := Iff.rfl

/-- Every budgeted vertex cover knapsack solution is a vertex cover knapsack solution. -/
theorem IsVCKBudgetSol.isVCKnapsackSol {G : SimpleGraph V} {w α : V → R} {s d : R} {k : ℕ}
    {U : Finset V} (hU : IsVCKBudgetSol G w α s d k U) : IsVCKnapsackSol G w α s d U :=
  ⟨hU.1, hU.2.2⟩

/-- Every budgeted vertex cover knapsack solution is a bounded vertex cover. -/
theorem IsVCKBudgetSol.isBoundedVertexCover {G : SimpleGraph V} {w α : V → R} {s d : R} {k : ℕ}
    {U : Finset V} (hU : IsVCKBudgetSol G w α s d k U) : IsBoundedVertexCover G k U :=
  ⟨hU.1, hU.2.1⟩

/-- Feasibility predicate for *Minimum Vertex Cover Knapsack*. -/
@[expose] def IsMinVCKSol (G : SimpleGraph V) (w α : V → R) (s d : R) (U : Finset V) : Prop :=
  IsMinVertexCover G (U : Set V) ∧ ∑ u ∈ U, w u ≤ s ∧ d ≤ ∑ u ∈ U, α u

/-- Characterization of `IsMinVCKSol`. -/
theorem isMinVCKSol_iff {G : SimpleGraph V} {w α : V → R} {s d : R} {U : Finset V} :
    IsMinVCKSol G w α s d U ↔
      IsMinVertexCover G (U : Set V) ∧ ∑ u ∈ U, w u ≤ s ∧ d ≤ ∑ u ∈ U, α u := Iff.rfl

/-- Feasibility predicate for *Minimal Vertex Cover Knapsack*. -/
@[expose] def IsMinimalVCKSol (G : SimpleGraph V) (w α : V → R) (s d : R) (U : Finset V) : Prop :=
  IsMinimalVertexCover G (U : Set V) ∧ ∑ u ∈ U, w u ≤ s ∧ d ≤ ∑ u ∈ U, α u

/-- Characterization of `IsMinimalVCKSol`. -/
theorem isMinimalVCKSol_iff {G : SimpleGraph V} {w α : V → R} {s d : R} {U : Finset V} :
    IsMinimalVCKSol G w α s d U ↔
      IsMinimalVertexCover G (U : Set V) ∧ ∑ u ∈ U, w u ≤ s ∧ d ≤ ∑ u ∈ U, α u := Iff.rfl

/-- Every minimum vertex cover knapsack solution is a minimal vertex cover knapsack solution. -/
theorem IsMinVCKSol.isMinimalVCKSol {G : SimpleGraph V} {w α : V → R} {s d : R} {U : Finset V}
    (hU : IsMinVCKSol G w α s d U) : IsMinimalVCKSol G w α s d U :=
  ⟨hU.1.isMinimalVertexCover U.finite_toSet, hU.2⟩

/-- Every minimal vertex cover knapsack solution is a vertex cover knapsack solution. -/
theorem IsMinimalVCKSol.isVCKnapsackSol {G : SimpleGraph V} {w α : V → R} {s d : R} {U : Finset V}
    (hU : IsMinimalVCKSol G w α s d U) : IsVCKnapsackSol G w α s d U :=
  ⟨hU.1.isVertexCover, hU.2⟩

/-- Feasibility predicate for *Vertex Cover Knapsack with Target Value*. -/
@[expose] def IsVCKTVFeasible (G : SimpleGraph V) (α : V → R) (d : R) (U : Finset V) : Prop :=
  G.IsVertexCover (U : Set V) ∧ d ≤ ∑ u ∈ U, α u

/-- Characterization of `IsVCKTVFeasible`. -/
theorem isVCKTVFeasible_iff {G : SimpleGraph V} {α : V → R} {d : R} {U : Finset V} :
    IsVCKTVFeasible G α d U ↔ G.IsVertexCover (U : Set V) ∧ d ≤ ∑ u ∈ U, α u := Iff.rfl

/-- Feasibility predicate for *Vertex Cover Knapsack with Budgeted Weight*. -/
@[expose] def IsVCKBWFeasible (G : SimpleGraph V) (w : V → R) (s : R) (U : Finset V) : Prop :=
  G.IsVertexCover (U : Set V) ∧ ∑ u ∈ U, w u ≤ s

/-- Characterization of `IsVCKBWFeasible`. -/
theorem isVCKBWFeasible_iff {G : SimpleGraph V} {w : V → R} {s : R} {U : Finset V} :
    IsVCKBWFeasible G w s U ↔ G.IsVertexCover (U : Set V) ∧ ∑ u ∈ U, w u ≤ s := Iff.rfl

/-- Feasibility predicate for target-value *Minimal Vertex Cover Knapsack*. -/
@[expose] def IsMinimalVCKTVFeasible (G : SimpleGraph V) (α : V → R) (d : R)
    (U : Finset V) : Prop :=
  IsMinimalVertexCover G (U : Set V) ∧ d ≤ ∑ u ∈ U, α u

/-- Characterization of `IsMinimalVCKTVFeasible`. -/
theorem isMinimalVCKTVFeasible_iff {G : SimpleGraph V} {α : V → R} {d : R} {U : Finset V} :
    IsMinimalVCKTVFeasible G α d U ↔ IsMinimalVertexCover G (U : Set V) ∧ d ≤ ∑ u ∈ U, α u :=
  Iff.rfl

/-- Feasibility predicate for budgeted-weight *Minimal Vertex Cover Knapsack*. -/
@[expose] def IsMinimalVCKBWFeasible (G : SimpleGraph V) (w : V → R) (s : R)
    (U : Finset V) : Prop :=
  IsMinimalVertexCover G (U : Set V) ∧ ∑ u ∈ U, w u ≤ s

/-- Characterization of `IsMinimalVCKBWFeasible`. -/
theorem isMinimalVCKBWFeasible_iff {G : SimpleGraph V} {w : V → R} {s : R} {U : Finset V} :
    IsMinimalVCKBWFeasible G w s U ↔ IsMinimalVertexCover G (U : Set V) ∧ ∑ u ∈ U, w u ≤ s :=
  Iff.rfl

/-- Equivalence between `IsVCKnapsackSol` and simultaneous target-value/budgeted-weight
feasibility. -/
theorem isVCKnapsackSol_iff_isVCKTVFeasible_and_isVCKBWFeasible {G : SimpleGraph V} {w α : V → R}
    {s d : R} {U : Finset V} :
    IsVCKnapsackSol G w α s d U ↔ IsVCKTVFeasible G α d U ∧ IsVCKBWFeasible G w s U :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, ⟨h.1, h.2.1⟩⟩, fun h ↦ ⟨h.1.1, h.2.2, h.1.2⟩⟩

end VCKnapsack

section VCKOptimization

variable {V : Type*}

/-- Optimal minimum weight for *Vertex Cover Knapsack with Target Value*. -/
noncomputable def vcktvOpt (G : SimpleGraph V) (w α : V → ℝ) (d : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ U : Finset V, IsVCKTVFeasible G α d U ∧ ∑ u ∈ U, w u = x}

/-- Every feasible `U` for `IsVCKTVFeasible` has weight at least `vcktvOpt G w α d`. -/
theorem vcktvOpt_le [Finite V] {G : SimpleGraph V} {w α : V → ℝ} {d : ℝ} {U : Finset V}
    (hU : IsVCKTVFeasible G α d U) : vcktvOpt G w α d ≤ ∑ u ∈ U, w u :=
  sInf_image_le_of_finite _ (Set.toFinite _) (fun U ↦ ∑ u ∈ U, w u) hU

/-- Lower bound characterization for `vcktvOpt G w α d` when feasible. -/
theorem le_vcktvOpt {G : SimpleGraph V} {w α : V → ℝ} {d : ℝ}
    (hfeas : ∃ U : Finset V, IsVCKTVFeasible G α d U) {c : ℝ}
    (hc : ∀ U : Finset V, IsVCKTVFeasible G α d U → c ≤ ∑ u ∈ U, w u) : c ≤ vcktvOpt G w α d :=
  le_sInf_image_of_nonempty _ _ hfeas hc

/-- Attainment of `vcktvOpt G w α d` when feasible over finite `V`. -/
theorem exists_isVCKTVFeasible_sum_eq_vcktvOpt [Finite V] {G : SimpleGraph V} {w α : V → ℝ}
    {d : ℝ} (hfeas : ∃ U : Finset V, IsVCKTVFeasible G α d U) :
    ∃ U : Finset V, IsVCKTVFeasible G α d U ∧ ∑ u ∈ U, w u = vcktvOpt G w α d :=
  sInf_image_mem_of_finite _ (Set.toFinite _) (fun U ↦ ∑ u ∈ U, w u) hfeas

/-- Nonnegativity of `vcktvOpt G w α d` under nonnegative weights and feasibility. -/
theorem vcktvOpt_nonneg {G : SimpleGraph V} {w α : V → ℝ} {d : ℝ}
    (hfeas : ∃ U : Finset V, IsVCKTVFeasible G α d U) (hw : ∀ u, 0 ≤ w u) :
    0 ≤ vcktvOpt G w α d :=
  le_vcktvOpt hfeas fun _ _ ↦ Finset.sum_nonneg fun u _ ↦ hw u

/-- Optimal maximum value for *Vertex Cover Knapsack with Budgeted Weight*. -/
noncomputable def vckbwOpt (G : SimpleGraph V) (w α : V → ℝ) (s : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ U : Finset V, IsVCKBWFeasible G w s U ∧ ∑ u ∈ U, α u = x}

/-- Every feasible `U` for `IsVCKBWFeasible` has value at most `vckbwOpt G w α s`. -/
theorem le_vckbwOpt [Finite V] {G : SimpleGraph V} {w α : V → ℝ} {s : ℝ} {U : Finset V}
    (hU : IsVCKBWFeasible G w s U) : ∑ u ∈ U, α u ≤ vckbwOpt G w α s :=
  le_sSup_image_of_finite _ (Set.toFinite _) (fun U ↦ ∑ u ∈ U, α u) hU

/-- Upper bound characterization for `vckbwOpt G w α s` when feasible. -/
theorem vckbwOpt_le {G : SimpleGraph V} {w α : V → ℝ} {s : ℝ}
    (hfeas : ∃ U : Finset V, IsVCKBWFeasible G w s U) {c : ℝ}
    (hc : ∀ U : Finset V, IsVCKBWFeasible G w s U → ∑ u ∈ U, α u ≤ c) : vckbwOpt G w α s ≤ c :=
  sSup_image_le_of_nonempty _ _ hfeas hc

/-- Attainment of `vckbwOpt G w α s` when feasible over finite `V`. -/
theorem exists_isVCKBWFeasible_sum_eq_vckbwOpt [Finite V] {G : SimpleGraph V} {w α : V → ℝ}
    {s : ℝ} (hfeas : ∃ U : Finset V, IsVCKBWFeasible G w s U) :
    ∃ U : Finset V, IsVCKBWFeasible G w s U ∧ ∑ u ∈ U, α u = vckbwOpt G w α s :=
  sSup_image_mem_of_finite _ (Set.toFinite _) (fun U ↦ ∑ u ∈ U, α u) hfeas

/-- Nonnegativity of `vckbwOpt G w α s` under nonnegative values and feasibility. -/
theorem vckbwOpt_nonneg [Finite V] {G : SimpleGraph V} {w α : V → ℝ} {s : ℝ}
    (hfeas : ∃ U : Finset V, IsVCKBWFeasible G w s U) (hα : ∀ u, 0 ≤ α u) :
    0 ≤ vckbwOpt G w α s :=
  let ⟨_, hU⟩ := hfeas; (Finset.sum_nonneg fun u _ ↦ hα u).trans (le_vckbwOpt hU)

/-- Optimal minimum weight for target-value *Minimal Vertex Cover Knapsack*. -/
noncomputable def minimalVCKTVOpt (G : SimpleGraph V) (w α : V → ℝ) (d : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ U : Finset V, IsMinimalVCKTVFeasible G α d U ∧ ∑ u ∈ U, w u = x}

/-- Every feasible `U` for `IsMinimalVCKTVFeasible` has weight at least `minimalVCKTVOpt`. -/
theorem minimalVCKTVOpt_le [Finite V] {G : SimpleGraph V} {w α : V → ℝ} {d : ℝ} {U : Finset V}
    (hU : IsMinimalVCKTVFeasible G α d U) : minimalVCKTVOpt G w α d ≤ ∑ u ∈ U, w u :=
  sInf_image_le_of_finite _ (Set.toFinite _) (fun U ↦ ∑ u ∈ U, w u) hU

/-- Lower bound characterization for `minimalVCKTVOpt` when feasible. -/
theorem le_minimalVCKTVOpt {G : SimpleGraph V} {w α : V → ℝ} {d : ℝ}
    (hfeas : ∃ U : Finset V, IsMinimalVCKTVFeasible G α d U) {c : ℝ}
    (hc : ∀ U : Finset V, IsMinimalVCKTVFeasible G α d U → c ≤ ∑ u ∈ U, w u) :
    c ≤ minimalVCKTVOpt G w α d :=
  le_sInf_image_of_nonempty _ _ hfeas hc

/-- Optimal maximum value for budgeted-weight *Minimal Vertex Cover Knapsack*. -/
noncomputable def minimalVCKBWOpt (G : SimpleGraph V) (w α : V → ℝ) (s : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ U : Finset V, IsMinimalVCKBWFeasible G w s U ∧ ∑ u ∈ U, α u = x}

/-- Every feasible `U` for `IsMinimalVCKBWFeasible` has value at most `minimalVCKBWOpt`. -/
theorem le_minimalVCKBWOpt [Finite V] {G : SimpleGraph V} {w α : V → ℝ} {s : ℝ} {U : Finset V}
    (hU : IsMinimalVCKBWFeasible G w s U) : ∑ u ∈ U, α u ≤ minimalVCKBWOpt G w α s :=
  le_sSup_image_of_finite _ (Set.toFinite _) (fun U ↦ ∑ u ∈ U, α u) hU

/-- Upper bound characterization for `minimalVCKBWOpt` when feasible. -/
theorem minimalVCKBWOpt_le {G : SimpleGraph V} {w α : V → ℝ} {s : ℝ}
    (hfeas : ∃ U : Finset V, IsMinimalVCKBWFeasible G w s U) {c : ℝ}
    (hc : ∀ U : Finset V, IsMinimalVCKBWFeasible G w s U → ∑ u ∈ U, α u ≤ c) :
    minimalVCKBWOpt G w α s ≤ c :=
  sSup_image_le_of_nonempty _ _ hfeas hc

end VCKOptimization

/-! ### Section 3: Set Cover and d-Hitting Set Knapsack Definitions and Duality -/

section SetCover

variable {ι β : Type*}

/-- A subcollection `I : Finset ι` is a *set cover* of `U : Finset β`
relative to `S : ι → Finset β` if every `e ∈ U` belongs to `S i` for some `i ∈ I`. -/
@[expose] def IsSetCover (U : Finset β) (S : ι → Finset β) (I : Finset ι) : Prop :=
  ∀ e ∈ U, ∃ i ∈ I, e ∈ S i

/-- Characterization of `IsSetCover`. -/
theorem isSetCover_iff {U : Finset β} {S : ι → Finset β} {I : Finset ι} :
    IsSetCover U S I ↔ ∀ e ∈ U, ∃ i ∈ I, e ∈ S i := Iff.rfl

/-- Indexed union characterization of `IsSetCover`: `I` covers `U` iff `U ⊆ I.biUnion S`. -/
theorem isSetCover_iff_subset_biUnion [DecidableEq β] {U : Finset β} {S : ι → Finset β}
    {I : Finset ι} : IsSetCover U S I ↔ U ⊆ I.biUnion S := by
  simp only [isSetCover_iff, Finset.subset_iff, Finset.mem_biUnion]

/-- Exact union equality characterization of `IsSetCover` when every `S i ⊆ U`. -/
theorem isSetCover_iff_biUnion_eq [DecidableEq β] {U : Finset β} {S : ι → Finset β}
    {I : Finset ι} (hS : ∀ i, S i ⊆ U) : IsSetCover U S I ↔ I.biUnion S = U := by
  rw [isSetCover_iff_subset_biUnion]
  exact ⟨fun h ↦ Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun i _ ↦ hS i) h,
    fun h ↦ h.symm.subset⟩

/-- Set covers are upward-closed under subset inclusion on index sets. -/
theorem IsSetCover.mono {U : Finset β} {S : ι → Finset β} {I I' : Finset ι}
    (hI : IsSetCover U S I) (hII' : I ⊆ I') : IsSetCover U S I' :=
  fun e he ↦ let ⟨i, hi, hei⟩ := hI e he; ⟨i, hII' hi, hei⟩

/-- Every index set covers the empty universe `∅`. -/
theorem isSetCover_empty (S : ι → Finset β) (I : Finset ι) : IsSetCover ∅ S I :=
  fun _ h ↦ (Finset.notMem_empty _ h).elim

end SetCover

section SetCoverKnapsack

variable {ι β R : Type*} [AddCommMonoid R] [LE R]

/-- Feasibility predicate for *Set Cover Knapsack with Target Value*. -/
@[expose] def IsSetCoverKTVFeasible (U : Finset β) (S : ι → Finset β) (α : ι → R) (d : R)
    (I : Finset ι) : Prop :=
  IsSetCover U S I ∧ d ≤ ∑ i ∈ I, α i

/-- Characterization of `IsSetCoverKTVFeasible`. -/
theorem isSetCoverKTVFeasible_iff {U : Finset β} {S : ι → Finset β} {α : ι → R} {d : R}
    {I : Finset ι} :
    IsSetCoverKTVFeasible U S α d I ↔ IsSetCover U S I ∧ d ≤ ∑ i ∈ I, α i := Iff.rfl

/-- Feasibility predicate for *Set Cover Knapsack with Budgeted Weight*. -/
@[expose] def IsSetCoverKBWFeasible (U : Finset β) (S : ι → Finset β) (w : ι → R) (s : R)
    (I : Finset ι) : Prop :=
  IsSetCover U S I ∧ ∑ i ∈ I, w i ≤ s

/-- Characterization of `IsSetCoverKBWFeasible`. -/
theorem isSetCoverKBWFeasible_iff {U : Finset β} {S : ι → Finset β} {w : ι → R} {s : R}
    {I : Finset ι} :
    IsSetCoverKBWFeasible U S w s I ↔ IsSetCover U S I ∧ ∑ i ∈ I, w i ≤ s := Iff.rfl

end SetCoverKnapsack

section SetCoverOptimization

variable {ι β : Type*}

/-- Optimal minimum weight for *Set Cover*. -/
noncomputable def setCoverOpt (U : Finset β) (S : ι → Finset β) (w : ι → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ I : Finset ι, IsSetCover U S I ∧ ∑ i ∈ I, w i = x}

/-- Every set cover `I` of `U` has weight at least `setCoverOpt U S w`. -/
theorem setCoverOpt_le [Finite ι] {U : Finset β} {S : ι → Finset β} {w : ι → ℝ} {I : Finset ι}
    (hI : IsSetCover U S I) : setCoverOpt U S w ≤ ∑ i ∈ I, w i :=
  sInf_image_le_of_finite _ (Set.toFinite _) (fun I ↦ ∑ i ∈ I, w i) hI

/-- Lower bound characterization for `setCoverOpt U S w` when feasible. -/
theorem le_setCoverOpt {U : Finset β} {S : ι → Finset β} {w : ι → ℝ}
    (hfeas : ∃ I : Finset ι, IsSetCover U S I) {c : ℝ}
    (hc : ∀ I : Finset ι, IsSetCover U S I → c ≤ ∑ i ∈ I, w i) : c ≤ setCoverOpt U S w :=
  le_sInf_image_of_nonempty _ _ hfeas hc

/-- Attainment of `setCoverOpt U S w` when feasible over finite `ι`. -/
theorem exists_isSetCover_sum_eq_setCoverOpt [Finite ι] {U : Finset β} {S : ι → Finset β}
    {w : ι → ℝ} (hfeas : ∃ I : Finset ι, IsSetCover U S I) :
    ∃ I : Finset ι, IsSetCover U S I ∧ ∑ i ∈ I, w i = setCoverOpt U S w :=
  sInf_image_mem_of_finite _ (Set.toFinite _) (fun I ↦ ∑ i ∈ I, w i) hfeas

/-- Optimal minimum weight for *Set Cover Knapsack with Target Value*. -/
noncomputable def setCoverKTVOpt (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I ∧ ∑ i ∈ I, w i = x}

/-- Every feasible `I` for `IsSetCoverKTVFeasible` has weight at least `setCoverKTVOpt`. -/
theorem setCoverKTVOpt_le [Finite ι] {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    {I : Finset ι} (hI : IsSetCoverKTVFeasible U S α d I) :
    setCoverKTVOpt U S w α d ≤ ∑ i ∈ I, w i :=
  sInf_image_le_of_finite _ (Set.toFinite _) (fun I ↦ ∑ i ∈ I, w i) hI

/-- Lower bound characterization for `setCoverKTVOpt` when feasible. -/
theorem le_setCoverKTVOpt {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I) {c : ℝ}
    (hc : ∀ I : Finset ι, IsSetCoverKTVFeasible U S α d I → c ≤ ∑ i ∈ I, w i) :
    c ≤ setCoverKTVOpt U S w α d :=
  le_sInf_image_of_nonempty _ _ hfeas hc

/-- Attainment of `setCoverKTVOpt` when feasible over finite `ι`. -/
theorem exists_isSetCoverKTVFeasible_sum_eq_setCoverKTVOpt [Finite ι] {U : Finset β}
    {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I) :
    ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I ∧ ∑ i ∈ I, w i = setCoverKTVOpt U S w α d :=
  sInf_image_mem_of_finite _ (Set.toFinite _) (fun I ↦ ∑ i ∈ I, w i) hfeas

/-- Nonnegativity of `setCoverKTVOpt` under nonnegative weights and feasibility. -/
theorem setCoverKTVOpt_nonneg {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ setCoverKTVOpt U S w α d :=
  le_setCoverKTVOpt hfeas fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ hw i

/-- Optimal maximum value for *Set Cover Knapsack with Budgeted Weight*. -/
noncomputable def setCoverKBWOpt (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (s : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ I : Finset ι, IsSetCoverKBWFeasible U S w s I ∧ ∑ i ∈ I, α i = x}

/-- Every feasible `I` for `IsSetCoverKBWFeasible` has value at most `setCoverKBWOpt`. -/
theorem le_setCoverKBWOpt [Finite ι] {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {s : ℝ}
    {I : Finset ι} (hI : IsSetCoverKBWFeasible U S w s I) :
    ∑ i ∈ I, α i ≤ setCoverKBWOpt U S w α s :=
  le_sSup_image_of_finite _ (Set.toFinite _) (fun I ↦ ∑ i ∈ I, α i) hI

/-- Upper bound characterization for `setCoverKBWOpt` when feasible. -/
theorem setCoverKBWOpt_le {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {s : ℝ}
    (hfeas : ∃ I : Finset ι, IsSetCoverKBWFeasible U S w s I) {c : ℝ}
    (hc : ∀ I : Finset ι, IsSetCoverKBWFeasible U S w s I → ∑ i ∈ I, α i ≤ c) :
    setCoverKBWOpt U S w α s ≤ c :=
  sSup_image_le_of_nonempty _ _ hfeas hc

/-- Attainment of `setCoverKBWOpt` when feasible over finite `ι`. -/
theorem exists_isSetCoverKBWFeasible_sum_eq_setCoverKBWOpt [Finite ι] {U : Finset β}
    {S : ι → Finset β} {w α : ι → ℝ} {s : ℝ}
    (hfeas : ∃ I : Finset ι, IsSetCoverKBWFeasible U S w s I) :
    ∃ I : Finset ι, IsSetCoverKBWFeasible U S w s I ∧ ∑ i ∈ I, α i = setCoverKBWOpt U S w α s :=
  sSup_image_mem_of_finite _ (Set.toFinite _) (fun I ↦ ∑ i ∈ I, α i) hfeas

/-- Nonnegativity of `setCoverKBWOpt` under nonnegative values and feasibility. -/
theorem setCoverKBWOpt_nonneg [Finite ι] {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ}
    {s : ℝ} (hfeas : ∃ I : Finset ι, IsSetCoverKBWFeasible U S w s I) (hα : ∀ i, 0 ≤ α i) :
    0 ≤ setCoverKBWOpt U S w α s :=
  let ⟨_, hI⟩ := hfeas; (Finset.sum_nonneg fun i _ ↦ hα i).trans (le_setCoverKBWOpt hI)

end SetCoverOptimization

section HittingSet

variable {ι β : Type*}

/-- A finite subset `J : Finset β` is a *hitting set* of `F : ι → Finset β` if
`J` meets every hyperedge `F i`. -/
@[expose] def IsHittingSet (F : ι → Finset β) (J : Finset β) : Prop :=
  ∀ i : ι, ∃ x ∈ F i, x ∈ J

/-- Characterization of `IsHittingSet`. -/
theorem isHittingSet_iff {F : ι → Finset β} {J : Finset β} :
    IsHittingSet F J ↔ ∀ i : ι, ∃ x ∈ F i, x ∈ J := Iff.rfl

/-- Intersection nonemptiness characterization of `IsHittingSet`. -/
theorem isHittingSet_iff_inter_nonempty [DecidableEq β] {F : ι → Finset β} {J : Finset β} :
    IsHittingSet F J ↔ ∀ i : ι, (F i ∩ J).Nonempty := by
  simp only [isHittingSet_iff, Finset.Nonempty, Finset.mem_inter]

/-- Hitting sets are upward-closed under subset inclusion. -/
theorem IsHittingSet.mono {F : ι → Finset β} {J J' : Finset β} (hJ : IsHittingSet F J)
    (hJJ' : J ⊆ J') : IsHittingSet F J' :=
  fun i ↦ let ⟨x, hxF, hxJ⟩ := hJ i; ⟨x, hxF, hJJ' hxJ⟩

/-- Reindexing hyperedges along an equivalence preserves `IsHittingSet`. -/
theorem isHittingSet_comp_equiv {ι' : Type*} (e : ι' ≃ ι) (F : ι → Finset β) (J : Finset β) :
    IsHittingSet (F ∘ e) J ↔ IsHittingSet F J :=
  ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- An indexed hyperedge family `F : ι → Finset β` has *bounded rank* `dMax` if every hyperedge
`F i` has cardinality at most `dMax`. -/
@[expose] def IsBoundedRankFamily (F : ι → Finset β) (dMax : ℕ) : Prop :=
  ∀ i : ι, (F i).card ≤ dMax

/-- Characterization of `IsBoundedRankFamily`. -/
theorem isBoundedRankFamily_iff {F : ι → Finset β} {dMax : ℕ} :
    IsBoundedRankFamily F dMax ↔ ∀ i : ι, (F i).card ≤ dMax := Iff.rfl

/-- Monotonicity of `IsBoundedRankFamily` in the rank bound `dMax`. -/
theorem IsBoundedRankFamily.mono {F : ι → Finset β} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hF : IsBoundedRankFamily F d₁) : IsBoundedRankFamily F d₂ := fun i ↦ (hF i).trans hd

end HittingSet

section HittingSetKnapsack

variable {ι β R : Type*} [AddCommMonoid R] [LE R]

/-- Feasibility predicate for *Hitting Set Knapsack with Target Value*. -/
@[expose] def IsHittingSetKTVFeasible (U : Finset β) (F : ι → Finset β) (α : β → R) (target : R)
    (J : Finset β) : Prop :=
  J ⊆ U ∧ IsHittingSet F J ∧ target ≤ ∑ j ∈ J, α j

/-- Characterization of `IsHittingSetKTVFeasible`. -/
theorem isHittingSetKTVFeasible_iff {U : Finset β} {F : ι → Finset β} {α : β → R} {target : R}
    {J : Finset β} :
    IsHittingSetKTVFeasible U F α target J ↔
      J ⊆ U ∧ IsHittingSet F J ∧ target ≤ ∑ j ∈ J, α j := Iff.rfl

/-- Feasibility predicate for *Hitting Set Knapsack with Budgeted Weight*. -/
@[expose] def IsHittingSetKBWFeasible (U : Finset β) (F : ι → Finset β) (w : β → R) (s : R)
    (J : Finset β) : Prop :=
  J ⊆ U ∧ IsHittingSet F J ∧ ∑ j ∈ J, w j ≤ s

/-- Characterization of `IsHittingSetKBWFeasible`. -/
theorem isHittingSetKBWFeasible_iff {U : Finset β} {F : ι → Finset β} {w : β → R} {s : R}
    {J : Finset β} :
    IsHittingSetKBWFeasible U F w s J ↔
      J ⊆ U ∧ IsHittingSet F J ∧ ∑ j ∈ J, w j ≤ s := Iff.rfl

end HittingSetKnapsack

section HittingSetOptimization

variable {ι β : Type*}

private lemma finite_subset_powerset {U : Finset β} (P : Finset β → Prop)
    (hP : ∀ J, P J → J ⊆ U) : {J : Finset β | P J}.Finite := by
  classical
  exact (U.powerset : Finset (Finset β)).finite_toSet.subset fun J hJ ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hP J hJ))

/-- Optimal minimum weight for *Hitting Set Knapsack with Target Value*. -/
noncomputable def hittingSetKTVOpt (U : Finset β) (F : ι → Finset β) (w α : β → ℝ)
    (target : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ J : Finset β, IsHittingSetKTVFeasible U F α target J ∧ ∑ j ∈ J, w j = x}

/-- Every feasible `J` for `IsHittingSetKTVFeasible` has weight at least `hittingSetKTVOpt`. -/
theorem hittingSetKTVOpt_le {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {target : ℝ}
    {J : Finset β} (hJ : IsHittingSetKTVFeasible U F α target J) :
    hittingSetKTVOpt U F w α target ≤ ∑ j ∈ J, w j :=
  sInf_image_le_of_finite _ (finite_subset_powerset _ fun _ h ↦ h.1) (fun J ↦ ∑ j ∈ J, w j) hJ

/-- Lower bound characterization for `hittingSetKTVOpt` when feasible. -/
theorem le_hittingSetKTVOpt {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {target : ℝ}
    (hfeas : ∃ J : Finset β, IsHittingSetKTVFeasible U F α target J) {c : ℝ}
    (hc : ∀ J : Finset β, IsHittingSetKTVFeasible U F α target J → c ≤ ∑ j ∈ J, w j) :
    c ≤ hittingSetKTVOpt U F w α target :=
  le_sInf_image_of_nonempty _ _ hfeas hc

/-- Attainment of `hittingSetKTVOpt` when feasible. -/
theorem exists_isHittingSetKTVFeasible_sum_eq_hittingSetKTVOpt {U : Finset β} {F : ι → Finset β}
    {w α : β → ℝ} {target : ℝ} (hfeas : ∃ J : Finset β, IsHittingSetKTVFeasible U F α target J) :
    ∃ J : Finset β,
      IsHittingSetKTVFeasible U F α target J ∧ ∑ j ∈ J, w j = hittingSetKTVOpt U F w α target :=
  sInf_image_mem_of_finite _ (finite_subset_powerset _ fun _ h ↦ h.1) (fun J ↦ ∑ j ∈ J, w j) hfeas

/-- Nonnegativity of `hittingSetKTVOpt` under nonnegative weights and feasibility. -/
theorem hittingSetKTVOpt_nonneg {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {target : ℝ}
    (hfeas : ∃ J : Finset β, IsHittingSetKTVFeasible U F α target J) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ hittingSetKTVOpt U F w α target :=
  le_hittingSetKTVOpt hfeas fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ hw j

/-- Optimal maximum value for *Hitting Set Knapsack with Budgeted Weight*. -/
noncomputable def hittingSetKBWOpt (U : Finset β) (F : ι → Finset β) (w α : β → ℝ) (s : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ J : Finset β, IsHittingSetKBWFeasible U F w s J ∧ ∑ j ∈ J, α j = x}

/-- Every feasible `J` for `IsHittingSetKBWFeasible` has value at most `hittingSetKBWOpt`. -/
theorem le_hittingSetKBWOpt {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {s : ℝ}
    {J : Finset β} (hJ : IsHittingSetKBWFeasible U F w s J) :
    ∑ j ∈ J, α j ≤ hittingSetKBWOpt U F w α s :=
  le_sSup_image_of_finite _ (finite_subset_powerset _ fun _ h ↦ h.1) (fun J ↦ ∑ j ∈ J, α j) hJ

/-- Upper bound characterization for `hittingSetKBWOpt` when feasible. -/
theorem hittingSetKBWOpt_le {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {s : ℝ}
    (hfeas : ∃ J : Finset β, IsHittingSetKBWFeasible U F w s J) {c : ℝ}
    (hc : ∀ J : Finset β, IsHittingSetKBWFeasible U F w s J → ∑ j ∈ J, α j ≤ c) :
    hittingSetKBWOpt U F w α s ≤ c :=
  sSup_image_le_of_nonempty _ _ hfeas hc

/-- Attainment of `hittingSetKBWOpt` when feasible. -/
theorem exists_isHittingSetKBWFeasible_sum_eq_hittingSetKBWOpt {U : Finset β} {F : ι → Finset β}
    {w α : β → ℝ} {s : ℝ} (hfeas : ∃ J : Finset β, IsHittingSetKBWFeasible U F w s J) :
    ∃ J : Finset β,
      IsHittingSetKBWFeasible U F w s J ∧ ∑ j ∈ J, α j = hittingSetKBWOpt U F w α s :=
  sSup_image_mem_of_finite _ (finite_subset_powerset _ fun _ h ↦ h.1) (fun J ↦ ∑ j ∈ J, α j) hfeas

/-- Nonnegativity of `hittingSetKBWOpt` under nonnegative values and feasibility. -/
theorem hittingSetKBWOpt_nonneg {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {s : ℝ}
    (hfeas : ∃ J : Finset β, IsHittingSetKBWFeasible U F w s J) (hα : ∀ j, 0 ≤ α j) :
    0 ≤ hittingSetKBWOpt U F w α s :=
  let ⟨_, hJ⟩ := hfeas; (Finset.sum_nonneg fun j _ ↦ hα j).trans (le_hittingSetKBWOpt hJ)

end HittingSetOptimization

section SetCoverHittingSetDuality

variable {ι β : Type*}

/-- The dual hyperedge family of a Set Cover instance `(U, S)`: each `e : U` maps to
`{i : ι | e.1 ∈ S i}`. -/
@[expose] def dualFamily [Fintype ι] [DecidableEq β] (U : Finset β) (S : ι → Finset β)
    (e : U) : Finset ι :=
  Finset.univ.filter fun i ↦ e.1 ∈ S i

/-- Membership characterization of `dualFamily`. -/
@[simp] theorem mem_dualFamily_iff [Fintype ι] [DecidableEq β] {U : Finset β}
    {S : ι → Finset β} {e : U} {i : ι} : i ∈ dualFamily U S e ↔ e.1 ∈ S i := by
  simp [dualFamily]

/-- **Set Cover / Hitting Set Duality**: `I` covers `U` relative to `S` if and only if `I` is a
hitting set of `dualFamily U S`. -/
theorem isSetCover_iff_dual_isHittingSet [Fintype ι] [DecidableEq β] (U : Finset β)
    (S : ι → Finset β) (I : Finset ι) :
    IsSetCover U S I ↔ IsHittingSet (dualFamily U S) I := by
  simp only [isSetCover_iff, isHittingSet_iff, mem_dualFamily_iff, Subtype.forall]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_comm

/-- Target-value feasibility duality between Set Cover Knapsack and Hitting Set Knapsack. -/
theorem isSetCoverKTVFeasible_iff_dual {R : Type*} [AddCommMonoid R] [LE R] [Fintype ι]
    [DecidableEq β] (U : Finset β) (S : ι → Finset β) (α : ι → R) (target : R) (I : Finset ι) :
    IsSetCoverKTVFeasible U S α target I ↔
      IsHittingSetKTVFeasible Finset.univ (dualFamily U S) α target I := by
  rw [isSetCoverKTVFeasible_iff, isHittingSetKTVFeasible_iff, isSetCover_iff_dual_isHittingSet]
  simp

/-- Budgeted-weight feasibility duality between Set Cover Knapsack and Hitting Set Knapsack. -/
theorem isSetCoverKBWFeasible_iff_dual {R : Type*} [AddCommMonoid R] [LE R] [Fintype ι]
    [DecidableEq β] (U : Finset β) (S : ι → Finset β) (w : ι → R) (s : R) (I : Finset ι) :
    IsSetCoverKBWFeasible U S w s I ↔
      IsHittingSetKBWFeasible Finset.univ (dualFamily U S) w s I := by
  rw [isSetCoverKBWFeasible_iff, isHittingSetKBWFeasible_iff, isSetCover_iff_dual_isHittingSet]
  simp

/-- Equality of target-value optimization values under Set Cover / Hitting Set duality. -/
theorem setCoverKTVOpt_eq_dual_hittingSetKTVOpt [Fintype ι] [DecidableEq β] (U : Finset β)
    (S : ι → Finset β) (w α : ι → ℝ) (target : ℝ) :
    setCoverKTVOpt U S w α target =
      hittingSetKTVOpt Finset.univ (dualFamily U S) w α target := by
  simp only [setCoverKTVOpt, hittingSetKTVOpt, isSetCoverKTVFeasible_iff_dual]

/-- Equality of budgeted-weight optimization values under Set Cover / Hitting Set duality. -/
theorem setCoverKBWOpt_eq_dual_hittingSetKBWOpt [Fintype ι] [DecidableEq β] (U : Finset β)
    (S : ι → Finset β) (w α : ι → ℝ) (s : ℝ) :
    setCoverKBWOpt U S w α s = hittingSetKBWOpt Finset.univ (dualFamily U S) w α s := by
  simp only [setCoverKBWOpt, hittingSetKBWOpt, isSetCoverKBWFeasible_iff_dual]

end SetCoverHittingSetDuality

section EdgeHyperedges

variable {V : Type*}

/-- The edge hyperedge family of a finite-edge simple graph `G`: each edge `e : G.edgeFinset`
maps to its two-element endpoint finset `(e : Sym2 V).toFinset`. -/
@[expose] def edgeFamily (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (e : G.edgeFinset) : Finset V := (e : Sym2 V).toFinset

/-- Membership characterization of `edgeFamily`. -/
@[simp] theorem mem_edgeFamily_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    {e : G.edgeFinset} {v : V} : v ∈ edgeFamily G e ↔ v ∈ (e : Sym2 V) := by
  simp [edgeFamily]

/-- Every hyperedge in `edgeFamily G` has cardinality `2`. -/
theorem card_edgeFamily (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (e : G.edgeFinset) : (edgeFamily G e).card = 2 := G.card_toFinset_mem_edgeFinset e

/-- The edge hyperedge family of `G` has bounded rank `2`. -/
theorem isBoundedRankFamily_edgeFamily (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] :
    IsBoundedRankFamily (edgeFamily G) 2 := fun e ↦ (card_edgeFamily G e).le

/-- **Vertex Cover = 2-Hitting Set**: `U : Finset V` is a vertex cover of `G` if and only if `U`
is a hitting set of `edgeFamily G`. -/
theorem isVertexCover_iff_isHittingSet_edges (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] (U : Finset V) :
    G.IsVertexCover (U : Set V) ↔ IsHittingSet (edgeFamily G) U := by
  rw [isHittingSet_iff]
  constructor
  · intro hU ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases hU (SimpleGraph.mem_edgeFinset.mp he) with hu | hv
      · exact ⟨u, (mem_edgeFamily_iff G).mpr (Sym2.mem_iff.mpr (Or.inl rfl)), hu⟩
      · exact ⟨v, (mem_edgeFamily_iff G).mpr (Sym2.mem_iff.mpr (Or.inr rfl)), hv⟩
  · intro hhit u v hadj
    obtain ⟨x, hx, hxU⟩ := hhit ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
    rcases Sym2.mem_iff.mp ((mem_edgeFamily_iff G).mp hx) with rfl | rfl
    · exact Or.inl hxU
    · exact Or.inr hxU

/-- Target-value feasibility equivalence between Vertex Cover Knapsack and 2-Hitting Set. -/
theorem isVCKTVFeasible_iff_isHittingSetKTVFeasible_edges {R : Type*} [AddCommMonoid R] [LE R]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (α : V → R)
    (target : R) (U : Finset V) :
    IsVCKTVFeasible G α target U ↔
      IsHittingSetKTVFeasible Finset.univ (edgeFamily G) α target U := by
  simp [isVCKTVFeasible_iff, isHittingSetKTVFeasible_iff, isVertexCover_iff_isHittingSet_edges]

/-- Budgeted-weight feasibility equivalence between Vertex Cover Knapsack and 2-Hitting Set. -/
theorem isVCKBWFeasible_iff_isHittingSetKBWFeasible_edges {R : Type*} [AddCommMonoid R] [LE R]
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (w : V → R)
    (s : R) (U : Finset V) :
    IsVCKBWFeasible G w s U ↔ IsHittingSetKBWFeasible Finset.univ (edgeFamily G) w s U := by
  simp [isVCKBWFeasible_iff, isHittingSetKBWFeasible_iff, isVertexCover_iff_isHittingSet_edges]

/-- Equality of target-value optima between Vertex Cover Knapsack and 2-Hitting Set. -/
theorem vcktvOpt_eq_hittingSetKTVOpt_edges [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] (w α : V → ℝ) (target : ℝ) :
    vcktvOpt G w α target = hittingSetKTVOpt Finset.univ (edgeFamily G) w α target := by
  simp only [vcktvOpt, hittingSetKTVOpt, isVCKTVFeasible_iff_isHittingSetKTVFeasible_edges]

/-- Equality of budgeted-weight optima between Vertex Cover Knapsack and 2-Hitting Set. -/
theorem vckbwOpt_eq_hittingSetKBWOpt_edges [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq V] (w α : V → ℝ) (s : ℝ) :
    vckbwOpt G w α s = hittingSetKBWOpt Finset.univ (edgeFamily G) w α s := by
  simp only [vckbwOpt, hittingSetKBWOpt, isVCKBWFeasible_iff_isHittingSetKBWFeasible_edges]

end EdgeHyperedges

/-! ### Section 4: Complexity Carriers, Binary/Unary Encodings, and Decision Languages -/

section ComplexityCarriers

/-- An instance of *Vertex Cover Knapsack*, backed by `Cslib.Complexity.Graph`. The weight and
value of a declared
vertex `v ∈ graph.vertices` are read at its first occurrence `graph.vertices.idxOf v` (default `0`).
-/
@[ext]
structure VCKnapsackInst where
  /-- The underlying graph. -/
  graph : Cslib.Complexity.Graph
  /-- Vertex weights aligned with `graph.vertices`. -/
  weights : List ℕ
  /-- Vertex values aligned with `graph.vertices`. -/
  values : List ℕ
  /-- Knapsack weight capacity `s`. -/
  size : ℕ
  /-- Knapsack target value `d`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Weight function of `I : VCKnapsackInst` on vertex labels `ℕ`, reading the first occurrence in
`I.graph.vertices`. -/
@[expose] def VCKnapsackInst.weightNat (I : VCKnapsackInst) (v : ℕ) : ℕ :=
  I.weights.getD (I.graph.vertices.idxOf v) 0

/-- Value function of `I : VCKnapsackInst` on vertex labels `ℕ`, reading the first occurrence in
`I.graph.vertices`. -/
@[expose] def VCKnapsackInst.valueNat (I : VCKnapsackInst) (v : ℕ) : ℕ :=
  I.values.getD (I.graph.vertices.idxOf v) 0

/-- Weight function of `I : VCKnapsackInst` on its declared vertex subtype. -/
@[expose] def VCKnapsackInst.weightOf (I : VCKnapsackInst) (v : {u // u ∈ I.graph.vertices}) : ℕ :=
  I.weightNat v.1

/-- Value function of `I : VCKnapsackInst` on its declared vertex subtype. -/
@[expose] def VCKnapsackInst.valueOf (I : VCKnapsackInst) (v : {u // u ∈ I.graph.vertices}) : ℕ :=
  I.valueNat v.1

/-- Lookup characterization of `VCKnapsackInst.weightNat`. -/
theorem VCKnapsackInst.weightNat_eq_getD (I : VCKnapsackInst) (v : ℕ) :
    I.weightNat v = I.weights.getD (I.graph.vertices.idxOf v) 0 :=
  rfl

/-- Lookup characterization of `VCKnapsackInst.valueNat`. -/
theorem VCKnapsackInst.valueNat_eq_getD (I : VCKnapsackInst) (v : ℕ) :
    I.valueNat v = I.values.getD (I.graph.vertices.idxOf v) 0 :=
  rfl

/-- Subtype weight equals the underlying vertex-label weight. -/
theorem VCKnapsackInst.weightOf_eq_weightNat (I : VCKnapsackInst)
    (v : {u // u ∈ I.graph.vertices}) :
    I.weightOf v = I.weightNat v.1 :=
  rfl

/-- Subtype value equals the underlying vertex-label value. -/
theorem VCKnapsackInst.valueOf_eq_valueNat (I : VCKnapsackInst)
    (v : {u // u ∈ I.graph.vertices}) :
    I.valueOf v = I.valueNat v.1 :=
  rfl

/-- Framed binary encoding of `VCKnapsackInst` (all numerical parameters in binary `encNat`). -/
enc_structure encVCKnapsack : VCKnapsackInst where
  graph : Cslib.Complexity.encGraph,
  weights : (encList encNat),
  values : (encList encNat),
  size : encNat,
  target : encNat

/-- Framed unary-numerical encoding of `VCKnapsackInst` (weights, values, `size`, and `target` in
unary `encUnary`, formalizing strong NP-completeness). -/
enc_structure encVCKnapsackUnary : VCKnapsackInst where
  graph : Cslib.Complexity.encGraph,
  weights : (encList encUnary),
  values : (encList encUnary),
  size : encUnary,
  target : encUnary

/-- An instance of *Vertex Cover Knapsack with Budget*. -/
@[ext]
structure VCKBudgetInst where
  /-- The underlying vertex cover knapsack instance. -/
  inst : VCKnapsackInst
  /-- Cardinality budget `k` on the vertex cover. -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `VCKBudgetInst`. -/
enc_structure encVCKBudget : VCKBudgetInst where
  inst : encVCKnapsack,
  budget : encNat

/-- Framed unary-numerical encoding of `VCKBudgetInst` (all numerical parameters, including
`budget`, in unary `encUnary`). -/
enc_structure encVCKBudgetUnary : VCKBudgetInst where
  inst : encVCKnapsackUnary,
  budget : encUnary

/-- The *Vertex Cover Knapsack* decision language. -/
@[expose] def VCKnapsack : Set VCKnapsackInst :=
  {I | ∃ U : Finset {v // v ∈ I.graph.vertices},
    IsVCKnapsackSol I.graph.induced I.weightOf I.valueOf I.size I.target U}

/-- The *Vertex Cover Knapsack with Budget* decision language. -/
@[expose] def VCKBudget : Set VCKBudgetInst :=
  {I | ∃ U : Finset {v // v ∈ I.inst.graph.vertices},
    IsVCKBudgetSol I.inst.graph.induced I.inst.weightOf I.inst.valueOf I.inst.size I.inst.target
      I.budget U}

/-- The *Minimum Vertex Cover Knapsack* decision language. -/
@[expose] def MinVCKnapsack : Set VCKnapsackInst :=
  {I | ∃ U : Finset {v // v ∈ I.graph.vertices},
    IsMinVCKSol I.graph.induced I.weightOf I.valueOf I.size I.target U}

/-- The *Minimal Vertex Cover Knapsack* decision language. -/
@[expose] def MinimalVCKnapsack : Set VCKnapsackInst :=
  {I | ∃ U : Finset {v // v ∈ I.graph.vertices},
    IsMinimalVCKSol I.graph.induced I.weightOf I.valueOf I.size I.target U}

/-- The *Minimal Vertex Cover Knapsack* decision language restricted to trees. -/
@[expose] def MinimalVCKnapsackTree : Set VCKnapsackInst :=
  {I | I.graph.induced.IsTree ∧ I ∈ MinimalVCKnapsack}

/-- Membership characterization of `MinimalVCKnapsackTree`. -/
theorem mem_MinimalVCKnapsackTree_iff {I : VCKnapsackInst} :
    I ∈ MinimalVCKnapsackTree ↔ I.graph.induced.IsTree ∧ I ∈ MinimalVCKnapsack :=
  Iff.rfl

/-- Subtype-free characterization of `VCKnapsack` via finite subsets of declared vertices. -/
theorem mem_VCKnapsack_iff {I : VCKnapsackInst} :
    I ∈ VCKnapsack ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.graph.vertices) ∧
        (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
          I.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        ∑ v ∈ S, I.weightNat v ≤ I.size ∧ I.target ≤ ∑ v ∈ S, I.valueNat v := by
  constructor
  · rintro ⟨U, hUcov, hUw, hUv⟩
    refine ⟨U.map (.subtype _),
      fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv; exact u.2,
      fun u hu v hv huv ↦
        (@hUcov ⟨u, hu⟩ ⟨v, hv⟩ huv).imp (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _),
      by simpa [VCKnapsackInst.weightOf] using hUw,
      by simpa [VCKnapsackInst.valueOf] using hUv⟩
  · rintro ⟨S, hSV, hScov, hSw, hSv⟩
    have hmap : (S.subtype (· ∈ I.graph.vertices)).map (.subtype _) = S :=
      (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
    refine ⟨S.subtype (· ∈ I.graph.vertices), fun u v huv ↦ ?_, ?_, ?_⟩
    · simpa [Finset.mem_subtype] using hScov u.1 u.2 v.1 v.2 huv
    · have := Finset.sum_map (S.subtype (· ∈ I.graph.vertices)) (.subtype _) I.weightNat
      rw [hmap] at this; simpa [VCKnapsackInst.weightOf, this] using hSw
    · have := Finset.sum_map (S.subtype (· ∈ I.graph.vertices)) (.subtype _) I.valueNat
      rw [hmap] at this; simpa [VCKnapsackInst.valueOf, this] using hSv

/-- Subtype-free characterization of `VCKBudget`. -/
theorem mem_VCKBudget_iff {I : VCKBudgetInst} :
    I ∈ VCKBudget ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.inst.graph.vertices) ∧
        (∀ u ∈ I.inst.graph.vertices, ∀ v ∈ I.inst.graph.vertices,
          I.inst.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ I.budget ∧
        ∑ v ∈ S, I.inst.weightNat v ≤ I.inst.size ∧ I.inst.target ≤ ∑ v ∈ S, I.inst.valueNat v := by
  constructor
  · rintro ⟨U, hUcov, hUcard, hUw, hUv⟩
    refine ⟨U.map (.subtype _),
      fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv; exact u.2,
      fun u hu v hv huv ↦
        (@hUcov ⟨u, hu⟩ ⟨v, hv⟩ huv).imp (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _),
      by simpa using hUcard,
      by simpa [VCKnapsackInst.weightOf] using hUw,
      by simpa [VCKnapsackInst.valueOf] using hUv⟩
  · rintro ⟨S, hSV, hScov, hScard, hSw, hSv⟩
    have hmap : (S.subtype (· ∈ I.inst.graph.vertices)).map (.subtype _) = S :=
      (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
    refine ⟨S.subtype (· ∈ I.inst.graph.vertices), fun u v huv ↦ ?_, ?_, ?_, ?_⟩
    · simpa [Finset.mem_subtype] using hScov u.1 u.2 v.1 v.2 huv
    · rw [← Finset.card_map (.subtype _), hmap]; exact hScard
    · have := Finset.sum_map (S.subtype (· ∈ I.inst.graph.vertices)) (.subtype _) I.inst.weightNat
      rw [hmap] at this; simpa [VCKnapsackInst.weightOf, this] using hSw
    · have := Finset.sum_map (S.subtype (· ∈ I.inst.graph.vertices)) (.subtype _) I.inst.valueNat
      rw [hmap] at this; simpa [VCKnapsackInst.valueOf, this] using hSv

/-- Subtype-free private-neighbor characterization of `MinimalVCKnapsack`. -/
theorem mem_MinimalVCKnapsack_iff {I : VCKnapsackInst} :
    I ∈ MinimalVCKnapsack ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.graph.vertices) ∧
        (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
          I.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        (∀ u ∈ S, ∃ v ∈ I.graph.vertices, I.graph.toSimpleGraph.Adj u v ∧ v ∉ S) ∧
        ∑ v ∈ S, I.weightNat v ≤ I.size ∧ I.target ≤ ∑ v ∈ S, I.valueNat v := by
  constructor
  · rintro ⟨U, hUmin, hUw, hUv⟩
    obtain ⟨hUcov, hUpriv⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hUmin
    refine ⟨U.map (.subtype _),
      fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv; exact u.2,
      fun u hu v hv huv ↦
        (@hUcov ⟨u, hu⟩ ⟨v, hv⟩ huv).imp (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _),
      fun u hu ↦ ?_,
      by simpa [VCKnapsackInst.weightOf] using hUw,
      by simpa [VCKnapsackInst.valueOf] using hUv⟩
    obtain ⟨u', hu'U, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨v', huv', hv'U⟩ := hUpriv u' hu'U
    exact ⟨v'.1, v'.2, huv', fun hv'm ↦ hv'U (by
      obtain ⟨w, hw, hweq⟩ := Finset.mem_map.mp hv'm; exact Subtype.ext hweq ▸ hw)⟩
  · rintro ⟨S, hSV, hScov, hSpriv, hSw, hSv⟩
    have hmap : (S.subtype (· ∈ I.graph.vertices)).map (.subtype _) = S :=
      (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
    refine ⟨S.subtype (· ∈ I.graph.vertices), ?_, ?_, ?_⟩
    · rw [isMinimalVertexCover_iff_exists_adj_notMem]
      refine ⟨fun u v huv ↦ by simpa [Finset.mem_subtype] using hScov u.1 u.2 v.1 v.2 huv,
        fun u hu ↦ ?_⟩
      obtain ⟨v, hvV, huv, hvS⟩ := hSpriv u.1 (by simpa [Finset.mem_subtype] using hu)
      exact ⟨⟨v, hvV⟩, huv, by simpa [Finset.mem_subtype] using hvS⟩
    · have := Finset.sum_map (S.subtype (· ∈ I.graph.vertices)) (.subtype _) I.weightNat
      rw [hmap] at this; simpa [VCKnapsackInst.weightOf, this] using hSw
    · have := Finset.sum_map (S.subtype (· ∈ I.graph.vertices)) (.subtype _) I.valueNat
      rw [hmap] at this; simpa [VCKnapsackInst.valueOf, this] using hSv

/-- Every minimum vertex cover knapsack instance belongs to `MinimalVCKnapsack`. -/
theorem minVCKnapsack_subset_minimalVCKnapsack : MinVCKnapsack ⊆ MinimalVCKnapsack :=
  fun _ ⟨U, hU⟩ ↦ ⟨U, hU.isMinimalVCKSol⟩

/-- Every minimal vertex cover knapsack instance belongs to `VCKnapsack`. -/
theorem minimalVCKnapsack_subset_vcknapsack : MinimalVCKnapsack ⊆ VCKnapsack :=
  fun _ ⟨U, hU⟩ ↦ ⟨U, hU.isVCKnapsackSol⟩

/-- Every tree minimal vertex cover knapsack instance belongs to `MinimalVCKnapsack`. -/
theorem minimalVCKnapsackTree_subset_minimalVCKnapsack :
    MinimalVCKnapsackTree ⊆ MinimalVCKnapsack := fun _ hI ↦ hI.2

/-- Every budgeted vertex cover knapsack instance has underlying instance in `VCKnapsack`. -/
theorem vckbudget_mem_vcknapsack {I : VCKBudgetInst} (hI : I ∈ VCKBudget) : I.inst ∈ VCKnapsack :=
  let ⟨U, hU⟩ := hI; ⟨U, hU.isVCKnapsackSol⟩

end ComplexityCarriers

/-! ### Section 5: Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma not_isVertexCover_empty_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : ¬ G.IsVertexCover (∅ : Set V) :=
  fun h ↦ by rcases h huv with hmem | hmem <;> simp at hmem

private lemma pathGraph_three_vc_card_le_one_eq {U : Finset (Fin 3)}
    (hU : (SimpleGraph.pathGraph 3).IsVertexCover (U : Set (Fin 3))) (hcard : U.card ≤ 1) :
    U = {1} := by
  have h1 : (1 : Fin 3) ∈ U := by
    by_contra h1not
    have h0 : (0 : Fin 3) ∈ U :=
      (hU (by simp [SimpleGraph.pathGraph_adj] : (SimpleGraph.pathGraph 3).Adj 0 1)).resolve_right
        h1not
    have h2 : (2 : Fin 3) ∈ U :=
      (hU (by simp [SimpleGraph.pathGraph_adj] : (SimpleGraph.pathGraph 3).Adj 1 2)).resolve_left
        h1not
    have h2le : 2 ≤ U.card := by
      simpa using Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h2⟩)
    omega
  have hsing : ({1} : Finset (Fin 3)).card = U.card := by
    have h1le := Finset.card_le_card (Finset.singleton_subset_iff.mpr h1)
    simp only [Finset.card_singleton] at h1le ⊢
    omega
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h1) hsing.ge).symm

/-- On $K_2 = \top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,2)$, `{0, 1}` is a vertex cover that is
not minimal. -/
theorem isVertexCover_and_not_isMinimalVertexCover_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsVertexCover ({0, 1} : Finset (Fin 2)) ∧
      ¬ IsMinimalVertexCover (⊤ : SimpleGraph (Fin 2)) ({0, 1} : Finset (Fin 2)) := by
  refine ⟨fun u v _ ↦ by fin_cases u <;> simp, ?_⟩
  rw [isMinimalVertexCover_iff_exists_adj_notMem]
  rintro ⟨_, hpriv⟩
  obtain ⟨w, _, hw⟩ := hpriv 0 (by simp)
  exact hw (by fin_cases w <;> simp)

/-- On $K_2 = \top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,2)$, `{0}` is a minimum vertex cover. -/
theorem isMinVertexCover_top_fin_two :
    IsMinVertexCover (⊤ : SimpleGraph (Fin 2)) ({0} : Finset (Fin 2)) := by
  rw [isMinVertexCover_iff_forall_card_le]
  refine ⟨fun u v huv ↦ ?_, fun D hD ↦ ?_⟩
  · fin_cases u <;> fin_cases v
    · exact (huv.ne rfl).elim
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact (huv.ne rfl).elim
  · by_contra hlt; simp only [Finset.card_singleton, not_le] at hlt
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega); subst hD0
    exact not_isVertexCover_empty_of_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
      (Finset.coe_empty ▸ hD)

/-- On $P_3 = \mathrm{pathGraph}\,3$, `{0, 1}` is a vertex cover that is not minimal. -/
theorem isVertexCover_and_not_isMinimalVertexCover_pathGraph_three :
    (SimpleGraph.pathGraph 3).IsVertexCover ({0, 1} : Finset (Fin 3)) ∧
      ¬ IsMinimalVertexCover (SimpleGraph.pathGraph 3) ({0, 1} : Finset (Fin 3)) := by
  refine ⟨fun u v huv ↦ ?_, ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]
  · rw [isMinimalVertexCover_iff_exists_adj_notMem]
    rintro ⟨_, hpriv⟩
    obtain ⟨w, h0w, hw⟩ := hpriv 0 (by simp)
    fin_cases w <;> simp_all [SimpleGraph.pathGraph_adj]

/-- On $P_3 = \mathrm{pathGraph}\,3$, `{0, 2}` is a minimal vertex cover that is not minimum. -/
theorem isMinimalVertexCover_and_not_isMinVertexCover_pathGraph_three :
    IsMinimalVertexCover (SimpleGraph.pathGraph 3) ({0, 2} : Finset (Fin 3)) ∧
      ¬ IsMinVertexCover (SimpleGraph.pathGraph 3) ({0, 2} : Finset (Fin 3)) := by
  refine ⟨?_, ?_⟩
  · rw [isMinimalVertexCover_iff_exists_adj_notMem]
    refine ⟨fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj],
      fun v hv ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> exact ⟨1, by simp [SimpleGraph.pathGraph_adj], by simp⟩
  · rw [isMinVertexCover_iff_forall_card_le]
    rintro ⟨_, hle⟩
    have h1cov : (SimpleGraph.pathGraph 3).IsVertexCover ({1} : Finset (Fin 3)) := fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]
    have hcard := hle {1} h1cov
    simp at hcard

/-- On $P_3 = \mathrm{pathGraph}\,3$, `{1}` is a minimum vertex cover. -/
theorem isMinVertexCover_pathGraph_three :
    IsMinVertexCover (SimpleGraph.pathGraph 3) ({1} : Finset (Fin 3)) := by
  rw [isMinVertexCover_iff_forall_card_le]
  refine ⟨fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj],
    fun D hD ↦ ?_⟩
  by_contra hlt; simp only [Finset.card_singleton, not_le] at hlt
  have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega); subst hD0
  exact not_isVertexCover_empty_of_adj
    (by simp [SimpleGraph.pathGraph_adj] : (SimpleGraph.pathGraph 3).Adj 0 1)
    (Finset.coe_empty ▸ hD)

/-- Strict separation of `IsMinVertexCover`, `IsMinimalVertexCover`, and `IsVertexCover` on
`pathGraph 3`. -/
theorem exists_strict_vertexCover_separation_fin_three :
    ∃ (G : SimpleGraph (Fin 3)) (C₁ C₂ C₃ : Finset (Fin 3)),
      G.IsTree ∧ IsMinVertexCover G (C₁ : Set (Fin 3)) ∧
      IsMinimalVertexCover G (C₂ : Set (Fin 3)) ∧ ¬ IsMinVertexCover G (C₂ : Set (Fin 3)) ∧
      G.IsVertexCover (C₃ : Set (Fin 3)) ∧ ¬ IsMinimalVertexCover G (C₃ : Set (Fin 3)) :=
  ⟨SimpleGraph.pathGraph 3, {1}, {0, 2}, {0, 1}, SimpleGraph.isTree_pathGraph.mpr (by decide),
    isMinVertexCover_pathGraph_three,
    isMinimalVertexCover_and_not_isMinVertexCover_pathGraph_three.1,
    isMinimalVertexCover_and_not_isMinVertexCover_pathGraph_three.2,
    isVertexCover_and_not_isMinimalVertexCover_pathGraph_three.1,
    isVertexCover_and_not_isMinimalVertexCover_pathGraph_three.2⟩

/-- Concrete positive `VCKnapsackInst` on the 3-vertex path graph `{0-1-2}` admitting minimal
vertex cover `{0, 2}` of weight `2 ≤ 2` and value `4 ≥ 4`, while `{1}` fails both constraints. -/
@[expose] def yesWitnessVCKnapsackInst : VCKnapsackInst where
  graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  weights := [1, 3, 1]
  values := [2, 1, 2]
  size := 2
  target := 4

/-- Concrete negative `VCKnapsackInst` on the 3-vertex path graph where every vertex cover has
weight at least `2 > 1 = size`. -/
@[expose] def noWitnessVCKnapsackInst : VCKnapsackInst where
  graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  weights := [2, 2, 2]
  values := [1, 1, 1]
  size := 1
  target := 1

/-- Concrete positive `VCKnapsackInst` on the 3-vertex path graph admitting minimum vertex cover
`{1}` of weight `2 ≤ 2` and value `3 ≥ 3`. -/
@[expose] def yesWitnessMinVCKnapsackInst : VCKnapsackInst where
  graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  weights := [1, 2, 1]
  values := [1, 3, 1]
  size := 2
  target := 3

private lemma adj_path3_inst {G : Cslib.Complexity.Graph} (hG : G = ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩)
    {u v : ℕ} :
    G.toSimpleGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) := by
  subst hG
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

/-- `yesWitnessVCKnapsackInst` belongs to `MinimalVCKnapsack` and `VCKnapsack`, and separates
`MinimalVCKnapsack` from `MinVCKnapsack`. -/
theorem yesWitnessVCKnapsackInst_separation :
    yesWitnessVCKnapsackInst ∈ MinimalVCKnapsack ∧
      yesWitnessVCKnapsackInst ∈ VCKnapsack ∧
      yesWitnessVCKnapsackInst ∉ MinVCKnapsack := by
  have hmem : yesWitnessVCKnapsackInst ∈ MinimalVCKnapsack := by
    rw [mem_MinimalVCKnapsack_iff]
    refine ⟨{0, 2}, fun v hv ↦ by simp [yesWitnessVCKnapsackInst] at hv ⊢; omega,
      fun u _ v _ huv ↦ ?_, fun u hu ↦ ?_, ?_, ?_⟩
    · rw [adj_path3_inst (show yesWitnessVCKnapsackInst.graph = _ from rfl)] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨1, by simp [yesWitnessVCKnapsackInst],
          (adj_path3_inst (show yesWitnessVCKnapsackInst.graph = _ from rfl)).2
            (Or.inl ⟨rfl, rfl⟩), by decide⟩
      · exact ⟨1, by simp [yesWitnessVCKnapsackInst],
          (adj_path3_inst (show yesWitnessVCKnapsackInst.graph = _ from rfl)).2
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), by decide⟩
    · rw [Finset.sum_pair (by decide)]
      simp [yesWitnessVCKnapsackInst, VCKnapsackInst.weightNat]
    · rw [Finset.sum_pair (by decide)]
      simp [yesWitnessVCKnapsackInst, VCKnapsackInst.valueNat]
  refine ⟨hmem, minimalVCKnapsack_subset_vcknapsack hmem, ?_⟩
  rintro ⟨U, hUmin, hUw, _⟩
  let f : {v // v ∈ yesWitnessVCKnapsackInst.graph.vertices} ≃ Fin 3 :=
    { toFun := fun v ↦ ⟨v.1, by
        have hv := v.2
        simp only [yesWitnessVCKnapsackInst, List.mem_cons, List.not_mem_nil, or_false] at hv
        omega⟩
      invFun := fun i ↦ ⟨i.1, by fin_cases i <;> simp [yesWitnessVCKnapsackInst]⟩
      left_inv := fun v ↦ Subtype.ext rfl
      right_inv := fun i ↦ Fin.ext rfl }
  have hcov3 : (SimpleGraph.pathGraph 3).IsVertexCover ((U.map f.toEmbedding) : Set (Fin 3)) := by
    intro a b hab
    have hfb : yesWitnessVCKnapsackInst.graph.induced.Adj (f.symm a) (f.symm b) := by
      change yesWitnessVCKnapsackInst.graph.toSimpleGraph.Adj (f.symm a).1 (f.symm b).1
      rw [adj_path3_inst (show yesWitnessVCKnapsackInst.graph = _ from rfl)]
      fin_cases a <;> fin_cases b <;> simp_all [f, SimpleGraph.pathGraph_adj]
    rcases hUmin.isVertexCover hfb with ha | hb
    · exact Or.inl (by simpa using Finset.mem_map_of_mem f.toEmbedding ha)
    · exact Or.inr (by simpa using Finset.mem_map_of_mem f.toEmbedding hb)
  have h1cov : yesWitnessVCKnapsackInst.graph.induced.IsVertexCover
      (({⟨1, by simp [yesWitnessVCKnapsackInst]⟩} :
        Finset {v // v ∈ yesWitnessVCKnapsackInst.graph.vertices}) : Set _) := by
    intro u v huv
    change yesWitnessVCKnapsackInst.graph.toSimpleGraph.Adj u.1 v.1 at huv
    rw [adj_path3_inst (show yesWitnessVCKnapsackInst.graph = _ from rfl)] at huv
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      [exact Or.inr (by simpa using Subtype.ext hv); exact Or.inl (by simpa using Subtype.ext hu);
       exact Or.inl (by simpa using Subtype.ext hu); exact Or.inr (by simpa using Subtype.ext hv)]
  have hcard1 : (U.map f.toEmbedding).card ≤ 1 := by
    rw [Finset.card_map]
    exact (isMinVertexCover_iff_forall_card_le.mp hUmin).2 _ h1cov
  have hUmap : U.map f.toEmbedding = {1} := pathGraph_three_vc_card_le_one_eq hcov3 hcard1
  have h1U : (⟨1, by simp [yesWitnessVCKnapsackInst]⟩ :
      {v // v ∈ yesWitnessVCKnapsackInst.graph.vertices}) ∈ U := by
    have : (1 : Fin 3) ∈ U.map f.toEmbedding := by rw [hUmap]; simp
    obtain ⟨u, huU, hfu⟩ := Finset.mem_map.1 this
    have hu1 : u = ⟨1, by simp [yesWitnessVCKnapsackInst]⟩ :=
      Subtype.ext (congrArg Fin.val hfu)
    exact hu1 ▸ huU
  have hle3 : 3 ≤ ∑ u ∈ U, yesWitnessVCKnapsackInst.weightOf u := by
    simpa [VCKnapsackInst.weightOf, VCKnapsackInst.weightNat, yesWitnessVCKnapsackInst] using
      Finset.single_le_sum (f := yesWitnessVCKnapsackInst.weightOf) (fun _ _ ↦ Nat.zero_le _) h1U
  have hs2 : yesWitnessVCKnapsackInst.size = 2 := rfl
  omega

/-- `noWitnessVCKnapsackInst` does not belong to `VCKnapsack` or any stricter variant. -/
theorem noWitnessVCKnapsackInst_not_mem_all :
    noWitnessVCKnapsackInst ∉ VCKnapsack ∧
      noWitnessVCKnapsackInst ∉ MinimalVCKnapsack ∧
      noWitnessVCKnapsackInst ∉ MinVCKnapsack ∧
      (⟨noWitnessVCKnapsackInst, 3⟩ : VCKBudgetInst) ∉ VCKBudget := by
  have hnot : noWitnessVCKnapsackInst ∉ VCKnapsack := by
    rw [mem_VCKnapsack_iff]
    rintro ⟨S, hSV, hScov, hSw, _⟩
    have hadj : noWitnessVCKnapsackInst.graph.toSimpleGraph.Adj 0 1 :=
      (adj_path3_inst (show noWitnessVCKnapsackInst.graph = _ from rfl)).2 (Or.inl ⟨rfl, rfl⟩)
    have h01 : 0 ∈ S ∨ 1 ∈ S :=
      hScov 0 (by simp [noWitnessVCKnapsackInst]) 1 (by simp [noWitnessVCKnapsackInst]) hadj
    have hge : 2 ≤ ∑ v ∈ S, noWitnessVCKnapsackInst.weightNat v := by
      rcases h01 with h0 | h1
      · simpa [noWitnessVCKnapsackInst, VCKnapsackInst.weightNat] using
          Finset.single_le_sum (f := noWitnessVCKnapsackInst.weightNat) (fun _ _ ↦ Nat.zero_le _) h0
      · simpa [noWitnessVCKnapsackInst, VCKnapsackInst.weightNat] using
          Finset.single_le_sum (f := noWitnessVCKnapsackInst.weightNat) (fun _ _ ↦ Nat.zero_le _) h1
    have hs1 : noWitnessVCKnapsackInst.size = 1 := rfl
    omega
  refine ⟨hnot, fun h ↦ hnot (minimalVCKnapsack_subset_vcknapsack h),
    fun h ↦ hnot (minimalVCKnapsack_subset_vcknapsack (minVCKnapsack_subset_minimalVCKnapsack h)),
    fun h ↦ hnot (vckbudget_mem_vcknapsack h)⟩

/-- Positive and negative non-vacuity witnesses for `IsSetCoverKTVFeasible` and
`IsSetCoverKBWFeasible` on `Fin 3`. -/
theorem exists_isSetCoverKTVFeasible_and_not_fin_three :
    let U : Finset (Fin 3) := Finset.univ
    let S : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let w : Fin 3 → ℝ := ![3, 2, 1]
    let α : Fin 3 → ℝ := ![1, 2, 2]
    IsSetCoverKTVFeasible U S α 3 {1, 2} ∧ ¬ IsSetCoverKTVFeasible U S α 3 {0} ∧
      IsSetCoverKBWFeasible U S w 3 {1, 2} ∧ ¬ IsSetCoverKBWFeasible U S w 2 {1, 2} := by
  intro U S w α
  have hcov : IsSetCover U S {1, 2} := fun e _ ↦ by
    fin_cases e <;> [exact ⟨2, by simp, by simp [S]⟩; exact ⟨1, by simp, by simp [S]⟩;
      exact ⟨1, by simp, by simp [S]⟩]
  refine ⟨⟨hcov, ?_⟩, ?_, ⟨hcov, ?_⟩, ?_⟩
  · rw [Finset.sum_pair (by decide)]; norm_num [α]
  · intro h; obtain ⟨i, hi, hei⟩ := h.1 (2 : Fin 3) (Finset.mem_univ _)
    rw [Finset.mem_singleton.mp hi] at hei; simp [S] at hei
  · rw [Finset.sum_pair (by decide)]; norm_num [w]
  · intro h; have hw := h.2; rw [Finset.sum_pair (by decide)] at hw; norm_num [w] at hw

/-- Positive and negative non-vacuity witnesses for `IsHittingSetKTVFeasible`,
`IsHittingSetKBWFeasible`, and `IsBoundedRankFamily` on `Fin 3`. -/
theorem exists_isHittingSetKTVFeasible_and_not_fin_three :
    let U : Finset (Fin 3) := Finset.univ
    let F : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
    let w : Fin 3 → ℝ := ![1, 3, 1]
    let α : Fin 3 → ℝ := ![2, 1, 2]
    IsBoundedRankFamily F 2 ∧ IsHittingSetKTVFeasible U F α 3 {0, 2} ∧
      ¬ IsHittingSetKTVFeasible U F α 3 {0} ∧ ¬ IsHittingSetKTVFeasible U F α 3 {1} ∧
      IsHittingSetKBWFeasible U F w 2 {0, 2} := by
  intro U F w α
  have hhit02 : IsHittingSet F {0, 2} := fun i ↦ by
    fin_cases i <;> [exact ⟨0, by simp [F], by simp⟩; exact ⟨2, by simp [F], by simp⟩]
  refine ⟨fun i ↦ by fin_cases i <;> decide, ⟨Finset.subset_univ _, hhit02, ?_⟩, ?_, ?_,
      ⟨Finset.subset_univ _, hhit02, ?_⟩⟩
  · rw [Finset.sum_pair (by decide)]; norm_num [α]
  · intro h; obtain ⟨x, hxF, hx0⟩ := h.2.1 1
    rw [Finset.mem_singleton.mp hx0] at hxF; simp [F] at hxF
  · intro h; have hv := h.2.2; norm_num [α] at hv
  · rw [Finset.sum_pair (by decide)]; norm_num [w]

end Witnesses

end Papers.arxiv_2406_01057
