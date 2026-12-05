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

public import PaperLib.Optimization.LinearProgramming.StrictComplementarity
public import TauCeti.Combinatorics.Network.MinimumCut.Poset
public import TauCeti.Combinatorics.Network.ShortestAugmentation
import Mathlib.Tactic.Ring

/-!
# Flow-Cut Duality, Strict Complementarity, and Edge Classification

This module formalizes Sections 1 and 2 of Tianhang Lu, "Note about network decomposition by
maximum flow" (`arXiv:2410.15718v1`), on directed networks represented by an explicit arrow family
`Q : V → V → Type*` with capacities `cap : Assignment Q K` and terminals `s, t : V`:

* Cut edge sets `outCutEdges` ($\delta^+(S)$) and `inCutEdges` ($\delta^-(S)$), endpoint sets
  `edgeEndpoints` ($\alpha(e)$), minimum `s`–`t` cut predicates `IsMinStCut` and `minStCutSides`,
  and the Max-Flow Min-Cut Theorem on `Flow cap s t` (Section 1, Theorem 1.1).
* Goldman–Tucker strict complementarity (Theorem 2.1) for linear programs in
  inequality form (`IsMaxIneqPrimalFeasible`, `IsMaxIneqPrimalOptimal`, `IsMinIneqDualFeasible`,
  `IsMinIneqDualOptimal`, `optimalPrimalPosSet`, `optimalDualStrictSet`,
  `optimalPrimalSlackSet`, `optimalDualPosSet`, `strict_complementarity_maxIneq`,
  `exists_strictlyComplementary_maxIneq_pair`), proved from
  `PaperLib.Optimization.LinearProgramming.StrictComplementarity`.
* Dual linear programs (2.1) (`IsReducedMinCutDualFeasible`) and (2.2)
  (`IsMinCutDualFeasible`, `minCutDualObj`, `IsMinCutDualOptimal`), with exact duality-gap,
  weak-duality, complementary-slackness, and strong-duality characterizations.
* Edge classification (Definition 2.2) into essential edges `A` (`IsEssentialEdge` /
  `essentialEdges`), dummy edges (`IsDummyEdge` / `dummyEdges`), dummy I edges `C` (`IsDummyIEdge` /
  `dummyIEdges`), and dummy II edges `R` (`IsDummyIIEdge` / `dummyIIEdges`), proved via the
  midpoint of maximum flows over a linearly ordered field to cover `E` and partition `E` when
  capacities are strictly positive.

## Main declarations

* `Papers.arxiv_2410_15718.NetworkEdge`, `Papers.arxiv_2410_15718.edgeEndpoints`,
  `Papers.arxiv_2410_15718.outCutEdges`, `Papers.arxiv_2410_15718.inCutEdges`,
  `Papers.arxiv_2410_15718.IsMinStCut`, `Papers.arxiv_2410_15718.minStCutSides`
* `Papers.arxiv_2410_15718.flow_val_eq_arrowSum_source`,
  `Papers.arxiv_2410_15718.flow_val_eq_pairMinimumValue`,
  `Papers.arxiv_2410_15718.exists_isMaximum_and_isMinimum_val_eq_arrowSum`
* `Papers.arxiv_2410_15718.IsMaxIneqPrimalFeasible`,
  `Papers.arxiv_2410_15718.IsMaxIneqPrimalOptimal`,
  `Papers.arxiv_2410_15718.IsMinIneqDualFeasible`,
  `Papers.arxiv_2410_15718.IsMinIneqDualOptimal`,
  `Papers.arxiv_2410_15718.optimalPrimalPosSet`,
  `Papers.arxiv_2410_15718.optimalDualStrictSet`,
  `Papers.arxiv_2410_15718.optimalPrimalSlackSet`,
  `Papers.arxiv_2410_15718.optimalDualPosSet`,
  `Papers.arxiv_2410_15718.strict_complementarity_maxIneq`,
  `Papers.arxiv_2410_15718.exists_strictlyComplementary_maxIneq_pair`
* `Papers.arxiv_2410_15718.IsMinCutDualFeasible`,
  `Papers.arxiv_2410_15718.IsReducedMinCutDualFeasible`,
  `Papers.arxiv_2410_15718.minCutDualObj`, `Papers.arxiv_2410_15718.IsMinCutDualOptimal`,
  `Papers.arxiv_2410_15718.minCutDualObj_sub_val`,
  `Papers.arxiv_2410_15718.flow_val_le_minCutDualObj`,
  `Papers.arxiv_2410_15718.minCutDualObj_eq_val_iff`,
  `Papers.arxiv_2410_15718.exists_isMinCutDualOptimal`
* `Papers.arxiv_2410_15718.IsEssentialEdge`, `Papers.arxiv_2410_15718.IsDummyEdge`,
  `Papers.arxiv_2410_15718.IsDummyIEdge`, `Papers.arxiv_2410_15718.IsDummyIIEdge`,
  `Papers.arxiv_2410_15718.essentialEdges`, `Papers.arxiv_2410_15718.dummyEdges`,
  `Papers.arxiv_2410_15718.dummyIEdges`, `Papers.arxiv_2410_15718.dummyIIEdges`,
  `Papers.arxiv_2410_15718.flowMidpoint`,
  `Papers.arxiv_2410_15718.essentialEdges_union_dummyIEdges_union_dummyIIEdges`

## Source correspondence

Tianhang Lu, "Note about network decomposition by maximum flow", `arXiv:2410.15718v1`:
* Section 1 (lines 70–111): `NetworkEdge`, `outCutEdges`, `inCutEdges`,
  `IsMinStCut`, `minStCutSides`, `flow_val_eq_arrowSum_source`, `flow_val_eq_pairMinimumValue`,
  `exists_isMaximum_and_isMinimum_val_eq_arrowSum`.
* Theorem 2.1 (lines 144–151) and optimal partitions `(N₁, N₂)`, `(M₁, M₂)`
  (lines 153–170): `IsMaxIneqPrimalFeasible`, `IsMaxIneqPrimalOptimal`, `IsMinIneqDualFeasible`,
  `IsMinIneqDualOptimal`, `optimalPrimalPosSet`, `optimalDualStrictSet`,
  `optimalPrimalSlackSet`, `optimalDualPosSet`, `strict_complementarity_maxIneq`,
  `exists_strictlyComplementary_maxIneq_pair`.
* Dual LPs (2.1) and (2.2) (lines 172–195):
  `IsReducedMinCutDualFeasible`, `IsMinCutDualFeasible`,
  `isMinCutDualFeasible_iff_isReducedMinCutDualFeasible`, `minCutDualObj`, `IsMinCutDualOptimal`,
  `minCutDualObj_sub_val`, `flow_val_le_minCutDualObj`, `minCutDualObj_eq_val_iff`,
  `exists_isMinCutDualOptimal`.
* Definition 2.2 (lines 198–209): `IsEssentialEdge`, `IsDummyEdge`, `IsDummyIEdge`,
  `IsDummyIIEdge`, `essentialEdges`, `dummyEdges`, `dummyIEdges`, `dummyIIEdges`,
  `essentialEdges_union_dummyIEdges_union_dummyIIEdges`.
-/

@[expose] public section

namespace Papers.arxiv_2410_15718

open Finset TauCeti

universe u v w

/-! ### Bundled Edges and Cut Edge Sets -/

section EdgesAndCuts

variable {V : Type u} (Q : V → V → Type v)

/-- A bundled directed edge of an explicit arrow family `Q`, recording its source, target, and
arrow. -/
abbrev NetworkEdge : Type (max u v) := Σ u v : V, Q u v

variable {Q}

/-- The endpoint set `{u, v}` of a bundled edge `⟨u, v, e⟩`. -/
def edgeEndpoints (e : Σ u v : V, Q u v) : Set V :=
  {e.1, e.2.1}

theorem edgeEndpoints_def (e : Σ u v : V, Q u v) : edgeEndpoints e = {e.1, e.2.1} := rfl

@[simp, grind =]
theorem mem_edgeEndpoints_iff (e : Σ u v : V, Q u v) (w : V) :
    w ∈ edgeEndpoints e ↔ w = e.1 ∨ w = e.2.1 := Iff.rfl

@[simp, grind =]
theorem edgeEndpoints_mk {u v : V} (e : Q u v) :
    edgeEndpoints (⟨u, v, e⟩ : Σ u v : V, Q u v) = {u, v} := rfl

/-- The endpoints of `e` lie in `B` if and only if both source and target belong to `B`. -/
theorem edgeEndpoints_subset_iff (e : Σ u v : V, Q u v) (B : Set V) :
    edgeEndpoints e ⊆ B ↔ e.1 ∈ B ∧ e.2.1 ∈ B := by
  simp [edgeEndpoints_def, Set.insert_subset_iff]

/-- The endpoint set of `e` meets the complement of `B` iff an endpoint lies outside `B`. -/
theorem edgeEndpoints_sdiff_nonempty_iff (e : Σ u v : V, Q u v) (B : Set V) :
    (edgeEndpoints e \ B).Nonempty ↔ e.1 ∉ B ∨ e.2.1 ∉ B := by
  simp [Set.Nonempty, edgeEndpoints_def]

variable (Q) in
/-- The cut `δ⁺(S)` of edges leaving a finite vertex set `S`. -/
def outCutEdges (S : Finset V) : Set (Σ u v : V, Q u v) :=
  {e | e.1 ∈ S ∧ e.2.1 ∉ S}

theorem outCutEdges_def (S : Finset V) :
    outCutEdges Q S = {e | e.1 ∈ S ∧ e.2.1 ∉ S} := rfl

@[simp, grind =]
theorem mem_outCutEdges_iff (S : Finset V) (e : Σ u v : V, Q u v) :
    e ∈ outCutEdges Q S ↔ e.1 ∈ S ∧ e.2.1 ∉ S := Iff.rfl

variable (Q) in
/-- The cut `δ⁻(S)` of edges entering a finite vertex set `S`. -/
def inCutEdges (S : Finset V) : Set (Σ u v : V, Q u v) :=
  {e | e.1 ∉ S ∧ e.2.1 ∈ S}

theorem inCutEdges_def (S : Finset V) :
    inCutEdges Q S = {e | e.1 ∉ S ∧ e.2.1 ∈ S} := rfl

@[simp, grind =]
theorem mem_inCutEdges_iff (S : Finset V) (e : Σ u v : V, Q u v) :
    e ∈ inCutEdges Q S ↔ e.1 ∉ S ∧ e.2.1 ∈ S := Iff.rfl

/-- Edges entering `S` are precisely the edges leaving `Sᶜ`. -/
theorem inCutEdges_eq_outCutEdges_compl [Fintype V] [DecidableEq V] (S : Finset V) :
    inCutEdges Q S = outCutEdges Q Sᶜ := by
  ext e
  simp

end EdgesAndCuts

/-! ### Source Flow Formula, Minimum Cuts, and Max-Flow Min-Cut -/

section SectionOne

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- The net flow leaving the source `s` of a bounded `s`–`t` assignment equals its value. -/
theorem boundedFlow_val_eq_arrowSum_source [AddCommGroup K] [Preorder K]
    {lo hi : Assignment Q K} {s t : V} (f : BoundedFlow lo hi s t) :
    arrowSum f.toFun {s} Finset.univ - arrowSum f.toFun Finset.univ {s} = f.val := by
  rw [← neg_sub, ← excessAt_eq_arrowSum_sub, f.excessAt_source, neg_neg]

/-- The net flow leaving the source `s` of an ordinary `s`–`t` flow equals its value. -/
theorem flow_val_eq_arrowSum_source [AddCommGroup K] [Preorder K]
    {cap : Assignment Q K} {s t : V} (f : Flow cap s t) :
    arrowSum f.toFun {s} Finset.univ - arrowSum f.toFun Finset.univ {s} = f.val :=
  boundedFlow_val_eq_arrowSum_source f.toBoundedFlow

/-- The cut capacity `arrowSum cap S Sᶜ` expressed as a sum over edges leaving `S`. -/
theorem arrowSum_compl_eq_sum_outCutEdges [DecidableEq V] [AddCommMonoid K]
    (cap : Assignment Q K) (S : Finset V) :
    arrowSum cap S Sᶜ =
      ∑ e ∈ (Finset.univ.filter fun e : Σ u v, Q u v ↦ e.1 ∈ S ∧ e.2.1 ∉ S), cap e.2.2 := by
  have h1 : (∑ u, ∑ v, ∑ e : Q u v, if u ∈ S ∧ v ∈ Sᶜ then cap e else 0) =
      ∑ e : Σ u v, Q u v, if e.1 ∈ S ∧ e.2.1 ∈ Sᶜ then cap e.2.2 else 0 := by
    simp only [Fintype.sum_sigma]
  rw [arrowSum_eq_sum_ite, h1, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl

section MinCut

variable [DecidableEq V] [AddCommMonoid K] [Preorder K]

/-- `S` is the source side of a minimum `s`–`t` cut for capacities `cap`. -/
def IsMinStCut (cap : Assignment Q K) (s t : V) (S : Finset V) : Prop :=
  TerminalCut.IsMinimum (fun T ↦ arrowSum cap T Tᶜ) {s} {t} S

theorem isMinStCut_def (cap : Assignment Q K) (s t : V) (S : Finset V) :
    IsMinStCut cap s t S = TerminalCut.IsMinimum (fun T ↦ arrowSum cap T Tᶜ) {s} {t} S := rfl

@[simp, grind =]
theorem isMinStCut_iff {cap : Assignment Q K} {s t : V} {S : Finset V} :
    IsMinStCut cap s t S ↔ s ∈ S ∧ t ∉ S ∧ ∀ T : Finset V, s ∈ T → t ∉ T →
      arrowSum cap S Sᶜ ≤ arrowSum cap T Tᶜ :=
  TerminalCut.isMinimum_singleton_iff

/-- Unpacks `IsMinStCut` as `TerminalCut.IsMinimum`. -/
theorem IsMinStCut.isMinimum {cap : Assignment Q K} {s t : V} {S : Finset V}
    (hS : IsMinStCut cap s t S) :
    TerminalCut.IsMinimum (fun T ↦ arrowSum cap T Tᶜ) {s} {t} S := hS

/-- A minimum `s`–`t` cut side contains `s`. -/
theorem IsMinStCut.mem_source {cap : Assignment Q K} {s t : V} {S : Finset V}
    (hS : IsMinStCut cap s t S) : s ∈ S :=
  (isMinStCut_iff.1 hS).1

/-- A minimum `s`–`t` cut side avoids `t`. -/
theorem IsMinStCut.notMem_sink {cap : Assignment Q K} {s t : V} {S : Finset V}
    (hS : IsMinStCut cap s t S) : t ∉ S :=
  (isMinStCut_iff.1 hS).2.1

/-- The capacity of a minimum `s`–`t` cut is at most that of any `s`–`t` cut. -/
theorem IsMinStCut.arrowSum_le {cap : Assignment Q K} {s t : V} {S T : Finset V}
    (hS : IsMinStCut cap s t S) (hs : s ∈ T) (ht : t ∉ T) :
    arrowSum cap S Sᶜ ≤ arrowSum cap T Tᶜ :=
  (isMinStCut_iff.1 hS).2.2 T hs ht

/-- The set of source sides of all minimum `s`–`t` cuts. -/
def minStCutSides (cap : Assignment Q K) (s t : V) : Set (Finset V) :=
  {S | IsMinStCut cap s t S}

theorem minStCutSides_def (cap : Assignment Q K) (s t : V) :
    minStCutSides cap s t = {S | IsMinStCut cap s t S} := rfl

@[simp, grind =]
theorem mem_minStCutSides_iff {cap : Assignment Q K} {s t : V} {S : Finset V} :
    S ∈ minStCutSides cap s t ↔ IsMinStCut cap s t S := Iff.rfl

end MinCut

/-- All maximum ordinary `s`–`t` flows have the same value. -/
theorem isMaximum_flow_val_eq [AddCommGroup K] [PartialOrder K]
    {cap : Assignment Q K} {s t : V} {f₁ f₂ : Flow cap s t}
    (hf₁ : f₁.IsMaximum) (hf₂ : f₂.IsMaximum) : f₁.val = f₂.val :=
  le_antisymm (Flow.isMaximum_iff.1 hf₂ f₁) (Flow.isMaximum_iff.1 hf₁ f₂)

section MaxFlowMinCut

variable [DecidableEq V] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- The value of a maximum ordinary `s`–`t` flow equals the minimum `s`–`t` cut capacity. -/
theorem flow_val_eq_pairMinimumValue {cap : Assignment Q K} {s t : V}
    {f : Flow cap s t} (hf : f.IsMaximum) :
    f.val = TerminalCut.pairMinimumValue (fun S ↦ arrowSum cap S Sᶜ) s t := by
  rw [← funext (cutBound_zero_left cap)]
  exact ((Flow.isMaximum_toBoundedFlow f).2 hf).val_eq_pairMinimumValue

/-- A maximum ordinary `s`–`t` flow between distinct terminals attains the capacity of some
minimum `s`–`t` cut. -/
theorem exists_isMinStCut_val_eq_of_isMaximum {cap : Assignment Q K} {s t : V}
    (hst : s ≠ t) {f : Flow cap s t} (hf : f.IsMaximum) :
    ∃ S : Finset V, IsMinStCut cap s t S ∧ f.val = arrowSum cap S Sᶜ := by
  obtain ⟨S, hs, ht, hS⟩ := hf.exists_val_eq_arrowSum hst
  exact ⟨S, isMinStCut_iff.2 ⟨hs, ht, fun T hsT htT ↦ hS.symm.le.trans (f.val_le_arrowSum hsT htT)⟩,
    hS⟩

/-- **Max-Flow Min-Cut Theorem.** For nonnegative capacities and distinct terminals, there exist a
maximum ordinary `s`–`t` flow and a minimum `s`–`t` cut of equal value. -/
theorem exists_isMaximum_and_isMinimum_val_eq_arrowSum {cap : Assignment Q K} {s t : V}
    (hst : s ≠ t) (hcap : 0 ≤ cap) :
    ∃ (f : Flow cap s t) (S : Finset V),
      f.IsMaximum ∧ IsMinStCut cap s t S ∧ f.val = arrowSum cap S Sᶜ := by
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum hcap
  obtain ⟨S, hS, hval⟩ := exists_isMinStCut_val_eq_of_isMaximum hst hf
  exact ⟨f, S, hf, hS, hval⟩

end MaxFlowMinCut

end SectionOne

/-! ### Strict Complementarity Conditions (Theorem 2.1) -/

section StrictComplementaritySection

open scoped Matrix

section MaxIneqDefs

variable {m n R : Type*} [CommRing R] [PartialOrder R]

/-- Primal feasibility for `(P) max {cᵀ x | A x ≤ b, x ≥ 0}`. -/
def IsMaxIneqPrimalFeasible [Fintype n] (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  (∀ j, (A *ᵥ x) j ≤ b j) ∧ ∀ i, 0 ≤ x i

theorem isMaxIneqPrimalFeasible_def [Fintype n] (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsMaxIneqPrimalFeasible A b x = ((∀ j, (A *ᵥ x) j ≤ b j) ∧ ∀ i, 0 ≤ x i) := rfl

@[simp, grind =]
theorem isMaxIneqPrimalFeasible_iff [Fintype n] {A : Matrix m n R} {b : m → R} {x : n → R} :
    IsMaxIneqPrimalFeasible A b x ↔ (∀ j, (A *ᵥ x) j ≤ b j) ∧ ∀ i, 0 ≤ x i := Iff.rfl

/-- Primal optimality for `(P) max {cᵀ x | A x ≤ b, x ≥ 0}`. -/
def IsMaxIneqPrimalOptimal [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) :
    Prop :=
  IsMaxIneqPrimalFeasible A b x ∧ ∀ x', IsMaxIneqPrimalFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x

theorem isMaxIneqPrimalOptimal_def [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R)
    (x : n → R) :
    IsMaxIneqPrimalOptimal A b c x =
      (IsMaxIneqPrimalFeasible A b x ∧ ∀ x', IsMaxIneqPrimalFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x) :=
  rfl

@[simp, grind =]
theorem isMaxIneqPrimalOptimal_iff [Fintype n] {A : Matrix m n R} {b : m → R} {c : n → R}
    {x : n → R} :
    IsMaxIneqPrimalOptimal A b c x ↔
      IsMaxIneqPrimalFeasible A b x ∧ ∀ x', IsMaxIneqPrimalFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x :=
  Iff.rfl

/-- Dual feasibility for `(D) min {bᵀ y | Aᵀ y ≥ c, y ≥ 0}`. -/
def IsMinIneqDualFeasible [Fintype m] (A : Matrix m n R) (c : n → R) (y : m → R) : Prop :=
  (∀ i, c i ≤ (Aᵀ *ᵥ y) i) ∧ ∀ j, 0 ≤ y j

theorem isMinIneqDualFeasible_def [Fintype m] (A : Matrix m n R) (c : n → R) (y : m → R) :
    IsMinIneqDualFeasible A c y = ((∀ i, c i ≤ (Aᵀ *ᵥ y) i) ∧ ∀ j, 0 ≤ y j) := rfl

@[simp, grind =]
theorem isMinIneqDualFeasible_iff [Fintype m] {A : Matrix m n R} {c : n → R} {y : m → R} :
    IsMinIneqDualFeasible A c y ↔ (∀ i, c i ≤ (Aᵀ *ᵥ y) i) ∧ ∀ j, 0 ≤ y j := Iff.rfl

/-- Dual optimality for `(D) min {bᵀ y | Aᵀ y ≥ c, y ≥ 0}`. -/
def IsMinIneqDualOptimal [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) :
    Prop :=
  IsMinIneqDualFeasible A c y ∧ ∀ y', IsMinIneqDualFeasible A c y' → b ⬝ᵥ y ≤ b ⬝ᵥ y'

theorem isMinIneqDualOptimal_def [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R)
    (y : m → R) :
    IsMinIneqDualOptimal A b c y =
      (IsMinIneqDualFeasible A c y ∧ ∀ y', IsMinIneqDualFeasible A c y' → b ⬝ᵥ y ≤ b ⬝ᵥ y') :=
  rfl

@[simp, grind =]
theorem isMinIneqDualOptimal_iff [Fintype m] {A : Matrix m n R} {b : m → R} {c : n → R}
    {y : m → R} :
    IsMinIneqDualOptimal A b c y ↔
      IsMinIneqDualFeasible A c y ∧ ∀ y', IsMinIneqDualFeasible A c y' → b ⬝ᵥ y ≤ b ⬝ᵥ y' :=
  Iff.rfl

/-- Optimal primal positive-variable support `N₁ = {i | ∃ x ∈ Opt(P), x i > 0}`. -/
def optimalPrimalPosSet [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) : Set n :=
  {i | ∃ x, IsMaxIneqPrimalOptimal A b c x ∧ 0 < x i}

theorem optimalPrimalPosSet_def [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) :
    optimalPrimalPosSet A b c = {i | ∃ x, IsMaxIneqPrimalOptimal A b c x ∧ 0 < x i} := rfl

@[simp, grind =]
theorem mem_optimalPrimalPosSet_iff [Fintype n] {A : Matrix m n R} {b : m → R} {c : n → R}
    {i : n} :
    i ∈ optimalPrimalPosSet A b c ↔ ∃ x, IsMaxIneqPrimalOptimal A b c x ∧ 0 < x i := Iff.rfl

/-- Optimal dual strict-constraint support `N₂ = {i | ∃ y ∈ Opt(D), (Aᵀ y) i > c i}`. -/
def optimalDualStrictSet [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) : Set n :=
  {i | ∃ y, IsMinIneqDualOptimal A b c y ∧ c i < (Aᵀ *ᵥ y) i}

theorem optimalDualStrictSet_def [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) :
    optimalDualStrictSet A b c = {i | ∃ y, IsMinIneqDualOptimal A b c y ∧ c i < (Aᵀ *ᵥ y) i} := rfl

@[simp, grind =]
theorem mem_optimalDualStrictSet_iff [Fintype m] {A : Matrix m n R} {b : m → R} {c : n → R}
    {i : n} :
    i ∈ optimalDualStrictSet A b c ↔ ∃ y, IsMinIneqDualOptimal A b c y ∧ c i < (Aᵀ *ᵥ y) i :=
  Iff.rfl

/-- Optimal primal strict-slack constraint set `M₁ = {j | ∃ x ∈ Opt(P), (A x) j < b j}`. -/
def optimalPrimalSlackSet [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) : Set m :=
  {j | ∃ x, IsMaxIneqPrimalOptimal A b c x ∧ (A *ᵥ x) j < b j}

theorem optimalPrimalSlackSet_def [Fintype n] (A : Matrix m n R) (b : m → R) (c : n → R) :
    optimalPrimalSlackSet A b c = {j | ∃ x, IsMaxIneqPrimalOptimal A b c x ∧ (A *ᵥ x) j < b j} :=
  rfl

@[simp, grind =]
theorem mem_optimalPrimalSlackSet_iff [Fintype n] {A : Matrix m n R} {b : m → R} {c : n → R}
    {j : m} :
    j ∈ optimalPrimalSlackSet A b c ↔ ∃ x, IsMaxIneqPrimalOptimal A b c x ∧ (A *ᵥ x) j < b j :=
  Iff.rfl

/-- Optimal dual positive-variable set `M₂ = {j | ∃ y ∈ Opt(D), y j > 0}`. -/
def optimalDualPosSet [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) : Set m :=
  {j | ∃ y, IsMinIneqDualOptimal A b c y ∧ 0 < y j}

theorem optimalDualPosSet_def [Fintype m] (A : Matrix m n R) (b : m → R) (c : n → R) :
    optimalDualPosSet A b c = {j | ∃ y, IsMinIneqDualOptimal A b c y ∧ 0 < y j} := rfl

@[simp, grind =]
theorem mem_optimalDualPosSet_iff [Fintype m] {A : Matrix m n R} {b : m → R} {c : n → R}
    {j : m} :
    j ∈ optimalDualPosSet A b c ↔ ∃ y, IsMinIneqDualOptimal A b c y ∧ 0 < y j := Iff.rfl

end MaxIneqDefs

private lemma isMaxIneqPrimalFeasible_iff_neg {m n R : Type*} [Fintype n]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {b : m → R} {x : n → R} :
    IsMaxIneqPrimalFeasible A b x ↔ LinearProgramming.IsIneqPrimalFeasible (-A) (-b) x := by
  simp [IsMaxIneqPrimalFeasible, LinearProgramming.isIneqPrimalFeasible_iff, Matrix.neg_mulVec]

private lemma isMaxIneqPrimalOptimal_iff_neg {m n R : Type*} [Fintype n]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {b : m → R} {c : n → R} {x : n → R} :
    IsMaxIneqPrimalOptimal A b c x ↔
      LinearProgramming.IsIneqPrimalOptimal (-A) (-b) (-c) x := by
  simp only [isMaxIneqPrimalOptimal_iff, LinearProgramming.isIneqPrimalOptimal_iff,
    isMaxIneqPrimalFeasible_iff_neg, neg_dotProduct, neg_le_neg_iff]

private lemma isMinIneqDualFeasible_iff_neg {m n R : Type*} [Fintype m]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {c : n → R} {y : m → R} :
    IsMinIneqDualFeasible A c y ↔ LinearProgramming.IsIneqDualFeasible (-A) (-c) y := by
  simp [IsMinIneqDualFeasible, LinearProgramming.isIneqDualFeasible_iff, Matrix.transpose_neg,
    Matrix.neg_mulVec]

private lemma isMinIneqDualOptimal_iff_neg {m n R : Type*} [Fintype m]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {b : m → R} {c : n → R} {y : m → R} :
    IsMinIneqDualOptimal A b c y ↔
      LinearProgramming.IsIneqDualOptimal (-A) (-b) (-c) y := by
  simp only [isMinIneqDualOptimal_iff, LinearProgramming.isIneqDualOptimal_iff,
    isMinIneqDualFeasible_iff_neg, neg_dotProduct, neg_le_neg_iff]

/-- **Theorem 2.1, simultaneous strictly complementary pair.** When `(P)` and
`(D)` are both feasible over a linearly ordered field `K`, there exists a simultaneous primal–dual
optimal pair `(x*, y*)` satisfying `c ⬝ᵥ x* = b ⬝ᵥ y*` and strict complementarity on every
variable and constraint, realizing the optimal partitions `(N₁, N₂)` and `(M₁, M₂)`. -/
theorem exists_strictlyComplementary_maxIneq_pair {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsMaxIneqPrimalFeasible A b x)
    (hD : ∃ y, IsMinIneqDualFeasible A c y) :
    ∃ (x : n → K) (y : m → K),
      IsMaxIneqPrimalOptimal A b c x ∧
      IsMinIneqDualOptimal A b c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y ∧
      (∀ i, 0 < x i + ((Aᵀ *ᵥ y) i - c i)) ∧
      (∀ j, 0 < (b j - (A *ᵥ x) j) + y j) ∧
      optimalPrimalPosSet A b c = {i | 0 < x i} ∧
      optimalDualStrictSet A b c = {i | c i < (Aᵀ *ᵥ y) i} ∧
      optimalPrimalSlackSet A b c = {j | (A *ᵥ x) j < b j} ∧
      optimalDualPosSet A b c = {j | 0 < y j} := by
  obtain ⟨x, y, hsc⟩ := LinearProgramming.exists_isIneqStrictlyComplementary_of_feasible
    (let ⟨x₀, hx₀⟩ := hP; ⟨x₀, isMaxIneqPrimalFeasible_iff_neg.1 hx₀⟩)
    (let ⟨y₀, hy₀⟩ := hD; ⟨y₀, isMinIneqDualFeasible_iff_neg.1 hy₀⟩)
  have hxopt : IsMaxIneqPrimalOptimal A b c x :=
    isMaxIneqPrimalOptimal_iff_neg.2 hsc.isIneqPrimalOptimal
  have hyopt : IsMinIneqDualOptimal A b c y :=
    isMinIneqDualOptimal_iff_neg.2 hsc.isIneqDualOptimal
  have hobj : c ⬝ᵥ x = b ⬝ᵥ y := by
    have hneg := hsc.primalObj_eq_dualObj
    simpa [neg_dotProduct] using hneg
  have hvar_pos : ∀ i, 0 < x i + ((Aᵀ *ᵥ y) i - c i) := fun i ↦ by
    have h := hsc.2.2.2.2.1 i
    simp only [LinearProgramming.dualSlack_apply, Matrix.transpose_neg, Matrix.neg_mulVec,
      Pi.neg_apply] at h
    linarith
  have hcon_pos : ∀ j, 0 < (b j - (A *ᵥ x) j) + y j := fun j ↦ by
    have h := hsc.2.2.2.2.2 j
    simp only [Matrix.neg_mulVec, Pi.neg_apply] at h
    linarith
  have hcs_var : ∀ {x' : n → K} {y' : m → K},
      IsMaxIneqPrimalOptimal A b c x' → IsMinIneqDualOptimal A b c y' →
      ∀ i, ((Aᵀ *ᵥ y') i - c i) * x' i = 0 := by
    intro x' y' hx' hy' i
    have hobj' : c ⬝ᵥ x' = b ⬝ᵥ y' :=
      le_antisymm (by linarith [hxopt.2 x' hx'.1, hyopt.2 y' hy'.1])
        (by linarith [hy'.2 y hyopt.1, hx'.2 x hxopt.1])
    have hcs := (LinearProgramming.ineq_complementary_slackness_iff
      (isMaxIneqPrimalFeasible_iff_neg.1 hx'.1)
      (isMinIneqDualFeasible_iff_neg.1 hy'.1)).1 (by simpa [neg_dotProduct] using hobj')
    have hi := hcs.1 i
    simp only [LinearProgramming.dualSlack_apply, Matrix.transpose_neg, Matrix.neg_mulVec,
      Pi.neg_apply] at hi
    linear_combination hi
  have hcs_con : ∀ {x' : n → K} {y' : m → K},
      IsMaxIneqPrimalOptimal A b c x' → IsMinIneqDualOptimal A b c y' →
      ∀ j, (b j - (A *ᵥ x') j) * y' j = 0 := by
    intro x' y' hx' hy' j
    have hobj' : c ⬝ᵥ x' = b ⬝ᵥ y' :=
      le_antisymm (by linarith [hxopt.2 x' hx'.1, hyopt.2 y' hy'.1])
        (by linarith [hy'.2 y hyopt.1, hx'.2 x hxopt.1])
    have hcs := (LinearProgramming.ineq_complementary_slackness_iff
      (isMaxIneqPrimalFeasible_iff_neg.1 hx'.1)
      (isMinIneqDualFeasible_iff_neg.1 hy'.1)).1 (by simpa [neg_dotProduct] using hobj')
    have hj := hcs.2 j
    simp only [Matrix.neg_mulVec, Pi.neg_apply] at hj
    linear_combination hj
  refine ⟨x, y, hxopt, hyopt, hobj, hvar_pos, hcon_pos, ?_, ?_, ?_, ?_⟩
  · ext i
    simp only [mem_optimalPrimalPosSet_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun hxi ↦ ⟨x, hxopt, hxi⟩⟩
    rintro ⟨x', hx', hxi'⟩
    by_contra hle
    push Not at hle
    have hx0 : x i = 0 := le_antisymm hle (hxopt.1.2 i)
    have hslack : 0 < (Aᵀ *ᵥ y) i - c i := by linarith [hvar_pos i]
    exact (mul_ne_zero hslack.ne' hxi'.ne') (hcs_var hx' hyopt i)
  · ext i
    simp only [mem_optimalDualStrictSet_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun hyi ↦ ⟨y, hyopt, hyi⟩⟩
    rintro ⟨y', hy', hyi'⟩
    by_contra hle
    push Not at hle
    have hslack0 : (Aᵀ *ᵥ y) i - c i ≤ 0 := sub_nonpos.2 hle
    have hxi : 0 < x i := by linarith [hvar_pos i]
    exact (mul_ne_zero (sub_pos.2 hyi').ne' hxi.ne') (hcs_var hxopt hy' i)
  · ext j
    simp only [mem_optimalPrimalSlackSet_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun hxj ↦ ⟨x, hxopt, hxj⟩⟩
    rintro ⟨x', hx', hxj'⟩
    by_contra hle
    push Not at hle
    have hslack0 : b j - (A *ᵥ x) j ≤ 0 := sub_nonpos.2 hle
    have hyj : 0 < y j := by linarith [hcon_pos j]
    exact (mul_ne_zero (sub_pos.2 hxj').ne' hyj.ne') (hcs_con hx' hyopt j)
  · ext j
    simp only [mem_optimalDualPosSet_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun hyj ↦ ⟨y, hyopt, hyj⟩⟩
    rintro ⟨y', hy', hyj'⟩
    by_contra hle
    push Not at hle
    have hy0 : y j = 0 := le_antisymm hle (hyopt.1.2 j)
    have hslack : 0 < b j - (A *ᵥ x) j := by linarith [hcon_pos j]
    exact (mul_ne_zero hslack.ne' hyj'.ne') (hcs_con hxopt hy' j)

/-- **Theorem 2.1, coordinatewise dichotomy.** For a jointly feasible linear
program `(P) max {cᵀ x | A x ≤ b, x ≥ 0}` and its dual `(D) min {bᵀ y | Aᵀ y ≥ c, y ≥ 0}` over a
linearly ordered field `K`, for each variable `i`, exclusively either some primal optimal `x` has
`x i > 0` or some dual optimal `y` has `(Aᵀ *ᵥ y) i > c i`. -/
theorem strict_complementarity_maxIneq {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsMaxIneqPrimalFeasible A b x)
    (hD : ∃ y, IsMinIneqDualFeasible A c y) (i : n) :
    Xor (∃ x, IsMaxIneqPrimalOptimal A b c x ∧ 0 < x i)
      (∃ y, IsMinIneqDualOptimal A b c y ∧ c i < (Aᵀ *ᵥ y) i) := by
  obtain ⟨x, y, hxopt, hyopt, hobj, hvar_pos, _, hN1, hN2, _, _⟩ :=
    exists_strictlyComplementary_maxIneq_pair hP hD
  have h1 : (∃ x', IsMaxIneqPrimalOptimal A b c x' ∧ 0 < x' i) ↔ 0 < x i := by
    change i ∈ optimalPrimalPosSet A b c ↔ i ∈ {k | 0 < x k}
    rw [hN1]
  have h2 : (∃ y', IsMinIneqDualOptimal A b c y' ∧ c i < (Aᵀ *ᵥ y') i) ↔ c i < (Aᵀ *ᵥ y) i := by
    change i ∈ optimalDualStrictSet A b c ↔ i ∈ {k | c k < (Aᵀ *ᵥ y) k}
    rw [hN2]
  rw [h1, h2]
  by_cases hxi : 0 < x i
  · refine Or.inl ⟨hxi, not_lt.2 ?_⟩
    have hcs := (LinearProgramming.ineq_complementary_slackness_iff
      (isMaxIneqPrimalFeasible_iff_neg.1 hxopt.1)
      (isMinIneqDualFeasible_iff_neg.1 hyopt.1)).1 (by simpa [neg_dotProduct] using hobj)
    have hi := hcs.1 i
    simp only [LinearProgramming.dualSlack_apply, Matrix.transpose_neg, Matrix.neg_mulVec,
      Pi.neg_apply] at hi
    have hslack0 : (Aᵀ *ᵥ y) i - c i = 0 := by
      rcases mul_eq_zero.1 hi with h0 | h0
      · linear_combination h0
      · exact False.elim (hxi.ne' h0)
    linarith
  · refine Or.inr ⟨?_, hxi⟩
    have hx0 : x i = 0 := le_antisymm (not_lt.1 hxi) (hxopt.1.2 i)
    linarith [hvar_pos i]

end StrictComplementaritySection

/-! ### Dual Linear Programs, Weak Duality, and Complementary Slackness -/

section DualLP

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

section Feasibility

variable [Zero K] [One K] [Add K] [Sub K] [LE K]

/-- Feasibility for the rewritten dual linear program `(LP:re-min-cut)` on `(y, π)`. -/
def IsMinCutDualFeasible (s t : V) (y : Assignment Q K) (π : V → K) : Prop :=
  (∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ π v - π u + y e) ∧ π s = 1 ∧ π t = 0 ∧
    ∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ y e

theorem isMinCutDualFeasible_def (s t : V) (y : Assignment Q K) (π : V → K) :
    IsMinCutDualFeasible s t y π =
      ((∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ π v - π u + y e) ∧ π s = 1 ∧ π t = 0 ∧
        ∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ y e) := rfl

@[simp, grind =]
theorem isMinCutDualFeasible_iff {s t : V} {y : Assignment Q K} {π : V → K} :
    IsMinCutDualFeasible s t y π ↔
      (∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ π v - π u + y e) ∧ π s = 1 ∧ π t = 0 ∧
        ∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ y e := Iff.rfl

/-- Feasibility for the reduced dual linear program `(LP:min-cut)` on `(y, π)`. -/
def IsReducedMinCutDualFeasible (s t : V) (y : Assignment Q K) (π : V → K) : Prop :=
  (∀ ⦃v : V⦄ (e : Q s v), 1 ≤ π v + y e) ∧
  (∀ ⦃u v : V⦄ (e : Q u v), u ≠ s → v ≠ t → 0 ≤ π v - π u + y e) ∧
  (∀ ⦃u : V⦄ (e : Q u t), π u ≤ y e) ∧
  (∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ y e)

theorem isReducedMinCutDualFeasible_def (s t : V) (y : Assignment Q K) (π : V → K) :
    IsReducedMinCutDualFeasible s t y π =
      ((∀ ⦃v : V⦄ (e : Q s v), 1 ≤ π v + y e) ∧
       (∀ ⦃u v : V⦄ (e : Q u v), u ≠ s → v ≠ t → 0 ≤ π v - π u + y e) ∧
       (∀ ⦃u : V⦄ (e : Q u t), π u ≤ y e) ∧
       (∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ y e)) := rfl

@[simp, grind =]
theorem isReducedMinCutDualFeasible_iff {s t : V} {y : Assignment Q K} {π : V → K} :
    IsReducedMinCutDualFeasible s t y π ↔
      (∀ ⦃v : V⦄ (e : Q s v), 1 ≤ π v + y e) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), u ≠ s → v ≠ t → 0 ≤ π v - π u + y e) ∧
      (∀ ⦃u : V⦄ (e : Q u t), π u ≤ y e) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ y e) := Iff.rfl

end Feasibility

/-- Setting `π s = 1` and `π t = 0` bridges `(LP:re-min-cut)` and `(LP:min-cut)`. -/
theorem isMinCutDualFeasible_iff_isReducedMinCutDualFeasible
    [AddCommGroup K] [One K] [PartialOrder K] [IsOrderedAddMonoid K]
    {s t : V} {y : Assignment Q K} {π : V → K} :
    IsMinCutDualFeasible s t y π ↔
      IsReducedMinCutDualFeasible s t y π ∧ π s = 1 ∧ π t = 0 := by
  constructor
  · rintro ⟨h1, hs, ht, hy⟩
    refine ⟨⟨fun v e ↦ ?_, fun u v e _ _ ↦ h1 e, fun u e ↦ ?_, hy⟩, hs, ht⟩
    · have := h1 e; rwa [hs, sub_add_eq_add_sub, sub_nonneg] at this
    · have := h1 e; rwa [ht, zero_sub, neg_add_eq_sub, sub_nonneg] at this
  · rintro ⟨⟨hsv, huv, hut, hy⟩, hs, ht⟩
    refine ⟨fun u v e ↦ ?_, hs, ht, hy⟩
    by_cases hu : u = s
    · subst hu; rw [hs, sub_add_eq_add_sub, sub_nonneg]; exact hsv e
    · by_cases hv : v = t
      · subst hv; rw [ht, zero_sub, neg_add_eq_sub, sub_nonneg]; exact hut e
      · exact huv e hu hv

variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Objective function `∑ e, cap e * y e` of the dual linear program `(LP:re-min-cut)`. -/
def minCutDualObj [AddCommMonoid K] [Mul K] (cap y : Assignment Q K) : K :=
  ∑ u, ∑ v, ∑ e : Q u v, cap e * y e

theorem minCutDualObj_def [AddCommMonoid K] [Mul K] (cap y : Assignment Q K) :
    minCutDualObj cap y = ∑ u, ∑ v, ∑ e : Q u v, cap e * y e := rfl

section Optimality

variable [AddCommMonoid K] [One K] [Sub K] [Mul K] [LE K]

/-- Optimality for the rewritten dual linear program `(LP:re-min-cut)`. -/
def IsMinCutDualOptimal (cap : Assignment Q K) (s t : V) (y : Assignment Q K) (π : V → K) : Prop :=
  IsMinCutDualFeasible s t y π ∧
    ∀ (y' : Assignment Q K) (π' : V → K),
      IsMinCutDualFeasible s t y' π' → minCutDualObj cap y ≤ minCutDualObj cap y'

theorem isMinCutDualOptimal_def (cap : Assignment Q K) (s t : V) (y : Assignment Q K)
    (π : V → K) :
    IsMinCutDualOptimal cap s t y π =
      (IsMinCutDualFeasible s t y π ∧
        ∀ (y' : Assignment Q K) (π' : V → K),
          IsMinCutDualFeasible s t y' π' → minCutDualObj cap y ≤ minCutDualObj cap y') := rfl

@[simp, grind =]
theorem isMinCutDualOptimal_iff {cap : Assignment Q K} {s t : V} {y : Assignment Q K}
    {π : V → K} :
    IsMinCutDualOptimal cap s t y π ↔
      IsMinCutDualFeasible s t y π ∧
        ∀ (y' : Assignment Q K) (π' : V → K),
          IsMinCutDualFeasible s t y' π' → minCutDualObj cap y ≤ minCutDualObj cap y' := Iff.rfl

end Optimality

private theorem sum_mul_sub_eq_sum_excessAt_mul [CommRing K] (f : Assignment Q K) (π : V → K) :
    (∑ u, ∑ v, ∑ e : Q u v, f e * (π v - π u)) = ∑ v, excessAt f v * π v := by
  simp only [mul_sub, sum_sub_distrib, excessAt_def, sub_mul]
  congr 1
  · rw [sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by simp [Finset.sum_mul]
  · exact Finset.sum_congr rfl fun u _ ↦ by simp [Finset.sum_mul]

/-- Exact duality-gap identity between any ordinary flow `f : Flow cap s t` and any pair `(y, π)`
satisfying `π s = 1` and `π t = 0`. -/
theorem minCutDualObj_sub_val [CommRing K] [Preorder K]
    {cap : Assignment Q K} {s t : V} (f : Flow cap s t)
    {y : Assignment Q K} {π : V → K} (hs : π s = 1) (ht : π t = 0) :
    minCutDualObj cap y - f.val =
      (∑ u, ∑ v, ∑ e : Q u v, (cap e - f.toFun e) * y e) +
        ∑ u, ∑ v, ∑ e : Q u v, f.toFun e * (π v - π u + y e) := by
  classical
  have hstokes : ∑ u, ∑ v, ∑ e : Q u v, f.toFun e * (π v - π u) = -f.val := by
    rw [sum_mul_sub_eq_sum_excessAt_mul, f.toBoundedFlow.excessAt_eq_single_sub_single]
    simp [sub_mul, Pi.single_apply, hs, ht]
  have hexpand :
      (∑ u, ∑ v, ∑ e : Q u v, (cap e - f.toFun e) * y e) +
        (∑ u, ∑ v, ∑ e : Q u v, f.toFun e * (π v - π u + y e)) =
      (∑ u, ∑ v, ∑ e : Q u v, cap e * y e) +
        ∑ u, ∑ v, ∑ e : Q u v, f.toFun e * (π v - π u) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hexpand, ← minCutDualObj_def, hstokes, sub_eq_add_neg]

section StrongDuality

variable [CommRing K] [LinearOrder K] [IsOrderedRing K]

/-- **Weak duality** for `(LP:re-min-cut)`: every ordinary `s`–`t` flow has value at most the
dual objective of any dual-feasible `(y, π)`. -/
theorem flow_val_le_minCutDualObj {cap : Assignment Q K} {s t : V} (f : Flow cap s t)
    {y : Assignment Q K} {π : V → K} (hdual : IsMinCutDualFeasible s t y π) :
    f.val ≤ minCutDualObj cap y := by
  rw [← sub_nonneg, minCutDualObj_sub_val f hdual.2.1 hdual.2.2.1]
  refine add_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (sub_nonneg.2 (f.le_upper e)) (hdual.2.2.2 e))
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (f.nonneg e) (hdual.1 e))

/-- **Complementary slackness** for `(LP:re-min-cut)`: equality `minCutDualObj cap y = f.val`
holds if and only if both primal and dual complementary slackness conditions vanish everywhere. -/
theorem minCutDualObj_eq_val_iff {cap : Assignment Q K} {s t : V} (f : Flow cap s t)
    {y : Assignment Q K} {π : V → K} (hdual : IsMinCutDualFeasible s t y π) :
    minCutDualObj cap y = f.val ↔
      (∀ ⦃u v : V⦄ (e : Q u v), (cap e - f.toFun e) * y e = 0) ∧
        ∀ ⦃u v : V⦄ (e : Q u v), f.toFun e * (π v - π u + y e) = 0 := by
  have h1 : ∀ u ∈ (Finset.univ : Finset V),
      0 ≤ ∑ v, ∑ e : Q u v, (cap e - f.toFun e) * y e := fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (sub_nonneg.2 (f.le_upper e)) (hdual.2.2.2 e)
  have h2 : ∀ u ∈ (Finset.univ : Finset V),
      0 ≤ ∑ v, ∑ e : Q u v, f.toFun e * (π v - π u + y e) := fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (f.nonneg e) (hdual.1 e)
  rw [← sub_eq_zero, minCutDualObj_sub_val f hdual.2.1 hdual.2.2.1,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ h1 u hu,
    Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ h2 u hu,
    Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (sub_nonneg.2 (f.le_upper e)) (hdual.2.2.2 e),
    Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (f.nonneg e) (hdual.1 e),
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (sub_nonneg.2 (f.le_upper e)) (hdual.2.2.2 e),
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (f.nonneg e) (hdual.1 e),
    Finset.mem_univ, true_implies]

/-- Any `s`–`t` cut `S` induces a dual-feasible `(y, π)` for `(LP:re-min-cut)` whose dual objective
equals `arrowSum cap S Sᶜ`. -/
theorem isMinCutDualFeasible_of_cut [DecidableEq V] (cap : Assignment Q K)
    {s t : V} {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    let π : V → K := fun v ↦ if v ∈ S then 1 else 0
    let y : Assignment Q K := fun u v _ ↦ if u ∈ S ∧ v ∉ S then 1 else 0
    IsMinCutDualFeasible s t y π ∧ minCutDualObj cap y = arrowSum cap S Sᶜ := by
  intro π y
  refine ⟨⟨fun u v e ↦ ?_, by simp [π, hs], by simp [π, ht], fun u v e ↦ ?_⟩, ?_⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [π, y, hu, hv]
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [y, hu, hv]
  · simp [minCutDualObj_def, arrowSum_eq_sum_ite, y]

/-- Strong duality for `(LP:re-min-cut)`: when `0 ≤ cap` and `s ≠ t`, there exists an optimal dual
solution `(y, π)` whose objective equals the maximum flow value. -/
theorem exists_isMinCutDualOptimal {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {s t : V} (hst : s ≠ t) :
    ∃ (y : Assignment Q K) (π : V → K) (f : Flow cap s t),
      f.IsMaximum ∧ IsMinCutDualOptimal cap s t y π ∧ minCutDualObj cap y = f.val := by
  classical
  obtain ⟨f, S, hf, hS, hval⟩ := exists_isMaximum_and_isMinimum_val_eq_arrowSum hst hcap
  obtain ⟨hdual, hobj⟩ := isMinCutDualFeasible_of_cut cap hS.mem_source hS.notMem_sink
  exact ⟨_, _, f, hf, ⟨hdual, fun y' π' hdual' ↦ (hobj.trans hval.symm) ▸
    flow_val_le_minCutDualObj f hdual'⟩, hobj.trans hval.symm⟩

/-- When `f` is a maximum flow between distinct terminals, `(y, π)` is optimal for `(LP:re-min-cut)`
if and only if it is feasible and `minCutDualObj cap y = f.val`. -/
theorem isMinCutDualOptimal_iff_minCutDualObj_eq_val
    {cap : Assignment Q K} {s t : V} (hst : s ≠ t) {f : Flow cap s t} (hf : f.IsMaximum)
    {y : Assignment Q K} {π : V → K} :
    IsMinCutDualOptimal cap s t y π ↔
      IsMinCutDualFeasible s t y π ∧ minCutDualObj cap y = f.val := by
  classical
  constructor
  · rintro ⟨hdual, hopt⟩
    obtain ⟨S, hS, hval⟩ := exists_isMinStCut_val_eq_of_isMaximum hst hf
    obtain ⟨hdual', hobj'⟩ := isMinCutDualFeasible_of_cut cap hS.mem_source hS.notMem_sink
    exact ⟨hdual, le_antisymm ((hopt _ _ hdual').trans (hobj'.trans hval.symm).le)
      (flow_val_le_minCutDualObj f hdual)⟩
  · rintro ⟨hdual, hval⟩
    exact ⟨hdual, fun y' π' hdual' ↦ hval.symm ▸ flow_val_le_minCutDualObj f hdual'⟩

end StrongDuality

end DualLP

/-! ### Edge Classification and Midpoint Closure -/

section EdgeClassification

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)]

section Predicates

variable [AddCommGroup K] [Preorder K]

/-- An edge `e` is *essential* if `f.toFun e = cap e` for every maximum `s`–`t` flow `f`. -/
def IsEssentialEdge (cap : Assignment Q K) (s t : V) {u v : V} (e : Q u v) : Prop :=
  ∀ f : Flow cap s t, f.IsMaximum → f.toFun e = cap e

theorem isEssentialEdge_def (cap : Assignment Q K) (s t : V) {u v : V} (e : Q u v) :
    IsEssentialEdge cap s t e = ∀ f : Flow cap s t, f.IsMaximum → f.toFun e = cap e := rfl

@[simp, grind =]
theorem isEssentialEdge_iff {cap : Assignment Q K} {s t : V} {u v : V} {e : Q u v} :
    IsEssentialEdge cap s t e ↔ ∀ f : Flow cap s t, f.IsMaximum → f.toFun e = cap e := Iff.rfl

/-- An edge `e` is *dummy* if it is not essential. -/
def IsDummyEdge (cap : Assignment Q K) (s t : V) {u v : V} (e : Q u v) : Prop :=
  ¬ IsEssentialEdge cap s t e

theorem isDummyEdge_def (cap : Assignment Q K) (s t : V) {u v : V} (e : Q u v) :
    IsDummyEdge cap s t e = ¬ IsEssentialEdge cap s t e := rfl

@[simp, grind =]
theorem isDummyEdge_iff {cap : Assignment Q K} {s t : V} {u v : V} {e : Q u v} :
    IsDummyEdge cap s t e ↔ ¬ IsEssentialEdge cap s t e := Iff.rfl

/-- An edge `e` is *dummy I* if some maximum `s`–`t` flow `f` satisfies `0 < f.toFun e < cap e`. -/
def IsDummyIEdge (cap : Assignment Q K) (s t : V) {u v : V} (e : Q u v) : Prop :=
  ∃ f : Flow cap s t, f.IsMaximum ∧ 0 < f.toFun e ∧ f.toFun e < cap e

theorem isDummyIEdge_def (cap : Assignment Q K) (s t : V) {u v : V} (e : Q u v) :
    IsDummyIEdge cap s t e =
      ∃ f : Flow cap s t, f.IsMaximum ∧ 0 < f.toFun e ∧ f.toFun e < cap e := rfl

@[simp, grind =]
theorem isDummyIEdge_iff {cap : Assignment Q K} {s t : V} {u v : V} {e : Q u v} :
    IsDummyIEdge cap s t e ↔
      ∃ f : Flow cap s t, f.IsMaximum ∧ 0 < f.toFun e ∧ f.toFun e < cap e := Iff.rfl

/-- An edge `e` is *dummy II* if `f.toFun e = 0` for every maximum `s`–`t` flow `f`. -/
def IsDummyIIEdge (cap : Assignment Q K) (s t : V) {u v : V} (e : Q u v) : Prop :=
  ∀ f : Flow cap s t, f.IsMaximum → f.toFun e = 0

theorem isDummyIIEdge_def (cap : Assignment Q K) (s t : V) {u v : V} (e : Q u v) :
    IsDummyIIEdge cap s t e = ∀ f : Flow cap s t, f.IsMaximum → f.toFun e = 0 := rfl

@[simp, grind =]
theorem isDummyIIEdge_iff {cap : Assignment Q K} {s t : V} {u v : V} {e : Q u v} :
    IsDummyIIEdge cap s t e ↔ ∀ f : Flow cap s t, f.IsMaximum → f.toFun e = 0 := Iff.rfl

/-- The set `A` of all essential edges. -/
def essentialEdges (cap : Assignment Q K) (s t : V) : Set (Σ u v : V, Q u v) :=
  {e | IsEssentialEdge cap s t e.2.2}

theorem essentialEdges_def (cap : Assignment Q K) (s t : V) :
    essentialEdges cap s t = {e | IsEssentialEdge cap s t e.2.2} := rfl

@[simp, grind =]
theorem mem_essentialEdges_iff {cap : Assignment Q K} {s t : V} {e : Σ u v : V, Q u v} :
    e ∈ essentialEdges cap s t ↔ IsEssentialEdge cap s t e.2.2 := Iff.rfl

/-- The set of all dummy edges. -/
def dummyEdges (cap : Assignment Q K) (s t : V) : Set (Σ u v : V, Q u v) :=
  {e | IsDummyEdge cap s t e.2.2}

theorem dummyEdges_def (cap : Assignment Q K) (s t : V) :
    dummyEdges cap s t = {e | IsDummyEdge cap s t e.2.2} := rfl

@[simp, grind =]
theorem mem_dummyEdges_iff {cap : Assignment Q K} {s t : V} {e : Σ u v : V, Q u v} :
    e ∈ dummyEdges cap s t ↔ IsDummyEdge cap s t e.2.2 := Iff.rfl

/-- The set `C` of all dummy I edges. -/
def dummyIEdges (cap : Assignment Q K) (s t : V) : Set (Σ u v : V, Q u v) :=
  {e | IsDummyIEdge cap s t e.2.2}

theorem dummyIEdges_def (cap : Assignment Q K) (s t : V) :
    dummyIEdges cap s t = {e | IsDummyIEdge cap s t e.2.2} := rfl

@[simp, grind =]
theorem mem_dummyIEdges_iff {cap : Assignment Q K} {s t : V} {e : Σ u v : V, Q u v} :
    e ∈ dummyIEdges cap s t ↔ IsDummyIEdge cap s t e.2.2 := Iff.rfl

/-- The set `R` of all dummy II edges. -/
def dummyIIEdges (cap : Assignment Q K) (s t : V) : Set (Σ u v : V, Q u v) :=
  {e | IsDummyIIEdge cap s t e.2.2}

theorem dummyIIEdges_def (cap : Assignment Q K) (s t : V) :
    dummyIIEdges cap s t = {e | IsDummyIIEdge cap s t e.2.2} := rfl

@[simp, grind =]
theorem mem_dummyIIEdges_iff {cap : Assignment Q K} {s t : V} {e : Σ u v : V, Q u v} :
    e ∈ dummyIIEdges cap s t ↔ IsDummyIIEdge cap s t e.2.2 := Iff.rfl

/-- An essential edge cannot be dummy I. -/
theorem IsEssentialEdge.not_isDummyIEdge {cap : Assignment Q K} {s t : V} {u v : V} {e : Q u v}
    (hA : IsEssentialEdge cap s t e) : ¬ IsDummyIEdge cap s t e := by
  rintro ⟨f, hf, -, hlt⟩; exact hlt.ne (hA f hf)

/-- A dummy I edge cannot be dummy II. -/
theorem IsDummyIEdge.not_isDummyIIEdge {cap : Assignment Q K} {s t : V} {u v : V} {e : Q u v}
    (hC : IsDummyIEdge cap s t e) : ¬ IsDummyIIEdge cap s t e := by
  rintro hR; obtain ⟨f, hf, hpos, -⟩ := hC; exact hpos.ne' (hR f hf)

/-- `essentialEdges` and `dummyIEdges` are disjoint. -/
theorem disjoint_essentialEdges_dummyIEdges (cap : Assignment Q K) (s t : V) :
    Disjoint (essentialEdges cap s t) (dummyIEdges cap s t) :=
  Set.disjoint_left.2 fun _ hA hC ↦ hA.not_isDummyIEdge hC

/-- `dummyIEdges` and `dummyIIEdges` are disjoint. -/
theorem disjoint_dummyIEdges_dummyIIEdges (cap : Assignment Q K) (s t : V) :
    Disjoint (dummyIEdges cap s t) (dummyIIEdges cap s t) :=
  Set.disjoint_left.2 fun _ hC hR ↦ hC.not_isDummyIIEdge hR

end Predicates

section Midpoint

private theorem excessAt_smul [Ring K] (c : K) (f : Assignment Q K) (v : V) :
    excessAt (c • f) v = c * excessAt f v := by
  simp only [excessAt_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The midpoint `(2⁻¹ • f₁ + 2⁻¹ • f₂)` of two ordinary `s`–`t` flows. -/
def flowMidpoint {cap : Assignment Q K} {s t : V} (f₁ f₂ : Flow cap s t) : Flow cap s t where
  toFun := (2 : K)⁻¹ • f₁.toFun + (2 : K)⁻¹ • f₂.toFun
  mem_Icc := by
    have h2 : (0 : K) < (2 : K)⁻¹ := inv_pos.2 zero_lt_two
    refine ⟨fun u v e ↦ add_nonneg (mul_nonneg h2.le (f₁.nonneg e))
      (mul_nonneg h2.le (f₂.nonneg e)), fun u v e ↦ ?_⟩
    calc (2 : K)⁻¹ * f₁.toFun e + (2 : K)⁻¹ * f₂.toFun e
        ≤ (2 : K)⁻¹ * cap e + (2 : K)⁻¹ * cap e :=
          add_le_add (mul_le_mul_of_nonneg_left (f₁.le_upper e) h2.le)
            (mul_le_mul_of_nonneg_left (f₂.le_upper e) h2.le)
      _ = cap e := by rw [← add_mul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_mul]
  conserve v hvs hvt := by
    rw [excessAt_add, excessAt_smul, excessAt_smul, f₁.conserve v hvs hvt,
      f₂.conserve v hvs hvt, mul_zero, add_zero]
  excessAt_sink_nonneg := by
    have h2 : (0 : K) < (2 : K)⁻¹ := inv_pos.2 zero_lt_two
    rw [excessAt_add, excessAt_smul, excessAt_smul]
    exact add_nonneg (mul_nonneg h2.le f₁.excessAt_sink_nonneg)
      (mul_nonneg h2.le f₂.excessAt_sink_nonneg)

@[simp, grind =]
theorem flowMidpoint_toFun {cap : Assignment Q K} {s t : V} (f₁ f₂ : Flow cap s t)
    {u v : V} (e : Q u v) :
    (flowMidpoint f₁ f₂).toFun e = (2 : K)⁻¹ * f₁.toFun e + (2 : K)⁻¹ * f₂.toFun e := rfl

@[simp, grind =]
theorem flow_val_midpoint {cap : Assignment Q K} {s t : V} (f₁ f₂ : Flow cap s t) :
    (flowMidpoint f₁ f₂).val = (2 : K)⁻¹ * f₁.val + (2 : K)⁻¹ * f₂.val := by
  rw [BoundedFlow.val_def, flowMidpoint, excessAt_add, excessAt_smul, excessAt_smul,
    ← BoundedFlow.val_def, ← BoundedFlow.val_def]

/-- The midpoint of two maximum `s`–`t` flows is a maximum `s`–`t` flow. -/
theorem isMaximum_flowMidpoint {cap : Assignment Q K} {s t : V} {f₁ f₂ : Flow cap s t}
    (hf₁ : f₁.IsMaximum) (hf₂ : f₂.IsMaximum) : (flowMidpoint f₁ f₂).IsMaximum := by
  rw [Flow.isMaximum_iff]
  intro g
  have hval : (flowMidpoint f₁ f₂).val = f₁.val := by
    rw [flow_val_midpoint, isMaximum_flow_val_eq hf₁ hf₂, ← add_mul, ← two_mul,
      mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [hval]
  exact Flow.isMaximum_iff.1 hf₁ g

/-- Every edge of a network with nonnegative capacities is essential, dummy I, or dummy II. -/
theorem isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge
    {cap : Assignment Q K} (_hcap : 0 ≤ cap) (s t : V) {u v : V} (e : Q u v) :
    IsEssentialEdge cap s t e ∨ IsDummyIEdge cap s t e ∨ IsDummyIIEdge cap s t e := by
  by_cases hA : IsEssentialEdge cap s t e
  · exact Or.inl hA
  by_cases hR : IsDummyIIEdge cap s t e
  · exact Or.inr (Or.inr hR)
  refine Or.inr (Or.inl ?_)
  simp only [isEssentialEdge_iff, not_forall] at hA
  simp only [isDummyIIEdge_iff, not_forall] at hR
  obtain ⟨f₁, hf₁, hne₁⟩ := hA
  obtain ⟨f₂, hf₂, hne₂⟩ := hR
  have hlt₁ : f₁.toFun e < cap e := lt_of_le_of_ne (f₁.le_upper e) hne₁
  have hpos₂ : 0 < f₂.toFun e := lt_of_le_of_ne (f₂.nonneg e) (Ne.symm hne₂)
  have h2 : (0 : K) < (2 : K)⁻¹ := inv_pos.2 zero_lt_two
  refine ⟨flowMidpoint f₁ f₂, isMaximum_flowMidpoint hf₁ hf₂, ?_, ?_⟩
  · rw [flowMidpoint_toFun]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h2.le (f₁.nonneg e)) (mul_pos h2 hpos₂)
  · calc (flowMidpoint f₁ f₂).toFun e
        = (2 : K)⁻¹ * f₁.toFun e + (2 : K)⁻¹ * f₂.toFun e := rfl
      _ < (2 : K)⁻¹ * cap e + (2 : K)⁻¹ * cap e :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt₁ h2)
          (mul_le_mul_of_nonneg_left (f₂.le_upper e) h2.le)
      _ = cap e := by rw [← add_mul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_mul]

/-- The sets `A`, `C`, and `R` cover all edges when capacities are nonnegative. -/
theorem essentialEdges_union_dummyIEdges_union_dummyIIEdges
    {cap : Assignment Q K} (hcap : 0 ≤ cap) (s t : V) :
    essentialEdges cap s t ∪ dummyIEdges cap s t ∪ dummyIIEdges cap s t = Set.univ := by
  ext e
  simp only [Set.mem_union, mem_essentialEdges_iff, mem_dummyIEdges_iff, mem_dummyIIEdges_iff,
    Set.mem_univ, iff_true]
  simpa [or_assoc] using isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap s t e.2.2

/-- On an edge of positive capacity, being essential and being dummy II are mutually exclusive. -/
theorem IsEssentialEdge.not_isDummyIIEdge {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {s t : V} {u v : V} {e : Q u v} (he : 0 < cap e)
    (hA : IsEssentialEdge cap s t e) : ¬ IsDummyIIEdge cap s t e := by
  intro hR
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap
  exact he.ne ((hR f hf).symm.trans (hA f hf))

/-- On an edge of positive capacity, `IsDummyEdge` is equivalent to `IsDummyIEdge ∨ IsDummyIIEdge`.
-/
theorem isDummyEdge_iff_isDummyIEdge_or_isDummyIIEdge {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {s t : V} {u v : V} {e : Q u v} (he : 0 < cap e) :
    IsDummyEdge cap s t e ↔ IsDummyIEdge cap s t e ∨ IsDummyIIEdge cap s t e := by
  constructor
  · intro hD
    exact (isEssentialEdge_or_isDummyIEdge_or_isDummyIIEdge hcap s t e).resolve_left hD
  · rintro (hC | hR) hA
    · exact hA.not_isDummyIEdge hC
    · exact hA.not_isDummyIIEdge hcap he hR

/-- When all edges have positive capacity, `dummyEdges` equals `dummyIEdges ∪ dummyIIEdges`. -/
theorem dummyEdges_eq_dummyIEdges_union_dummyIIEdges
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) (s t : V) :
    dummyEdges cap s t = dummyIEdges cap s t ∪ dummyIIEdges cap s t := by
  ext e
  simp only [mem_dummyEdges_iff, Set.mem_union, mem_dummyIEdges_iff, mem_dummyIIEdges_iff]
  exact isDummyEdge_iff_isDummyIEdge_or_isDummyIIEdge (fun _ _ e' ↦ (hcap e').le) (hcap e.2.2)

/-- When all edges have positive capacity, `essentialEdges` and `dummyIIEdges` are disjoint. -/
theorem disjoint_essentialEdges_dummyIIEdges_of_pos
    {cap : Assignment Q K} (hcap : ∀ ⦃u v : V⦄ (e : Q u v), 0 < cap e) (s t : V) :
    Disjoint (essentialEdges cap s t) (dummyIIEdges cap s t) :=
  Set.disjoint_left.2 fun e hA hR ↦
    IsEssentialEdge.not_isDummyIIEdge (cap := cap) (s := s) (t := t)
      (fun _ _ e' ↦ (hcap e').le) (hcap e.2.2) hA hR

end Midpoint

end EdgeClassification

end Papers.arxiv_2410_15718
