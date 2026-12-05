module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajitesh Srivastava, Shang-Hua Teng,
   "Overcoming Non-Submodularity: Towards Constant Approximation for Network Immunization",
   arXiv:2410.19205, https://arxiv.org/abs/2410.19205. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import CslibFrontier.GameTheory.Network.InfluenceModels
public import CslibFrontier.GameTheory.Network.InfluenceMaximization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Network Immunization (arXiv:2410.19205)

This module defines the mathematical objects of Srivastava and Teng,
*Overcoming Non-Submodularity: Towards Constant Approximation for Network Immunization*
(`arXiv:2410.19205`), reusing `Cslib.Algorithms.Lean.Submodular` and
`Cslib.GameTheory.Network.IndependentCascadeModel`.

## Main definitions

* `IsSubmodular`, `IsSupermodular`, `marginalGain`, `greedySet`, `IsGreedySequence`:
  set-function submodularity/supermodularity (Sections 2.2–2.3) and the greedy algorithm
  (Algorithm 1, `alg:greedy`).
* `liveEdgeProb`, `liveExpect`, `liveProb`, `DependsOnlyOnEdges`:
  live-edge distribution and disjoint-edge factorization for the Independent Cascade model
  (Section 2.1).
* `expectedSpread`, `survivingNodes`, `savedNodes`, `blocksTarget`, `marginalBlock`,
  `immunizationObj`, `IsOptimalNodeImmunization`:
  expected spread (Eq. (1)–(2)), immunization objective `π` (Eq. (3)), and Node Immunization
  (Problem 1, `prob:node`).
* `ImmunizationGroup`, `groupImmunizationObj`, `IsOptimalGroupImmunization`:
  group immunization policies and Problem 2 (`prob:general`).
* `IsCriticalSubset`, `minCriticalSize`, `totalDegree`, `maxIncidentProb`, `effectiveDegree`,
  `maxEffectiveDegree`, `phi`, `approxFactor`:
  critical subsets, effective degree `λ_u = (1 - p_u)^{-d_u/2} - 1`, and the factor
  `1 - exp(-φ(λ))` (Section 3.1).
-/

public section

open Cslib.Algorithms.Lean.Submodular Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

/-! ## Section 2.2: Submodular and Supermodular Set Functions -/

section SubSupermodular

/-- Submodularity of a set function `f : Finset α → β` (Section 2.2, `main.tex:238-244`),
reusing `Cslib.Algorithms.Lean.Submodular.IsSubmodular`. -/
public abbrev IsSubmodular {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    [Preorder β] (f : Finset α → β) : Prop :=
  Cslib.Algorithms.Lean.Submodular.IsSubmodular f

/-- Marginal gain `f (insert x S) - f S` of adding `x` to `S`, reusing
`Cslib.Algorithms.Lean.Submodular.marginalGain`. -/
public abbrev marginalGain {α β : Type*} [DecidableEq α] [Sub β]
    (f : Finset α → β) (S : Finset α) (x : α) : β :=
  Cslib.Algorithms.Lean.Submodular.marginalGain f S x

/-- Equivalence of the lattice and diminishing-returns characterizations of submodularity
(Section 2.2, `main.tex:238-244`). -/
theorem isSubmodular_iff_marginalGain_le {α β : Type*} [DecidableEq α] [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] {f : Finset α → β} :
    IsSubmodular f ↔
      ∀ ⦃S T : Finset α⦄ (v : α), S ⊆ T → v ∉ T → marginalGain f T v ≤ marginalGain f S v :=
  Cslib.Algorithms.Lean.Submodular.isSubmodular_iff_marginalGain_le

/-- A set function `f : Finset α → β` is **supermodular** if `f A + f B ≤ f (A ∪ B) + f (A ∩ B)`
for all finite sets `A, B` (Section 2.2, `main.tex:246-252`). -/
@[expose] def IsSupermodular {α β : Type*} [DecidableEq α] [AddCommMonoid β] [Preorder β]
    (f : Finset α → β) : Prop :=
  ∀ A B : Finset α, f A + f B ≤ f (A ∪ B) + f (A ∩ B)

/-- Supermodularity of `f` is equivalent to submodularity of `-f`. -/
theorem isSupermodular_iff_isSubmodular_neg {α β : Type*} [DecidableEq α] [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] {f : Finset α → β} :
    IsSupermodular f ↔ IsSubmodular (fun S ↦ -f S) := by
  constructor
  · intro hf A B
    have h := hf A B
    dsimp only
    rw [← neg_add, ← neg_add]
    exact neg_le_neg h
  · intro hf A B
    have h := hf A B
    dsimp only at h
    rw [← neg_add, ← neg_add] at h
    exact neg_le_neg_iff.mp h

/-- Equivalence of the lattice and increasing-returns characterizations of supermodularity
(Section 2.2, `main.tex:246-252`). -/
theorem isSupermodular_iff_marginalGain_le {α β : Type*} [DecidableEq α] [AddCommGroup β]
    [PartialOrder β] [IsOrderedAddMonoid β] {f : Finset α → β} :
    IsSupermodular f ↔
      ∀ ⦃S T : Finset α⦄ (v : α), S ⊆ T → v ∉ T → marginalGain f S v ≤ marginalGain f T v := by
  rw [isSupermodular_iff_isSubmodular_neg, isSubmodular_iff_marginalGain_le]
  constructor
  · intro h S T v hST hv
    have h' := h v hST hv
    simp only [marginalGain, Cslib.Algorithms.Lean.Submodular.marginalGain] at h' ⊢
    have hrew : ∀ A : Finset α, -f (insert v A) - -f A = -(f (insert v A) - f A) := by
      intro A; abel
    rw [hrew T, hrew S] at h'
    exact neg_le_neg_iff.mp h'
  · intro h S T v hST hv
    have h' := h v hST hv
    simp only [marginalGain, Cslib.Algorithms.Lean.Submodular.marginalGain] at h' ⊢
    have hrew : ∀ A : Finset α, -f (insert v A) - -f A = -(f (insert v A) - f A) := by
      intro A; abel
    rw [hrew T, hrew S]
    exact neg_le_neg h'

end SubSupermodular

/-! ## Section 2.3: Greedy Algorithm (Algorithm 1) -/

section Greedy

/-- The `k`-step deterministic greedy algorithm (Algorithm 1, `alg:greedy`, `main.tex:319-332`),
reusing `Cslib.Algorithms.Lean.Submodular.submodularGreedy`. -/
public abbrev greedySet {α β : Type*} [DecidableEq α] [LinearOrder β]
    (f : Finset α → β) (xs : List α) (k : ℕ) : Finset α :=
  Cslib.Algorithms.Lean.Submodular.submodularGreedy f xs k

/-- Relational specification of a valid `k`-step greedy execution (Algorithm 1, `alg:greedy`,
`main.tex:319-332`) on candidate universe `U : Finset α` with arbitrary tie-breaking:
`S 0 = ∅`, and for each `i < k`, either `S (i + 1) = S i` when `U ⊆ S i`, or `S (i + 1) =
insert v (S i)` for some `v ∈ U` maximizing `f (insert v (S i))` over all `w ∈ U`. -/
structure IsGreedySequence {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (U : Finset α)
    (k : ℕ) (S : ℕ → Finset α) : Prop where
  /-- Starts from the empty set `S 0 = ∅`. -/
  init : S 0 = ∅
  /-- Each iterate stays inside the candidate universe `U`. -/
  subset_univ : ∀ i ≤ k, S i ⊆ U
  /-- Each step either terminates when no candidates remain or inserts a greedy maximizer. -/
  step : ∀ i < k,
    (∀ w ∈ U, w ∈ S i) ∧ S (i + 1) = S i ∨
    ∃ v ∈ U, v ∉ S i ∧ S (i + 1) = insert v (S i) ∧
      ∀ w ∈ U, f (insert w (S i)) ≤ f (insert v (S i))

/-- Each step of a greedy sequence is monotone in set inclusion (`S i ⊆ S (i + 1)`). -/
theorem IsGreedySequence.subset_step {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    {U : Finset α} {k : ℕ} {S : ℕ → Finset α} (hG : IsGreedySequence f U k S)
    {i : ℕ} (hi : i < k) : S i ⊆ S (i + 1) := by
  rcases hG.step i hi with ⟨_, hEq⟩ | ⟨v, _, _, hEq, _⟩
  · rw [hEq]
  · rw [hEq]; exact Finset.subset_insert v (S i)

/-- Every step of a greedy sequence achieves at least the value of inserting any element of `U`. -/
theorem IsGreedySequence.le_step {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    {U : Finset α} {k : ℕ} {S : ℕ → Finset α} (hG : IsGreedySequence f U k S)
    {i : ℕ} (hi : i < k) {w : α} (hw : w ∈ U) :
    f (insert w (S i)) ≤ f (S (i + 1)) := by
  rcases hG.step i hi with ⟨hall, hEq⟩ | ⟨v, _, _, hEq, hmax⟩
  · rw [hEq, Finset.insert_eq_of_mem (hall w hw)]
  · rw [hEq]
    exact hmax w hw

/-- Every iterate of a greedy sequence has cardinality at most the step index. -/
theorem IsGreedySequence.card_le {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    {U : Finset α} {k : ℕ} {S : ℕ → Finset α} (hG : IsGreedySequence f U k S) :
    ∀ i ≤ k, (S i).card ≤ i := by
  intro i hi
  induction i with
  | zero => simp [hG.init]
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_le hi
    have ihm := ih (Nat.le_of_lt hm)
    rcases hG.step m hm with ⟨_, hEq⟩ | ⟨v, _, _, hEq, _⟩
    · rw [hEq]; omega
    · rw [hEq]
      exact le_trans (Finset.card_insert_le v (S m)) (Nat.add_le_add_right ihm 1)

/-- If a greedy sequence runs on a universe `U` of size at least `k`, then `|S i| = i` for all
`i ≤ k`. -/
theorem IsGreedySequence.card_eq {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    {U : Finset α} {k : ℕ} {S : ℕ → Finset α} (hG : IsGreedySequence f U k S)
    (hkU : k ≤ U.card) : ∀ i ≤ k, (S i).card = i := by
  intro i hi
  induction i with
  | zero => simp [hG.init]
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_le hi
    have ihm := ih (Nat.le_of_lt hm)
    rcases hG.step m hm with ⟨hall, _⟩ | ⟨v, _, hv, hEq, _⟩
    · have hle : U.card ≤ (S m).card := Finset.card_le_card hall
      omega
    · rw [hEq, Finset.card_insert_of_notMem hv, ihm]

/-- The deterministic `Cslib` greedy iterates `i ↦ submodularGreedy f xs i` form a valid
`IsGreedySequence` over `xs.toFinset` for any monotone `f`. -/
theorem isGreedySequence_submodularGreedy {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hmono : Monotone f) (xs : List α) (k : ℕ) :
    IsGreedySequence f xs.toFinset k (fun i ↦ submodularGreedy f xs i) where
  init := submodularGreedy_zero f xs
  subset_univ i _ := submodularGreedy_subset_toFinset f xs i
  step i _ := by
    rw [submodularGreedy_succ]
    set S := submodularGreedy f xs i
    have hfilt : (xs.eraseDups.filter (fun x ↦ decide (x ∉ S))) = [] ∨
        ∃ c₀ cs, xs.eraseDups.filter (fun x ↦ decide (x ∉ S)) = c₀ :: cs := by
      cases h : xs.eraseDups.filter (fun x ↦ decide (x ∉ S)) with
      | nil => exact Or.inl rfl
      | cons c₀ cs => exact Or.inr ⟨c₀, cs, rfl⟩
    rcases hfilt with hnil | ⟨c₀, cs, hcons⟩
    · left
      refine ⟨?_, ?_⟩
      · intro w hw
        by_contra hwS
        have hmem : w ∈ xs.eraseDups.filter (fun x ↦ decide (x ∉ S)) := by
          simp only [List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
          exact ⟨List.mem_toFinset.mp hw, hwS⟩
        rw [hnil] at hmem
        simp at hmem
      · unfold submodularGreedyStep
        rw [hnil]
    · right
      set best := (scanCandidates f S c₀ (f (insert c₀ S)) cs).1
      have hstep : submodularGreedyStep f xs.eraseDups S = insert best S := by
        unfold submodularGreedyStep
        rw [hcons]
      have hbest_mem : best ∈ c₀ :: cs :=
        scanCandidates_fst_mem f S c₀ (f (insert c₀ S)) cs
      have hbest_filt : best ∈ xs.eraseDups.filter (fun x ↦ decide (x ∉ S)) := hcons ▸ hbest_mem
      have hbest_u : best ∈ xs.toFinset := by
        have h1 := (List.mem_filter.mp hbest_filt).1
        exact List.mem_toFinset.mpr ((List.mem_eraseDups).mp h1)
      have hbest_notS : best ∉ S := by
        have h2 := (List.mem_filter.mp hbest_filt).2
        simpa using h2
      refine ⟨best, hbest_u, hbest_notS, hstep, ?_⟩
      intro w hw
      by_cases hwS : w ∈ S
      · rw [Finset.insert_eq_of_mem hwS]
        exact hmono (Finset.subset_insert best S)
      · rw [← hstep]
        exact submodularGreedyStep_max f xs.eraseDups S
          ((List.mem_eraseDups).mpr (List.mem_toFinset.mp hw)) hwS

end Greedy

/-! ## Section 2.1: Independent Cascade Live-Edge Probability and Factorization -/

section LiveEdgeProb

/-- Product Bernoulli weight of an edge subset `E` restricted to a finite edge set `U`. -/
@[expose] noncomputable def bernWeight {α : Type*} [DecidableEq α] (p : α → ℝ)
    (U E : Finset α) : ℝ :=
  ∏ a ∈ U, if a ∈ E then p a else 1 - p a

/-- Product expansion of `bernWeight`. -/
theorem bernWeight_eq_prod {α : Type*} [DecidableEq α] (p : α → ℝ) (U E : Finset α) :
    bernWeight p U E = ∏ a ∈ U, if a ∈ E then p a else 1 - p a := rfl

/-- `bernWeight` depends only on `E ∩ U`. -/
theorem bernWeight_congr_inter {α : Type*} [DecidableEq α] (p : α → ℝ) (U E : Finset α) :
    bernWeight p U E = bernWeight p U (E ∩ U) := by
  unfold bernWeight
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  simp [ha]

/-- Product Bernoulli weights over all subsets of `U` sum to `1`. -/
theorem sum_bernWeight {α : Type*} [DecidableEq α] (p : α → ℝ) (U : Finset α) :
    ∑ E ∈ U.powerset, bernWeight p U E = 1 := by
  have h1 : ∏ a ∈ U, (p a + (1 - p a)) = 1 := by
    refine Finset.prod_eq_one fun a _ ↦ ?_
    ring
  rw [← h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hEU : E ⊆ U := Finset.mem_powerset.mp hE
  unfold bernWeight
  rw [← Finset.prod_sdiff hEU, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    simp [ha]
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    have haE : a ∉ E := (Finset.mem_sdiff.mp ha).2
    simp [haE]

/-- Factoring `bernWeight` across a disjoint union `U₁ ∪ U₂`. -/
theorem bernWeight_union {α : Type*} [DecidableEq α] (p : α → ℝ)
    {U₁ U₂ : Finset α} (hdisj : Disjoint U₁ U₂) (E : Finset α) :
    bernWeight p (U₁ ∪ U₂) E = bernWeight p U₁ E * bernWeight p U₂ E :=
  Finset.prod_union hdisj

/-- Sum of `bernWeight p (U₁ ∪ U₂) E * f E` splits as a double sum over `U₁.powerset` and
`U₂.powerset` when `U₁` and `U₂` are disjoint. -/
theorem sum_bernWeight_union {α : Type*} [DecidableEq α] (p : α → ℝ)
    {U₁ U₂ : Finset α} (hdisj : Disjoint U₁ U₂) (f : Finset α → ℝ) :
    ∑ E ∈ (U₁ ∪ U₂).powerset, bernWeight p (U₁ ∪ U₂) E * f E =
      ∑ E₁ ∈ U₁.powerset, ∑ E₂ ∈ U₂.powerset,
        bernWeight p U₁ E₁ * bernWeight p U₂ E₂ * f (E₁ ∪ E₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (pair : Finset α × Finset α) _ ↦ pair.1 ∪ pair.2) ?_ ?_ ?_ ?_
  · intro ⟨E₁, E₂⟩ hpair
    rcases Finset.mem_product.mp hpair with ⟨h1, h2⟩
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
  · intro ⟨E₁, E₂⟩ h1 ⟨F₁, F₂⟩ h2 hEq
    rcases Finset.mem_product.mp h1 with ⟨hE1, hE2⟩
    rcases Finset.mem_product.mp h2 with ⟨hF1, hF2⟩
    have hE1U : E₁ ⊆ U₁ := Finset.mem_powerset.mp hE1
    have hE2U : E₂ ⊆ U₂ := Finset.mem_powerset.mp hE2
    have hF1U : F₁ ⊆ U₁ := Finset.mem_powerset.mp hF1
    have hF2U : F₂ ⊆ U₂ := Finset.mem_powerset.mp hF2
    ext a
    · constructor
      · intro ha
        have hmem : a ∈ F₁ ∪ F₂ := hEq ▸ Finset.mem_union_left E₂ ha
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hdisj (hE1U ha) (hF2U h))
      · intro ha
        have hmem : a ∈ E₁ ∪ E₂ := hEq.symm ▸ Finset.mem_union_left F₂ ha
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hdisj (hF1U ha) (hE2U h))
    · constructor
      · intro ha
        have hmem : a ∈ F₁ ∪ F₂ := hEq ▸ Finset.mem_union_right E₁ ha
        rcases Finset.mem_union.mp hmem with h | h
        · exact False.elim (Finset.disjoint_left.mp hdisj (hF1U h) (hE2U ha))
        · exact h
      · intro ha
        have hmem : a ∈ E₁ ∪ E₂ := hEq.symm ▸ Finset.mem_union_right F₁ ha
        rcases Finset.mem_union.mp hmem with h | h
        · exact False.elim (Finset.disjoint_left.mp hdisj (hE1U h) (hF2U ha))
        · exact h
  · intro E hE
    refine ⟨(E ∩ U₁, E ∩ U₂), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hE)
  · intro ⟨E₁, E₂⟩ hpair
    rcases Finset.mem_product.mp hpair with ⟨h1, h2⟩
    have hE1U : E₁ ⊆ U₁ := Finset.mem_powerset.mp h1
    have hE2U : E₂ ⊆ U₂ := Finset.mem_powerset.mp h2
    rw [bernWeight_union p hdisj]
    congr 1
    congr 1
    · unfold bernWeight
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have ha2 : a ∉ E₂ := fun h ↦ Finset.disjoint_left.mp hdisj ha (hE2U h)
      simp [ha2]
    · unfold bernWeight
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have ha1 : a ∉ E₁ := fun h ↦ Finset.disjoint_left.mp hdisj (hE1U h) ha
      simp [ha1]

/-- Realized live-edge probability `P(H)` under an `IndependentCascadeModel G`. -/
noncomputable def liveEdgeProb {V : Type*} [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (H : Digraph V) : ℝ :=
  by classical
     exact ∏ e : V × V, if H.Adj e.1 e.2 then IC.edgeProb e.1 e.2 else 1 - IC.edgeProb e.1 e.2

/-- Digraph constructed from a finite set of directed edges. -/
@[expose] def ofEdgeFinset {V : Type*} (E : Finset (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ E

/-- Edge finset of a digraph on a finite vertex type. -/
noncomputable def toEdgeFinset {V : Type*} [Fintype V] (H : Digraph V) : Finset (V × V) :=
  by classical exact Finset.univ.filter fun e : V × V ↦ H.Adj e.1 e.2

/-- Membership characterization of `toEdgeFinset`. -/
theorem mem_toEdgeFinset {V : Type*} [Fintype V] {H : Digraph V} {e : V × V} :
    e ∈ toEdgeFinset H ↔ H.Adj e.1 e.2 := by
  classical
  unfold toEdgeFinset
  simp

/-- Equivalence between `Digraph V` and `Finset (V × V)`. -/
noncomputable def digraphEquivEdges (V : Type*) [DecidableEq V] [Fintype V] :
    Digraph V ≃ Finset (V × V) where
  toFun := toEdgeFinset
  invFun := ofEdgeFinset
  left_inv H := by
    classical
    ext u v
    simp [ofEdgeFinset, toEdgeFinset]
  right_inv E := by
    classical
    ext ⟨u, v⟩
    simp [ofEdgeFinset, toEdgeFinset]

/-- `liveEdgeProb` is nonnegative for every digraph `H`. -/
theorem liveEdgeProb_nonneg {V : Type*} [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (H : Digraph V) : 0 ≤ liveEdgeProb IC H := by
  classical
  unfold liveEdgeProb
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs
  · exact IC.edgeProb_nonneg e.1 e.2
  · exact sub_nonneg.mpr (IC.edgeProb_le_one e.1 e.2)

/-- `liveEdgeProb IC H = 0` whenever `H` contains an edge not in `G`. -/
theorem liveEdgeProb_eq_zero_of_not_le {V : Type*} [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {H : Digraph V} (hnot : ¬ H ≤ G) :
    liveEdgeProb IC H = 0 := by
  classical
  unfold liveEdgeProb
  by_contra hne
  refine hnot fun u v huv ↦ ?_
  by_contra hno
  exact hne (Finset.prod_eq_zero (Finset.mem_univ (u, v))
    (by simp [huv, IC.edgeProb_eq_zero_of_not_adj u v hno]))

/-- `liveEdgeProb` matches `bernWeight` over all ordered pairs `V × V`. -/
theorem liveEdgeProb_ofEdgeFinset {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (E : Finset (V × V)) :
    liveEdgeProb IC (ofEdgeFinset E) =
      bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) Finset.univ E := by
  classical
  unfold liveEdgeProb bernWeight ofEdgeFinset
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp

/-- `liveEdgeProb IC H` equals `bernWeight` applied to `toEdgeFinset H`. -/
theorem liveEdgeProb_eq_bernWeight_toEdgeFinset {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (H : Digraph V) :
    liveEdgeProb IC H =
      bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) Finset.univ (toEdgeFinset H) := by
  have hinv : ofEdgeFinset (toEdgeFinset H) = H := (digraphEquivEdges V).left_inv H
  rw [← liveEdgeProb_ofEdgeFinset IC (toEdgeFinset H), hinv]

/-- Expected value of a real-valued function `F` over realized live-edge graphs of `IC`. -/
noncomputable def liveExpect {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (F : Digraph V → ℝ) : ℝ :=
  ∑ H : Digraph V, liveEdgeProb IC H * F H

/-- Probability of an event `P : Digraph V → Prop` over realized live-edge graphs of `IC`. -/
noncomputable def liveProb {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (P : Digraph V → Prop) : ℝ :=
  by classical exact liveExpect IC (fun H ↦ if P H then 1 else 0)

/-- Rewriting `liveExpect` as a sum over edge subsets `E ∈ univ.powerset`. -/
theorem liveExpect_eq_sum_powerset {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (F : Digraph V → ℝ) :
    liveExpect IC F =
      ∑ E ∈ (Finset.univ : Finset (V × V)).powerset,
        bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) Finset.univ E *
          F (ofEdgeFinset E) := by
  unfold liveExpect
  rw [show (Finset.univ : Finset (V × V)).powerset = Finset.univ by
    ext E; simp]
  refine Fintype.sum_equiv (digraphEquivEdges V) _ _ fun H ↦ ?_
  have hinv : ofEdgeFinset (digraphEquivEdges V H) = H := (digraphEquivEdges V).left_inv H
  rw [hinv, ← liveEdgeProb_ofEdgeFinset IC (digraphEquivEdges V H), hinv]

/-- Live-edge probabilities sum to `1`. -/
theorem sum_liveEdgeProb {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) :
    ∑ H : Digraph V, liveEdgeProb IC H = 1 := by
  have h := liveExpect_eq_sum_powerset IC (fun _ ↦ (1 : ℝ))
  simp only [liveExpect, mul_one] at h
  rw [h, sum_bernWeight]

/-- Expectation of a constant equals that constant. -/
theorem liveExpect_const {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (c : ℝ) :
    liveExpect IC (fun _ ↦ c) = c := by
  unfold liveExpect
  rw [← Finset.sum_mul, sum_liveEdgeProb, one_mul]

/-- Additivity of `liveExpect`. -/
theorem liveExpect_add {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (F₁ F₂ : Digraph V → ℝ) :
    liveExpect IC (fun H ↦ F₁ H + F₂ H) = liveExpect IC F₁ + liveExpect IC F₂ := by
  unfold liveExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Subtraction under `liveExpect`. -/
theorem liveExpect_sub {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (F₁ F₂ : Digraph V → ℝ) :
    liveExpect IC (fun H ↦ F₁ H - F₂ H) = liveExpect IC F₁ - liveExpect IC F₂ := by
  unfold liveExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication under `liveExpect`. -/
theorem liveExpect_const_mul {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (c : ℝ) (F : Digraph V → ℝ) :
    liveExpect IC (fun H ↦ c * F H) = c * liveExpect IC F := by
  unfold liveExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ ↦ by ring

/-- Finite sums commute with `liveExpect`. -/
theorem liveExpect_sum {V ι : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (s : Finset ι) (F : ι → Digraph V → ℝ) :
    liveExpect IC (fun H ↦ ∑ i ∈ s, F i H) = ∑ i ∈ s, liveExpect IC (F i) := by
  unfold liveExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Monotonicity of `liveExpect`. -/
theorem liveExpect_mono {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {F₁ F₂ : Digraph V → ℝ} (h : ∀ H, F₁ H ≤ F₂ H) :
    liveExpect IC F₁ ≤ liveExpect IC F₂ := by
  unfold liveExpect
  refine Finset.sum_le_sum fun H _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (h H) (liveEdgeProb_nonneg IC H)

/-- Monotonicity of `liveExpect` restricted to subgraphs `H ≤ G`. -/
theorem liveExpect_mono_of_le {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {F₁ F₂ : Digraph V → ℝ}
    (h : ∀ H, H ≤ G → F₁ H ≤ F₂ H) :
    liveExpect IC F₁ ≤ liveExpect IC F₂ := by
  unfold liveExpect
  refine Finset.sum_le_sum fun H _ ↦ ?_
  by_cases hle : H ≤ G
  · exact mul_le_mul_of_nonneg_left (h H hle) (liveEdgeProb_nonneg IC H)
  · rw [liveEdgeProb_eq_zero_of_not_le IC hle, zero_mul, zero_mul]

/-- `liveProb` is nonnegative. -/
theorem liveProb_nonneg {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (P : Digraph V → Prop) : 0 ≤ liveProb IC P := by
  classical
  calc (0 : ℝ) = liveExpect IC (fun _ ↦ 0) := (liveExpect_const IC 0).symm
    _ ≤ liveProb IC P := by
        unfold liveProb
        exact liveExpect_mono IC fun H ↦ by split_ifs <;> linarith

/-- `liveProb` is at most `1`. -/
theorem liveProb_le_one {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (P : Digraph V → Prop) : liveProb IC P ≤ 1 := by
  classical
  calc liveProb IC P ≤ liveExpect IC (fun _ ↦ 1) := by
        unfold liveProb
        exact liveExpect_mono IC fun H ↦ by split_ifs <;> linarith
    _ = 1 := liveExpect_const IC 1

/-- Monotonicity of `liveProb` under implication. -/
theorem liveProb_mono {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {P Q : Digraph V → Prop} (h : ∀ H, P H → Q H) :
    liveProb IC P ≤ liveProb IC Q := by
  classical
  unfold liveProb
  refine liveExpect_mono IC fun H ↦ ?_
  split_ifs with hP hQ
  · exact le_rfl
  · exact False.elim (hQ (h H hP))
  · linarith
  · exact le_rfl

/-- `liveProb` of the impossible event is `0`. -/
theorem liveProb_false {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) : liveProb IC (fun _ ↦ False) = 0 := by
  unfold liveProb
  simpa using liveExpect_const IC 0

/-- `liveProb` of the certain event is `1`. -/
theorem liveProb_true {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) : liveProb IC (fun _ ↦ True) = 1 := by
  unfold liveProb
  simpa using liveExpect_const IC 1

/-- `liveProb` of the complement event equals `1 - liveProb IC P`. -/
theorem liveProb_not {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (P : Digraph V → Prop) :
    liveProb IC (fun H ↦ ¬ P H) = 1 - liveProb IC P := by
  classical
  have h1 : (1 : ℝ) - liveProb IC P =
      liveExpect IC (fun H ↦ (1 : ℝ) - if P H then 1 else 0) := by
    rw [liveExpect_sub, liveExpect_const]
    rfl
  rw [h1]
  unfold liveProb
  congr 1; funext H
  by_cases hP : P H <;> simp [hP]

/-- Additivity of `liveProb` for disjoint events. -/
theorem liveProb_or_of_disjoint {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {P Q : Digraph V → Prop}
    (hdisj : ∀ H, ¬ (P H ∧ Q H)) :
    liveProb IC (fun H ↦ P H ∨ Q H) = liveProb IC P + liveProb IC Q := by
  classical
  unfold liveProb
  rw [← liveExpect_add]
  congr 1; funext H
  by_cases hP : P H
  · have hQ : ¬ Q H := fun hQ ↦ hdisj H ⟨hP, hQ⟩
    simp [hP, hQ]
  · by_cases hQ : Q H <;> simp [hP, hQ]

/-- Congruence of `liveProb` for pointwise equivalent events. -/
theorem liveProb_congr {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {P Q : Digraph V → Prop} (h : ∀ H, P H ↔ Q H) :
    liveProb IC P = liveProb IC Q := by
  classical
  unfold liveProb
  congr 1; funext H
  by_cases hP : P H
  · simp [hP, (h H).mp hP]
  · simp [hP, mt (h H).mpr hP]

/-- Congruence of `liveExpect` for pointwise equal functions on subgraphs `H ≤ G`. -/
theorem liveExpect_congr_of_le {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {F₁ F₂ : Digraph V → ℝ}
    (h : ∀ H, H ≤ G → F₁ H = F₂ H) :
    liveExpect IC F₁ = liveExpect IC F₂ :=
  le_antisymm
    (liveExpect_mono_of_le IC fun H hle ↦ (h H hle).le)
    (liveExpect_mono_of_le IC fun H hle ↦ (h H hle).ge)

/-- Congruence of `liveProb` for events equivalent on subgraphs `H ≤ G`. -/
theorem liveProb_congr_of_le {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {P Q : Digraph V → Prop}
    (h : ∀ H, H ≤ G → (P H ↔ Q H)) :
    liveProb IC P = liveProb IC Q := by
  classical
  unfold liveProb
  refine liveExpect_congr_of_le IC fun H hle ↦ ?_
  by_cases hP : P H
  · simp [hP, (h H hle).mp hP]
  · simp [hP, mt (h H hle).mpr hP]

/-- Probability of a finite disjunction of pairwise disjoint events equals the sum of their
probabilities. -/
theorem liveProb_exists_of_pairwiseDisjoint {V ι : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (s : Finset ι)
    (P : ι → Digraph V → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ H, ¬ (P i H ∧ P j H)) :
    liveProb IC (fun H ↦ ∃ i ∈ s, P i H) = ∑ i ∈ s, liveProb IC (P i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : liveProb IC (fun _ ↦ False) = 0 := by
      unfold liveProb
      simpa using liveExpect_const IC 0
    rw [← h0]
    exact liveProb_congr IC fun _ ↦ by simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : liveProb IC (fun H ↦ ∃ i ∈ insert a t, P i H) =
        liveProb IC (fun H ↦ P a H ∨ ∃ i ∈ t, P i H) :=
      liveProb_congr IC fun H ↦ by simp [Finset.mem_insert]
    rw [hEq, liveProb_or_of_disjoint]
    · rw [ih (fun i hi j hj hij H ↦
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij H)]
    · rintro H ⟨hPa, i, hit, hPi⟩
      have hne : a ≠ i := fun h ↦ ha (h ▸ hit)
      exact hdisj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hit) hne H ⟨hPa, hPi⟩

/-- Union bound for `liveProb` over a finite index set. -/
theorem liveProb_exists_le_sum {V ι : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (s : Finset ι) (P : ι → Digraph V → Prop) :
    liveProb IC (fun H ↦ ∃ i ∈ s, P i H) ≤ ∑ i ∈ s, liveProb IC (P i) := by
  classical
  unfold liveProb
  rw [← liveExpect_sum]
  refine liveExpect_mono IC fun H ↦ ?_
  by_cases hex : ∃ i ∈ s, P i H
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨i, hi, hPi⟩
    calc (1 : ℝ) = (if P i H then 1 else 0) := by simp [hPi]
      _ ≤ ∑ j ∈ s, (if P j H then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun j ↦ if P j H then (1 : ℝ) else 0)
            (fun j _ ↦ by split_ifs <;> linarith) hi
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith

/-- Predicate asserting that `F : Digraph V → α` depends only on the live/dead status of edges in
`U : Finset (V × V)`. -/
@[expose] def DependsOnlyOnEdges {V α : Type*} (U : Finset (V × V)) (F : Digraph V → α) : Prop :=
  ∀ H₁ H₂ : Digraph V, (∀ e ∈ U, H₁.Adj e.1 e.2 ↔ H₂.Adj e.1 e.2) → F H₁ = F H₂

/-- Marginalization lemma: if `F` depends only on edges in `U`, its expectation reduces to a sum
over `U.powerset`. -/
theorem liveExpect_eq_sum_powerset_subset {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) {U : Finset (V × V)}
    {F : Digraph V → ℝ} (hF : DependsOnlyOnEdges U F) :
    liveExpect IC F =
      ∑ E ∈ U.powerset,
        bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) U E * F (ofEdgeFinset E) := by
  rw [liveExpect_eq_sum_powerset]
  have huniv : (Finset.univ : Finset (V × V)) = U ∪ Uᶜ := (Finset.union_compl U).symm
  have hdisj : Disjoint U Uᶜ := disjoint_compl_right
  rw [huniv, sum_bernWeight_union _ hdisj]
  refine Finset.sum_congr rfl fun E₁ hE₁ ↦ ?_
  have hcongr : ∀ E₂ ∈ Uᶜ.powerset,
      F (ofEdgeFinset (E₁ ∪ E₂)) = F (ofEdgeFinset E₁) := by
    intro E₂ hE₂
    refine hF _ _ fun e he ↦ ?_
    have he2 : e ∉ E₂ := fun h ↦
      Finset.disjoint_left.mp hdisj he (Finset.mem_powerset.mp hE₂ h)
    simp [ofEdgeFinset, he2]
  calc ∑ E₂ ∈ Uᶜ.powerset,
        bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) U E₁ *
          bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) Uᶜ E₂ *
          F (ofEdgeFinset (E₁ ∪ E₂))
      = ∑ E₂ ∈ Uᶜ.powerset,
          (bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) U E₁ * F (ofEdgeFinset E₁)) *
            bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) Uᶜ E₂ := by
        refine Finset.sum_congr rfl fun E₂ hE₂ ↦ ?_
        rw [hcongr E₂ hE₂]; ring
    _ = (bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) U E₁ * F (ofEdgeFinset E₁)) *
          ∑ E₂ ∈ Uᶜ.powerset, bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) Uᶜ E₂ := by
        rw [← Finset.mul_sum]
    _ = bernWeight (fun e : V × V ↦ IC.edgeProb e.1 e.2) U E₁ * F (ofEdgeFinset E₁) := by
        rw [sum_bernWeight, mul_one]

/-- Independence of disjoint edge sets: if `F₁` depends only on edges in `U₁` and `F₂` depends only
on edges in `U₂` with `Disjoint U₁ U₂`, then `𝔼[F₁ · F₂] = 𝔼[F₁] · 𝔼[F₂]`. -/
theorem liveExpect_mul_of_disjoint_support {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) {U₁ U₂ : Finset (V × V)}
    (hdisj : Disjoint U₁ U₂) {F₁ F₂ : Digraph V → ℝ}
    (hF₁ : DependsOnlyOnEdges U₁ F₁) (hF₂ : DependsOnlyOnEdges U₂ F₂) :
    liveExpect IC (fun H ↦ F₁ H * F₂ H) = liveExpect IC F₁ * liveExpect IC F₂ := by
  have hprod : DependsOnlyOnEdges (U₁ ∪ U₂) (fun H ↦ F₁ H * F₂ H) := by
    intro H₁ H₂ h
    dsimp only
    rw [hF₁ H₁ H₂ fun e he ↦ h e (Finset.mem_union_left U₂ he),
      hF₂ H₁ H₂ fun e he ↦ h e (Finset.mem_union_right U₁ he)]
  rw [liveExpect_eq_sum_powerset_subset IC hprod,
    liveExpect_eq_sum_powerset_subset IC hF₁,
    liveExpect_eq_sum_powerset_subset IC hF₂,
    sum_bernWeight_union _ hdisj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun E₁ hE₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E₂ hE₂ ↦ ?_
  have h1 : F₁ (ofEdgeFinset (E₁ ∪ E₂)) = F₁ (ofEdgeFinset E₁) := by
    refine hF₁ _ _ fun e he ↦ ?_
    have he2 : e ∉ E₂ := fun h ↦
      Finset.disjoint_left.mp hdisj he (Finset.mem_powerset.mp hE₂ h)
    simp [ofEdgeFinset, he2]
  have h2 : F₂ (ofEdgeFinset (E₁ ∪ E₂)) = F₂ (ofEdgeFinset E₂) := by
    refine hF₂ _ _ fun e he ↦ ?_
    have he1 : e ∉ E₁ := fun h ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_powerset.mp hE₁ h) he
    simp [ofEdgeFinset, he1]
  rw [h1, h2]; ring

/-- Independence of two events depending on disjoint edge sets. -/
theorem liveProb_and_of_disjoint_support {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) {U₁ U₂ : Finset (V × V)}
    (hdisj : Disjoint U₁ U₂) {P₁ P₂ : Digraph V → Prop}
    (hP₁ : DependsOnlyOnEdges U₁ P₁) (hP₂ : DependsOnlyOnEdges U₂ P₂) :
    liveProb IC (fun H ↦ P₁ H ∧ P₂ H) = liveProb IC P₁ * liveProb IC P₂ := by
  classical
  unfold liveProb
  have hF₁ : DependsOnlyOnEdges U₁ (fun H ↦ if P₁ H then (1 : ℝ) else 0) := by
    intro H₁ H₂ h; dsimp only; rw [hP₁ H₁ H₂ h]
  have hF₂ : DependsOnlyOnEdges U₂ (fun H ↦ if P₂ H then (1 : ℝ) else 0) := by
    intro H₁ H₂ h; dsimp only; rw [hP₂ H₁ H₂ h]
  rw [← liveExpect_mul_of_disjoint_support IC hdisj hF₁ hF₂]
  congr 1; funext H
  by_cases h1 : P₁ H <;> by_cases h2 : P₂ H <;> simp [h1, h2]

/-- Probability that a single directed edge `(u, v)` is live equals `IC.edgeProb u v`. -/
theorem liveProb_edge {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (u v : V) :
    liveProb IC (fun H ↦ H.Adj u v) = IC.edgeProb u v := by
  classical
  unfold liveProb
  have hdep : DependsOnlyOnEdges {(u, v)} (fun H ↦ if H.Adj u v then (1 : ℝ) else 0) := by
    intro H₁ H₂ h
    have huv := h (u, v) (Finset.mem_singleton_self _)
    simp [huv]
  rw [liveExpect_eq_sum_powerset_subset IC hdep]
  have hp : ({(u, v)} : Finset (V × V)).powerset = {∅, {(u, v)}} := by
    ext E; simp [Finset.subset_singleton_iff]
  rw [hp, Finset.sum_pair (by simp)]
  simp [bernWeight, ofEdgeFinset]

end LiveEdgeProb

/-! ## Sections 2.1 & 2.3: Expected Spread and Immunization Objective -/

section ImmunizationObj

/-- Expected weighted spread `σ(I) = 𝔼_{H ∼ IC}[∑_{t ∈ reachable(H, I)} a_t]`
(Eq. (1), `main.tex:220-222`). -/
noncomputable def expectedSpread {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (a : V → ℝ) (I : Finset V) : ℝ :=
  liveExpect IC (fun H ↦ ∑ t ∈ liveReachable H I, a t)

/-- Linearity of expected spread (Eq. (2), `main.tex:224-229`):
`σ(I) = ∑_t a_t · P(t is reachable from I)`. -/
theorem expectedSpread_eq_sum_reachProb {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (a : V → ℝ) (I : Finset V) :
    expectedSpread IC a I =
      ∑ t : V, a t * liveProb IC (fun H ↦ t ∈ liveReachable H I) := by
  classical
  unfold expectedSpread liveProb
  have hrew : ∀ H : Digraph V,
      ∑ t ∈ liveReachable H I, a t =
        ∑ t : V, a t * (if t ∈ liveReachable H I then (1 : ℝ) else 0) := by
    intro H
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hrew, liveExpect_sum, liveExpect_const_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1; unfold liveExpect
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  by_cases ht : t ∈ liveReachable H I <;> simp [ht]

/-- Uniform-target formulation of Eq. (2) (`main.tex:226-229`):
`σ(I) = n · (∑_t (1/n) · a_t · P(t is reachable from I))` for nonempty `V`. -/
theorem expectedSpread_eq_card_mul_avg {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ) (I : Finset V) :
    expectedSpread IC a I =
      (Fintype.card V : ℝ) *
        ∑ t : V, ((1 : ℝ) / Fintype.card V) * a t *
          liveProb IC (fun H ↦ t ∈ liveReachable H I) := by
  rw [expectedSpread_eq_sum_reachProb, Finset.mul_sum]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Finset.sum_congr rfl fun t _ ↦ by field_simp [hcard]

/-- Induced live-edge digraph obtained by removing all edges incident to immunized vertices `S`. -/
@[expose] def removeNodes {V : Type*} (H : Digraph V) (S : Finset V) : Digraph V where
  Adj u v := H.Adj u v ∧ u ∉ S ∧ v ∉ S

/-- Vertices still reachable from `I` after immunizing (removing) vertices `S` in live graph `H`. -/
noncomputable def survivingNodes {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I S : Finset V) : Finset V :=
  liveReachable (removeNodes H S) (I \ S)

/-- Membership characterization of `survivingNodes`: `t` survives iff there is a directed path from
some `s ∈ I \ S` to `t` in `removeNodes H S`. -/
theorem mem_survivingNodes {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I S : Finset V} {t : V} :
    t ∈ survivingNodes H I S ↔
      ∃ s ∈ I \ S, Relation.ReflTransGen (removeNodes H S).Adj s t :=
  mem_liveReachable

/-- No immunized node belongs to `survivingNodes H I S`. -/
theorem notMem_survivingNodes_of_mem {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I S : Finset V} {t : V} (ht : t ∈ S) :
    t ∉ survivingNodes H I S := by
  rw [mem_survivingNodes]
  rintro ⟨s, hs, hp⟩
  cases hp with
  | refl => exact (Finset.mem_sdiff.mp hs).2 ht
  | tail _ hadj => exact hadj.2.2 ht

/-- Removing no nodes leaves reachability unchanged. -/
theorem survivingNodes_empty {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) :
    survivingNodes H I ∅ = liveReachable H I := by
  ext t
  simp only [mem_survivingNodes, Finset.sdiff_empty, mem_liveReachable]
  have hAdj : (removeNodes H ∅).Adj = H.Adj := by
    funext u v; simp [removeNodes]
  rw [hAdj]

/-- `survivingNodes` is antitone in the immunized set `S`. -/
theorem survivingNodes_anti {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    survivingNodes H I S₂ ⊆ survivingNodes H I S₁ := by
  intro t ht
  rcases mem_survivingNodes.mp ht with ⟨s, hs, hp⟩
  clear ht
  refine mem_survivingNodes.mpr ⟨s, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1,
    fun h1 ↦ (Finset.mem_sdiff.mp hs).2 (h h1)⟩, ?_⟩
  induction hp with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail ⟨hadj.1, fun h1 ↦ hadj.2.1 (h h1), fun h2 ↦ hadj.2.2 (h h2)⟩

/-- Every surviving node was originally reachable from `I`. -/
theorem survivingNodes_subset_liveReachable {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I S : Finset V) :
    survivingNodes H I S ⊆ liveReachable H I := by
  rw [← survivingNodes_empty H I]
  exact survivingNodes_anti H I (Finset.empty_subset S)

/-- Nodes saved from `I` by immunizing `S` in live-edge graph `H`: originally reachable from `I`,
but no longer reachable after removing `S`. -/
noncomputable def savedNodes {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I S : Finset V) : Finset V :=
  liveReachable H I \ survivingNodes H I S

/-- Membership characterization of `savedNodes`. -/
theorem mem_savedNodes {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I S : Finset V} {t : V} :
    t ∈ savedNodes H I S ↔ t ∈ liveReachable H I ∧ t ∉ survivingNodes H I S := by
  unfold savedNodes
  exact Finset.mem_sdiff

/-- `savedNodes H I ∅ = ∅`. -/
theorem savedNodes_empty {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) : savedNodes H I ∅ = ∅ := by
  simp [savedNodes, survivingNodes_empty]

/-- `savedNodes` is monotone in the immunized set `S`. -/
theorem monotone_savedNodes {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) : Monotone (savedNodes H I) := by
  intro S₁ S₂ h
  exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (survivingNodes_anti H I h)

/-- Indicator `X(S)` (`main.tex:483`): `t` is saved from `I` by `S` in live-edge graph `H`. -/
@[expose] def blocksTarget {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) (t : V) (S : Finset V) : Prop :=
  t ∈ savedNodes H I S

/-- Characterization of `blocksTarget`: `t` lies in `savedNodes H I S`. -/
theorem blocksTarget_iff {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I : Finset V} {t : V} {S : Finset V} :
    blocksTarget H I t S ↔ t ∈ savedNodes H I S := Iff.rfl

/-- Marginal blocking event `D(A|B) = 1` (`main.tex:406, 484`): `A ∪ B` saves `t` from `I` in `H`,
while `B` alone does not. -/
@[expose] def marginalBlock {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) (t : V) (A B : Finset V) : Prop :=
  blocksTarget H I t (A ∪ B) ∧ ¬ blocksTarget H I t B

/-- Characterization of `marginalBlock`: `A ∪ B` blocks `t` while `B` alone does not. -/
theorem marginalBlock_iff {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I : Finset V} {t : V} {A B : Finset V} :
    marginalBlock H I t A B ↔ blocksTarget H I t (A ∪ B) ∧ ¬ blocksTarget H I t B := Iff.rfl

/-- Monotonicity of `blocksTarget` in the immunized set `S`. -/
theorem blocksTarget_mono {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I : Finset V} {t : V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (hb : blocksTarget H I t S₁) : blocksTarget H I t S₂ :=
  monotone_savedNodes H I h hb

/-- Immunization objective `π(S) = 𝔼_{H ∼ IC}[∑_{t ∈ savedNodes H I S} a_t]`
(Eq. (3), `main.tex:280-283`). -/
noncomputable def immunizationObj {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (a : V → ℝ) (I S : Finset V) : ℝ :=
  liveExpect IC (fun H ↦ ∑ t ∈ savedNodes H I S, a t)

/-- `π(∅) = 0`. -/
theorem immunizationObj_empty {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (a : V → ℝ) (I : Finset V) :
    immunizationObj IC a I ∅ = 0 := by
  unfold immunizationObj
  simp [savedNodes_empty, liveExpect_const]

/-- `π` is monotone whenever node utilities `a` are nonnegative. -/
theorem monotone_immunizationObj {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) (I : Finset V) :
    Monotone (immunizationObj IC a I) := by
  intro S₁ S₂ h
  unfold immunizationObj
  refine liveExpect_mono IC fun H ↦ ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (monotone_savedNodes H I h)
    fun v _ _ ↦ ha v

/-- Linearity of the immunization objective (Eq. (3), `main.tex:282`):
`π(S) = ∑_t a_t · P(t is saved from I by S)`. -/
theorem immunizationObj_eq_sum_savedProb {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (a : V → ℝ) (I S : Finset V) :
    immunizationObj IC a I S =
      ∑ t : V, a t * liveProb IC (fun H ↦ blocksTarget H I t S) := by
  classical
  unfold immunizationObj liveProb blocksTarget
  have hrew : ∀ H : Digraph V,
      ∑ t ∈ savedNodes H I S, a t =
        ∑ t : V, a t * (if t ∈ savedNodes H I S then (1 : ℝ) else 0) := by
    intro H
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hrew, liveExpect_sum, liveExpect_const_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1; unfold liveExpect
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  by_cases ht : t ∈ savedNodes H I S <;> simp [ht]

/-- Uniform-target formulation of Eq. (3) (`main.tex:282`):
`π(S) = n · ∑_t (1/n) · a_t · P(t is saved from I by S)` for nonempty `V`. -/
theorem immunizationObj_eq_card_mul_avg {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ) (I S : Finset V) :
    immunizationObj IC a I S =
      (Fintype.card V : ℝ) *
        ∑ t : V, ((1 : ℝ) / Fintype.card V) * a t *
          liveProb IC (fun H ↦ blocksTarget H I t S) := by
  rw [immunizationObj_eq_sum_savedProb, Finset.mul_sum]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Finset.sum_congr rfl fun t _ ↦ by field_simp [hcard]

/-- Deterministic live-edge evaluation: if every edge of `G` has probability `1`, then
`liveExpect IC F = F G`. -/
theorem liveExpect_deterministic {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (hdet : ∀ u v, G.Adj u v → IC.edgeProb u v = 1)
    (F : Digraph V → ℝ) : liveExpect IC F = F G := by
  classical
  unfold liveExpect
  rw [Finset.sum_eq_single G]
  · have h1 : liveEdgeProb IC G = 1 := by
      unfold liveEdgeProb
      refine Finset.prod_eq_one fun e _ ↦ ?_
      by_cases hadj : G.Adj e.1 e.2
      · simp [hadj, hdet e.1 e.2 hadj]
      · simp [hadj, IC.edgeProb_eq_zero_of_not_adj e.1 e.2 hadj]
    rw [h1, one_mul]
  · intro H _ hne
    have hzero : liveEdgeProb IC H = 0 := by
      unfold liveEdgeProb
      have hex : ∃ u v, ¬ (H.Adj u v ↔ G.Adj u v) := by
        by_contra hall
        push Not at hall
        exact hne (Digraph.ext (funext fun u ↦ funext fun v ↦ propext (hall u v)))
      rcases hex with ⟨u, v, huv⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (u, v)) ?_
      by_cases hH : H.Adj u v
      · have hG : ¬ G.Adj u v := fun hG ↦ huv ⟨fun _ ↦ hG, fun _ ↦ hH⟩
        simp [hH, IC.edgeProb_eq_zero_of_not_adj u v hG]
      · have hG : G.Adj u v := by
          by_contra hG
          exact huv ⟨fun h ↦ False.elim (hH h), fun h ↦ False.elim (hG h)⟩
        simp [hH, hdet u v hG]
    rw [hzero, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ G))

/-- On a deterministic graph (every edge probability `1`), `π(S)` equals the deterministic sum of
utilities of nodes saved from `I` by `S`. -/
theorem immunizationObj_deterministic {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (hdet : ∀ u v, G.Adj u v → IC.edgeProb u v = 1)
    (a : V → ℝ) (I S : Finset V) :
    immunizationObj IC a I S = ∑ t ∈ savedNodes G I S, a t :=
  liveExpect_deterministic IC hdet _

/-- Problem 1 (Node Immunization, `prob:node`, `main.tex:293-296`): `S*` is optimal among sets of
cardinality at most `k`. -/
def IsOptimalNodeImmunization {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (a : V → ℝ) (I : Finset V) (k : ℕ)
    (S_opt : Finset V) : Prop :=
  S_opt.card ≤ k ∧
    ∀ S : Finset V, S.card ≤ k → immunizationObj IC a I S ≤ immunizationObj IC a I S_opt

end ImmunizationObj

/-! ## Section 2.3: Immunization Groups and Group Immunization (Problem 2) -/

section GroupImmunization

/-- An **immunization group** `V_j = (U_j, ρ_j)` (Section 2.3, `main.tex:298-300`):
a node set `nodes` equipped with a probability distribution `prob` over immunized subsets of `nodes`
that is independent of the epidemic process. -/
@[ext]
structure ImmunizationGroup (V : Type*) [DecidableEq V] [Fintype V] where
  /-- Underlying subset of candidate nodes `U_j`. -/
  nodes : Finset V
  /-- Probability `ρ_j(A)` that exactly subset `A` accepts the vaccine when the group is chosen. -/
  prob : Finset V → ℝ
  /-- Acceptance probabilities are nonnegative. -/
  prob_nonneg : ∀ A : Finset V, 0 ≤ prob A
  /-- Only subsets of `nodes` receive positive probability. -/
  prob_eq_zero_of_not_subset : ∀ A : Finset V, ¬ A ⊆ nodes → prob A = 0
  /-- Total probability mass over all subsets is `1`. -/
  sum_prob : ∑ A : Finset V, prob A = 1

/-- Joint product weight of a vaccine-acceptance realization `A : ι → Finset V` across a finite
family of immunization groups `g : ι → ImmunizationGroup V`. -/
noncomputable def groupAcceptWeight {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι]
    (g : ι → ImmunizationGroup V) (A : ι → Finset V) : ℝ :=
  ∏ j : ι, (g j).prob (A j)

/-- Equation lemma expanding `groupAcceptWeight` as a product over groups. -/
theorem groupAcceptWeight_eq_prod {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι]
    (g : ι → ImmunizationGroup V) (A : ι → Finset V) :
    groupAcceptWeight g A = ∏ j : ι, (g j).prob (A j) := by rfl

/-- `groupAcceptWeight` is nonnegative. -/
theorem groupAcceptWeight_nonneg {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι]
    (g : ι → ImmunizationGroup V) (A : ι → Finset V) : 0 ≤ groupAcceptWeight g A :=
  Finset.prod_nonneg fun j _ ↦ (g j).prob_nonneg (A j)

/-- Joint acceptance weights over all realizations sum to `1`. -/
theorem sum_groupAcceptWeight {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] (g : ι → ImmunizationGroup V) :
    ∑ A : ι → Finset V, groupAcceptWeight g A = 1 := by
  classical
  unfold groupAcceptWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ (g j).sum_prob

/-- Group immunization objective `π(𝒮)` (Section 2.3, `main.tex:306-311`): expected utility saved
when selecting groups `𝒮 : Finset ι`, averaging over independent acceptance realizations. -/
noncomputable def groupImmunizationObj {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ)
    (I : Finset V) (g : ι → ImmunizationGroup V) (S : Finset ι) : ℝ :=
  ∑ A : ι → Finset V, groupAcceptWeight g A * immunizationObj IC a I (S.biUnion A)

/-- Equation lemma expanding `groupImmunizationObj` as the expectation over acceptance
realizations. -/
theorem groupImmunizationObj_eq_sum {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ)
    (I : Finset V) (g : ι → ImmunizationGroup V) (S : Finset ι) :
    groupImmunizationObj IC a I g S =
      ∑ A : ι → Finset V, groupAcceptWeight g A * immunizationObj IC a I (S.biUnion A) := by rfl

/-- `groupImmunizationObj` vanishes on the empty set of groups. -/
theorem groupImmunizationObj_empty {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ)
    (I : Finset V) (g : ι → ImmunizationGroup V) :
    groupImmunizationObj IC a I g ∅ = 0 := by
  unfold groupImmunizationObj
  simp [immunizationObj_empty]

/-- `groupImmunizationObj` is monotone in the selected set of groups whenever `a ≥ 0`. -/
theorem monotone_groupImmunizationObj {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] {G : Digraph V} (IC : IndependentCascadeModel G) {a : V → ℝ}
    (ha : ∀ v, 0 ≤ a v) (I : Finset V) (g : ι → ImmunizationGroup V) :
    Monotone (groupImmunizationObj IC a I g) := by
  intro S₁ S₂ h
  unfold groupImmunizationObj
  refine Finset.sum_le_sum fun A _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (monotone_immunizationObj IC ha I (Finset.biUnion_subset_biUnion_of_subset_left A h))
    (groupAcceptWeight_nonneg g A)

/-- Deterministic singleton immunization group `({v}, δ_{v})`, embedding Node Immunization into
Group Immunization. -/
noncomputable def singletonGroup {V : Type*} [DecidableEq V] [Fintype V] (v : V) :
    ImmunizationGroup V where
  nodes := {v}
  prob A := if A = {v} then 1 else 0
  prob_nonneg A := by split_ifs <;> linarith
  prob_eq_zero_of_not_subset A h := by
    have hne : A ≠ {v} := fun heq ↦ h (heq ▸ Finset.Subset.rfl)
    simp [hne]
  sum_prob := by simp

/-- On deterministic singleton groups indexed by `f : ι → V`, `groupImmunizationObj` equals
`immunizationObj` evaluated on `S.image f`. -/
theorem groupImmunizationObj_singletonGroup_comp {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ)
    (I : Finset V) (f : ι → V) (S : Finset ι) :
    groupImmunizationObj IC a I (fun j ↦ singletonGroup (f j)) S =
      immunizationObj IC a I (S.image f) := by
  classical
  unfold groupImmunizationObj
  let A₀ : ι → Finset V := fun j ↦ {f j}
  rw [Finset.sum_eq_single A₀]
  · have hw : groupAcceptWeight (fun j ↦ singletonGroup (f j)) A₀ = 1 := by
      unfold groupAcceptWeight
      refine Finset.prod_eq_one fun j _ ↦ by simp [singletonGroup, A₀]
    have hbi : S.biUnion A₀ = S.image f := by
      ext v; simp [A₀, eq_comm]
    rw [hw, one_mul, hbi]
  · intro A _ hne
    have hex : ∃ j, A j ≠ A₀ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨j, hj⟩
    have hw : groupAcceptWeight (fun j ↦ singletonGroup (f j)) A = 0 := by
      unfold groupAcceptWeight
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [singletonGroup, A₀, hj])
    rw [hw, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ A₀))

/-- On deterministic singleton groups, `groupImmunizationObj` coincides with `immunizationObj`. -/
theorem groupImmunizationObj_singletonGroup {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ) (I S : Finset V) :
    groupImmunizationObj IC a I (singletonGroup (V := V)) S = immunizationObj IC a I S := by
  classical
  unfold groupImmunizationObj
  let A₀ : V → Finset V := fun v ↦ {v}
  rw [Finset.sum_eq_single A₀]
  · have hw : groupAcceptWeight (singletonGroup (V := V)) A₀ = 1 := by
      unfold groupAcceptWeight singletonGroup
      exact Finset.prod_eq_one fun v _ ↦ by simp [A₀]
    have hbi : S.biUnion A₀ = S := by
      ext v; simp [A₀]
    rw [hw, one_mul, hbi]
  · intro A _ hne
    have hex : ∃ v : V, A v ≠ {v} := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨v, hv⟩
    have hw : groupAcceptWeight (singletonGroup (V := V)) A = 0 := by
      unfold groupAcceptWeight
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [singletonGroup, hv])
    rw [hw, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ A₀))

/-- Problem 2 (Group Immunization, `prob:general`, `main.tex:306-311`): `𝒮*` is optimal among
group subsets of cardinality at most `k`. -/
def IsOptimalGroupImmunization {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ)
    (I : Finset V) (g : ι → ImmunizationGroup V) (k : ℕ) (S_opt : Finset ι) : Prop :=
  S_opt.card ≤ k ∧
    ∀ S : Finset ι, S.card ≤ k →
      groupImmunizationObj IC a I g S ≤ groupImmunizationObj IC a I g S_opt

end GroupImmunization

/-! ## Section 3.1: Critical Subsets, Effective Degree, and Approximation Factor -/

section CriticalAndDegree

/-- A subset `S' ⊆ S*` is a **critical subset** with respect to `(H, I, t, S*, S_i)`
(Section 3.1, `main.tex:408-410`) if `S_i ∪ S'` blocks `t` from `I` in `H` while `S_i` does not,
and `S'` has minimum cardinality among all subsets of `S*` with this property. -/
structure IsCriticalSubset {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) (t : V) (S_star S_i S' : Finset V) : Prop where
  /-- Critical subset lies in `S*`. -/
  subset : S' ⊆ S_star
  /-- `S_i` alone does not block `t`. -/
  not_blocked : ¬ blocksTarget H I t S_i
  /-- `S_i ∪ S'` blocks `t`. -/
  blocked : blocksTarget H I t (S_i ∪ S')
  /-- `S'` has minimum cardinality among subsets of `S*` whose union with `S_i` blocks `t`. -/
  min_card : ∀ T : Finset V, T ⊆ S_star → blocksTarget H I t (S_i ∪ T) → S'.card ≤ T.card

/-- Minimum size `|S'|` of a critical subset `S' ⊆ S*` when `marginalBlock H I t S* S_i` holds,
and `0` otherwise. -/
noncomputable def minCriticalSize {V : Type*} [DecidableEq V] [Fintype V]
    (H : Digraph V) (I : Finset V) (t : V) (S_star S_i : Finset V) : ℕ :=
  by classical
     exact if h : marginalBlock H I t S_star S_i then
       Nat.find (show ∃ n : ℕ, ∃ S' ⊆ S_star, S'.card = n ∧ blocksTarget H I t (S_i ∪ S') from
         ⟨S_star.card, S_star, Finset.Subset.rfl, rfl, by
           simpa [Finset.union_comm] using h.1⟩)
     else 0

/-- When `marginalBlock H I t S* S_i` holds, there exists a critical subset of cardinality
`minCriticalSize H I t S* S_i`. -/
theorem exists_isCriticalSubset_of_marginalBlock {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I : Finset V} {t : V} {S_star S_i : Finset V}
    (hm : marginalBlock H I t S_star S_i) :
    ∃ S' : Finset V, IsCriticalSubset H I t S_star S_i S' ∧
      S'.card = minCriticalSize H I t S_star S_i := by
  classical
  have hex : ∃ n : ℕ, ∃ S' ⊆ S_star, S'.card = n ∧ blocksTarget H I t (S_i ∪ S') :=
    ⟨S_star.card, S_star, Finset.Subset.rfl, rfl, by simpa [Finset.union_comm] using hm.1⟩
  have hspec := Nat.find_spec hex
  rcases hspec with ⟨S', hsub, hcard, hblk⟩
  refine ⟨S', ⟨hsub, hm.2, hblk, ?_⟩, ?_⟩
  · intro T hTsub hTblk
    rw [hcard]
    exact Nat.find_min' hex ⟨T, hTsub, rfl, hTblk⟩
  · unfold minCriticalSize
    rw [dite_eq_left_of_eq_true (eq_true hm), hcard]

/-- Any critical subset has cardinality equal to `minCriticalSize`. -/
theorem IsCriticalSubset.card_eq_minCriticalSize {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I : Finset V} {t : V} {S_star S_i S' : Finset V}
    (hc : IsCriticalSubset H I t S_star S_i S') :
    S'.card = minCriticalSize H I t S_star S_i := by
  have hm : marginalBlock H I t S_star S_i := by
    refine ⟨?_, hc.not_blocked⟩
    rw [Finset.union_comm]
    exact blocksTarget_mono (Finset.union_subset_union_right hc.subset) hc.blocked
  rcases exists_isCriticalSubset_of_marginalBlock hm with ⟨T, hT, hTcard⟩
  have h1 : S'.card ≤ T.card := hc.min_card T hT.subset hT.blocked
  have h2 : T.card ≤ S'.card := hT.min_card S' hc.subset hc.blocked
  omega

/-- `minCriticalSize ≥ 1` iff `marginalBlock H I t S* S_i` holds. -/
theorem one_le_minCriticalSize_iff {V : Type*} [DecidableEq V] [Fintype V]
    {H : Digraph V} {I : Finset V} {t : V} {S_star S_i : Finset V} :
    1 ≤ minCriticalSize H I t S_star S_i ↔ marginalBlock H I t S_star S_i := by
  constructor
  · intro h1
    by_contra hm
    unfold minCriticalSize at h1
    rw [dite_eq_right_of_eq_false (eq_false hm)] at h1
    omega
  · intro hm
    rcases exists_isCriticalSubset_of_marginalBlock hm with ⟨S', hc, hcard⟩
    rw [← hcard]
    by_contra h0
    have hemp : S' = ∅ := Finset.card_eq_zero.mp (by omega)
    have hblk := hc.blocked
    rw [hemp, Finset.union_empty] at hblk
    exact hc.not_blocked hblk

/-- Set of all directed edges of `G` incident to vertex `u` (both incoming and outgoing). -/
noncomputable def incidentEdges {V : Type*} [DecidableEq V] [Fintype V]
    (G : Digraph V) (u : V) : Finset (V × V) :=
  by classical exact Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ (e.1 = u ∨ e.2 = u)

/-- Membership characterization of `incidentEdges`. -/
theorem mem_incidentEdges {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} {u : V} {e : V × V} :
    e ∈ incidentEdges G u ↔ G.Adj e.1 e.2 ∧ (e.1 = u ∨ e.2 = u) := by
  classical
  unfold incidentEdges
  simp

/-- Total degree `d_u` of vertex `u` in `G` (count of incident directed edges). -/
noncomputable def totalDegree {V : Type*} [DecidableEq V] [Fintype V]
    (G : Digraph V) (u : V) : ℕ :=
  (incidentEdges G u).card

/-- `totalDegree G u` equals the cardinality of `incidentEdges G u`. -/
theorem totalDegree_eq_card {V : Type*} [DecidableEq V] [Fintype V]
    (G : Digraph V) (u : V) : totalDegree G u = (incidentEdges G u).card := by rfl

/-- Maximum probability `p_u` among edges incident to vertex `u` in `IC`
(Section 3.1, `main.tex:413`). -/
noncomputable def maxIncidentProb {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (u : V) : ℝ :=
  if h : (incidentEdges G u).Nonempty then
    (incidentEdges G u).sup' h (fun e ↦ IC.edgeProb e.1 e.2)
  else 0

/-- `maxIncidentProb` is bounded above by `p` whenever every edge incident to `u` has
probability at most `p` (with `0 ≤ p`). -/
theorem maxIncidentProb_le {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (u : V) {p : ℝ} (hp0 : 0 ≤ p)
    (h : ∀ e ∈ incidentEdges G u, IC.edgeProb e.1 e.2 ≤ p) :
    maxIncidentProb IC u ≤ p := by
  unfold maxIncidentProb
  split_ifs with hne
  · exact Finset.sup'_le hne _ h
  · exact hp0

/-- `maxIncidentProb` is at least the probability of any incident edge. -/
theorem le_maxIncidentProb {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) {u : V} {e : V × V} (he : e ∈ incidentEdges G u) :
    IC.edgeProb e.1 e.2 ≤ maxIncidentProb IC u := by
  have hne : (incidentEdges G u).Nonempty := ⟨e, he⟩
  unfold maxIncidentProb
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun x ↦ IC.edgeProb x.1 x.2) he

/-- `maxIncidentProb` is nonnegative. -/
theorem maxIncidentProb_nonneg {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (u : V) : 0 ≤ maxIncidentProb IC u := by
  unfold maxIncidentProb
  split_ifs with hne
  · rcases hne with ⟨e, he⟩
    exact le_trans (IC.edgeProb_nonneg e.1 e.2) (Finset.le_sup' (fun x ↦ IC.edgeProb x.1 x.2) he)
  · exact le_rfl

/-- Effective degree `λ_u = (1 - p_u)^{-d_u/2} - 1` of node `u` (Section 3.1, intended formula
used throughout `main.tex:206, 351, 454, 556, 735, 868`; note `main.tex:413` drops the minus sign
in the exponent). -/
@[expose] noncomputable def effectiveDegree {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (u : V) : ℝ :=
  (1 - maxIncidentProb IC u) ^ (-((totalDegree G u : ℝ) / 2)) - 1

/-- Closed-form formula for `effectiveDegree`. -/
theorem effectiveDegree_eq_rpow {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (u : V) :
    effectiveDegree IC u =
      (1 - maxIncidentProb IC u) ^ (-((totalDegree G u : ℝ) / 2)) - 1 := rfl

/-- Monotonicity bound on `effectiveDegree`: if `p_u ≤ p < 1` and `d_u ≤ d`, then
`effectiveDegree IC u ≤ (1 - p)^{-d/2} - 1`. -/
theorem effectiveDegree_le_of_le {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (u : V) {p : ℝ} {d : ℕ}
    (hp1 : p < 1) (hp : maxIncidentProb IC u ≤ p) (hd : totalDegree G u ≤ d) :
    effectiveDegree IC u ≤ (1 - p) ^ (-((d : ℝ) / 2)) - 1 := by
  unfold effectiveDegree
  have h1p : 0 < 1 - p := by linarith
  have h1pu : 0 < 1 - maxIncidentProb IC u := by linarith
  have hpu1 : 1 - maxIncidentProb IC u ≤ 1 := by linarith [maxIncidentProb_nonneg IC u]
  have hbase : 1 - p ≤ 1 - maxIncidentProb IC u := by linarith
  have hstep1 : (1 - maxIncidentProb IC u) ^ (-((totalDegree G u : ℝ) / 2)) ≤
      (1 - maxIncidentProb IC u) ^ (-((d : ℝ) / 2)) := by
    have hd_real : (totalDegree G u : ℝ) ≤ d := by exact_mod_cast hd
    have hexp : -((d : ℝ) / 2) ≤ -((totalDegree G u : ℝ) / 2) := by linarith
    exact Real.rpow_le_rpow_of_exponent_ge h1pu hpu1 hexp
  have hstep2 : (1 - maxIncidentProb IC u) ^ (-((d : ℝ) / 2)) ≤
      (1 - p) ^ (-((d : ℝ) / 2)) := by
    have hexp_nonpos : -((d : ℝ) / 2) ≤ 0 := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    exact Real.rpow_le_rpow_of_nonpos h1p hbase hexp_nonpos
  linarith

/-- Maximum effective degree `λ = max_u λ_u` over all vertices of `G` (Section 3.1,
`main.tex:413-414`). -/
noncomputable def maxEffectiveDegree {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    {G : Digraph V} (IC : IndependentCascadeModel G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (effectiveDegree IC)

/-- Each vertex's effective degree is at most `maxEffectiveDegree IC`. -/
theorem le_maxEffectiveDegree {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    {G : Digraph V} (IC : IndependentCascadeModel G) (u : V) :
    effectiveDegree IC u ≤ maxEffectiveDegree IC :=
  Finset.le_sup' (effectiveDegree IC) (Finset.mem_univ u)

/-- `maxEffectiveDegree IC ≤ B` whenever `effectiveDegree IC u ≤ B` for every `u`. -/
theorem maxEffectiveDegree_le {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    {G : Digraph V} (IC : IndependentCascadeModel G) {B : ℝ}
    (h : ∀ u : V, effectiveDegree IC u ≤ B) :
    maxEffectiveDegree IC ≤ B :=
  Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ h u

/-- The function `φ(λ) = λ / (e^λ - 1)` appearing in Lemma `lem:critcal_subset`, Theorem
`thm:small_deg`, and Theorem `thm:gen-immunization` (`main.tex:421, 499, 661`). -/
@[expose] noncomputable def phi (lam : ℝ) : ℝ :=
  lam / (Real.exp lam - 1)

/-- Quotient formula for `phi`. -/
theorem phi_eq_div (lam : ℝ) : phi lam = lam / (Real.exp lam - 1) := rfl

/-- The claimed greedy approximation ratio `1 - exp(-φ(λ))` (`main.tex:499, 661`). -/
@[expose] noncomputable def approxFactor (lam : ℝ) : ℝ :=
  1 - Real.exp (-phi lam)

/-- Exponential formula for `approxFactor`. -/
theorem approxFactor_eq_one_sub_exp (lam : ℝ) :
    approxFactor lam = 1 - Real.exp (-phi lam) := rfl

/-- `phi` is strictly positive on `(0, ∞)`. -/
theorem phi_pos {lam : ℝ} (hlam : 0 < lam) : 0 < phi lam := by
  unfold phi
  refine div_pos hlam ?_
  linarith [Real.add_one_lt_exp hlam.ne']

/-- `phi lam ≤ 1` for `0 < lam`. -/
theorem phi_le_one {lam : ℝ} (hlam : 0 < lam) : phi lam ≤ 1 := by
  unfold phi
  have hden : 0 < Real.exp lam - 1 := by linarith [Real.add_one_lt_exp hlam.ne']
  rw [div_le_one hden]
  linarith [Real.add_one_le_exp lam]

end CriticalAndDegree

end Papers.arxiv_2410_19205
