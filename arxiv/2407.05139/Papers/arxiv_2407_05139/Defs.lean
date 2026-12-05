module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Kaviani, Masoud Seddighin,
   AmirMohammad Shahrezaei, "Almost Envy-free Allocation of Indivisible Goods: A Tale of Two
   Valuations", arXiv:2407.05139, https://arxiv.org/abs/2407.05139. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for "Almost Envy-free Allocation of Indivisible Goods: A Tale of Two Valuations"

This module formalizes the foundational definitions from Section 2 (`sec:bc`) of Kaviani,
Seddighin, and Shahrezaei, *Almost Envy-free Allocation of Indivisible Goods: A Tale of Two
Valuations* (`arXiv:2407.05139`), built directly on top of the canonical indivisible fair-division
carriers `Cslib.GameTheory.FairDivision.Indivisible.{BundleAllocation, MonotoneValuation,
AdditiveValuation}`.

## Main definitions

* `RestrictedAdditive`: restricted additive valuation profiles (`v_i({g}) ∈ {0, v_g}`).
* `IsRelevant`, `IsStrictlyMonotoneRelevant`, `relevantGoods`, `commonRelevantGoods`,
  `IsPQBounded`: good relevance and `(p, q)`-bounded monotone valuations.
* `pool`, `BetaEnvies`, `BetaStronglyEnvies`, `IsInvBetaEFX`, `IsApproxEFX`, `IsEF2X`,
  `IsApproxEF2X`: unallocated pool and approximate `EFX`/`EF2X` fairness predicates.
* `envyWeight`, `IsBetaEnvyEdge`, `IsPosEnvyEdge`, `IsBasicFeasibleAllocation`: weighted envy
  graph and basic feasible allocations.
* `pathWeight`, `cycleWeight`, `NoCycleWeightGtOneOn`, `LP1FeasibleOn`, `rankOn`, `rankPathOn`,
  `rootOn`, `virtualValueOn`, and their full-agent specializations (`\label{def:rank}`, LP
  `\eqref{lp1}`).
-/

public section

namespace Papers.arxiv_2407_05139

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Pool, normalization, relevance, and `(p, q)`-bounded valuations -/

section Valuations

variable {n m : ℕ}

/-- The pool `X₀` of unallocated goods under allocation `A`. -/
@[expose] def pool (A : BundleAllocation n m) : Finset (Fin m) :=
  Finset.univ \ A.allocatedGoods

@[simp] theorem mem_pool {A : BundleAllocation n m} {g : Fin m} :
    g ∈ pool A ↔ ∀ i : Fin n, g ∉ A.bundle i := by
  simp [pool]

theorem disjoint_pool_bundle (A : BundleAllocation n m) (i : Fin n) :
    Disjoint (pool A) (A.bundle i) :=
  Finset.disjoint_left.2 fun _ hg hgi => (mem_pool.1 hg i) hgi

theorem isComplete_iff_pool_eq_empty {A : BundleAllocation n m} :
    A.IsComplete ↔ pool A = ∅ := by
  rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ, pool,
    Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => h ▸ Finset.Subset.rfl, fun h => Finset.Subset.antisymm (Finset.subset_univ _) h⟩

/-- A monotone valuation profile is normalized when every agent assigns value `0` to the empty
bundle (ensuring `v_i : 2^M → ℝ≥0`). -/
def IsNormalized (V : MonotoneValuation n m ℝ) : Prop :=
  ∀ i : Fin n, V.val i ∅ = 0

theorem IsNormalized.val_empty {V : MonotoneValuation n m ℝ} (hN : IsNormalized V) (i : Fin n) :
    V.val i ∅ = 0 :=
  hN i

theorem IsNormalized.val_nonneg {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    (i : Fin n) (S : Finset (Fin m)) : 0 ≤ V.val i S :=
  (hN i).symm ▸ V.mono i (Finset.empty_subset S)

/-- Good `g` is relevant to agent `i` under `V` when adding `g` changes `i`'s value on some bundle
not containing `g` (negation of Definition `\label{def1}`). -/
def IsRelevant (V : MonotoneValuation n m ℝ) (i : Fin n) (g : Fin m) : Prop :=
  ∃ S : Finset (Fin m), g ∉ S ∧ V.val i (insert g S) ≠ V.val i S

theorem isRelevant_iff {V : MonotoneValuation n m ℝ} {i : Fin n} {g : Fin m} :
    IsRelevant V i g ↔ ∃ S : Finset (Fin m), g ∉ S ∧ V.val i (insert g S) ≠ V.val i S :=
  Iff.rfl

/-- Strictly monotone on relevant goods (Section 2, `main.tex:323-325`): every relevant good has
strictly positive marginal value on every bundle not containing it. -/
def IsStrictlyMonotoneRelevant (V : MonotoneValuation n m ℝ) : Prop :=
  ∀ (i : Fin n) (g : Fin m), IsRelevant V i g →
    ∀ S : Finset (Fin m), g ∉ S → V.val i S < V.val i (insert g S)

theorem val_insert_eq_of_not_isRelevant {V : MonotoneValuation n m ℝ} {i : Fin n} {g : Fin m}
    (h : ¬ IsRelevant V i g) {S : Finset (Fin m)} (hg : g ∉ S) :
    V.val i (insert g S) = V.val i S := by
  by_contra hne
  exact h ⟨S, hg, hne⟩

theorem val_eq_of_forall_not_isRelevant {V : MonotoneValuation n m ℝ} {i : Fin n}
    {S T : Finset (Fin m)} (hsub : S ⊆ T) (hirr : ∀ g ∈ T \ S, ¬ IsRelevant V i g) :
    V.val i T = V.val i S := by
  classical
  have haux : ∀ D : Finset (Fin m), Disjoint D S → (∀ g ∈ D, ¬ IsRelevant V i g) →
      V.val i (D ∪ S) = V.val i S := by
    intro D
    induction D using Finset.induction with
    | empty =>
      intro _ _
      simp
    | @insert g D' hgD' ih =>
      intro hdisj hD
      have hgS : g ∉ S := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self g D')
      have hdisj' : Disjoint D' S :=
        hdisj.mono_left (Finset.subset_insert g D')
      have hD' : ∀ x ∈ D', ¬ IsRelevant V i x :=
        fun x hx => hD x (Finset.mem_insert_of_mem hx)
      rw [Finset.insert_union,
        val_insert_eq_of_not_isRelevant (hD g (Finset.mem_insert_self g D'))
          (by simp [hgD', hgS]),
        ih hdisj' hD']
  have hEq : (T \ S) ∪ S = T := Finset.sdiff_union_of_subset hsub
  rw [← hEq]
  exact haux (T \ S) Finset.sdiff_disjoint hirr

theorem val_eq_zero_of_forall_not_isRelevant {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {i : Fin n} {S : Finset (Fin m)} (hirr : ∀ g ∈ S, ¬ IsRelevant V i g) :
    V.val i S = 0 := by
  have h := val_eq_of_forall_not_isRelevant (Finset.empty_subset S)
    (fun g hg => hirr g (Finset.mem_sdiff.1 hg).1)
  rwa [hN i] at h

/-- Subset `S[i]` of goods in `S` relevant to agent `i`, defined as `{g ∈ S | v_i({g}) > 0}`
(`main.tex:326-328`). -/
noncomputable def relevantGoods (V : MonotoneValuation n m ℝ) (S : Finset (Fin m))
    (i : Fin n) : Finset (Fin m) := by
  classical
  exact S.filter fun g => 0 < V.val i {g}

@[simp] theorem mem_relevantGoods {V : MonotoneValuation n m ℝ} {S : Finset (Fin m)}
    {i : Fin n} {g : Fin m} :
    g ∈ relevantGoods V S i ↔ g ∈ S ∧ 0 < V.val i {g} := by
  classical
  simp [relevantGoods]

theorem relevantGoods_subset (V : MonotoneValuation n m ℝ) (S : Finset (Fin m)) (i : Fin n) :
    relevantGoods V S i ⊆ S := by
  classical
  exact Finset.filter_subset _ S

theorem isRelevant_iff_val_singleton_pos {V : MonotoneValuation n m ℝ}
    (hN : IsNormalized V) (hSM : IsStrictlyMonotoneRelevant V) (i : Fin n) (g : Fin m) :
    IsRelevant V i g ↔ 0 < V.val i {g} := by
  constructor
  · intro hrel
    have hlt := hSM i g hrel ∅ (Finset.notMem_empty g)
    simpa [hN i] using hlt
  · intro hpos
    exact ⟨∅, Finset.notMem_empty g, by simpa [hN i] using hpos.ne'⟩

theorem val_relevantGoods_eq {V : MonotoneValuation n m ℝ}
    (hN : IsNormalized V) (hSM : IsStrictlyMonotoneRelevant V)
    (i : Fin n) (S : Finset (Fin m)) :
    V.val i (relevantGoods V S i) = V.val i S := by
  symm
  refine val_eq_of_forall_not_isRelevant (relevantGoods_subset V S i) fun g hg => ?_
  obtain ⟨hgS, hgNot⟩ := Finset.mem_sdiff.1 hg
  rw [isRelevant_iff_val_singleton_pos hN hSM]
  intro hpos
  exact hgNot (mem_relevantGoods.2 ⟨hgS, hpos⟩)

/-- Subset `S[i, j]` of goods in `S` relevant to both agents `i` and `j` (`main.tex:329`). -/
noncomputable def commonRelevantGoods (V : MonotoneValuation n m ℝ) (S : Finset (Fin m))
    (i j : Fin n) : Finset (Fin m) :=
  relevantGoods V S i ∩ relevantGoods V S j

@[simp] theorem mem_commonRelevantGoods {V : MonotoneValuation n m ℝ} {S : Finset (Fin m)}
    {i j : Fin n} {g : Fin m} :
    g ∈ commonRelevantGoods V S i j ↔ g ∈ S ∧ 0 < V.val i {g} ∧ 0 < V.val j {g} := by
  simp only [commonRelevantGoods, Finset.mem_inter, mem_relevantGoods]
  tauto

/-- `(p, q)`-bounded valuations (Definition `\label{def1}`, `main.tex:310-322`): each good is
relevant to at most `p` agents, and any pair of distinct agents shares at most `q` common relevant
goods. Parameters `p q : ℕ∞` allow `⊤` for `∞`. -/
structure IsPQBounded (V : MonotoneValuation n m ℝ) (p q : ℕ∞) : Prop where
  /-- Each good is relevant to at most `p` agents. -/
  card_agents_le :
    ∀ (g : Fin m) (S : Finset (Fin n)), (∀ i ∈ S, IsRelevant V i g) → (S.card : ℕ∞) ≤ p
  /-- Any two distinct agents share at most `q` common relevant goods. -/
  card_goods_le :
    ∀ i j : Fin n, i ≠ j → ∀ T : Finset (Fin m),
      (∀ g ∈ T, IsRelevant V i g ∧ IsRelevant V j g) → (T.card : ℕ∞) ≤ q

/-- Agents for whom good `g` is relevant. -/
noncomputable def relevantAgents (V : MonotoneValuation n m ℝ) (g : Fin m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => IsRelevant V i g

theorem mem_relevantAgents {V : MonotoneValuation n m ℝ} {g : Fin m} {i : Fin n} :
    i ∈ relevantAgents V g ↔ IsRelevant V i g := by
  classical
  simp [relevantAgents]

/-- Goods relevant to both agents `i` and `j` (under the general marginal-value definition of
`IsRelevant`). -/
noncomputable def sharedRelevantGoods (V : MonotoneValuation n m ℝ) (i j : Fin n) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun g => IsRelevant V i g ∧ IsRelevant V j g

theorem mem_sharedRelevantGoods {V : MonotoneValuation n m ℝ} {i j : Fin n} {g : Fin m} :
    g ∈ sharedRelevantGoods V i j ↔ IsRelevant V i g ∧ IsRelevant V j g := by
  classical
  simp [sharedRelevantGoods]

theorem isPQBounded_iff_filter_card {V : MonotoneValuation n m ℝ} {p q : ℕ∞} :
    IsPQBounded V p q ↔
      (∀ g : Fin m, ((relevantAgents V g).card : ℕ∞) ≤ p) ∧
      (∀ i j : Fin n, i ≠ j → ((sharedRelevantGoods V i j).card : ℕ∞) ≤ q) := by
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨fun g => hp g _ fun i hi => mem_relevantAgents.1 hi,
      fun i j hij => hq i j hij _ fun g hg => mem_sharedRelevantGoods.1 hg⟩
  · rintro ⟨hp, hq⟩
    refine ⟨fun g S hS => ?_, fun i j hij T hT => ?_⟩
    · have hsub : S ⊆ relevantAgents V g := fun i hi => mem_relevantAgents.2 (hS i hi)
      exact (ENat.natCast_le_natCast.2 (Finset.card_le_card hsub)).trans (hp g)
    · have hsub : T ⊆ sharedRelevantGoods V i j := fun g hg => mem_sharedRelevantGoods.2 (hT g hg)
      exact (ENat.natCast_le_natCast.2 (Finset.card_le_card hsub)).trans (hq i j hij)

/-! ### Restricted additive valuations -/

/-- A restricted additive valuation profile (`main.tex:304-306`): additive nonnegative valuations
where every good `g` has an inherent value `inherent g ≥ 0` and `weight i g ∈ {0, inherent g}` for
every agent `i`. -/
structure RestrictedAdditive (n m : ℕ) extends AdditiveValuation n m ℝ where
  /-- Inherent value `v_g` of each good `g`. -/
  inherent : Fin m → ℝ
  /-- Every good has nonnegative inherent value. -/
  inherent_nonneg : ∀ g : Fin m, 0 ≤ inherent g
  /-- Every agent values each good `g` at either `0` or `inherent g`. -/
  weight_eq_zero_or_inherent : ∀ (i : Fin n) (g : Fin m), weight i g = 0 ∨ weight i g = inherent g

namespace RestrictedAdditive

variable (W : RestrictedAdditive n m)

/-- Inherent value `v(S) = ∑ g ∈ S, v_g` of a bundle `S` (`main.tex:305`). -/
def inherentVal (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, W.inherent g

@[simp] theorem inherentVal_empty : W.inherentVal ∅ = 0 :=
  Finset.sum_empty

@[simp] theorem inherentVal_singleton (g : Fin m) : W.inherentVal {g} = W.inherent g :=
  Finset.sum_singleton _ _

theorem inherentVal_nonneg (S : Finset (Fin m)) : 0 ≤ W.inherentVal S :=
  Finset.sum_nonneg fun g _ => W.inherent_nonneg g

theorem inherentVal_mono {S T : Finset (Fin m)} (hST : S ⊆ T) :
    W.inherentVal S ≤ W.inherentVal T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun g _ _ => W.inherent_nonneg g

theorem inherentVal_insert {g : Fin m} {S : Finset (Fin m)} (hg : g ∉ S) :
    W.inherentVal (insert g S) = W.inherentVal S + W.inherent g := by
  simp only [inherentVal, Finset.sum_insert hg, add_comm]

theorem inherentVal_sdiff_singleton {g : Fin m} {S : Finset (Fin m)} (hg : g ∈ S) :
    W.inherentVal (S \ {g}) = W.inherentVal S - W.inherent g := by
  have h := W.inherentVal_insert (g := g) (S := S \ {g}) (by simp)
  rw [Finset.sdiff_singleton_eq_erase] at h ⊢
  rw [Finset.insert_erase hg] at h
  linarith

theorem weight_le_inherent (i : Fin n) (g : Fin m) : W.weight i g ≤ W.inherent g := by
  rcases W.weight_eq_zero_or_inherent i g with h0 | heq
  · rw [h0]; exact W.inherent_nonneg g
  · rw [heq]

theorem weight_eq_inherent_of_pos {i : Fin n} {g : Fin m} (hpos : 0 < W.weight i g) :
    W.weight i g = W.inherent g :=
  (W.weight_eq_zero_or_inherent i g).resolve_left hpos.ne'

theorem bundleVal_le_inherentVal (i : Fin n) (S : Finset (Fin m)) :
    W.bundleVal i S ≤ W.inherentVal S :=
  Finset.sum_le_sum fun g _ => W.weight_le_inherent i g

theorem exists_weight_eq_zero_of_bundleVal_lt_inherentVal {i : Fin n} {S : Finset (Fin m)}
    (hlt : W.bundleVal i S < W.inherentVal S) :
    ∃ g ∈ S, W.weight i g = 0 := by
  have hex : ∃ g ∈ S, W.weight i g < W.inherent g := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (Finset.sum_le_sum hall) hlt
  obtain ⟨g, hg, hlt_g⟩ := hex
  exact ⟨g, hg, (W.weight_eq_zero_or_inherent i g).resolve_right hlt_g.ne⟩

theorem isNormalized : IsNormalized W.toMonotoneValuation :=
  fun i => W.bundleVal_empty i

theorem isRelevant_iff (i : Fin n) (g : Fin m) :
    IsRelevant W.toMonotoneValuation i g ↔ 0 < W.weight i g := by
  constructor
  · rintro ⟨S, hgS, hne⟩
    simp only [AdditiveValuation.toMonotoneValuation_val, W.bundleVal_insert hgS] at hne
    have hw : W.weight i g ≠ 0 := fun h0 => hne (by simp [h0])
    exact lt_of_le_of_ne (W.weight_nonneg i g) (Ne.symm hw)
  · intro hpos
    refine ⟨∅, Finset.notMem_empty g, ?_⟩
    simp [hpos.ne']

theorem isStrictlyMonotoneRelevant : IsStrictlyMonotoneRelevant W.toMonotoneValuation := by
  intro i g hrel S hgS
  have hpos : 0 < W.weight i g := (W.isRelevant_iff i g).1 hrel
  simp only [AdditiveValuation.toMonotoneValuation_val, W.bundleVal_insert hgS]
  linarith

theorem mem_relevantGoods_iff {S : Finset (Fin m)} {i : Fin n} {g : Fin m} :
    g ∈ relevantGoods W.toMonotoneValuation S i ↔ g ∈ S ∧ 0 < W.weight i g := by
  simp [mem_relevantGoods]

theorem bundleVal_eq_inherentVal_of_forall_pos {i : Fin n} {S : Finset (Fin m)}
    (h : ∀ g ∈ S, 0 < W.weight i g) :
    W.bundleVal i S = W.inherentVal S :=
  Finset.sum_congr rfl fun g hg => W.weight_eq_inherent_of_pos (h g hg)

theorem bundleVal_eq_inherentVal_of_relevantGoods_eq {i : Fin n} {S : Finset (Fin m)}
    (h : relevantGoods W.toMonotoneValuation S i = S) :
    W.bundleVal i S = W.inherentVal S :=
  W.bundleVal_eq_inherentVal_of_forall_pos fun _ hg =>
    (W.mem_relevantGoods_iff.1 (h ▸ hg)).2

theorem bundleVal_eq_inherentVal_relevantGoods (i : Fin n) (S : Finset (Fin m)) :
    W.bundleVal i S = W.inherentVal (relevantGoods W.toMonotoneValuation S i) := by
  rw [← W.toMonotoneValuation_val,
    ← val_relevantGoods_eq W.isNormalized W.isStrictlyMonotoneRelevant i S,
    W.toMonotoneValuation_val]
  exact W.bundleVal_eq_inherentVal_of_forall_pos fun _ hg => (W.mem_relevantGoods_iff.1 hg).2

theorem bundleVal_eq_zero_of_forall_eq_zero {i : Fin n} {S : Finset (Fin m)}
    (h : ∀ g ∈ S, W.weight i g = 0) :
    W.bundleVal i S = 0 :=
  Finset.sum_eq_zero h

theorem bundleVal_union_of_disjoint (i : Fin n) {S T : Finset (Fin m)} (hST : Disjoint S T) :
    W.bundleVal i (S ∪ T) = W.bundleVal i S + W.bundleVal i T :=
  Finset.sum_union hST

theorem inherentVal_union_of_disjoint {S T : Finset (Fin m)} (hST : Disjoint S T) :
    W.inherentVal (S ∪ T) = W.inherentVal S + W.inherentVal T :=
  Finset.sum_union hST

end RestrictedAdditive

/-! ### Approximate EFX and EF2X fairness notions -/

/-- Agent `i` `β`-envies agent `j` in allocation `A` when `β * v_i(A_i) < v_i(A_j)`
(`main.tex:338`). -/
def BetaEnvies (V : MonotoneValuation n m ℝ) (β : ℝ) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  β * V.val i (A.bundle i) < V.val i (A.bundle j)

/-- Agent `i` `β`-strongly envies agent `j` in allocation `A` when there exists `g ∈ A_j` such
that `β * v_i(A_i) < v_i(A_j \ {g})` (`main.tex:338`). -/
def BetaStronglyEnvies (V : MonotoneValuation n m ℝ) (β : ℝ) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  ∃ g ∈ A.bundle j, β * V.val i (A.bundle i) < V.val i (A.bundle j \ {g})

/-- Allocation `A` is `(1/β)`-EFX when no agent `β`-strongly envies another (`main.tex:338`). -/
def IsInvBetaEFX (V : MonotoneValuation n m ℝ) (β : ℝ) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ¬ BetaStronglyEnvies V β A i j

theorem isInvBetaEFX_iff {V : MonotoneValuation n m ℝ} {β : ℝ} {A : BundleAllocation n m} :
    IsInvBetaEFX V β A ↔
      ∀ i j : Fin n, ∀ g ∈ A.bundle j, V.val i (A.bundle j \ {g}) ≤ β * V.val i (A.bundle i) := by
  simp [IsInvBetaEFX, BetaStronglyEnvies]

theorem isInvBetaEFX_one_iff_isEFX {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m} :
    IsInvBetaEFX V 1 A ↔ V.IsEFX A := by
  simp [isInvBetaEFX_iff, MonotoneValuation.IsEFX]

/-- Allocation `A` is `α`-EFX when `α * v_i(A_j \ {g}) ≤ v_i(A_i)` for all `i, j` and `g ∈ A_j`
(`main.tex:274, 368`). -/
def IsApproxEFX (V : MonotoneValuation n m ℝ) (α : ℝ) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∀ g ∈ A.bundle j, α * V.val i (A.bundle j \ {g}) ≤ V.val i (A.bundle i)

theorem isApproxEFX_iff {V : MonotoneValuation n m ℝ} {α : ℝ} {A : BundleAllocation n m} :
    IsApproxEFX V α A ↔
      ∀ i j : Fin n, ∀ g ∈ A.bundle j, α * V.val i (A.bundle j \ {g}) ≤ V.val i (A.bundle i) :=
  Iff.rfl

theorem isApproxEFX_one_iff_isEFX {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m} :
    IsApproxEFX V 1 A ↔ V.IsEFX A := by
  simp [IsApproxEFX, MonotoneValuation.IsEFX]

theorem isApproxEFX_inv_iff_isInvBetaEFX {V : MonotoneValuation n m ℝ} {β : ℝ} (hβ : 0 < β)
    {A : BundleAllocation n m} :
    IsApproxEFX V β⁻¹ A ↔ IsInvBetaEFX V β A := by
  rw [isInvBetaEFX_iff, IsApproxEFX]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun g =>
    forall_congr' fun _ => ?_
  rw [inv_mul_le_iff₀ hβ]

/-- Allocation `A` is `EF2X` when removing any two goods from `A_j` eliminates `i`'s envy
(`main.tex:339-342`). -/
def IsEF2X (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∀ g₁ ∈ A.bundle j, ∀ g₂ ∈ A.bundle j,
    V.val i (A.bundle j \ {g₁, g₂}) ≤ V.val i (A.bundle i)

/-- Allocation `A` is `α`-EF2X when `α * v_i(A_j \ {g₁, g₂}) ≤ v_i(A_i)` for all `i, j` and
`g₁, g₂ ∈ A_j` (`main.tex:368`). -/
def IsApproxEF2X (V : MonotoneValuation n m ℝ) (α : ℝ) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∀ g₁ ∈ A.bundle j, ∀ g₂ ∈ A.bundle j,
    α * V.val i (A.bundle j \ {g₁, g₂}) ≤ V.val i (A.bundle i)

theorem isApproxEF2X_iff {V : MonotoneValuation n m ℝ} {α : ℝ} {A : BundleAllocation n m} :
    IsApproxEF2X V α A ↔
      ∀ i j : Fin n, ∀ g₁ ∈ A.bundle j, ∀ g₂ ∈ A.bundle j,
        α * V.val i (A.bundle j \ {g₁, g₂}) ≤ V.val i (A.bundle i) :=
  Iff.rfl

theorem isApproxEF2X_one_iff_isEF2X {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m} :
    IsApproxEF2X V 1 A ↔ IsEF2X V A := by
  simp [IsApproxEF2X, IsEF2X]

/-! ### Weighted envy graph, basic feasible allocations, rank, and virtual value -/

/-- Edge weight `w_A(i, j) = v_i(A_j) / v_i(A_i)` in the weighted envy graph `G_A`
(Definition `\label{weighted-envy-def}`, `main.tex:354-356`). -/
noncomputable def envyWeight (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i j : Fin n) : ℝ :=
  V.val i (A.bundle j) / V.val i (A.bundle i)

theorem envyWeight_eq_div (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) (i j : Fin n) :
    envyWeight V A i j = V.val i (A.bundle j) / V.val i (A.bundle i) := by
  rw [envyWeight]

theorem envyWeight_self {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m} {i : Fin n}
    (hpos : 0 < V.val i (A.bundle i)) :
    envyWeight V A i i = 1 :=
  div_self hpos.ne'

theorem envyWeight_nonneg {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    (A : BundleAllocation n m) (i j : Fin n) :
    0 ≤ envyWeight V A i j :=
  div_nonneg (hN.val_nonneg i _) (hN.val_nonneg i _)

/-- Directed edge `i → j` in the threshold subgraph `G_{β, A}` (`main.tex:462`), requiring `i ≠ j`
and `β * v_i(A_i) < v_i(A_j)`. -/
structure IsBetaEnvyEdge (V : MonotoneValuation n m ℝ) (β : ℝ) (A : BundleAllocation n m)
    (i j : Fin n) : Prop where
  /-- Distinct endpoints (no self-loops). -/
  ne : i ≠ j
  /-- Strict `β`-envy inequality `β * v_i(A_i) < v_i(A_j)`. -/
  lt : β * V.val i (A.bundle i) < V.val i (A.bundle j)

/-- Directed edge `i → j` in `G_{0, A}` (`i ≠ j` and `0 < v_i(A_j)`). -/
structure IsPosEnvyEdge (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i j : Fin n) : Prop where
  /-- Distinct endpoints (no self-loops). -/
  ne : i ≠ j
  /-- Strictly positive valuation `0 < v_i(A_j)`. -/
  pos : 0 < V.val i (A.bundle j)

theorem isBetaEnvyEdge_zero_iff (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i j : Fin n) :
    IsBetaEnvyEdge V 0 A i j ↔ IsPosEnvyEdge V A i j := by
  constructor
  · rintro ⟨hne, hlt⟩; exact ⟨hne, by simpa using hlt⟩
  · rintro ⟨hne, hpos⟩; exact ⟨hne, by simpa using hpos⟩

theorem isBetaEnvyEdge_iff_envyWeight_gt {V : MonotoneValuation n m ℝ} {β : ℝ}
    {A : BundleAllocation n m} {i j : Fin n} (hpos : 0 < V.val i (A.bundle i)) :
    IsBetaEnvyEdge V β A i j ↔ i ≠ j ∧ β < envyWeight V A i j := by
  constructor
  · rintro ⟨hne, hlt⟩; exact ⟨hne, (lt_div_iff₀ hpos).2 hlt⟩
  · rintro ⟨hne, hlt⟩; exact ⟨hne, (lt_div_iff₀ hpos).1 hlt⟩

theorem isPosEnvyEdge_iff_envyWeight_pos {V : MonotoneValuation n m ℝ}
    {A : BundleAllocation n m} {i j : Fin n} (hpos : 0 < V.val i (A.bundle i)) :
    IsPosEnvyEdge V A i j ↔ i ≠ j ∧ 0 < envyWeight V A i j := by
  rw [← isBetaEnvyEdge_zero_iff, isBetaEnvyEdge_iff_envyWeight_gt hpos]

/-- Basic feasible allocation (`main.tex:360-362`): every agent receives exactly one good and the
product `∏ i, v_i(A_i)` is maximized among all such single-item allocations. -/
structure IsBasicFeasibleAllocation (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) :
    Prop where
  /-- Every agent receives exactly one good. -/
  card_eq_one : ∀ i : Fin n, (A.bundle i).card = 1
  /-- Nash product `∏ i, v_i(A_i)` is maximized among all single-item allocations. -/
  prod_le : ∀ B : BundleAllocation n m, (∀ i : Fin n, (B.bundle i).card = 1) →
    ∏ i : Fin n, V.val i (B.bundle i) ≤ ∏ i : Fin n, V.val i (A.bundle i)

/-- Weight product `∏_{e ∈ p} w_A(e)` along a vertex list `p` in `G_A`. -/
noncomputable def pathWeight (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) :
    List (Fin n) → ℝ
  | [] => 1
  | [_] => 1
  | u :: v :: rest => envyWeight V A u v * pathWeight V A (v :: rest)

@[simp] theorem pathWeight_nil (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) :
    pathWeight V A [] = 1 := by rw [pathWeight]

@[simp] theorem pathWeight_singleton (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (u : Fin n) : pathWeight V A [u] = 1 := by rw [pathWeight]

@[simp] theorem pathWeight_cons_cons (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (u v : Fin n) (rest : List (Fin n)) :
    pathWeight V A (u :: v :: rest) = envyWeight V A u v * pathWeight V A (v :: rest) := by
  rw [pathWeight]

theorem pathWeight_nonneg {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    (A : BundleAllocation n m) : ∀ p : List (Fin n), 0 ≤ pathWeight V A p
  | [] => zero_le_one
  | [_] => zero_le_one
  | u :: v :: rest => mul_nonneg (envyWeight_nonneg hN A u v) (pathWeight_nonneg hN A (v :: rest))

theorem pathWeight_append (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) :
    ∀ (p q : List (Fin n)) (u : Fin n),
      pathWeight V A (p ++ u :: q) = pathWeight V A (p ++ [u]) * pathWeight V A (u :: q)
  | [], q, u => by simp
  | [x], q, u => by simp
  | x :: y :: rest, q, u => by
    have ih := pathWeight_append V A (y :: rest) q u
    simp only [List.cons_append] at ih ⊢
    rw [pathWeight_cons_cons, pathWeight_cons_cons, ih, mul_assoc]

theorem pathWeight_concat (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (p : List (Fin n)) (u v : Fin n) :
    pathWeight V A (p ++ [u, v]) = pathWeight V A (p ++ [u]) * envyWeight V A u v := by
  have h := pathWeight_append V A p [v] u
  simpa using h

/-- Cycle weight product along a nonempty vertex list `c = [i₀, ..., i_{k-1}]` closed by
returning to `i₀`. -/
noncomputable def cycleWeight (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (c : List (Fin n)) (hc : c ≠ []) : ℝ :=
  pathWeight V A (c ++ [c.head hc])

theorem cycleWeight_cons (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (u : Fin n) (rest : List (Fin n)) :
    cycleWeight V A (u :: rest) (List.cons_ne_nil u rest) =
      pathWeight V A ((u :: rest) ++ [u]) := by
  rw [cycleWeight]; rfl

/-- No directed cycle (or closed walk) inside `rem` has weight product strictly exceeding `1`
(`main.tex:379, 415`). -/
def NoCycleWeightGtOneOn (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) : Prop :=
  ∀ (c : List (Fin n)) (hc : c ≠ []), (∀ u ∈ c, u ∈ rem) → cycleWeight V A c hc ≤ 1

theorem noCycleWeightGtOneOn_iff {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} :
    NoCycleWeightGtOneOn V A rem ↔
      ∀ (c : List (Fin n)) (hc : c ≠ []), (∀ u ∈ c, u ∈ rem) → cycleWeight V A c hc ≤ 1 :=
  Iff.rfl

/-- Full-instance no-cycle-of-weight-gt-1 condition (`rem = Finset.univ`). -/
abbrev NoCycleWeightGtOne (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) :
    Prop :=
  NoCycleWeightGtOneOn V A Finset.univ

/-- Feasibility of LP `\eqref{lp1}` (`main.tex:408-412`) restricted to remaining agents `rem`:
`r_i ≥ 1` and `r_i * w_A(i, j) ≤ r_j` for all `i, j ∈ rem`. -/
structure LP1FeasibleOn (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) (r : Fin n → ℝ) : Prop where
  /-- Lower bound `1 ≤ r_i` for every `i ∈ rem`. -/
  one_le : ∀ i ∈ rem, 1 ≤ r i
  /-- Edge constraint `r_i * w_A(i, j) ≤ r_j` for all `i, j ∈ rem`. -/
  mul_le : ∀ i ∈ rem, ∀ j ∈ rem, r i * envyWeight V A i j ≤ r j

/-- Full-instance LP `\eqref{lp1}` feasibility (`rem = Finset.univ`). -/
abbrev LP1Feasible (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (r : Fin n → ℝ) : Prop :=
  LP1FeasibleOn V A Finset.univ r

/-- Computable finite enumeration of all `Nodup` lists of length `≤ k` with elements in `S`. -/
def nodupListsOfLenLE {α : Type*} [DecidableEq α] : Finset α → ℕ → Finset (List α)
  | _, 0 => {[]}
  | S, k + 1 =>
    insert [] (S.biUnion fun a => (nodupListsOfLenLE (S.erase a) k).image (a :: ·))

theorem mem_nodupListsOfLenLE {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (S : Finset α) (p : List α),
      p ∈ nodupListsOfLenLE S k ↔ p.Nodup ∧ (∀ x ∈ p, x ∈ S) ∧ p.length ≤ k
  | 0, S, p => by
    cases p with
    | nil => simp [nodupListsOfLenLE]
    | cons a t => simp [nodupListsOfLenLE]
  | k + 1, S, p => by
    cases p with
    | nil => simp [nodupListsOfLenLE]
    | cons a t =>
      simp only [nodupListsOfLenLE, Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_biUnion, Finset.mem_image, List.cons.injEq, List.nodup_cons,
        List.mem_cons, forall_eq_or_imp, List.length_cons, Nat.add_le_add_iff_right]
      constructor
      · rintro ⟨b, hbS, l, hl, rfl, rfl⟩
        obtain ⟨hlNodup, hlSub, hlLen⟩ := (mem_nodupListsOfLenLE k (S.erase b) l).1 hl
        have hbNot : b ∉ l := fun hbl => (Finset.mem_erase.1 (hlSub b hbl)).1 rfl
        exact ⟨⟨hbNot, hlNodup⟩, ⟨hbS, fun x hx => Finset.mem_of_mem_erase (hlSub x hx)⟩, hlLen⟩
      · rintro ⟨⟨haNot, htNodup⟩, ⟨haS, htSub⟩, htLen⟩
        refine ⟨a, haS, t, (mem_nodupListsOfLenLE k (S.erase a) t).2
          ⟨htNodup, fun x hx => Finset.mem_erase.2 ⟨fun hxa => haNot (hxa ▸ hx), htSub x hx⟩,
            htLen⟩, rfl, rfl⟩

/-- Finite set of all simple (vertex-disjoint) paths in `rem` ending at vertex `i`. -/
def simplePathsEndingAt (rem : Finset (Fin n)) (i : Fin n) : Finset (List (Fin n)) :=
  (nodupListsOfLenLE rem rem.card).filter fun p => p.getLast? = some i

theorem mem_simplePathsEndingAt {rem : Finset (Fin n)} {i : Fin n} {p : List (Fin n)} :
    p ∈ simplePathsEndingAt rem i ↔ p.Nodup ∧ (∀ u ∈ p, u ∈ rem) ∧ p.getLast? = some i := by
  simp only [simplePathsEndingAt, Finset.mem_filter, mem_nodupListsOfLenLE]
  constructor
  · rintro ⟨⟨hnd, hsub, _⟩, hlast⟩
    exact ⟨hnd, hsub, hlast⟩
  · rintro ⟨hnd, hsub, hlast⟩
    have hlen : p.length ≤ rem.card := by
      calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ rem.card := Finset.card_le_card fun x hx => hsub x (List.mem_toFinset.1 hx)
    exact ⟨⟨hnd, hsub, hlen⟩, hlast⟩

theorem singleton_mem_simplePathsEndingAt {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    [i] ∈ simplePathsEndingAt rem i :=
  mem_simplePathsEndingAt.2 ⟨List.nodup_singleton i, by simpa using hi, rfl⟩

theorem simplePathsEndingAt_nonempty {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    (simplePathsEndingAt rem i).Nonempty :=
  ⟨[i], singleton_mem_simplePathsEndingAt hi⟩

/-- Rank `R_i(A)` of agent `i` in `G_A` restricted to `rem` (Definition `\label{def:rank}`,
`main.tex:378-387`): maximum weight product over all simple paths in `rem` ending at `i`. -/
noncomputable def rankOn (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) (i : Fin n) : ℝ :=
  if h : (simplePathsEndingAt rem i).Nonempty then
    ((simplePathsEndingAt rem i).image (pathWeight V A)).max' (h.image _)
  else 1

/-- Full-instance rank `R_i(A)` (`rem = Finset.univ`). -/
noncomputable abbrev rank (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i : Fin n) : ℝ :=
  rankOn V A Finset.univ i

theorem pathWeight_le_rankOn {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} {p : List (Fin n)} (hp : p ∈ simplePathsEndingAt rem i) :
    pathWeight V A p ≤ rankOn V A rem i := by
  have hne : (simplePathsEndingAt rem i).Nonempty := ⟨p, hp⟩
  rw [rankOn, dite_eq_left hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)

theorem one_le_rankOn {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    1 ≤ rankOn V A rem i :=
  pathWeight_singleton V A i ▸ pathWeight_le_rankOn (singleton_mem_simplePathsEndingAt hi)

theorem rankOn_pos {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    0 < rankOn V A rem i :=
  lt_of_lt_of_le zero_lt_one (one_le_rankOn hi)

/-- Canonical rankpath of agent `i` in `G_A` restricted to `rem` (Definition `\label{def:rank}`,
`main.tex:383-386`): among simple paths in `rem` ending at `i` achieving `rankOn V A rem i`, picks
one with fewest edges, breaking ties by smallest root index (and then lexicographically). -/
noncomputable def rankPathOn (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) (i : Fin n) : List (Fin n) := by
  classical
  exact
    if h : (simplePathsEndingAt rem i).Nonempty then
      let best := (simplePathsEndingAt rem i).filter fun p => pathWeight V A p = rankOn V A rem i
      have hbest : best.Nonempty := by
        have hmax := ((simplePathsEndingAt rem i).image (pathWeight V A)).max'_mem (h.image _)
        obtain ⟨p, hp, hpw⟩ := Finset.mem_image.1 hmax
        exact ⟨p, Finset.mem_filter.2 ⟨hp, by simpa [rankOn, dite_eq_left h] using hpw⟩⟩
      let minLen := (best.image List.length).min' (hbest.image _)
      let shortest := best.filter fun p => p.length = minLen
      have hshort : shortest.Nonempty := by
        obtain ⟨p, hp, hpl⟩ :=
          Finset.mem_image.1 ((best.image List.length).min'_mem (hbest.image _))
        exact ⟨p, Finset.mem_filter.2 ⟨hp, hpl⟩⟩
      let minRoot := (shortest.image fun p => p.head?.getD i).min' (hshort.image _)
      let bestRoot := shortest.filter fun p => p.head?.getD i = minRoot
      have hroot : bestRoot.Nonempty := by
        obtain ⟨p, hp, hpr⟩ := Finset.mem_image.1
          ((shortest.image fun p => p.head?.getD i).min'_mem (hshort.image _))
        exact ⟨p, Finset.mem_filter.2 ⟨hp, hpr⟩⟩
      bestRoot.min' hroot
    else [i]

/-- Full-instance rankpath of agent `i` (`rem = Finset.univ`). -/
noncomputable abbrev rankPath (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i : Fin n) : List (Fin n) :=
  rankPathOn V A Finset.univ i

theorem rankPathOn_spec {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    let p := rankPathOn V A rem i
    p ∈ simplePathsEndingAt rem i ∧
      pathWeight V A p = rankOn V A rem i ∧
      (∀ q ∈ simplePathsEndingAt rem i, pathWeight V A q = rankOn V A rem i →
        p.length ≤ q.length) ∧
      (∀ q ∈ simplePathsEndingAt rem i, pathWeight V A q = rankOn V A rem i →
        q.length = p.length → p.head?.getD i ≤ q.head?.getD i) := by
  classical
  have hne : (simplePathsEndingAt rem i).Nonempty := simplePathsEndingAt_nonempty hi
  simp only [rankPathOn, dite_eq_left hne]
  set best := (simplePathsEndingAt rem i).filter fun p => pathWeight V A p = rankOn V A rem i
  have hbest : best.Nonempty := by
    have hmax := ((simplePathsEndingAt rem i).image (pathWeight V A)).max'_mem (hne.image _)
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.1 hmax
    exact ⟨p, Finset.mem_filter.2 ⟨hp, by simpa [rankOn, dite_eq_left hne] using hpw⟩⟩
  set minLen := (best.image List.length).min' (hbest.image _)
  set shortest := best.filter fun p => p.length = minLen
  have hshort : shortest.Nonempty := by
    obtain ⟨p, hp, hpl⟩ := Finset.mem_image.1 ((best.image List.length).min'_mem (hbest.image _))
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpl⟩⟩
  set minRoot := (shortest.image fun p => p.head?.getD i).min' (hshort.image _)
  set bestRoot := shortest.filter fun p => p.head?.getD i = minRoot
  have hroot : bestRoot.Nonempty := by
    obtain ⟨p, hp, hpr⟩ := Finset.mem_image.1
      ((shortest.image fun p => p.head?.getD i).min'_mem (hshort.image _))
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpr⟩⟩
  have hmemRoot : bestRoot.min' hroot ∈ bestRoot := bestRoot.min'_mem hroot
  obtain ⟨hmemShort, hheadEq⟩ := Finset.mem_filter.1 hmemRoot
  obtain ⟨hmemBest, hlenEq⟩ := Finset.mem_filter.1 hmemShort
  obtain ⟨hmemPaths, hweightEq⟩ := Finset.mem_filter.1 hmemBest
  refine ⟨hmemPaths, hweightEq, fun q hq hqw => ?_, fun q hq hqw hql => ?_⟩
  · rw [hlenEq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, hqw⟩))
  · rw [hheadEq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hq, hqw⟩, hql.trans hlenEq⟩))

theorem rankPathOn_mem {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    rankPathOn V A rem i ∈ simplePathsEndingAt rem i :=
  (rankPathOn_spec hi).1

theorem rankPathOn_weight {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    pathWeight V A (rankPathOn V A rem i) = rankOn V A rem i :=
  (rankPathOn_spec hi).2.1

theorem rankPathOn_ne_nil {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    rankPathOn V A rem i ≠ [] := by
  have hlast : (rankPathOn V A rem i).getLast? = some i :=
    (mem_simplePathsEndingAt.1 (rankPathOn_mem (V := V) (A := A) hi)).2.2
  intro hnil
  simp [hnil] at hlast

/-- Root `root(i, A)` of agent `i` in `G_A` restricted to `rem`: first vertex of `rankPathOn`
(Definition `\label{def:rank}`, `main.tex:385-387`). -/
noncomputable def rootOn (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) (i : Fin n) : Fin n :=
  (rankPathOn V A rem i).head?.getD i

/-- Full-instance root `root(i, A)` (`rem = Finset.univ`). -/
noncomputable abbrev root (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i : Fin n) : Fin n :=
  rootOn V A Finset.univ i

theorem rootOn_eq_head {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    rootOn V A rem i = (rankPathOn V A rem i).head (rankPathOn_ne_nil hi) := by
  rw [rootOn, List.head?_eq_some_head (rankPathOn_ne_nil hi), Option.getD_some]

theorem rootOn_mem_rankPathOn {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    rootOn V A rem i ∈ rankPathOn V A rem i := by
  rw [rootOn_eq_head hi]
  exact List.head_mem (rankPathOn_ne_nil hi)

theorem rootOn_mem {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    rootOn V A rem i ∈ rem :=
  (mem_simplePathsEndingAt.1 (rankPathOn_mem hi)).2.1 _ (rootOn_mem_rankPathOn hi)

/-- Virtual value `v_i(A) / R_i(A)` of agent `i` in `G_A` restricted to `rem`
(Definition `\label{virtual-value-def}`, `main.tex:392-399`). -/
noncomputable def virtualValueOn (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) (i : Fin n) : ℝ :=
  V.val i (A.bundle i) / rankOn V A rem i

theorem virtualValueOn_eq_div (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) (i : Fin n) :
    virtualValueOn V A rem i = V.val i (A.bundle i) / rankOn V A rem i := by
  rw [virtualValueOn]

/-- Full-instance virtual value (`rem = Finset.univ`). -/
noncomputable abbrev virtualValue (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i : Fin n) : ℝ :=
  virtualValueOn V A Finset.univ i

theorem virtualValueOn_pos {V : MonotoneValuation n m ℝ} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) (hpos : 0 < V.val i (A.bundle i)) :
    0 < virtualValueOn V A rem i :=
  div_pos hpos (rankOn_pos hi)

theorem virtualValueOn_le_val {V : MonotoneValuation n m ℝ} (hN : IsNormalized V)
    {A : BundleAllocation n m} {rem : Finset (Fin n)} {i : Fin n} (hi : i ∈ rem) :
    virtualValueOn V A rem i ≤ V.val i (A.bundle i) :=
  div_le_self (hN.val_nonneg i _) (one_le_rankOn hi)

/-- Agent `i` virtually envies agent `j` in `A` (`main.tex:403`). -/
def VirtuallyEnvies (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  virtualValue V A i < V.val i (A.bundle j)

/-- Agent `i` virtually strongly envies agent `j` in `A` (`main.tex:403`). -/
def VirtuallyStronglyEnvies (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  ∃ g ∈ A.bundle j, virtualValue V A i < V.val i (A.bundle j \ {g})

/-- Allocation `A` is virtually `EFX` when no agent virtually strongly envies another
(`main.tex:403`). -/
def IsVirtuallyEFX (V : MonotoneValuation n m ℝ) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ¬ VirtuallyStronglyEnvies V A i j

end Valuations

end Papers.arxiv_2407_05139
