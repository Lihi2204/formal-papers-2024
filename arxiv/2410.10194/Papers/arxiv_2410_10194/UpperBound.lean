module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10194.SubsystemCode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graph Expansion and Upper Bounds on Local Subsystem Codes (Appendix A)

This module formalizes the graph expansion definition from Section 2.4 (`main.tex`:712–716) and
proves Appendix A (`main.tex`:1066–1118) completely unconditionally under standard Lean axioms:

* Theorem `thm:comb-partitioning` (Baspin–Krishna 2023, Theorem 13) proved directly by recursive
  sparse-cut charging with explicit universal constant $c = (\ln 2)^{-1}$.
* Corollary `cor:comb-partitioning`: amplified partitioning via a maximal disjoint family of
  $\alpha$-expanding induced subgraphs.
* Corollary `cor:bound-subsystem`: every local $[[n, k, d]]$ subsystem code on a connectivity graph
  $G$ ($n \ge 2$) contains pairwise-disjoint induced subgraphs $\{H_j\}$ with $|H_j| \ge d / 3$,
  $\sum_j |H_j| \ge k / 2$, and each $H_j$ an $\frac{k}{4 c \log(n) n}$-expander.

## Main definitions

* `Papers.arxiv_2410_10194.cutEdgesBetween`: undirected edges of `G` with one endpoint in `S` and
  the other in `T`.
* `Papers.arxiv_2410_10194.IsEdgeExpander`,
  `Papers.arxiv_2410_10194.IsInducedExpander`: $\alpha$-edge-expansion for graphs and induced
  subgraphs.
* `Papers.arxiv_2410_10194.interPartEdges`: edges of `G` whose endpoints lie in distinct parts of
  a vertex partition.

## Main results

* `Papers.arxiv_2410_10194.combinatorial_partitioning`: Theorem `thm:comb-partitioning`
  (`main.tex`:1071–1080).
* `Papers.arxiv_2410_10194.amplified_combinatorial_partitioning`: Corollary
  `cor:comb-partitioning` (`main.tex`:1084–1097).
* `Papers.arxiv_2410_10194.subsystem_code_expander_subgraph_bound`: Corollary
  `cor:bound-subsystem` (`main.tex`:1104–1112).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2410_10194

section ExpansionDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Undirected edges of `G` with one endpoint in `S` and one endpoint in `T`. -/
def cutEdgesBetween (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∈ T, e = s(u, v)

theorem mem_cutEdgesBetween_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    {e : Sym2 V} :
    e ∈ cutEdgesBetween G S T ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ S, ∃ v ∈ T, e = s(u, v) := by
  simp [cutEdgesBetween]

theorem cutEdgesBetween_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    cutEdgesBetween G S T = cutEdgesBetween G T S := by
  ext e
  simp only [mem_cutEdgesBetween_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- Graph expansion (`main.tex`:712–716): `G` is an `α`-expander if
`|E(S, Sᶜ)| ≥ α * min(|S|, |Sᶜ|)` for every `S : Finset V`. -/
def IsEdgeExpander (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Prop :=
  ∀ S : Finset V, α * (min S.card Sᶜ.card : ℕ) ≤ (cutEdgesBetween G S Sᶜ).card

theorem isEdgeExpander_iff {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ} :
    IsEdgeExpander G α ↔
      ∀ S : Finset V, α * (min S.card Sᶜ.card : ℕ) ≤ (cutEdgesBetween G S Sᶜ).card := Iff.rfl

/-- Induced subgraph expansion on `U : Finset V`: `G[U]` is an `α`-expander if
`|E(S, U \ S)| ≥ α * min(|S|, |U \ S|)` for every `S ⊆ U`. -/
def IsInducedExpander (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (α : ℝ) : Prop :=
  ∀ S : Finset V, S ⊆ U → α * (min S.card (U \ S).card : ℕ) ≤ (cutEdgesBetween G S (U \ S)).card

theorem isInducedExpander_iff {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {α : ℝ} :
    IsInducedExpander G U α ↔
      ∀ S : Finset V, S ⊆ U →
        α * (min S.card (U \ S).card : ℕ) ≤ (cutEdgesBetween G S (U \ S)).card := Iff.rfl

theorem isInducedExpander_univ_iff (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    IsInducedExpander G Finset.univ α ↔ IsEdgeExpander G α := by
  constructor
  · intro h S
    have hs : Finset.univ \ S = Sᶜ := by ext x; simp
    simpa [hs] using h S (Finset.subset_univ S)
  · intro h S _
    have hs : Finset.univ \ S = Sᶜ := by ext x; simp
    simpa [hs] using h S

/-- Edges of `G` with both endpoints in `U` not lying completely inside any part of `parts`. -/
def interPartEdgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (parts : Finset (Finset V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    (∀ x ∈ e, x ∈ U) ∧ ∀ A ∈ parts, ∃ x ∈ e, x ∉ A

/-- Edges of `G` whose endpoints lie in distinct parts of `parts`. -/
def interPartEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (parts : Finset (Finset V)) : Finset (Sym2 V) :=
  interPartEdgesIn G Finset.univ parts

/-- Universal partitioning constant $c = (\ln 2)^{-1} > 0$. -/
def partitioningConst : ℝ := (Real.log 2)⁻¹

theorem partitioningConst_pos : 0 < partitioningConst :=
  inv_pos.mpr (Real.log_pos (by norm_num))

end ExpansionDefs

/-! ### 1. Potential-function proof of Theorem `thm:comb-partitioning` -/

private lemma log_potential_step {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) * Real.log a + (b : ℝ) * Real.log b + (a : ℝ) * Real.log 2 ≤
      ((a + b : ℕ) : ℝ) * Real.log ((a + b : ℕ) : ℝ) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
  have h2a_le : (2 : ℝ) * a ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (show 2 * a ≤ a + b by omega)
  have hb_le : (b : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (show b ≤ a + b by omega)
  have hlog1 : Real.log a + Real.log 2 ≤ Real.log ((a + b : ℕ) : ℝ) := by
    rw [← Real.log_mul ha_pos.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    exact Real.log_le_log (by positivity) h2a_le
  have hlog2 : Real.log b ≤ Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_le_log hb_pos hb_le
  have h1 : (a : ℝ) * (Real.log a + Real.log 2) ≤ (a : ℝ) * Real.log ((a + b : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlog1 ha_pos.le
  have h2 : (b : ℝ) * Real.log b ≤ (b : ℝ) * Real.log ((a + b : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlog2 hb_pos.le
  push_cast at h1 h2 ⊢
  linarith

private lemma cut_potential_step {a b : ℕ} {α : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hα : 0 ≤ α) :
    partitioningConst * Real.log a * α * a + partitioningConst * Real.log b * α * b +
        α * (min a b : ℕ) ≤
      partitioningConst * Real.log ((a + b : ℕ) : ℝ) * α * ((a + b : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmain : (a : ℝ) * Real.log a + (b : ℝ) * Real.log b +
        ((min a b : ℕ) : ℝ) * Real.log 2 ≤
      ((a + b : ℕ) : ℝ) * Real.log ((a + b : ℕ) : ℝ) := by
    rcases le_total a b with hab | hba
    · simpa [min_eq_left hab] using log_potential_step ha hab
    · have h := log_potential_step hb hba
      rw [Nat.add_comm b a] at h
      simpa [min_eq_right hba, add_comm ((a : ℝ) * Real.log a)] using h
  have hmul := mul_le_mul_of_nonneg_left hmain (mul_nonneg partitioningConst_pos.le hα)
  have hcancel : partitioningConst * α * (((min a b : ℕ) : ℝ) * Real.log 2) =
      α * (min a b : ℕ) := by
    rw [partitioningConst]
    field_simp [hlog2.ne']
  linarith

private lemma interPartEdgesIn_union_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U S : Finset V}
    {P₁ P₂ : Finset (Finset V)} :
    interPartEdgesIn G U (P₁ ∪ P₂) ⊆
      interPartEdgesIn G S P₁ ∪ interPartEdgesIn G (U \ S) P₂ ∪ cutEdgesBetween G S (U \ S) := by
  intro e he
  simp only [interPartEdgesIn, Finset.mem_filter] at he
  rcases he with ⟨heG, heU, heP⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huU : u ∈ U := heU u (Sym2.mem_mk_left u v)
    have hvU : v ∈ U := heU v (Sym2.mem_mk_right u v)
    by_cases huS : u ∈ S
    · by_cases hvS : v ∈ S
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simp only [interPartEdgesIn, Finset.mem_filter]
        refine ⟨heG, fun x hx ↦ ?_, fun A hA ↦ heP A (Finset.mem_union_left _ hA)⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      · refine Finset.mem_union_right _ ?_
        rw [mem_cutEdgesBetween_iff]
        exact ⟨heG, u, huS, v, Finset.mem_sdiff.mpr ⟨hvU, hvS⟩, rfl⟩
    · by_cases hvS : v ∈ S
      · refine Finset.mem_union_right _ ?_
        rw [mem_cutEdgesBetween_iff]
        exact ⟨heG, v, hvS, u, Finset.mem_sdiff.mpr ⟨huU, huS⟩, Sym2.eq_swap⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        simp only [interPartEdgesIn, Finset.mem_filter]
        refine ⟨heG, fun x hx ↦ ?_, fun A hA ↦ heP A (Finset.mem_union_right _ hA)⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
          exact Finset.mem_sdiff.mpr ⟨by assumption, by assumption⟩

/-- Recursive partitioning on any vertex subset `U : Finset V` containing no `α`-expanding induced
subgraph of size `≥ m`. Produces parts of size `< m` (hence `< 3 * m`) and cuts at most
`partitioningConst * log |U| * α * |U|` edges inside `U`. -/
private theorem combinatorial_partitioning_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    ∀ k : ℕ, ∀ U : Finset V, U.card = k →
      (∀ W : Finset V, W ⊆ U → m ≤ W.card → ¬ IsInducedExpander G W α) →
      ∃ parts : Finset (Finset V),
        (∀ A ∈ parts, A.Nonempty) ∧
        (parts : Set (Finset V)).PairwiseDisjoint id ∧
        parts.biUnion id = U ∧
        (∀ A ∈ parts, A.card < m) ∧
        ((interPartEdgesIn G U parts).card : ℝ) ≤
          partitioningConst * Real.log U.card * α * U.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U hcard hno
    rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
    · refine ⟨∅, by simp, by simp, ?_, by simp, ?_⟩
      · simpa using (Finset.card_eq_zero.mp hU0).symm
      · have hempty : interPartEdgesIn G U ∅ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          simp only [interPartEdgesIn, Finset.mem_filter] at he
          induction e using Sym2.ind with
          | _ u v =>
            have hu : u ∈ U := he.2.1 u (Sym2.mem_mk_left u v)
            rw [Finset.card_eq_zero.mp hU0] at hu
            exact Finset.notMem_empty u hu
        simp [hempty, hU0]
    · by_cases hlt : U.card < m
      · refine ⟨{U}, ?_, by simp, by simp, ?_, ?_⟩
        · intro A hA; rw [Finset.mem_singleton.mp hA]; exact Finset.card_pos.mp hUpos
        · intro A hA; rw [Finset.mem_singleton.mp hA]; exact hlt
        · have hempty : interPartEdgesIn G U {U} = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            simp only [interPartEdgesIn, Finset.mem_filter] at he
            obtain ⟨x, hx, hxnot⟩ := he.2.2 U (Finset.mem_singleton_self U)
            exact hxnot (he.2.1 x hx)
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          have hlog : 0 ≤ Real.log (U.card : ℝ) := Real.log_nonneg (by exact_mod_cast hUpos)
          have hpc : 0 ≤ partitioningConst := partitioningConst_pos.le
          positivity
      · have hge : m ≤ U.card := Nat.le_of_not_lt hlt
        have hnotexp : ¬ IsInducedExpander G U α := hno U (Finset.Subset.refl U) hge
        unfold IsInducedExpander at hnotexp
        push Not at hnotexp
        obtain ⟨S, hSU, hcut⟩ := hnotexp
        let T := U \ S
        have hST_disj : Disjoint S T := Finset.disjoint_sdiff
        have hST_union : S ∪ T = U := Finset.union_sdiff_of_subset hSU
        have hcard_add : S.card + T.card = U.card := by
          rw [← Finset.card_union_of_disjoint hST_disj, hST_union]
        have hmin_pos : 0 < min S.card T.card := by
          by_contra h0
          have hmin0 : min S.card T.card = 0 := by omega
          rw [hmin0, Nat.cast_zero, mul_zero] at hcut
          linarith [Nat.cast_nonneg (α := ℝ) (cutEdgesBetween G S T).card]
        have hSpos : 1 ≤ S.card := by omega
        have hTpos : 1 ≤ T.card := by omega
        have hSlt : S.card < k := by omega
        have hTlt : T.card < k := by omega
        obtain ⟨P₁, hP₁ne, hP₁disj, hP₁u, hP₁sz, hP₁cut⟩ :=
          ih S.card hSlt S rfl fun W hWS hWm ↦ hno W (hWS.trans hSU) hWm
        obtain ⟨P₂, hP₂ne, hP₂disj, hP₂u, hP₂sz, hP₂cut⟩ :=
          ih T.card hTlt T rfl fun W hWT hWm ↦ hno W (hWT.trans Finset.sdiff_subset) hWm
        have hP₁sub : ∀ A ∈ P₁, A ⊆ S := fun A hA ↦ by
          rw [← hP₁u]; exact Finset.subset_biUnion_of_mem id hA
        have hP₂sub : ∀ A ∈ P₂, A ⊆ T := fun A hA ↦ by
          rw [← hP₂u]; exact Finset.subset_biUnion_of_mem id hA
        refine ⟨P₁ ∪ P₂, ?_, ?_, ?_, ?_, ?_⟩
        · intro A hA
          rcases Finset.mem_union.mp hA with h1 | h2
          · exact hP₁ne A h1
          · exact hP₂ne A h2
        · intro A hA B hB hne
          change Disjoint A B
          rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
            rcases Finset.mem_union.mp hB with hB1 | hB2
          · exact hP₁disj hA1 hB1 hne
          · exact hST_disj.mono (hP₁sub A hA1) (hP₂sub B hB2)
          · exact hST_disj.symm.mono (hP₂sub A hA2) (hP₁sub B hB1)
          · exact hP₂disj hA2 hB2 hne
        · rw [Finset.union_biUnion, hP₁u, hP₂u, hST_union]
        · intro A hA
          rcases Finset.mem_union.mp hA with h1 | h2
          · exact hP₁sz A h1
          · exact hP₂sz A h2
        · have hsub_edges := interPartEdgesIn_union_le G (U := U) (S := S) (P₁ := P₁) (P₂ := P₂)
          have hcard_le : (interPartEdgesIn G U (P₁ ∪ P₂)).card ≤
              (interPartEdgesIn G S P₁).card + (interPartEdgesIn G T P₂).card +
                (cutEdgesBetween G S T).card := by
            calc (interPartEdgesIn G U (P₁ ∪ P₂)).card
              _ ≤ (interPartEdgesIn G S P₁ ∪ interPartEdgesIn G T P₂ ∪
                    cutEdgesBetween G S T).card := Finset.card_le_card hsub_edges
              _ ≤ (interPartEdgesIn G S P₁ ∪ interPartEdgesIn G T P₂).card +
                    (cutEdgesBetween G S T).card := Finset.card_union_le _ _
              _ ≤ (interPartEdgesIn G S P₁).card + (interPartEdgesIn G T P₂).card +
                    (cutEdgesBetween G S T).card :=
                  Nat.add_le_add_right (Finset.card_union_le _ _) _
          have hcard_leR : ((interPartEdgesIn G U (P₁ ∪ P₂)).card : ℝ) ≤
              ((interPartEdgesIn G S P₁).card : ℝ) + ((interPartEdgesIn G T P₂).card : ℝ) +
                ((cutEdgesBetween G S T).card : ℝ) := by exact_mod_cast hcard_le
          have hstep := cut_potential_step hSpos hTpos hα
          rw [hcard_add] at hstep
          linarith

/-- **Theorem `thm:comb-partitioning`** (`main.tex`:1071–1080; Baspin–Krishna 2023, Theorem 13):
if a graph `G` on `n = |V|` vertices has no `α`-expanding induced subgraph of size `≥ m`, then `V`
admits a partition `parts` with every part of size `< m` (hence `< 3 * m`) and at most
`partitioningConst * log n * α * n` inter-part edges. -/
theorem combinatorial_partitioning {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hno : ∀ U : Finset V, m ≤ U.card → ¬ IsInducedExpander G U α) :
    ∃ parts : Finset (Finset V),
      (∀ A ∈ parts, A.Nonempty) ∧
      (parts : Set (Finset V)).PairwiseDisjoint id ∧
      parts.biUnion id = Finset.univ ∧
      (∀ A ∈ parts, A.card < m) ∧
      ((interPartEdges G parts).card : ℝ) ≤
        partitioningConst * Real.log (Fintype.card V) * α * Fintype.card V := by
  simpa [interPartEdges, Finset.card_univ] using
    combinatorial_partitioning_aux G hα (Fintype.card V) Finset.univ rfl fun W _ hWm ↦ hno W hWm

/-! ### 2. Amplified partitioning (Corollary `cor:comb-partitioning`) -/

private lemma card_biUnion_sym2_endpoints {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) :
    (E.biUnion fun e ↦ e.toFinset).card ≤ 2 * E.card := by
  calc (E.biUnion fun e ↦ e.toFinset).card
    _ ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          have h : (s(u, v) : Sym2 V).toFinset = {u, v} := by ext x; simp
          rw [h]
          exact (Finset.card_insert_le u {v}).trans (by simp)
    _ = 2 * E.card := by simp [mul_comm]

/-- **Corollary `cor:comb-partitioning`** (`main.tex`:1084–1097): either `G` contains a pairwise
disjoint family of `α`-expanding induced subgraphs `{H_j}` with `|H_j| ≥ m` and `∑ |H_j| ≥ M`,
or there is a vertex separator `S` of size `< M + 2 * c * log n * α * n` (strict when `M > 0`,
`≤` in general) whose complement splits into pairwise non-adjacent parts `{A_i}` of size `< m`
(hence `< 3 * m`). -/
theorem amplified_combinatorial_partitioning {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} {M α : ℝ}
    (hm : 1 ≤ m) (hα : 0 ≤ α) :
    (∃ H : Finset (Finset V),
      (H : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ H, m ≤ U.card) ∧
      M ≤ ∑ U ∈ H, (U.card : ℝ) ∧
      (∀ U ∈ H, IsInducedExpander G U α)) ∨
    (∃ (S : Finset V) (A : Finset (Finset V)),
      (A : Set (Finset V)).PairwiseDisjoint id ∧
      A.biUnion id = Sᶜ ∧
      (∀ B ∈ A, B.card < m) ∧
      (∀ B₁ ∈ A, ∀ B₂ ∈ A, B₁ ≠ B₂ → ∀ u ∈ B₁, ∀ v ∈ B₂, ¬ G.Adj u v) ∧
      (S.card : ℝ) <
        M + 2 * (partitioningConst * Real.log (Fintype.card V) * α * Fintype.card V)) := by
  classical
  let valid : Finset (Finset (Finset V)) :=
    Finset.univ.filter fun H ↦
      (H : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ H, m ≤ U.card) ∧
      (∀ U ∈ H, IsInducedExpander G U α)
  have hempty_mem : (∅ : Finset (Finset V)) ∈ valid := by simp [valid]
  obtain ⟨H, hHmem, hHmax⟩ :=
    Finset.exists_max_image valid (fun H ↦ (H.biUnion id).card) ⟨∅, hempty_mem⟩
  simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and] at hHmem
  rcases hHmem with ⟨hHdisj, hHsz, hHexp⟩
  have hHsum_eq : (H.biUnion id).card = ∑ U ∈ H, U.card := Finset.card_biUnion hHdisj
  by_cases hbig : M ≤ ∑ U ∈ H, (U.card : ℝ)
  · exact Or.inl ⟨H, hHdisj, hHsz, hbig, hHexp⟩
  · right
    have hltM : ∑ U ∈ H, (U.card : ℝ) < M := lt_of_not_ge hbig
    let R : Finset V := (H.biUnion id)ᶜ
    have hnoR : ∀ W : Finset V, W ⊆ R → m ≤ W.card → ¬ IsInducedExpander G W α := by
      intro W hWR hWm hWexp
      have hWpos : 0 < W.card := lt_of_lt_of_le (by omega) hWm
      have hWdisj : ∀ U ∈ H, Disjoint W U := fun U hU ↦ by
        rw [Finset.disjoint_left]
        intro x hxW hxU
        have hxR := hWR hxW
        simp only [R, Finset.mem_compl, Finset.mem_biUnion, id_eq] at hxR
        exact hxR ⟨U, hU, hxU⟩
      have hvalid' : insert W H ∈ valid := by
        simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact hHdisj.insert fun U hU _ ↦ hWdisj U hU
        · intro U hU; rcases Finset.mem_insert.mp hU with rfl | hUH
          · exact hWm
          · exact hHsz U hUH
        · intro U hU; rcases Finset.mem_insert.mp hU with rfl | hUH
          · exact hWexp
          · exact hHexp U hUH
      have hle := hHmax (insert W H) hvalid'
      have hcard_ins : ((insert W H).biUnion id).card = W.card + (H.biUnion id).card := by
        rw [Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_biUnion_right]
        exact hWdisj
      omega
    obtain ⟨parts, _, hPdisj, hPu, hPsz, hPcut⟩ :=
      combinatorial_partitioning_aux G hα R.card R rfl hnoR
    let Ecut : Finset (Sym2 V) := interPartEdgesIn G R parts
    let S : Finset V := H.biUnion id ∪ Ecut.biUnion (fun e ↦ e.toFinset)
    let A : Finset (Finset V) := (parts.image (· \ S)).erase ∅
    have hR_le : R.card ≤ Fintype.card V := R.card_le_univ
    have hlog_le : Real.log (R.card : ℝ) * (R.card : ℝ) ≤
        Real.log (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
      rcases Nat.eq_zero_or_pos R.card with hR0 | hRpos
      · simp only [hR0, Nat.cast_zero, mul_zero]
        rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
        · simp [hV0]
        · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hVpos)) (Nat.cast_nonneg _)
      · have hVpos : 1 ≤ Fintype.card V := hRpos.trans_le hR_le
        exact mul_le_mul (Real.log_le_log (by exact_mod_cast hRpos) (by exact_mod_cast hR_le))
          (by exact_mod_cast hR_le) (by positivity) (Real.log_nonneg (by exact_mod_cast hVpos))
    refine ⟨S, A, ?_, ?_, ?_, ?_, ?_⟩
    · intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint B₁ B₂
      have h1 := Finset.mem_image.mp (Finset.mem_of_mem_erase hB₁)
      have h2 := Finset.mem_image.mp (Finset.mem_of_mem_erase hB₂)
      obtain ⟨P₁, hP₁, rfl⟩ := h1
      obtain ⟨P₂, hP₂, rfl⟩ := h2
      have hPne : P₁ ≠ P₂ := fun h ↦ hne (by rw [h])
      exact (hPdisj hP₁ hP₂ hPne).mono Finset.sdiff_subset Finset.sdiff_subset
    · ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_compl]
      constructor
      · rintro ⟨B, hB, hxB⟩
        obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
        exact (Finset.mem_sdiff.mp hxB).2
      · intro hxS
        have hxR : x ∈ R := by
          simp only [R, Finset.mem_compl]
          exact fun hxH ↦ hxS (Finset.mem_union_left _ hxH)
        rw [← hPu, Finset.mem_biUnion] at hxR
        obtain ⟨P, hP, hxP⟩ := hxR
        refine ⟨P \ S, Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨P, hP, rfl⟩⟩,
          Finset.mem_sdiff.mpr ⟨hxP, hxS⟩⟩
        exact Finset.Nonempty.ne_empty ⟨x, Finset.mem_sdiff.mpr ⟨hxP, hxS⟩⟩
    · intro B hB
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
      exact (Finset.card_le_card Finset.sdiff_subset).trans_lt (hPsz P hP)
    · intro B₁ hB₁ B₂ hB₂ hne u hu v hv hadj
      obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB₁)
      obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB₂)
      have hPne : P₁ ≠ P₂ := fun h ↦ hne (by rw [h])
      have huP₁ : u ∈ P₁ := (Finset.mem_sdiff.mp hu).1
      have hvP₂ : v ∈ P₂ := (Finset.mem_sdiff.mp hv).1
      have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hmemE : s(u, v) ∈ Ecut := by
        simp only [Ecut, interPartEdgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨hadj, fun x hx ↦ ?_, fun P hP ↦ ?_⟩
        · rcases Sym2.mem_iff.mp hx with rfl | rfl
          · rw [← hPu]; exact Finset.mem_biUnion.mpr ⟨P₁, hP₁, huP₁⟩
          · rw [← hPu]; exact Finset.mem_biUnion.mpr ⟨P₂, hP₂, hvP₂⟩
        · by_cases hPP₁ : P = P₁
          · subst hPP₁
            exact ⟨v, Sym2.mem_mk_right u v, Finset.disjoint_right.mp (hPdisj hP hP₂ hPne) hvP₂⟩
          · exact ⟨u, Sym2.mem_mk_left u v,
              Finset.disjoint_left.mp (hPdisj hP₁ hP (Ne.symm hPP₁)) huP₁⟩
      apply huS
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s(u, v), hmemE, ?_⟩)
      simp
    · have hScard : S.card ≤ (H.biUnion id).card + 2 * Ecut.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_sym2_endpoints Ecut) _)
      have hScardR : (S.card : ℝ) ≤ (∑ U ∈ H, (U.card : ℝ)) + 2 * (Ecut.card : ℝ) := by
        rw [hHsum_eq] at hScard
        exact_mod_cast hScard
      have hEcutR : (Ecut.card : ℝ) ≤
          partitioningConst * Real.log (Fintype.card V) * α * Fintype.card V := by
        calc (Ecut.card : ℝ)
          _ ≤ partitioningConst * Real.log R.card * α * R.card := hPcut
          _ = (partitioningConst * α) * (Real.log R.card * R.card) := by ring
          _ ≤ (partitioningConst * α) * (Real.log (Fintype.card V) * Fintype.card V) :=
              mul_le_mul_of_nonneg_left hlog_le (mul_nonneg partitioningConst_pos.le hα)
          _ = partitioningConst * Real.log (Fintype.card V) * α * Fintype.card V := by ring
      linarith

/-! ### 3. Corollary `cor:bound-subsystem` (Appendix A main upper bound) -/

/-- **Corollary `cor:bound-subsystem`** (`main.tex`:1104–1112): for any `[[n, k, d]]` subsystem code
implemented locally on a connectivity graph `G` (1 qubit per vertex, `n ≥ 2`), there exists a
pairwise-disjoint family `H` of induced subgraphs of `G` satisfying:
1. `∀ U ∈ H, (d : ℝ) / 3 ≤ U.card`,
2. `(k : ℝ) / 2 ≤ ∑ U ∈ H, (U.card : ℝ)`,
3. `∀ U ∈ H, IsInducedExpander G U ((k : ℝ) / (4 * partitioningConst * Real.log n * n))`. -/
theorem subsystem_code_expander_subgraph_bound {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : PresentedSubsystemCode V κ)
    (hloc : C.IsLocalOnGraph G id 1)
    (hn : 2 ≤ Fintype.card V) :
    let k := C.toSubsystemCode.numLogicalQubits
    let d := C.toSubsystemCode.minDist
    let n := Fintype.card V
    ∃ H : Finset (Finset V),
      (H : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ H, (d : ℝ) / 3 ≤ U.card) ∧
      (k : ℝ) / 2 ≤ ∑ U ∈ H, (U.card : ℝ) ∧
      (∀ U ∈ H, IsInducedExpander G U
        ((k : ℝ) / (4 * partitioningConst * Real.log n * n))) := by
  intro k d n
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · exact ⟨∅, by simp, by simp, by simp [hk0], by simp⟩
  · have hdpos : 1 ≤ d := C.toSubsystemCode.minDist_pos hkpos
    let m : ℕ := (d + 2) / 3
    have hm_pos : 1 ≤ m := by omega
    have hm_le_d : m ≤ d := by omega
    have hm_ge_third : (d : ℝ) / 3 ≤ (m : ℝ) := by
      have : d ≤ 3 * m := by omega
      have hR : (d : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
      linarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hdenom_pos : 0 < 4 * partitioningConst * Real.log (n : ℝ) * (n : ℝ) := by
      have hpc := partitioningConst_pos
      positivity
    let α : ℝ := (k : ℝ) / (4 * partitioningConst * Real.log (n : ℝ) * (n : ℝ))
    have hα : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hdenom_pos.le
    rcases amplified_combinatorial_partitioning G (m := m) (M := (k : ℝ) / 2) (α := α)
        hm_pos hα with
      ⟨H, hHdisj, hHsz, hHsum, hHexp⟩ | ⟨S, A, hAdisj, hAu, hAsz, hAnonadj, hSbound⟩
    · refine ⟨H, hHdisj, fun U hU ↦ hm_ge_third.trans (by exact_mod_cast hHsz U hU), hHsum, hHexp⟩
    · exfalso
      -- Every part `B ∈ A` has size `< m ≤ d`, hence is bare-correctable.
      have hBcorr : ∀ B ∈ A, C.toSubsystemCode.IsBareCorrectable B := fun B hB ↦
        C.toSubsystemCode.isBareCorrectable_of_card_lt_minDist ((hAsz B hB).trans_le hm_le_d)
      -- By locality on `G` and non-adjacency of distinct parts in `A`, generators separate `A`.
      have hsep : ∀ g ∈ Set.range C.check, ∀ B₁ ∈ A, ∀ B₂ ∈ A,
          (g.support ∩ B₁).Nonempty → (g.support ∩ B₂).Nonempty → B₁ = B₂ := by
        rintro _ ⟨s, rfl⟩ B₁ hB₁ B₂ hB₂ ⟨u, hu⟩ ⟨v, hv⟩
        by_contra hne
        rw [Finset.mem_inter] at hu hv
        rcases hloc.adj_of_mem_support s hu.1 hv.1 with heq | hadj
        · simp only [id_eq] at heq
          subst heq
          exact Finset.disjoint_left.mp (hAdisj hB₁ hB₂ hne) hu.2 hv.2
        · exact hAnonadj B₁ hB₁ B₂ hB₂ hne u hu.2 v hv.2 hadj
      -- Bravyi union lemma + correctability dimension bound give `k ≤ |S|`.
      have hSc_corr : C.toSubsystemCode.IsBareCorrectable Sᶜ := by
        rw [← hAu]
        exact C.toSubsystemCode.isBareCorrectable_biUnion_of_generator_separated
          C.gauge_toSubsystemCode.symm hBcorr hAdisj hsep
      have hk_le_S : k ≤ S.card := by
        have h := C.toSubsystemCode.numLogicalQubits_le_card_sub_of_isBareCorrectable hSc_corr
        have hcompl : (Sᶜ).card = Fintype.card V - S.card := Finset.card_compl S
        have hSle : S.card ≤ Fintype.card V := S.card_le_univ
        omega
      have hbound_eq :
          (k : ℝ) / 2 + 2 * (partitioningConst * Real.log (n : ℝ) * α * (n : ℝ)) = (k : ℝ) := by
        dsimp only [α]
        have hpc_ne : partitioningConst ≠ 0 := partitioningConst_pos.ne'
        have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [hpc_ne, hlog_ne, hn_ne]
        ring
      rw [hbound_eq] at hSbound
      have hk_le_SR : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hk_le_S
      linarith

end Papers.arxiv_2410_10194
