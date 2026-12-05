module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yang Hung, Chih-Ya Shen, "Efficient
   Processing of Subsequent Densest Subgraph Query", arXiv:2402.18883,
   https://arxiv.org/abs/2402.18883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dynamic Constraint Member Selection (`arXiv:2402.18883`)

This module formalizes the mathematical objects, feasibility predicates, objective functions, and
algorithm specifications from Chia-Yang Hung and Chih-Ya Shen,
*Efficient Processing of Subsequent Densest Subgraph Query* (`arXiv:2402.18883`, `main.tex`).

## Main definitions

- `SimilarityGraph`: heterogeneous graph `G = (V, E, S)` consisting of an undirected
  `SimpleGraph V` topology `E` and symmetric, loopless similarity edge weights `w[u, v] ∈ [0, 1]`
  so that every positive similarity edge in `S` carries weight in `(0, 1]` (`main.tex:159`).
- `cutWeight`, `totalWeight`, `incidentWeight`, `avgSimilarity`: cross-edge weight `Δ`, subgraph
  similarity weight `W(F)`, incident weight `I_F(u)`, and average similarity `α(F) = W(F) / |F|`
  (`main.tex:166-167, 292, 313`).
- `IsMSPFeasible`, `IsDCMSPFeasible`: feasibility for MSP (`main.tex:160-167`) and
  DCMSP / EDCMSP (`main.tex:215-228`).
- `IsOptimalDCMSP`, `IsThirdApproxDCMSP`: exact optimality and `1/3`-approximation criteria on a
  vertex domain `D` (`main.tex:270-278`).
- `simFiltered`, `lowSimNodes`, `newlyEligibleNodes`: similarity-threshold vertex subsets used in
  preprocessing and dynamic similarity updates (`main.tex:175, 354, 362`).
- `IsPeelingStep`, `IsPeelingTrace`, `IsModifiedSGSELOutput`, `deterministicPeelingTrace`:
  relational and deterministic formalizations of Algorithm 2 (Modified SGSEL, `main.tex:282-304`).
- `IsGreedyAddStep`, `IsGreedyClosure`, `IsDCSELSizeIncreaseOutput`: formalizations of the greedy
  addition loop and size-increase step in Algorithm 1 (DCSEL, `main.tex:235-264`).
- `IsPosDeltaSReuseOutput`, `IsSupersetUpdate`: update specifications from the proofs of Lemma 3
  (`main.tex:354`), Lemma 4 (`main.tex:362`), and Theorem 3 (`main.tex:379`).
-/

public section

open Finset

namespace Papers.arxiv_2402_18883

section GraphWeights

variable {V : Type*}

/-- A heterogeneous similarity graph `G = (V, E, S)` (`main.tex:159`) on vertex type `V`,
combining a `SimpleGraph V` topology `E` with symmetric, loopless similarity weights
`w[u, v] ∈ [0, 1]` (so positive-weight similarity edges in `S` lie in `(0, 1]`). -/
@[ext]
structure SimilarityGraph (V : Type*) where
  /-- Underlying undirected topology graph `E`. -/
  topology : SimpleGraph V
  /-- Symmetric similarity edge weights `w[u, v] ∈ [0, 1]`. -/
  weight : V → V → ℝ
  /-- Similarity weights are nonnegative. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Similarity weights are at most `1` (`w ∈ (0, 1]` on edges of `S`, `main.tex:159`). -/
  weight_le_one : ∀ u v, weight u v ≤ 1
  /-- Similarity weights are symmetric (`w[u, v] = w[v, u]`, `main.tex:159`). -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Loops carry zero similarity weight. -/
  weight_self : ∀ v, weight v v = 0

/-- The similarity-edge support simple graph `S` whose edges are pairs with `0 < w[u, v]`. -/
def SimilarityGraph.simSupportGraph (G : SimilarityGraph V) : SimpleGraph V where
  Adj u v := 0 < G.weight u v
  symm := ⟨fun _ _ h ↦ by rwa [G.weight_symm]⟩
  loopless := ⟨fun v h ↦ by linarith [G.weight_self v]⟩

/-- Cross-set similarity weight `∑ u ∈ S, ∑ v ∈ T, w[u, v]` between two vertex subsets. -/
def cutWeight (G : SimilarityGraph V) (S T : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, G.weight u v

/-- Total internal similarity weight `W(F) = ∑_{{u,v} ⊆ F} w[u, v] = cutWeight(F, F) / 2` of an
induced subgraph on vertex subset `F` (`main.tex:166`). -/
noncomputable def totalWeight (G : SimilarityGraph V) (F : Finset V) : ℝ :=
  cutWeight G F F / 2

/-- Incident similarity weight `I_F(u) = ∑_{t ∈ F} w[u, t]` of vertex `u` with respect to `F`
(`main.tex:292`; since `G.weight u u = 0`, this equals the sum over `t ∈ F \ {u}`). -/
def incidentWeight (G : SimilarityGraph V) (F : Finset V) (u : V) : ℝ :=
  ∑ t ∈ F, G.weight u t

/-- Average similarity `α(F) = W(F) / |F|` of an induced subgraph `F` (`main.tex:167`).
By convention, `α(∅) = 0`. -/
noncomputable def avgSimilarity (G : SimilarityGraph V) (F : Finset V) : ℝ :=
  totalWeight G F / (F.card : ℝ)

/-- Sum formula for `cutWeight`. -/
theorem cutWeight_eq_sum (G : SimilarityGraph V) (S T : Finset V) :
    cutWeight G S T = ∑ u ∈ S, ∑ v ∈ T, G.weight u v := by
  rfl

/-- Half-cut formula for `totalWeight`. -/
theorem totalWeight_eq_half_cutWeight (G : SimilarityGraph V) (F : Finset V) :
    totalWeight G F = cutWeight G F F / 2 := by
  rfl

/-- Sum formula for `incidentWeight`. -/
theorem incidentWeight_eq_sum (G : SimilarityGraph V) (F : Finset V) (u : V) :
    incidentWeight G F u = ∑ t ∈ F, G.weight u t := by
  rfl

/-- Ratio formula for `avgSimilarity`. -/
theorem avgSimilarity_eq_div (G : SimilarityGraph V) (F : Finset V) :
    avgSimilarity G F = totalWeight G F / (F.card : ℝ) := by
  rfl

/-- `cutWeight` vanishes when all pairs across `S × T` have zero weight. -/
theorem cutWeight_eq_zero_of_forall_zero (G : SimilarityGraph V) {S T : Finset V}
    (h0 : ∀ u ∈ S, ∀ v ∈ T, G.weight u v = 0) :
    cutWeight G S T = 0 :=
  Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ h0 u hu v hv

/-- On a vertex subset `F` where every distinct pair has uniform weight `c`,
`totalWeight G F = |F| * (|F| - 1) * c / 2`. -/
theorem totalWeight_eq_of_uniform (G : SimilarityGraph V) {F : Finset V} {c : ℝ}
    (hunif : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → G.weight u v = c) :
    totalWeight G F = (F.card : ℝ) * ((F.card : ℝ) - 1) * c / 2 := by
  classical
  have hcut : cutWeight G F F = (F.card : ℝ) * ((F.card : ℝ) - 1) * c := by
    rw [cutWeight_eq_sum]
    have hinner : ∀ u ∈ F, ∑ v ∈ F, G.weight u v = ((F.card : ℝ) - 1) * c := by
      intro u hu
      rw [← Finset.add_sum_erase F _ hu, G.weight_self, zero_add]
      have hcongr : ∑ v ∈ F.erase u, G.weight u v = ∑ _v ∈ F.erase u, c :=
        Finset.sum_congr rfl fun v hv ↦ hunif u hu v (Finset.mem_of_mem_erase hv)
          (Finset.ne_of_mem_erase hv).symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
        Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [totalWeight_eq_half_cutWeight, hcut]

/-- On a nonempty vertex subset `F` where every distinct pair has uniform weight `c`,
`avgSimilarity G F = (|F| - 1) * c / 2`. -/
theorem avgSimilarity_eq_of_uniform (G : SimilarityGraph V) {F : Finset V}
    (hF : F.Nonempty) {c : ℝ} (hunif : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → G.weight u v = c) :
    avgSimilarity G F = ((F.card : ℝ) - 1) * c / 2 := by
  have hcard : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hF).ne'
  rw [avgSimilarity_eq_div, totalWeight_eq_of_uniform G hunif]
  field_simp [hcard]

/-- On a vertex subset `F` where every distinct pair has weight at most `c`,
`totalWeight G F ≤ |F| * (|F| - 1) * c / 2`. -/
theorem totalWeight_le_of_forall_le (G : SimilarityGraph V) {F : Finset V} {c : ℝ}
    (hle : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → G.weight u v ≤ c) :
    totalWeight G F ≤ (F.card : ℝ) * ((F.card : ℝ) - 1) * c / 2 := by
  classical
  have hcut : cutWeight G F F ≤ (F.card : ℝ) * ((F.card : ℝ) - 1) * c := by
    rw [cutWeight_eq_sum]
    have hinner : ∀ u ∈ F, ∑ v ∈ F, G.weight u v ≤ ((F.card : ℝ) - 1) * c := by
      intro u hu
      rw [← Finset.add_sum_erase F _ hu, G.weight_self, zero_add]
      calc
        ∑ v ∈ F.erase u, G.weight u v ≤ ∑ _v ∈ F.erase u, c :=
          Finset.sum_le_sum fun v hv ↦ hle u hu v (Finset.mem_of_mem_erase hv)
            (Finset.ne_of_mem_erase hv).symm
        _ = ((F.card : ℝ) - 1) * c := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
            Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
    calc
      ∑ u ∈ F, ∑ v ∈ F, G.weight u v ≤ ∑ _u ∈ F, ((F.card : ℝ) - 1) * c :=
        Finset.sum_le_sum hinner
      _ = (F.card : ℝ) * ((F.card : ℝ) - 1) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  rw [totalWeight_eq_half_cutWeight]
  linarith

/-- Cross-set similarity weight is nonnegative. -/
theorem cutWeight_nonneg (G : SimilarityGraph V) (S T : Finset V) : 0 ≤ cutWeight G S T :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ G.weight_nonneg u v

/-- Cross-set similarity weight is symmetric in its two subset arguments. -/
theorem cutWeight_symm (G : SimilarityGraph V) (S T : Finset V) :
    cutWeight G S T = cutWeight G T S := by
  unfold cutWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ G.weight_symm u v

/-- Cross-set similarity weight with the empty set on the left is zero. -/
@[simp]
theorem cutWeight_empty_left (G : SimilarityGraph V) (T : Finset V) : cutWeight G ∅ T = 0 := by
  simp [cutWeight]

/-- Cross-set similarity weight with the empty set on the right is zero. -/
@[simp]
theorem cutWeight_empty_right (G : SimilarityGraph V) (S : Finset V) : cutWeight G S ∅ = 0 := by
  simp [cutWeight]

/-- Total internal similarity weight is nonnegative. -/
theorem totalWeight_nonneg (G : SimilarityGraph V) (F : Finset V) : 0 ≤ totalWeight G F :=
  div_nonneg (cutWeight_nonneg G F F) (by norm_num)

/-- The empty subgraph has zero total weight. -/
@[simp]
theorem totalWeight_empty (G : SimilarityGraph V) : totalWeight G ∅ = 0 := by
  simp [totalWeight]

/-- A singleton subgraph has zero total weight. -/
@[simp]
theorem totalWeight_singleton (G : SimilarityGraph V) (v : V) : totalWeight G {v} = 0 := by
  simp [totalWeight, cutWeight, G.weight_self]

/-- Incident similarity weight is nonnegative. -/
theorem incidentWeight_nonneg (G : SimilarityGraph V) (F : Finset V) (u : V) :
    0 ≤ incidentWeight G F u :=
  Finset.sum_nonneg fun t _ ↦ G.weight_nonneg u t

/-- Incident similarity weight to the empty set is zero. -/
@[simp]
theorem incidentWeight_empty (G : SimilarityGraph V) (u : V) : incidentWeight G ∅ u = 0 := by
  simp [incidentWeight]

/-- Since `G.weight u u = 0`, `incidentWeight G F u` equals the sum over `F.erase u`. -/
theorem incidentWeight_eq_sum_erase [DecidableEq V] (G : SimilarityGraph V) (F : Finset V)
    (u : V) :
    incidentWeight G F u = ∑ t ∈ F.erase u, G.weight u t := by
  by_cases hu : u ∈ F
  · rw [incidentWeight, ← Finset.add_sum_erase F _ hu, G.weight_self, zero_add]
  · rw [Finset.erase_eq_of_notMem hu, incidentWeight]

/-- Incident similarity is additive on disjoint vertex sets. -/
theorem incidentWeight_union_of_disjoint [DecidableEq V] (G : SimilarityGraph V)
    {A B : Finset V} (hAB : Disjoint A B) (u : V) :
    incidentWeight G (A ∪ B) u = incidentWeight G A u + incidentWeight G B u :=
  Finset.sum_union hAB

/-- Incident similarity is monotone in the target vertex set. -/
theorem incidentWeight_mono (G : SimilarityGraph V) {A B : Finset V} (hAB : A ⊆ B) (u : V) :
    incidentWeight G A u ≤ incidentWeight G B u :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun t _ _ ↦ G.weight_nonneg u t

/-- Removing a vertex from `F` reduces `incidentWeight` by the weight to that vertex. -/
theorem incidentWeight_erase [DecidableEq V] (G : SimilarityGraph V) {F : Finset V} {v : V}
    (hv : v ∈ F) (u : V) :
    incidentWeight G (F.erase v) u = incidentWeight G F u - G.weight u v := by
  have h := Finset.add_sum_erase F (fun t ↦ G.weight u t) hv
  unfold incidentWeight
  linarith

/-- Handshaking identity on `F`: `∑ u ∈ F, I_F(u) = 2 * W(F)`. -/
theorem sum_incidentWeight (G : SimilarityGraph V) (F : Finset V) :
    ∑ u ∈ F, incidentWeight G F u = 2 * totalWeight G F := by
  simp only [incidentWeight, totalWeight, cutWeight]
  ring

/-- Additive decomposition of `totalWeight` on disjoint vertex sets:
`W(A ∪ B) = W(A) + W(B) + cutWeight(A, B)`. -/
theorem totalWeight_union_of_disjoint [DecidableEq V] (G : SimilarityGraph V)
    {A B : Finset V} (hAB : Disjoint A B) :
    totalWeight G (A ∪ B) = totalWeight G A + totalWeight G B + cutWeight G A B := by
  have hcut : cutWeight G (A ∪ B) (A ∪ B) =
      cutWeight G A A + cutWeight G B B + 2 * cutWeight G A B := by
    have h1 : cutWeight G (A ∪ B) (A ∪ B) =
        cutWeight G A (A ∪ B) + cutWeight G B (A ∪ B) := by
      simp only [cutWeight, Finset.sum_union hAB]
    have h2 : cutWeight G A (A ∪ B) = cutWeight G A A + cutWeight G A B := by
      simp only [cutWeight, Finset.sum_union hAB, Finset.sum_add_distrib]
    have h3 : cutWeight G B (A ∪ B) = cutWeight G B A + cutWeight G B B := by
      simp only [cutWeight, Finset.sum_union hAB, Finset.sum_add_distrib]
    rw [h1, h2, h3, cutWeight_symm G B A]
    ring
  simp only [totalWeight, hcut]
  ring

/-- Total internal weight is monotone under subset inclusion. -/
theorem totalWeight_mono (G : SimilarityGraph V) {A B : Finset V} (hAB : A ⊆ B) :
    totalWeight G A ≤ totalWeight G B := by
  classical
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hunion, totalWeight_union_of_disjoint G hdisj]
  linarith [totalWeight_nonneg G (B \ A), cutWeight_nonneg G A (B \ A)]

/-- Adding a new vertex `u ∉ F` increases `W(F)` by `I_F(u)` (`main.tex:347`). -/
theorem totalWeight_insert [DecidableEq V] (G : SimilarityGraph V) {F : Finset V} {u : V}
    (hu : u ∉ F) :
    totalWeight G (insert u F) = totalWeight G F + incidentWeight G F u := by
  have hdisj : Disjoint ({u} : Finset V) F := Finset.disjoint_singleton_left.mpr hu
  have hcut : cutWeight G {u} F = incidentWeight G F u := by
    simp [cutWeight, incidentWeight]
  rw [← Finset.singleton_union, totalWeight_union_of_disjoint G hdisj,
    totalWeight_singleton, zero_add, hcut]

/-- Removing a vertex `v ∈ F` decreases `W(F)` by `I_F(v)`. -/
theorem totalWeight_erase [DecidableEq V] (G : SimilarityGraph V) {F : Finset V} {v : V}
    (hv : v ∈ F) :
    totalWeight G (F.erase v) = totalWeight G F - incidentWeight G F v := by
  have hins := totalWeight_insert G (Finset.notMem_erase v F)
  have hinc : incidentWeight G (F.erase v) v = incidentWeight G F v := by
    rw [incidentWeight_erase G hv, G.weight_self, sub_zero]
  rw [Finset.insert_erase hv, hinc] at hins
  linarith

/-- Average similarity is nonnegative. -/
theorem avgSimilarity_nonneg (G : SimilarityGraph V) (F : Finset V) : 0 ≤ avgSimilarity G F :=
  div_nonneg (totalWeight_nonneg G F) (Nat.cast_nonneg _)

/-- Average similarity of the empty set is `0`. -/
@[simp]
theorem avgSimilarity_empty (G : SimilarityGraph V) : avgSimilarity G ∅ = 0 := by
  simp [avgSimilarity]

/-- Average similarity of a singleton is `0`. -/
@[simp]
theorem avgSimilarity_singleton (G : SimilarityGraph V) (v : V) : avgSimilarity G {v} = 0 := by
  simp [avgSimilarity]

/-- On a nonempty vertex set, `α(F) * |F| = W(F)`. -/
theorem avgSimilarity_mul_card (G : SimilarityGraph V) {F : Finset V} (hF : F.Nonempty) :
    avgSimilarity G F * (F.card : ℝ) = totalWeight G F := by
  have hcard : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hF).ne'
  simp [avgSimilarity, div_mul_cancel₀ _ hcard]

/-- Strictly positive average similarity forces the vertex set to be nonempty. -/
theorem nonempty_of_avgSimilarity_pos (G : SimilarityGraph V) {F : Finset V}
    (hpos : 0 < avgSimilarity G F) : F.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [h] at hpos

/-- Adding `u ∉ F` to a nonempty set `F` strictly increases `α` iff `α(F) < I_F(u)`
(`main.tex:257, 347`). -/
theorem avgSimilarity_lt_insert_iff [DecidableEq V] (G : SimilarityGraph V) {F : Finset V} {u : V}
    (hF : F.Nonempty) (hu : u ∉ F) :
    avgSimilarity G F < avgSimilarity G (insert u F) ↔
      avgSimilarity G F < incidentWeight G F u := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hcard1_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by linarith
  have hins_card : ((insert u F).card : ℝ) = (F.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]
  rw [avgSimilarity, avgSimilarity, hins_card, totalWeight_insert G hu,
    div_lt_div_iff₀ hcard_pos hcard1_pos, div_lt_iff₀ hcard_pos]
  constructor <;> intro h <;> nlinarith

/-- Adding `u ∉ F` to a nonempty set `F` weakly increases `α` iff `α(F) ≤ I_F(u)`. -/
theorem avgSimilarity_le_insert_iff [DecidableEq V] (G : SimilarityGraph V) {F : Finset V} {u : V}
    (hF : F.Nonempty) (hu : u ∉ F) :
    avgSimilarity G F ≤ avgSimilarity G (insert u F) ↔
      avgSimilarity G F ≤ incidentWeight G F u := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hcard1_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by linarith
  have hins_card : ((insert u F).card : ℝ) = (F.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]
  rw [avgSimilarity, avgSimilarity, hins_card, totalWeight_insert G hu,
    div_le_div_iff₀ hcard_pos hcard1_pos, div_le_iff₀ hcard_pos]
  constructor <;> intro h <;> nlinarith

/-- Upper bound on `avgSimilarity` from a uniform upper bound on internal incident weights. -/
theorem avgSimilarity_le_of_forall_incidentWeight_le (G : SimilarityGraph V) {F : Finset V}
    {M : ℝ} (hM : 0 ≤ M) (hdeg : ∀ u ∈ F, incidentWeight G F u ≤ M) :
    avgSimilarity G F ≤ M / 2 := by
  by_cases hF : F.Nonempty
  · have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
    have hsum : ∑ u ∈ F, incidentWeight G F u ≤ ∑ _u ∈ F, M := Finset.sum_le_sum hdeg
    rw [sum_incidentWeight, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [avgSimilarity, div_le_iff₀ hcard]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, avgSimilarity_empty]
    linarith

/-- Strict upper bound on `avgSimilarity` from a uniform strict upper bound on internal incident
weights of a nonempty subgraph. -/
theorem avgSimilarity_lt_of_forall_incidentWeight_lt (G : SimilarityGraph V) {F : Finset V}
    (hF : F.Nonempty) {M : ℝ} (hdeg : ∀ u ∈ F, incidentWeight G F u < M) :
    avgSimilarity G F < M / 2 := by
  have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hsum : ∑ u ∈ F, incidentWeight G F u < ∑ _u ∈ F, M :=
    Finset.sum_lt_sum_of_nonempty hF hdeg
  rw [sum_incidentWeight, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [avgSimilarity, div_lt_iff₀ hcard]
  linarith

end GraphWeights

section ProblemFormulations

variable {V : Type*}

/-- Feasibility for the Dynamic Constraint Member Selection Problem (DCMSP, `main.tex:215-220`)
and Extended DCMSP (`main.tex:223-228`): group size `|F| > p` and every member `v ∈ F` has at
least one incident similarity edge in `F` of weight strictly greater than `s`. -/
def IsDCMSPFeasible (G : SimilarityGraph V) (s : ℝ) (p : ℕ) (F : Finset V) : Prop :=
  p < F.card ∧ ∀ v ∈ F, ∃ u ∈ F, u ≠ v ∧ s < G.weight u v

/-- Feasibility for the original Member Selection Problem (MSP, `main.tex:160-167`), which
additionally requires `F` to be a clique in the underlying topology graph `G.topology`. -/
def IsMSPFeasible (G : SimilarityGraph V) (s : ℝ) (p : ℕ) (F : Finset V) : Prop :=
  IsDCMSPFeasible G s p F ∧ G.topology.IsClique (F : Set V)

/-- Characterization of `IsDCMSPFeasible`. -/
theorem isDCMSPFeasible_iff {G : SimilarityGraph V} {s : ℝ} {p : ℕ} {F : Finset V} :
    IsDCMSPFeasible G s p F ↔ p < F.card ∧ ∀ v ∈ F, ∃ u ∈ F, u ≠ v ∧ s < G.weight u v := by
  rfl

/-- Characterization of `IsMSPFeasible`. -/
theorem isMSPFeasible_iff {G : SimilarityGraph V} {s : ℝ} {p : ℕ} {F : Finset V} :
    IsMSPFeasible G s p F ↔ IsDCMSPFeasible G s p F ∧ G.topology.IsClique (F : Set V) := by
  rfl

/-- Every DCMSP-feasible subgraph is nonempty. -/
theorem IsDCMSPFeasible.nonempty {G : SimilarityGraph V} {s : ℝ} {p : ℕ} {F : Finset V}
    (h : IsDCMSPFeasible G s p F) : F.Nonempty :=
  Finset.card_pos.mp (Nat.zero_lt_of_lt h.1)

/-- Relaxing the size constraint `p₂ ≤ p₁` preserves DCMSP feasibility. -/
theorem IsDCMSPFeasible.mono_size {G : SimilarityGraph V} {s : ℝ} {p₁ p₂ : ℕ} {F : Finset V}
    (h : IsDCMSPFeasible G s p₁ F) (hp : p₂ ≤ p₁) : IsDCMSPFeasible G s p₂ F :=
  ⟨lt_of_le_of_lt hp h.1, h.2⟩

/-- Relaxing the similarity constraint `s₂ ≤ s₁` preserves DCMSP feasibility. -/
theorem IsDCMSPFeasible.mono_sim {G : SimilarityGraph V} {s₁ s₂ : ℝ} {p : ℕ} {F : Finset V}
    (h : IsDCMSPFeasible G s₁ p F) (hs : s₂ ≤ s₁) : IsDCMSPFeasible G s₂ p F :=
  ⟨h.1, fun v hv ↦
    let ⟨u, hu, hne, hw⟩ := h.2 v hv
    ⟨u, hu, hne, lt_of_le_of_lt hs hw⟩⟩

/-- Disjoint union of DCMSP-feasible subgraphs for `(s, p₁)` and `(s, p₂)` is DCMSP-feasible
for `(s, p₁ + p₂)`. -/
theorem IsDCMSPFeasible.union_of_disjoint [DecidableEq V] {G : SimilarityGraph V} {s : ℝ}
    {p₁ p₂ : ℕ} {F₁ F₂ : Finset V}
    (h₁ : IsDCMSPFeasible G s p₁ F₁) (h₂ : IsDCMSPFeasible G s p₂ F₂) (hdisj : Disjoint F₁ F₂) :
    IsDCMSPFeasible G s (p₁ + p₂) (F₁ ∪ F₂) := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj]
    exact Nat.add_lt_add h₁.1 h₂.1
  · rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨u, hu, hne, hw⟩ := h₁.2 v hv1
      exact ⟨u, Finset.mem_union_left F₂ hu, hne, hw⟩
    · obtain ⟨u, hu, hne, hw⟩ := h₂.2 v hv2
      exact ⟨u, Finset.mem_union_right F₁ hu, hne, hw⟩

/-- Exact optimality of `OPT` for DCMSP / EDCMSP on vertex domain `D` (`main.tex:273-274`). -/
def IsOptimalDCMSP (G : SimilarityGraph V) (D : Finset V) (s : ℝ) (p : ℕ) (OPT : Finset V) :
    Prop :=
  OPT ⊆ D ∧ IsDCMSPFeasible G s p OPT ∧
    ∀ F ⊆ D, IsDCMSPFeasible G s p F → avgSimilarity G F ≤ avgSimilarity G OPT

/-- A `1/3`-approximation solution for DCMSP / EDCMSP on vertex domain `D` (`main.tex:272`):
`F ⊆ D` is feasible and achieves at least `1/3` of the average similarity of every feasible
subgraph inside `D`. -/
def IsThirdApproxDCMSP (G : SimilarityGraph V) (D : Finset V) (s : ℝ) (p : ℕ) (F : Finset V) :
    Prop :=
  F ⊆ D ∧ IsDCMSPFeasible G s p F ∧
    ∀ H ⊆ D, IsDCMSPFeasible G s p H → avgSimilarity G H / 3 ≤ avgSimilarity G F

/-- Characterization of `IsOptimalDCMSP`. -/
theorem isOptimalDCMSP_iff {G : SimilarityGraph V} {D : Finset V} {s : ℝ} {p : ℕ}
    {OPT : Finset V} :
    IsOptimalDCMSP G D s p OPT ↔
      OPT ⊆ D ∧ IsDCMSPFeasible G s p OPT ∧
        ∀ F ⊆ D, IsDCMSPFeasible G s p F → avgSimilarity G F ≤ avgSimilarity G OPT := by
  rfl

/-- Characterization of `IsThirdApproxDCMSP`. -/
theorem isThirdApproxDCMSP_iff {G : SimilarityGraph V} {D : Finset V} {s : ℝ} {p : ℕ}
    {F : Finset V} :
    IsThirdApproxDCMSP G D s p F ↔
      F ⊆ D ∧ IsDCMSPFeasible G s p F ∧
        ∀ H ⊆ D, IsDCMSPFeasible G s p H → avgSimilarity G H / 3 ≤ avgSimilarity G F := by
  rfl

/-- Whenever a feasible subgraph exists inside a finite domain `D`, an optimal DCMSP solution
exists. -/
theorem exists_isOptimalDCMSP (G : SimilarityGraph V) (D : Finset V) (s : ℝ) (p : ℕ)
    (hex : ∃ F ⊆ D, IsDCMSPFeasible G s p F) :
    ∃ OPT, IsOptimalDCMSP G D s p OPT := by
  classical
  let feas : Finset (Finset V) := D.powerset.filter (IsDCMSPFeasible G s p)
  have hne : feas.Nonempty := by
    obtain ⟨F, hFD, hF⟩ := hex
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFD, hF⟩⟩
  obtain ⟨OPT, hOPTmem, hOPTmax⟩ := Finset.exists_max_image feas (avgSimilarity G) hne
  obtain ⟨hOPTsub, hOPTfeas⟩ := Finset.mem_filter.mp hOPTmem
  refine ⟨OPT, Finset.mem_powerset.mp hOPTsub, hOPTfeas, fun F hFD hF ↦ ?_⟩
  exact hOPTmax F (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFD, hF⟩)

/-- Given an optimal solution `OPT` on `D`, `F` is a `1/3`-approximation iff `F ⊆ D` is feasible
and `α(OPT) / 3 ≤ α(F)`. -/
theorem isThirdApproxDCMSP_iff_of_isOptimal {G : SimilarityGraph V} {D : Finset V} {s : ℝ}
    {p : ℕ} {OPT F : Finset V} (hOPT : IsOptimalDCMSP G D s p OPT) :
    IsThirdApproxDCMSP G D s p F ↔
      F ⊆ D ∧ IsDCMSPFeasible G s p F ∧ avgSimilarity G OPT / 3 ≤ avgSimilarity G F := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2 OPT hOPT.1 hOPT.2.1⟩, fun h ↦ ⟨h.1, h.2.1, fun H hHD hH ↦ ?_⟩⟩
  have hle : avgSimilarity G H ≤ avgSimilarity G OPT := hOPT.2.2 H hHD hH
  linarith [h.2.2]

/-- Every optimal DCMSP solution is a `1/3`-approximation. -/
theorem IsOptimalDCMSP.isThirdApproxDCMSP {G : SimilarityGraph V} {D : Finset V} {s : ℝ} {p : ℕ}
    {OPT : Finset V} (hOPT : IsOptimalDCMSP G D s p OPT) :
    IsThirdApproxDCMSP G D s p OPT := by
  rw [isThirdApproxDCMSP_iff_of_isOptimal hOPT]
  refine ⟨hOPT.1, hOPT.2.1, ?_⟩
  linarith [avgSimilarity_nonneg G OPT]

/-- Vertices of `D` having at least one incident similarity edge in `D` of weight `> s`
(preprocessing filter of SGSEL / DCSEL, `main.tex:175, 354`). -/
noncomputable def simFiltered (G : SimilarityGraph V) (D : Finset V) (s : ℝ) : Finset V := by
  classical
  exact D.filter fun v ↦ ∃ u ∈ D, u ≠ v ∧ s < G.weight u v

/-- Nodes `U` in `D` whose incident similarity edge weights in `D` are all at most `s'`
(`main.tex:354`, proof of Lemma 3 `positive_delta_s`). -/
noncomputable def lowSimNodes (G : SimilarityGraph V) (D : Finset V) (s' : ℝ) : Finset V := by
  classical
  exact D.filter fun v ↦ ∀ u ∈ D, G.weight u v ≤ s'

/-- Nodes `U` in `D` whose incident similarity edge weights in `D` are all at most `s` while having
at least one incident edge strictly above `s'` (`main.tex:362`, proof of Lemma 4
`negative_delta_s`). -/
noncomputable def newlyEligibleNodes (G : SimilarityGraph V) (D : Finset V) (s s' : ℝ) :
    Finset V := by
  classical
  exact D.filter fun v ↦ (∀ u ∈ D, G.weight u v ≤ s) ∧ ∃ u ∈ D, u ≠ v ∧ s' < G.weight u v

/-- Membership characterization of `simFiltered`. -/
theorem mem_simFiltered {G : SimilarityGraph V} {D : Finset V} {s : ℝ} {v : V} :
    v ∈ simFiltered G D s ↔ v ∈ D ∧ ∃ u ∈ D, u ≠ v ∧ s < G.weight u v := by
  classical
  simp [simFiltered]

/-- Membership characterization of `lowSimNodes`. -/
theorem mem_lowSimNodes {G : SimilarityGraph V} {D : Finset V} {s' : ℝ} {v : V} :
    v ∈ lowSimNodes G D s' ↔ v ∈ D ∧ ∀ u ∈ D, G.weight u v ≤ s' := by
  classical
  simp [lowSimNodes]

/-- Membership characterization of `newlyEligibleNodes`. -/
theorem mem_newlyEligibleNodes {G : SimilarityGraph V} {D : Finset V} {s s' : ℝ} {v : V} :
    v ∈ newlyEligibleNodes G D s s' ↔
      v ∈ D ∧ (∀ u ∈ D, G.weight u v ≤ s) ∧ ∃ u ∈ D, u ≠ v ∧ s' < G.weight u v := by
  classical
  simp [newlyEligibleNodes]

/-- `simFiltered G D s` is a subset of `D`. -/
theorem simFiltered_subset (G : SimilarityGraph V) (D : Finset V) (s : ℝ) :
    simFiltered G D s ⊆ D := by
  intro v hv
  exact (mem_simFiltered.mp hv).1

/-- Every DCMSP-feasible subgraph inside `D` is contained in `simFiltered G D s`. -/
theorem subset_simFiltered_of_isDCMSPFeasible {G : SimilarityGraph V} {D F : Finset V} {s : ℝ}
    {p : ℕ} (hFD : F ⊆ D) (hfeas : IsDCMSPFeasible G s p F) :
    F ⊆ simFiltered G D s := by
  intro v hv
  obtain ⟨u, hu, hne, hw⟩ := hfeas.2 v hv
  exact mem_simFiltered.mpr ⟨hFD hv, u, hFD hu, hne, hw⟩

end ProblemFormulations

section Algorithms

variable {V : Type*}

/-- One peeling step of Algorithm 2 (Modified SGSEL, `main.tex:292-293`): remove a vertex `v ∈ F`
minimizing the internal incident similarity `I_F(v)`. -/
def IsPeelingStep [DecidableEq V] (G : SimilarityGraph V) (F F' : Finset V) : Prop :=
  ∃ v ∈ F, (∀ u ∈ F, incidentWeight G F v ≤ incidentWeight G F u) ∧ F' = F.erase v

/-- A complete peeling trace `seq` starting from `D` down to `∅` (`main.tex:289-301`).
The head of `seq` is `D`, each consecutive pair satisfies `IsPeelingStep`, and the last element
is `∅`. -/
def IsPeelingTrace [DecidableEq V] (G : SimilarityGraph V) (D : Finset V)
    (seq : List (Finset V)) : Prop :=
  seq.head? = some D ∧
  seq.getLast? = some ∅ ∧
  seq.IsChain (IsPeelingStep G)

/-- Nondeterministic specification of Algorithm 2 (Modified SGSEL, `main.tex:282-304`) on domain
`D` with constraints `(s, p)`: `Fapx` is a maximum-`α` feasible subgraph encountered after at
least one peeling step (or at the start, via `includeInit : Bool`) along some valid peeling trace
starting from `simFiltered G D s`. Parameterizing `includeInit` ensures our results cover both
literal Algorithm 2 (`includeInit = false`) and the variant evaluating `D₀` before the first
deletion (`includeInit = true`). -/
def IsModifiedSGSELOutput [DecidableEq V] (G : SimilarityGraph V) (D : Finset V)
    (s : ℝ) (p : ℕ) (includeInit : Bool) (Fapx : Finset V) : Prop :=
  ∃ seq : List (Finset V),
    IsPeelingTrace G (simFiltered G D s) seq ∧
    let candidates := if includeInit then seq else seq.tail
    Fapx ∈ candidates ∧ IsDCMSPFeasible G s p Fapx ∧
    ∀ F ∈ candidates, IsDCMSPFeasible G s p F → avgSimilarity G F ≤ avgSimilarity G Fapx

/-- One greedy addition step from lines 257–259 of Algorithm 1 (DCSEL, `main.tex:257-259`):
add a vertex `u ∈ D \ F` whose incident weight to `F` strictly exceeds `α(F)`. -/
def IsGreedyAddStep [DecidableEq V] (G : SimilarityGraph V) (D : Finset V)
    (F F' : Finset V) : Prop :=
  ∃ u ∈ D, u ∉ F ∧ avgSimilarity G F < incidentWeight G F u ∧ F' = insert u F

/-- Every greedy addition step strictly increases `α(F)` on nonempty `F` (`main.tex:257, 347`). -/
theorem avgSimilarity_lt_of_isGreedyAddStep [DecidableEq V] {G : SimilarityGraph V}
    {D F F' : Finset V} (hF : F.Nonempty) (hstep : IsGreedyAddStep G D F F') :
    avgSimilarity G F < avgSimilarity G F' := by
  obtain ⟨u, _, hu, hlt, rfl⟩ := hstep
  exact (avgSimilarity_lt_insert_iff G hF hu).mpr hlt

/-- Reflexive-transitive closure of `IsGreedyAddStep` terminating at a fixed point `F_out` where
no remaining vertex in `D \ F_out` satisfies `I_{F_out}(u) > α(F_out)` (DCSEL lines 257–259). -/
def IsGreedyClosure [DecidableEq V] (G : SimilarityGraph V) (D : Finset V)
    (F_init F_out : Finset V) : Prop :=
  Relation.ReflTransGen (IsGreedyAddStep G D) F_init F_out ∧
    ∀ u ∈ D, u ∉ F_out → incidentWeight G F_out u ≤ avgSimilarity G F_out

/-- Every greedy-add step preserves subset inclusion `F ⊆ F'` and stays inside `D`. -/
theorem subset_of_isGreedyAddStep [DecidableEq V] {G : SimilarityGraph V} {D F F' : Finset V}
    (hFD : F ⊆ D) (hstep : IsGreedyAddStep G D F F') :
    F ⊆ F' ∧ F' ⊆ D := by
  obtain ⟨u, huD, _, _, rfl⟩ := hstep
  exact ⟨Finset.subset_insert u F, Finset.insert_subset huD hFD⟩

/-- Any reachable state of DCSEL's greedy `while` loop contains the initial set `F_init` and
stays inside `D`. -/
theorem subset_of_isGreedyClosure [DecidableEq V] {G : SimilarityGraph V}
    {D F_init F_out : Finset V} (hFD : F_init ⊆ D) (hcl : IsGreedyClosure G D F_init F_out) :
    F_init ⊆ F_out ∧ F_out ⊆ D := by
  have hrec : ∀ {A B}, Relation.ReflTransGen (IsGreedyAddStep G D) A B →
      A ⊆ D → A ⊆ B ∧ B ⊆ D := by
    intro A B hrt
    induction hrt with
    | refl => intro hAD; exact ⟨Finset.Subset.rfl, hAD⟩
    | tail _ hstep ih =>
      intro hAD
      obtain ⟨hAsub, hBsub⟩ := ih hAD
      obtain ⟨hBsub', hCsub⟩ := subset_of_isGreedyAddStep hBsub hstep
      exact ⟨hAsub.trans hBsub', hCsub⟩
  exact hrec hcl.1 hFD

/-- Specification of the size-increase step (`p₂ > p₁`, `p₂ ≥ |F₁|`) of Algorithm 1 (DCSEL,
`main.tex:256-259`): run Modified SGSEL on `D \ F₁` with size constraint `p₂ - p₁`, take the
union with `F₁`, and apply the greedy addition loop `while I_F(u) > α(F)`. -/
def IsDCSELSizeIncreaseOutput [DecidableEq V] (G : SimilarityGraph V) (D : Finset V)
    (s : ℝ) (p₁ p₂ : ℕ) (includeInit : Bool) (F₁ F_out : Finset V) : Prop :=
  ∃ F₂, IsModifiedSGSELOutput G (D \ F₁) s (p₂ - p₁) includeInit F₂ ∧
    IsGreedyClosure G D (F₁ ∪ F₂) F_out

/-- Specification of the `Δs > 0` reuse branch from the proof of Lemma 3 (`main.tex:354`):
remove `U = lowSimNodes G D (s + Δs)` from `F₁`; when `p ≤ |F₁ \ U|`, return `F₁ \ U`
unmodified. -/
def IsPosDeltaSReuseOutput [DecidableEq V] (G : SimilarityGraph V) (D : Finset V)
    (s Δs : ℝ) (p : ℕ) (F₁ F_out : Finset V) : Prop :=
  let U := lowSimNodes G D (s + Δs)
  p ≤ (F₁ \ U).card ∧ F_out = F₁ \ U

/-- Specification of any superset-based update for `Δs < 0` (`main.tex:362`, proof of Lemma 4:
adding nodes to `F₁` from `(G \ F₁) ∪ U`) or extra nodes `G ∪ G'` (`main.tex:379`, proof of
Theorem 3: adding nodes to `F₁` from `(G ∪ G') \ F₁`). -/
def IsSupersetUpdate (D : Finset V) (F₁ F_out : Finset V) : Prop :=
  F₁ ⊆ F_out ∧ F_out ⊆ D

/-- Characterization of `IsDCSELSizeIncreaseOutput`. -/
theorem isDCSELSizeIncreaseOutput_iff [DecidableEq V] {G : SimilarityGraph V} {D : Finset V}
    {s : ℝ} {p₁ p₂ : ℕ} {includeInit : Bool} {F₁ F_out : Finset V} :
    IsDCSELSizeIncreaseOutput G D s p₁ p₂ includeInit F₁ F_out ↔
      ∃ F₂, IsModifiedSGSELOutput G (D \ F₁) s (p₂ - p₁) includeInit F₂ ∧
        IsGreedyClosure G D (F₁ ∪ F₂) F_out := by
  rfl

/-- Characterization of `IsPosDeltaSReuseOutput`. -/
theorem isPosDeltaSReuseOutput_iff [DecidableEq V] {G : SimilarityGraph V} {D : Finset V}
    {s Δs : ℝ} {p : ℕ} {F₁ F_out : Finset V} :
    IsPosDeltaSReuseOutput G D s Δs p F₁ F_out ↔
      p ≤ (F₁ \ lowSimNodes G D (s + Δs)).card ∧ F_out = F₁ \ lowSimNodes G D (s + Δs) := by
  rfl

/-- Characterization of `IsSupersetUpdate`. -/
theorem isSupersetUpdate_iff {D F₁ F_out : Finset V} :
    IsSupersetUpdate D F₁ F_out ↔ F₁ ⊆ F_out ∧ F_out ⊆ D := by
  rfl

/-- Characterization of `IsGreedyClosure`. -/
theorem isGreedyClosure_iff [DecidableEq V] {G : SimilarityGraph V} {D F_init F_out : Finset V} :
    IsGreedyClosure G D F_init F_out ↔
      Relation.ReflTransGen (IsGreedyAddStep G D) F_init F_out ∧
        ∀ u ∈ D, u ∉ F_out → incidentWeight G F_out u ≤ avgSimilarity G F_out := by
  rfl

/-- If no vertex in `D \ F` has `I_F(u) > α(F)`, then `F` is the unique greedy closure of `F`. -/
theorem isGreedyClosure_eq_self [DecidableEq V] {G : SimilarityGraph V} {D F F_out : Finset V}
    (hstop : ∀ u ∈ D, u ∉ F → incidentWeight G F u ≤ avgSimilarity G F)
    (hcl : IsGreedyClosure G D F F_out) :
    F_out = F := by
  rcases Relation.ReflTransGen.cases_head hcl.1 with rfl | ⟨M, hstep, _⟩
  · rfl
  · obtain ⟨u, huD, huF, hlt, _⟩ := hstep
    linarith [hstop u huD huF]

/-- Every vertex subset `F_init ⊆ D` admits a terminating greedy closure `IsGreedyClosure`. -/
theorem exists_isGreedyClosure [DecidableEq V] (G : SimilarityGraph V) {D F_init : Finset V}
    (hFD : F_init ⊆ D) :
    ∃ F_out, IsGreedyClosure G D F_init F_out := by
  induction hn : (D \ F_init).card using Nat.strong_induction_on generalizing F_init with
  | ind k ih =>
    by_cases hex : ∃ u ∈ D, u ∉ F_init ∧ avgSimilarity G F_init < incidentWeight G F_init u
    · obtain ⟨u, huD, huF, hlt⟩ := hex
      have hstep : IsGreedyAddStep G D F_init (insert u F_init) := ⟨u, huD, huF, hlt, rfl⟩
      have hsub' : insert u F_init ⊆ D := Finset.insert_subset huD hFD
      have hcard' : (D \ insert u F_init).card < k := by
        rw [← hn]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert u F_init), ?_⟩
        intro heq
        have huin : u ∈ D \ F_init := Finset.mem_sdiff.mpr ⟨huD, huF⟩
        rw [← heq] at huin
        exact (Finset.mem_sdiff.mp huin).2 (Finset.mem_insert_self u F_init)
      obtain ⟨F_out, hrt, hterm⟩ := ih (D \ insert u F_init).card hcard' hsub' rfl
      exact ⟨F_out, Relation.ReflTransGen.head hstep hrt, hterm⟩
    · push Not at hex
      exact ⟨F_init, Relation.ReflTransGen.refl, hex⟩

/-- Deterministic minimum-incident-weight peeling trace (Algorithm 2, `main.tex:282-304`) using a
linear order on `V` to break ties in `argmin`. -/
noncomputable def deterministicPeelingTrace [LinearOrder V] (G : SimilarityGraph V) :
    Finset V → List (Finset V)
  | F =>
    if hF : F.Nonempty then
      let m := F.inf' hF (incidentWeight G F)
      let mins := F.filter (fun u ↦ incidentWeight G F u = m)
      have hmins : mins.Nonempty := by
        obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hF (incidentWeight G F)
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, heq.symm⟩⟩
      let v := mins.min' hmins
      have hv : v ∈ F := (Finset.mem_filter.mp (Finset.min'_mem mins hmins)).1
      have _hcard : (F.erase v).card < F.card := Finset.card_erase_lt_of_mem hv
      F :: deterministicPeelingTrace G (F.erase v)
    else
      [∅]
termination_by F => F.card

/-- `deterministicPeelingTrace G D` is always a valid `IsPeelingTrace G D`. -/
theorem deterministicPeelingTrace_isPeelingTrace [LinearOrder V] (G : SimilarityGraph V)
    (D : Finset V) :
    IsPeelingTrace G D (deterministicPeelingTrace G D) := by
  induction hn : D.card using Nat.strong_induction_on generalizing D with
  | ind k ih =>
    by_cases hD : D.Nonempty
    · rw [deterministicPeelingTrace]
      simp only [hD, ↓reduceDIte]
      set m := D.inf' hD (incidentWeight G D)
      set mins := D.filter (fun u ↦ incidentWeight G D u = m)
      have hmins : mins.Nonempty := by
        obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hD (incidentWeight G D)
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, heq.symm⟩⟩
      set v := mins.min' hmins
      have hv_mem : v ∈ mins := Finset.min'_mem mins hmins
      have hv : v ∈ D := (Finset.mem_filter.mp hv_mem).1
      have hvm : incidentWeight G D v = m := (Finset.mem_filter.mp hv_mem).2
      have hcard : (D.erase v).card < k := hn ▸ Finset.card_erase_lt_of_mem hv
      have hsub := ih (D.erase v).card hcard (D.erase v) rfl
      have hstep : IsPeelingStep G D (D.erase v) := by
        refine ⟨v, hv, fun u hu ↦ ?_, rfl⟩
        rw [hvm]
        exact Finset.inf'_le (incidentWeight G D) hu
      obtain ⟨hhead, hlast, hchain⟩ := hsub
      set rest := deterministicPeelingTrace G (D.erase v)
      cases hrest : rest with
      | nil => simp [hrest] at hhead
      | cons r rs =>
        rw [hrest] at hhead hlast hchain
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨rfl, ?_, ?_⟩
        · simpa using hlast
        · exact List.IsChain.cons_cons hstep hchain
    · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      subst hDe
      rw [deterministicPeelingTrace]
      simp [IsPeelingTrace]

/-- Every finite domain `D` admits a valid peeling trace. -/
theorem exists_isPeelingTrace [DecidableEq V] (G : SimilarityGraph V) (D : Finset V) :
    ∃ seq, IsPeelingTrace G D seq := by
  classical
  let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  refine ⟨deterministicPeelingTrace G D, ?_⟩
  convert deterministicPeelingTrace_isPeelingTrace G D

/-- Every element in a peeling trace starting from `D` is a subset of `D`. -/
theorem mem_isPeelingTrace_subset [DecidableEq V] {G : SimilarityGraph V} {D : Finset V}
    {seq : List (Finset V)} (htrace : IsPeelingTrace G D seq) :
    ∀ F ∈ seq, F ⊆ D := by
  induction seq generalizing D with
  | nil =>
    simp [IsPeelingTrace] at htrace
  | cons a rest ih =>
    obtain ⟨hhead, hlast, hchain⟩ := htrace
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    intro F hF
    rcases List.mem_cons.mp hF with rfl | hFrest
    · exact Finset.Subset.rfl
    · cases rest with
      | nil => simp at hFrest
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hchain
        obtain ⟨v, _, _, rfl⟩ := hchain.1
        have hlast' : (a.erase v :: rest').getLast? = some ∅ := by simpa using hlast
        have hsub : F ⊆ a.erase v := ih ⟨rfl, hlast', hchain.2⟩ F hFrest
        exact hsub.trans (Finset.erase_subset v a)

/-- Suffix of a peeling trace starting at a member `Q ∈ seq` is itself a valid peeling trace
starting at `Q`. -/
private theorem isPeelingTrace_suffix [DecidableEq V] {G : SimilarityGraph V} {D Q : Finset V}
    {seq : List (Finset V)} (htrace : IsPeelingTrace G D seq) (hQ : Q ∈ seq) :
    ∃ suf : List (Finset V), IsPeelingTrace G Q suf ∧ ∀ F ∈ suf, F ∈ seq := by
  induction seq generalizing D with
  | nil => simp at hQ
  | cons a rest ih =>
    obtain ⟨hhead, hlast, hchain⟩ := htrace
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases List.mem_cons.mp hQ with rfl | hQrest
    · exact ⟨Q :: rest, ⟨rfl, hlast, hchain⟩, fun _ h ↦ h⟩
    · cases rest with
      | nil => simp at hQrest
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hchain
        have hlast' : (b :: rest').getLast? = some ∅ := by simpa using hlast
        obtain ⟨suf, hsuf, hmem⟩ := ih ⟨rfl, hlast', hchain.2⟩ hQrest
        exact ⟨suf, hsuf, fun F hF ↦ List.mem_cons_of_mem a (hmem F hF)⟩

/-- Peeling dominance lemma: if `P` and `Q` are disjoint, `P` is nonempty, and every vertex of `P`
has strictly smaller incident weight in `P ∪ Q` than every vertex of `Q` has inside `Q` alone, then
every peeling trace starting from `P ∪ Q` peels all of `P` first and visits `Q` strictly inside
`seq.tail`. -/
theorem mem_tail_of_isPeelingTrace_dom [DecidableEq V] {G : SimilarityGraph V} {P Q : Finset V}
    (hdisj : Disjoint P Q) (hP : P.Nonempty)
    (hdom : ∀ v ∈ P, ∀ u ∈ Q, incidentWeight G (P ∪ Q) v < incidentWeight G Q u)
    {seq : List (Finset V)} (htrace : IsPeelingTrace G (P ∪ Q) seq) :
    Q ∈ seq.tail := by
  suffices hgen : ∀ n (P' : Finset V), P'.card = n → P' ⊆ P →
      ∀ {s : List (Finset V)}, IsPeelingTrace G (P' ∪ Q) s →
        (P'.Nonempty → Q ∈ s.tail) ∧ Q ∈ s by
    exact (hgen P.card P rfl Finset.Subset.rfl htrace).1 hP
  intro n
  induction n with
  | zero =>
    intro P' hcard _ s hs
    have hPe : P' = ∅ := Finset.card_eq_zero.mp hcard
    subst hPe
    rw [Finset.empty_union] at hs
    cases s with
    | nil => simp [IsPeelingTrace] at hs
    | cons a rest =>
      have ha : a = Q := by simpa [IsPeelingTrace] using hs.1
      subst ha
      exact ⟨fun hne ↦ absurd hne (by simp), List.mem_cons_self⟩
  | succ k ih =>
    intro P' hcard hP'P s hs
    have hP'ne : P'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hhead, hlast, hchain⟩ := hs
    cases s with
    | nil => simp at hhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        have hne : (P' ∪ Q).Nonempty := hP'ne.mono Finset.subset_union_left
        exact absurd hlast hne.ne_empty
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hchain
        obtain ⟨v, hv_mem, hv_min, rfl⟩ := hchain.1
        have hvP' : v ∈ P' := by
          rcases Finset.mem_union.mp hv_mem with hvP' | hvQ
          · exact hvP'
          · exfalso
            obtain ⟨w, hwP'⟩ := hP'ne
            have hle := hv_min w (Finset.mem_union_left Q hwP')
            have hw_ub : incidentWeight G (P' ∪ Q) w ≤ incidentWeight G (P ∪ Q) w :=
              incidentWeight_mono G (Finset.union_subset_union_left hP'P) w
            have hv_lb : incidentWeight G Q v ≤ incidentWeight G (P' ∪ Q) v :=
              incidentWeight_mono G Finset.subset_union_right v
            linarith [hdom w (hP'P hwP') v hvQ]
        have hvnotQ : v ∉ Q := Finset.disjoint_left.mp hdisj (hP'P hvP')
        have herase : (P' ∪ Q).erase v = P'.erase v ∪ Q := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨hxne, hxP' | hxQ⟩
            · exact Or.inl ⟨hxne, hxP'⟩
            · exact Or.inr hxQ
          · rintro (⟨hxne, hxP'⟩ | hxQ)
            · exact ⟨hxne, Or.inl hxP'⟩
            · exact ⟨fun hxv ↦ hvnotQ (hxv ▸ hxQ), Or.inr hxQ⟩
        have hlast' : ((P' ∪ Q).erase v :: rest').getLast? = some ∅ := by simpa using hlast
        rw [herase] at hlast' hchain
        have hcard' : (P'.erase v).card = k := by
          rw [Finset.card_erase_of_mem hvP', hcard]
          omega
        have hsub' : P'.erase v ⊆ P := (Finset.erase_subset v P').trans hP'P
        have hrec := (ih (P'.erase v) hcard' hsub' ⟨rfl, hlast', hchain.2⟩).2
        rw [← herase] at hrec
        exact ⟨fun _ ↦ hrec, List.mem_cons_of_mem _ hrec⟩

/-- Two-stage peeling dominance: if a peeling trace starting from `D` always visits `M` in its
tail, and every peeling trace starting from `M` visits `Q` in its tail, then every peeling trace
starting from `D` visits `Q` in its tail. -/
theorem mem_tail_of_isPeelingTrace_trans [DecidableEq V] {G : SimilarityGraph V} {D M Q : Finset V}
    {seq : List (Finset V)} (htrace : IsPeelingTrace G D seq)
    (hM : M ∈ seq.tail)
    (hMQ : ∀ s, IsPeelingTrace G M s → Q ∈ s.tail) :
    Q ∈ seq.tail := by
  cases seq with
  | nil => simp at hM
  | cons a rest =>
    simp only [List.tail_cons] at hM ⊢
    cases rest with
    | nil => simp at hM
    | cons b rest' =>
      obtain ⟨_, hlast, hchain⟩ := htrace
      rw [List.isChain_cons_cons] at hchain
      have htrace_rest : IsPeelingTrace G b (b :: rest') := ⟨rfl, by simpa using hlast, hchain.2⟩
      obtain ⟨suf, hsuf, hsub⟩ := isPeelingTrace_suffix htrace_rest hM
      have hQ_suf : Q ∈ suf.tail := hMQ suf hsuf
      exact hsub Q (List.mem_of_mem_tail hQ_suf)

/-- If `Q` is the strict unique maximizer of `avgSimilarity G` among all feasible subgraphs inside
`D` and `Q` appears in the tail of every peeling trace starting from `simFiltered G D s`, then
`Q` is the unique `IsModifiedSGSELOutput` (for both `includeInit = false` and `true`). -/
theorem isModifiedSGSELOutput_iff_eq_of_strict_unique_opt [DecidableEq V] {G : SimilarityGraph V}
    {D Q : Finset V} {s : ℝ} {p : ℕ} (includeInit : Bool)
    (hQfeas : IsDCMSPFeasible G s p Q)
    (hQstrict : ∀ F ⊆ D, IsDCMSPFeasible G s p F → F ≠ Q →
      avgSimilarity G F < avgSimilarity G Q)
    (hQtail : ∀ seq, IsPeelingTrace G (simFiltered G D s) seq → Q ∈ seq.tail) :
    ∀ F, IsModifiedSGSELOutput G D s p includeInit F ↔ F = Q := by
  have hQopt : ∀ F ⊆ D, IsDCMSPFeasible G s p F → avgSimilarity G F ≤ avgSimilarity G Q := by
    intro F hFD hF
    by_cases hFQ : F = Q
    · subst hFQ; exact le_rfl
    · exact (hQstrict F hFD hF hFQ).le
  intro F
  constructor
  · rintro ⟨seq, htrace, hFmem, hFfeas, hFmax⟩
    have hQmem_tail : Q ∈ seq.tail := hQtail seq htrace
    have hQmem_cand : Q ∈ (if includeInit then seq else seq.tail) := by
      cases includeInit
      · exact hQmem_tail
      · exact List.mem_of_mem_tail hQmem_tail
    have hFseq : F ∈ seq := by
      cases includeInit
      · exact List.mem_of_mem_tail hFmem
      · exact hFmem
    have hFD : F ⊆ D := by
      have hsub := mem_isPeelingTrace_subset htrace F hFseq
      exact hsub.trans (simFiltered_subset G D s)
    have hQleF : avgSimilarity G Q ≤ avgSimilarity G F := hFmax Q hQmem_cand hQfeas
    by_contra hne
    linarith [hQstrict F hFD hFfeas hne]
  · rintro rfl
    obtain ⟨seq, htrace⟩ := exists_isPeelingTrace G (simFiltered G D s)
    refine ⟨seq, htrace, ?_, hQfeas, ?_⟩
    · cases includeInit
      · exact hQtail seq htrace
      · exact List.mem_of_mem_tail (hQtail seq htrace)
    · intro H hHmem hHfeas
      have hHseq : H ∈ seq := by
        cases includeInit
        · exact List.mem_of_mem_tail hHmem
        · exact hHmem
      have hHD : H ⊆ D :=
        (mem_isPeelingTrace_subset htrace H hHseq).trans (simFiltered_subset G D s)
      exact hQopt H hHD hHfeas

end Algorithms

end Papers.arxiv_2402_18883
