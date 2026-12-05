

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Aragão, João Pedro Marciano, Walner
   Mendonça, "Degree conditions for Ramsey goodness of paths", arXiv:2403.13742,
   https://arxiv.org/abs/2403.13742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Transversal Independent Sets via Open-Neighborhood Set Domination

This module formalizes Section 3 of Aragão–Marciano–Mendonça,
*Degree conditions for Ramsey goodness of paths* (`arXiv:2403.13742`), completely under standard
Lean axioms:

1. **Open-neighborhood set domination (`SimpleGraph.IsSetDominatedBy`)**: A vertex set $A$ in $G$
   is dominated by $B$ if $A \subseteq N_G(B)$, i.e., every vertex in $A$ has an open neighbor in
   $B$, together with definitional, `@[simp, grind =]`, monotonicity, and graph-isomorphism APIs.
2. **Haxell's full independent transversal theorem (`haxell2001note`, Theorem 3)**:
   Using Haxell's augmenting-sequence method, if $P : \mathrm{Fin}\, m \to \mathrm{Finset}\, V$ is a
   family of pairwise disjoint vertex subsets such that for every $S \subseteq \mathrm{Fin}\, m$,
   $\bigcup_{i \in S} P_i$ is not dominated by any subset $X \subseteq \bigcup_{i \in S} P_i$ of
   cardinality at most $2(|S| - 1)$, then $G$ admits an independent set $I$ of cardinality $m$
   satisfying $|I \cap P_i| = 1$ for every $i \in \mathrm{Fin}\, m$
   (`SimpleGraph.exists_isIndepSet_inter_card_eq_one_of_not_dominated`).
3. **Theorem 3.1**: For $1 \le r \le m$ and a partition
   $V(G) = V_1 \cup \cdots \cup V_m$, if for every $S \subseteq [m]$, $V_S = \bigcup_{i \in S} V_i$
   is not dominated by any subset $X \subseteq V_S$ of cardinality at most $2(|S| - m + r - 1)$,
   then $G$ contains an independent set $I$ with $|I| \ge r$ and $|I \cap V_i| \le 1$ for every
   $i \in [m]$ (`SimpleGraph.exists_isIndepSet_transversal_of_not_dominated`), proved by padding
   $G$ with $k = m - r$ disjoint copies of $K_m$, together with a `Finpartition` formulation
   (`SimpleGraph.exists_isIndepSet_finpartition_of_not_dominated`) yielding $|I| = r$.
4. **Intended-domain non-vacuity and sharpness witnesses**:
   * A concrete $4$-partite $1$-regular matching graph on $8$ vertices with $m = 4, r = 3$
     ($r < m$ strictly) jointly satisfying all hypotheses of
     `exists_isIndepSet_transversal_of_not_dominated`
     (`SimpleGraph.fourPartMatching_transversal_witness`).
   * A sharpness witness on $K_{2, 2}$ at $m = r = 2$ where no subset of cardinality strictly below
     $2(|S| - 1)$ dominates $V_S$, a subset of cardinality $2 = 2(2 - 1)$ dominates $V$, and no
     independent transversal of size $2$ exists
     (`SimpleGraph.completeBipartite_two_two_sharpness_not_dominated`).

## Main declarations

* `SimpleGraph.IsSetDominatedBy`, `SimpleGraph.isSetDominatedBy_def`,
  `SimpleGraph.isSetDominatedBy_iff`, `SimpleGraph.isSetDominatedBy_coe_iff`,
  `SimpleGraph.isSetDominatedBy_iff_subset_biUnion_neighborSet`,
  `SimpleGraph.IsSetDominatedBy.mono_left`, `SimpleGraph.IsSetDominatedBy.mono_right`,
  `SimpleGraph.Iso.isSetDominatedBy_image_iff`: open-neighborhood set domination
  $A \subseteq N_G(B)$.
* `SimpleGraph.exists_isIndepSet_inter_card_eq_one_of_not_dominated`: Haxell's $m = r$ independent
  transversal theorem under subset domination.
* `SimpleGraph.exists_isIndepSet_transversal_of_not_dominated`: Theorem 3.1.
* `SimpleGraph.exists_isIndepSet_finpartition_of_not_dominated`: `Finpartition` form of Theorem 3.1
  producing an independent transversal of exact size $r$.
* `SimpleGraph.fourPartMatching_transversal_witness`: intended-domain non-vacuity witness at
  $m = 4, r = 3$.
* `SimpleGraph.completeBipartite_two_two_sharpness_not_dominated`: $K_{2, 2}$ sharpness witness at
  $m = r = 2$.

## Source correspondence

Source file: `main.tex`:
* Line 310 (open-neighborhood domination $A \subseteq N_G(B)$) —
  `SimpleGraph.IsSetDominatedBy`, `SimpleGraph.isSetDominatedBy_def`,
  `SimpleGraph.isSetDominatedBy_iff`, `SimpleGraph.isSetDominatedBy_iff_subset_biUnion_neighborSet`.
* Lines 322–324 (Haxell's $m = r$ independent transversal theorem, Theorem 3 of `haxell2001note`) —
  `SimpleGraph.exists_isIndepSet_inter_card_eq_one_of_not_dominated`.
* Lines 312–351 (`\label{thm:gen-haxel}`, Theorem 3.1) —
  `SimpleGraph.exists_isIndepSet_transversal_of_not_dominated`,
  `SimpleGraph.exists_isIndepSet_finpartition_of_not_dominated`,
  `SimpleGraph.fourPartMatching_transversal_witness`,
  `SimpleGraph.completeBipartite_two_two_sharpness_not_dominated`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Open-Neighborhood Set Domination -/

section SetDomination

variable {V W : Type*}

/-- A set of vertices `A` in `G` is dominated by another set of vertices `B` (in the
open-neighborhood sense $A \subseteq N_G(B)$) if every vertex in `A` is adjacent in `G` to at least
one vertex in `B`. -/
def IsSetDominatedBy (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ v ∈ A, ∃ x ∈ B, G.Adj v x

/-- Definitional unfolding of `SimpleGraph.IsSetDominatedBy`. -/
theorem isSetDominatedBy_def (G : SimpleGraph V) (A B : Set V) :
    G.IsSetDominatedBy A B = (∀ v ∈ A, ∃ x ∈ B, G.Adj v x) := by
  rfl

/-- Characterization of `SimpleGraph.IsSetDominatedBy` via vertex-wise open-neighborhood
domination. -/
@[simp, grind =]
theorem isSetDominatedBy_iff {G : SimpleGraph V} {A B : Set V} :
    G.IsSetDominatedBy A B ↔ ∀ v ∈ A, ∃ x ∈ B, G.Adj v x := by
  rfl

/-- Characterization of `SimpleGraph.IsSetDominatedBy` for coerced finite vertex sets. -/
theorem isSetDominatedBy_coe_iff {G : SimpleGraph V} {A B : Finset V} :
    G.IsSetDominatedBy (A : Set V) (B : Set V) ↔ ∀ v ∈ A, ∃ x ∈ B, G.Adj v x := by
  simp

/-- Open-neighborhood inclusion characterization: `A` is dominated by `B` in `G` if and only if
$A \subseteq \bigcup_{x \in B} N_G(x)$. -/
theorem isSetDominatedBy_iff_subset_biUnion_neighborSet {G : SimpleGraph V} {A B : Set V} :
    G.IsSetDominatedBy A B ↔ A ⊆ ⋃ x ∈ B, G.neighborSet x := by
  simp [Set.subset_def, adj_comm]

/-- Downward monotonicity of `IsSetDominatedBy` in the dominated set. -/
theorem IsSetDominatedBy.mono_left {G : SimpleGraph V} {A₁ A₂ B : Set V}
    (h : G.IsSetDominatedBy A₂ B) (hsub : A₁ ⊆ A₂) : G.IsSetDominatedBy A₁ B :=
  fun v hv ↦ h v (hsub hv)

/-- Upward monotonicity of `IsSetDominatedBy` in the dominating set. -/
theorem IsSetDominatedBy.mono_right {G : SimpleGraph V} {A B₁ B₂ : Set V}
    (h : G.IsSetDominatedBy A B₁) (hsub : B₁ ⊆ B₂) : G.IsSetDominatedBy A B₂ :=
  fun v hv ↦ let ⟨x, hx, hadj⟩ := h v hv; ⟨x, hsub hx, hadj⟩

/-- Graph isomorphisms preserve open-neighborhood set domination. -/
theorem Iso.isSetDominatedBy_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {A B : Set V} :
    H.IsSetDominatedBy (e '' A) (e '' B) ↔ G.IsSetDominatedBy A B := by
  constructor
  · intro h v hv
    obtain ⟨y, ⟨x, hx, rfl⟩, hadj⟩ := h (e v) ⟨v, hv, rfl⟩
    exact ⟨x, hx, e.map_adj_iff.mp hadj⟩
  · rintro h _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx, hadj⟩ := h v hv
    exact ⟨e x, ⟨x, hx, rfl⟩, e.map_adj_iff.mpr hadj⟩

end SetDomination

/-! ### 2. Haxell's Independent Transversal Theorem under Subset Domination -/

section HaxellDomination

variable {V : Type*}

private def IsPartialTrans [DecidableEq V] (G : SimpleGraph V) {ι : Type*}
    (P : ι → Finset V) (i₀ : ι) (T : Finset V) : Prop :=
  G.IsIndepSet (T : Set V) ∧ (∀ x ∈ T, ∃ i, i ≠ i₀ ∧ x ∈ P i) ∧
  T ∩ P i₀ = ∅ ∧ ∀ i, i ≠ i₀ → #(T ∩ P i) = 1

private def IsFullTrans [DecidableEq V] (G : SimpleGraph V) {ι : Type*}
    (P : ι → Finset V) (I : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ (∀ x ∈ I, ∃ i, x ∈ P i) ∧ ∀ i, #(I ∩ P i) = 1

private def haxellClusters [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) : List V → Finset ι
  | [] => {i₀}
  | w :: ws =>
    haxellClusters G P i₀ T ws ∪ Finset.univ.filter (fun i ↦ ∃ x ∈ T ∩ P i, G.Adj w x)

private def haxellC [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) (k : ℕ) : Finset ι :=
  haxellClusters G P i₀ T (W.take k).reverse

private lemma haxellC_succ [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V)
    (W : List V) {k : ℕ} (hk : k < W.length) :
    haxellC G P i₀ T W (k + 1) =
      haxellC G P i₀ T W k ∪ Finset.univ.filter (fun i ↦ ∃ x ∈ T ∩ P i, G.Adj W[k] x) := by
  simp only [haxellC, List.take_succ_eq_append_getElem hk, List.reverse_append,
    List.reverse_singleton, List.singleton_append, haxellClusters]

private lemma haxellC_mono [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V)
    (W : List V) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ W.length) :
    haxellC G P i₀ T W j ⊆ haxellC G P i₀ T W k := by
  induction k with
  | zero => exact (by omega : j = 0) ▸ Finset.Subset.refl _
  | succ k ih =>
    by_cases hjeq : j = k + 1
    · exact hjeq ▸ Finset.Subset.refl _
    · rw [haxellC_succ G P i₀ T W (by omega)]
      exact (ih (by omega) (by omega)).trans Finset.subset_union_left

private def IsFeasibleSeq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) : Prop :=
  W.Nodup ∧ (∀ a ∈ W, ∀ b ∈ W, ¬ G.Adj a b) ∧
  ∀ (k : ℕ) (hk : k < W.length),
    (∃ i ∈ haxellC G P i₀ T W k, W[k] ∈ P i) ∧
    (∀ i ∈ haxellC G P i₀ T W k, ∀ x ∈ T ∩ P i, ¬ G.Adj W[k] x) ∧
    (∃ i ∉ haxellC G P i₀ T W k, ∃ x ∈ T ∩ P i, G.Adj W[k] x)

private lemma haxellC_card_gt [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V)
    (W : List V) (hfeas : IsFeasibleSeq G P i₀ T W) :
    ∀ k ≤ W.length, k + 1 ≤ #(haxellC G P i₀ T W k) := by
  intro k hk
  induction k with
  | zero => simp [haxellC, haxellClusters]
  | succ k ih =>
    have hlt : k < W.length := by omega
    rw [haxellC_succ G P i₀ T W hlt]
    obtain ⟨i, hi_nmem, x, hx, hadj⟩ := (hfeas.2.2 k hlt).2.2
    have hss : haxellC G P i₀ T W k ⊂ haxellC G P i₀ T W k ∪
        Finset.univ.filter (fun j ↦ ∃ y ∈ T ∩ P j, G.Adj W[k] y) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hi_nmem <|
        heq ▸ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hadj⟩)⟩
    have := Finset.card_lt_card hss
    have := ih (by omega)
    omega

private def haxellDigit [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) (k : ℕ) : ℕ :=
  if k < W.length then #(haxellC G P i₀ T W (k + 1)) else Fintype.card ι + 1

private def haxellWeight [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι)
    (T : Finset V) (W : List V) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card ι),
    haxellDigit G P i₀ T W k * (Fintype.card ι + 2) ^ (Fintype.card ι - 1 - k)

private lemma haxellWeight_lt_of_prefix_lt (m : ℕ) (f g : ℕ → ℕ) (j : ℕ)
    (hj : j < m) (hpre : ∀ k < j, f k = g k) (hgt : f j < g j)
    (hbound : ∀ k < m, f k ≤ m + 1) :
    ∑ k ∈ Finset.range m, f k * (m + 2) ^ (m - 1 - k) <
      ∑ k ∈ Finset.range m, g k * (m + 2) ^ (m - 1 - k) := by
  set B := m + 2
  set L := m - 1 - j
  have hsplit : ∀ h : ℕ → ℕ, ∑ k ∈ Finset.range m, h k * B ^ (m - 1 - k) =
      (∑ k ∈ Finset.range j, h k * B ^ (m - 1 - k)) + h j * B ^ L +
      ∑ k ∈ Finset.Ico (j + 1) m, h k * B ^ (m - 1 - k) := fun h ↦ by
    rw [show Finset.range m = Finset.range (j + 1) ∪ Finset.Ico (j + 1) m by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), Finset.sum_range_succ]
  rw [hsplit f, hsplit g, Finset.sum_congr rfl fun k hk ↦ by rw [hpre k (Finset.mem_range.mp hk)]]
  have htail : ∑ k ∈ Finset.Ico (j + 1) m, f k * B ^ (m - 1 - k) ≤
      ∑ t ∈ Finset.range L, (B - 1) * B ^ t :=
    (Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _
      (by have := hbound k (Finset.mem_Ico.mp hk).2; omega)).trans_eq <|
      Finset.sum_bij (fun k _ ↦ m - 1 - k)
        (fun k hk ↦ by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
        (fun _ h1 _ h2 _ ↦ by simp only [Finset.mem_Ico] at h1 h2; omega)
        (fun t ht ↦ by
          simp only [Finset.mem_range] at ht
          exact ⟨m - 1 - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  have hgeom : ∑ t ∈ Finset.range L, (B - 1) * B ^ t = B ^ L - 1 := by
    clear htail hsplit
    induction L with
    | zero => simp
    | succ l ihl =>
      rw [Finset.sum_range_succ, ihl]
      have hpos : 1 ≤ B ^ l := Nat.one_le_pow l B (by omega)
      have hpow : B ^ (l + 1) = B ^ l + (B - 1) * B ^ l := by
        calc B ^ (l + 1) = (1 + (B - 1)) * B ^ l := by rw [pow_succ', show 1 + (B - 1) = B by omega]
          _ = B ^ l + (B - 1) * B ^ l := by rw [add_mul, one_mul]
      omega
  have hpos : 1 ≤ B ^ L := Nat.one_le_pow L B (by omega)
  have hstep : f j * B ^ L + B ^ L ≤ g j * B ^ L :=
    (show f j * B ^ L + B ^ L = (f j + 1) * B ^ L by ring).le.trans (Nat.mul_le_mul_right _ hgt)
  omega

private lemma haxell_first_step [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V) (i₀ : ι) (T : Finset V) (W : List V)
    {i : ι} (hi_ne : i ≠ i₀) (hi_C : i ∈ haxellC G P i₀ T W W.length) :
    ∃ j < W.length, i ∉ haxellC G P i₀ T W j ∧ i ∈ haxellC G P i₀ T W (j + 1) := by
  classical
  have hex : ∃ n, n ≤ W.length ∧ i ∈ haxellC G P i₀ T W n := ⟨W.length, le_rfl, hi_C⟩
  have hn_spec := Nat.find_spec hex
  have hn_pos : 0 < Nat.find hex := by
    by_contra h0
    have hmem0 := hn_spec.2
    rw [show Nat.find hex = 0 by omega] at hmem0
    exact hi_ne (Finset.mem_singleton.mp (hmem0 : i ∈ ({i₀} : Finset ι)))
  refine ⟨Nat.find hex - 1, by omega, fun hm ↦ Nat.find_min hex (by omega) ⟨by omega, hm⟩,
    by rw [Nat.sub_add_cancel hn_pos]; exact hn_spec.2⟩

private lemma exists_next_vertex_of_feasible_of_not_dominated [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hdom : ∀ (S : Finset ι) (X : Finset V), X ⊆ S.biUnion P →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - 1) → ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x)
    (i₀ : ι) (T : Finset V) (hT : IsPartialTrans G P i₀ T)
    (W : List V) (hfeas : IsFeasibleSeq G P i₀ T W) :
    ∃ v ∈ (haxellC G P i₀ T W W.length).biUnion P,
      v ∉ W ∧ (∀ w ∈ W, ¬ G.Adj v w) ∧
      (∀ i ∈ haxellC G P i₀ T W W.length, ∀ x ∈ T ∩ P i, ¬ G.Adj v x) := by
  set C := haxellC G P i₀ T W W.length
  set U := C.biUnion P
  set Wset : Finset V := W.toFinset
  set T_C : Finset V := (C.erase i₀).biUnion (fun i ↦ T ∩ P i)
  set X : Finset V := Wset ∪ T_C
  have hi₀_mem : i₀ ∈ C := haxellC_mono G P i₀ T W (Nat.zero_le _) le_rfl
    (Finset.mem_singleton_self i₀)
  have hC_ge : W.length + 1 ≤ #C := haxellC_card_gt G P i₀ T W hfeas W.length le_rfl
  have hW_sub : Wset ⊆ U := fun w hw ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
    obtain ⟨i, hi_k, hwk_P⟩ := (hfeas.2.2 k hk).1
    exact Finset.mem_biUnion.mpr ⟨i, haxellC_mono G P i₀ T W hk.le le_rfl hi_k, hwk_P⟩
  have hTC_sub : T_C ⊆ U := fun x hx ↦ by
    obtain ⟨i, hi_er, hxTP⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_of_mem_erase hi_er, (Finset.mem_inter.mp hxTP).2⟩
  have hX_sub : X ⊆ U := Finset.union_subset hW_sub hTC_sub
  have hTC_card : #T_C = #C - 1 := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦
        (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right),
      Finset.sum_congr rfl fun i hi ↦ hT.2.2.2 i (Finset.mem_erase.mp hi).1,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi₀_mem]
  have hX_card : (#X : ℤ) ≤ 2 * ((#C : ℤ) - 1) := by
    have h1 : #X ≤ #Wset + #T_C := Finset.card_union_le _ _
    have h2 : #Wset = W.length := List.toFinset_card_of_nodup hfeas.1
    omega
  have hW_dom : ∀ w ∈ Wset, ∃ x ∈ X, G.Adj w x := fun w hw ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
    obtain ⟨i, _, x, hxTP, hadj⟩ := (hfeas.2.2 k hk).2.2
    have hi_ne : i ≠ i₀ := fun heq ↦ Finset.notMem_empty x (hT.2.2.1 ▸ heq ▸ hxTP)
    have hi_C : i ∈ C := haxellC_mono G P i₀ T W hk le_rfl <| by
      rw [haxellC_succ G P i₀ T W hk]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxTP, hadj⟩)
    exact ⟨x, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hi_ne, hi_C⟩, hxTP⟩), hadj⟩
  by_contra hno
  push Not at hno
  refine hdom C X hX_sub hX_card fun v hvU ↦ ?_
  by_cases hvW : v ∈ W
  · exact hW_dom v (List.mem_toFinset.mpr hvW)
  · by_cases hv_adjW : ∃ w ∈ W, G.Adj v w
    · obtain ⟨w, hw, hadj⟩ := hv_adjW
      exact ⟨w, Finset.mem_union_left _ (List.mem_toFinset.mpr hw), hadj⟩
    · push Not at hv_adjW
      obtain ⟨i, hiC, x, hxTP, hadj⟩ := hno v hvU hvW hv_adjW
      have hi_ne : i ≠ i₀ := fun heq ↦ Finset.notMem_empty x (hT.2.2.1 ▸ heq ▸ hxTP)
      exact ⟨x, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hi_ne, hiC⟩, hxTP⟩), hadj⟩

private lemma haxell_insert_i0 [DecidableEq V] {G : SimpleGraph V} {ι : Type*}
    (P : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (i₀ : ι)
    {T : Finset V} (hT : IsPartialTrans G P i₀ T) {v : V} (hv_P₀ : v ∈ P i₀)
    (hv_nadjT : ∀ x ∈ T, ¬ G.Adj v x) : IsFullTrans G P (insert v T) := by
  refine ⟨fun a ha b hb hab hadj ↦ ?_, fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨i₀, h ▸ hv_P₀⟩)
        fun hxT ↦ let ⟨i, _, hxi⟩ := hT.2.1 x hxT; ⟨i, hxi⟩, fun i ↦ ?_⟩
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact hab rfl
    · exact hv_nadjT b hb' hadj
    · exact hv_nadjT a ha' hadj.symm
    · exact hT.1 ha' hb' hab hadj
  · by_cases hii : i = i₀
    · rw [hii, show insert v T ∩ P i₀ = {v} from by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨h, hxP⟩ ↦ h.resolve_right fun hxT ↦ ?_, fun h ↦ ⟨Or.inl h, h ▸ hv_P₀⟩⟩
        have : x ∈ T ∩ P i₀ := Finset.mem_inter.mpr ⟨hxT, hxP⟩
        rw [hT.2.2.1] at this; exact Finset.notMem_empty _ this, Finset.card_singleton]
    · have hv_nP : v ∉ P i := Finset.disjoint_left.mp (hdisj (Ne.symm hii)) hv_P₀
      rw [show insert v T ∩ P i = T ∩ P i from by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h, hxP⟩ ↦ ⟨h.resolve_left (fun heq ↦ hv_nP (heq ▸ hxP)), hxP⟩,
          fun ⟨hxT, hxP⟩ ↦ ⟨Or.inr hxT, hxP⟩⟩]
      exact hT.2.2.2 i hii

private lemma isPartialTrans_insert_erase [DecidableEq V] {G : SimpleGraph V} {ι : Type*}
    (P : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (i₀ : ι)
    {T : Finset V} (hT : IsPartialTrans G P i₀ T) {i_v : ι} (hi_v_eq : i_v ≠ i₀)
    {v x_old : V} (hv_P : v ∈ P i_v) (hx_old_eq : T ∩ P i_v = {x_old})
    (hv_nadjT : ∀ x ∈ T, ¬ G.Adj v x) :
    IsPartialTrans G P i₀ (insert v (T.erase x_old)) ∧
      insert v (T.erase x_old) ∩ P i_v = {v} ∧
      ∀ i, i ≠ i_v → insert v (T.erase x_old) ∩ P i = T ∩ P i := by
  have hx_old_P : x_old ∈ P i_v :=
    (Finset.mem_inter.mp (hx_old_eq ▸ Finset.mem_singleton_self x_old)).2
  have hT'_inter : ∀ i, i ≠ i_v → insert v (T.erase x_old) ∩ P i = T ∩ P i := fun i hii ↦ by
    have hv_nP : v ∉ P i := Finset.disjoint_left.mp (hdisj hii.symm) hv_P
    have hx_nP : x_old ∉ P i := Finset.disjoint_left.mp (hdisj hii.symm) hx_old_P
    ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨h, hyP⟩ ↦ h.elim (fun heq ↦ (hv_nP (heq ▸ hyP)).elim) fun ⟨_, hyT⟩ ↦ ⟨hyT, hyP⟩,
      fun ⟨hyT, hyP⟩ ↦ ⟨Or.inr ⟨fun heq ↦ hx_nP (heq ▸ hyP), hyT⟩, hyP⟩⟩
  have hT'_iv : insert v (T.erase x_old) ∩ P i_v = {v} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨h, hyP⟩ ↦ h.resolve_right fun ⟨hne, hyT⟩ ↦
        hne (Finset.mem_singleton.mp (hx_old_eq ▸ Finset.mem_inter.mpr ⟨hyT, hyP⟩)),
      fun hy ↦ ⟨Or.inl hy, hy ▸ hv_P⟩⟩
  refine ⟨⟨fun a ha b hb hab hadj ↦ ?_,
    fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨i_v, hi_v_eq, h ▸ hv_P⟩)
      fun hx' ↦ hT.2.1 x (Finset.mem_of_mem_erase hx'),
    by rw [hT'_inter i₀ (Ne.symm hi_v_eq), hT.2.2.1],
    fun i hi ↦ by
      by_cases hii : i = i_v
      · rw [hii, hT'_iv, Finset.card_singleton]
      · rw [hT'_inter i hii]; exact hT.2.2.2 i hi⟩, hT'_iv, hT'_inter⟩
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
  · exact hab rfl
  · exact hv_nadjT b (Finset.mem_of_mem_erase hb') hadj
  · exact hv_nadjT a (Finset.mem_of_mem_erase ha') hadj.symm
  · exact hT.1 (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab hadj

private lemma haxell_insert_free [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (i₀ : ι) :
    ∀ (r : ℕ) (T : Finset V) (W : List V) (v : V),
      W.length = r → IsPartialTrans G P i₀ T → IsFeasibleSeq G P i₀ T W →
      v ∈ (haxellC G P i₀ T W W.length).biUnion P →
      (∀ w ∈ W, ¬ G.Adj v w) → (∀ x ∈ T, ¬ G.Adj v x) →
      (∃ I : Finset V, IsFullTrans G P I) ∨
      (∃ (T' : Finset V) (W' : List V) (k₀ : ℕ),
        IsPartialTrans G P i₀ T' ∧ IsFeasibleSeq G P i₀ T' W' ∧ k₀ < r ∧
        (∀ k < k₀, haxellDigit G P i₀ T' W' k = haxellDigit G P i₀ T W k) ∧
        haxellDigit G P i₀ T' W' k₀ < haxellDigit G P i₀ T W k₀) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ihr =>
    intro T W v hlen hT hfeas hvU hv_nadjW hv_nadjT
    obtain ⟨i_v, hi_v_C, hv_P⟩ := Finset.mem_biUnion.mp hvU
    by_cases hi_v_eq : i_v = i₀
    · exact Or.inl ⟨insert v T, haxell_insert_i0 P hdisj i₀ hT (hi_v_eq ▸ hv_P) hv_nadjT⟩
    · obtain ⟨x_old, hx_old_eq⟩ := Finset.card_eq_one.mp (hT.2.2.2 i_v hi_v_eq)
      obtain ⟨j, hj_lt, hi_v_notCj, hmem_j1⟩ := haxell_first_step P i₀ T W hi_v_eq hi_v_C
      let T' : Finset V := insert v (T.erase x_old)
      obtain ⟨hT', hT'_iv, hT'_inter⟩ :=
        isPartialTrans_insert_erase P hdisj i₀ hT hi_v_eq hv_P hx_old_eq hv_nadjT
      change T' ∩ P i_v = {v} at hT'_iv
      change ∀ i, i ≠ i_v → T' ∩ P i = T ∩ P i at hT'_inter
      have hC_eq : ∀ k ≤ j, haxellC G P i₀ T' W k = haxellC G P i₀ T W k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [haxellC_succ G P i₀ T' W (by omega), haxellC_succ G P i₀ T W (by omega),
            ihk (by omega)]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hii : i = i_v
          · rw [hii]; refine ⟨fun ⟨x, hx, hadj⟩ ↦ ?_, fun ⟨x, hx, hadj⟩ ↦ ?_⟩
            · rw [hT'_iv, Finset.mem_singleton] at hx
              exact (hv_nadjW W[k] (List.getElem_mem _) (hx ▸ hadj.symm)).elim
            · exact (hi_v_notCj (haxellC_mono G P i₀ T W hk hj_lt.le <| by
                rw [haxellC_succ G P i₀ T W (by omega)]
                exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hadj⟩))).elim
          · rw [hT'_inter i hii]
      have hC_take : ∀ {L k : ℕ}, k ≤ L →
          haxellC G P i₀ T' (W.take L) k = haxellC G P i₀ T' W k := fun hkl ↦ by
        simp only [haxellC, List.take_take, Nat.min_eq_left hkl]
      have hfeas_take : ∀ (L : ℕ), L ≤ j + 1 →
          (L = j + 1 → ∃ i ∉ haxellC G P i₀ T' W j, ∃ x ∈ T' ∩ P i, G.Adj W[j] x) →
          IsFeasibleSeq G P i₀ T' (W.take L) := fun L hL htop ↦ by
        refine ⟨hfeas.1.sublist (List.take_sublist _ _),
          fun a ha b hb ↦ hfeas.2.1 a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb),
          fun k hk ↦ ?_⟩
        rw [List.length_take_of_le (by omega)] at hk
        have hkW : k < W.length := by omega
        rw [List.getElem_take, hC_take (by omega), hC_eq k (by omega)]
        have hfk := hfeas.2.2 k hkW
        refine ⟨hfk.1, fun i hi x hxTP ↦ hfk.2.1 i hi x (hT'_inter i (fun heq ↦
            hi_v_notCj (haxellC_mono G P i₀ T W (by omega : k ≤ j) hj_lt.le (heq ▸ hi))) ▸ hxTP),
          ?_⟩
        by_cases hkj : k = j
        · subst hkj; rw [← hC_eq k le_rfl]; exact htop (by omega)
        · obtain ⟨i, hi_notCk, x, hxTP, hadj⟩ := hfk.2.2
          have hii : i ≠ i_v := fun heq ↦ hi_v_notCj <|
            haxellC_mono G P i₀ T W (by omega : k + 1 ≤ j) hj_lt.le <| by
              rw [haxellC_succ G P i₀ T W hkW]
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, heq ▸ hxTP, hadj⟩)
          exact ⟨i, hi_notCk, x, (hT'_inter i hii).symm ▸ hxTP, hadj⟩
      by_cases hwj_has : ∃ i ∉ haxellC G P i₀ T' W j, ∃ x ∈ T' ∩ P i, G.Adj W[j] x
      · right
        let W' : List V := W.take (j + 1)
        have hW'_len : W'.length = j + 1 := List.length_take_of_le (by omega)
        refine ⟨T', W', j, hT', hfeas_take (j + 1) le_rfl (fun _ ↦ hwj_has), by omega,
          fun k hk ↦ ?_, ?_⟩
        · simp only [haxellDigit, show k < W.length by omega, show k < W'.length by omega,
            ↓reduceIte]
          rw [hC_take (by omega : k + 1 ≤ j + 1), hC_eq (k + 1) hk]
        · simp only [haxellDigit, hj_lt, show j < W'.length by omega, ↓reduceIte]
          rw [hC_take le_rfl, show haxellC G P i₀ T' W (j + 1) =
              (haxellC G P i₀ T W (j + 1)).erase i_v from by
            rw [haxellC_succ G P i₀ T' W hj_lt, haxellC_succ G P i₀ T W hj_lt, hC_eq j le_rfl]
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]
            by_cases hii : i = i_v
            · rw [hii]; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_or]
              refine ⟨hi_v_notCj, fun ⟨x, hx, hadj⟩ ↦ ?_⟩
              rw [hT'_iv, Finset.mem_singleton] at hx
              exact hv_nadjW W[j] (List.getElem_mem _) (hx ▸ hadj.symm)
            · simp only [hii, ne_eq, not_false_eq_true, true_and, hT'_inter i hii],
            Finset.card_erase_of_mem hmem_j1]
          have := Finset.card_pos.mpr ⟨i_v, hmem_j1⟩
          omega
      · push Not at hwj_has
        let Wj : List V := W.take j
        have hWj_len : Wj.length = j := List.length_take_of_le hj_lt.le
        have hwj_U : W[j] ∈ (haxellC G P i₀ T' Wj Wj.length).biUnion P := by
          rw [hWj_len, hC_take le_rfl, hC_eq j le_rfl]
          obtain ⟨i_w, hi_w, hwP⟩ := (hfeas.2.2 j hj_lt).1
          exact Finset.mem_biUnion.mpr ⟨i_w, hi_w, hwP⟩
        have hwj_nT' : ∀ x ∈ T', ¬ G.Adj W[j] x := fun x hxT' ↦ by
          obtain ⟨i, _, hxP⟩ := hT'.2.1 x hxT'
          by_cases hiC : i ∈ haxellC G P i₀ T' W j
          · exact (hfeas.2.2 j hj_lt).2.1 i (hC_eq j le_rfl ▸ hiC) x
              (hT'_inter i (fun heq ↦ hi_v_notCj (hC_eq j le_rfl ▸ heq ▸ hiC)) ▸
                Finset.mem_inter.mpr ⟨hxT', hxP⟩)
          · exact hwj_has i hiC x (Finset.mem_inter.mpr ⟨hxT', hxP⟩)
        rcases ihr j (by omega) T' Wj W[j] hWj_len hT'
            (hfeas_take j (by omega) (fun _ ↦ by omega)) hwj_U
            (fun w hw ↦ hfeas.2.1 W[j] (List.getElem_mem _) w (List.mem_of_mem_take hw))
            hwj_nT' with hdone | ⟨T'', W'', k₀, h1, h2, hk₀j, hpre, hlt⟩
        · exact Or.inl hdone
        · right
          have hdig : ∀ k < j, haxellDigit G P i₀ T' Wj k = haxellDigit G P i₀ T W k :=
            fun k hk ↦ by
              simp only [haxellDigit, show k < W.length by omega, show k < Wj.length by omega,
                ↓reduceIte]
              rw [hC_take (by omega : k + 1 ≤ j), hC_eq (k + 1) hk]
          exact ⟨T'', W'', k₀, h1, h2, by omega,
            fun k hk ↦ (hpre k hk).trans (hdig k (by omega)),
            lt_of_lt_of_eq hlt (hdig k₀ hk₀j)⟩

private lemma haxell_augment_of_not_dominated [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hdom : ∀ (S : Finset ι) (X : Finset V), X ⊆ S.biUnion P →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - 1) → ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x)
    (i₀ : ι) :
    ∀ (w : ℕ) (T : Finset V) (W : List V),
      haxellWeight G P i₀ T W = w → IsPartialTrans G P i₀ T → IsFeasibleSeq G P i₀ T W →
      ∃ I : Finset V, IsFullTrans G P I := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro T W hw hT hfeas
    set m := Fintype.card ι
    have hlt_len : W.length < m := by
      have h1 := haxellC_card_gt G P i₀ T W hfeas W.length le_rfl
      have h2 : #(haxellC G P i₀ T W W.length) ≤ m := Finset.card_le_univ _
      omega
    obtain ⟨v, hvU, hv_notW, hv_nadjW, hv_nadjC⟩ :=
      exists_next_vertex_of_feasible_of_not_dominated P hdisj hdom i₀ T hT W hfeas
    obtain ⟨i_v, hi_v_C, hv_P⟩ := Finset.mem_biUnion.mp hvU
    have hdig_bound : ∀ (T' : Finset V) (W' : List V) (k : ℕ),
        haxellDigit G P i₀ T' W' k ≤ m + 1 := fun T' W' k ↦ by
      simp only [haxellDigit]; split_ifs
      · exact (Finset.card_le_univ _).trans (Nat.le_succ m)
      · exact le_rfl
    by_cases hnbrT : ∃ x ∈ T, G.Adj v x
    · obtain ⟨x₀, hx₀T, hvx₀⟩ := hnbrT
      obtain ⟨i_x, _, hx₀P⟩ := hT.2.1 x₀ hx₀T
      have hi_x_notC : i_x ∉ haxellC G P i₀ T W W.length := fun hmem ↦
        hv_nadjC i_x hmem x₀ (Finset.mem_inter.mpr ⟨hx₀T, hx₀P⟩) hvx₀
      let W' : List V := W ++ [v]
      have hW'_len : W'.length = W.length + 1 := by simp [W']
      have htake_eq : ∀ k ≤ W.length, haxellC G P i₀ T W' k = haxellC G P i₀ T W k :=
        fun k hk ↦ by simp only [haxellC, W', List.take_append_of_le_length hk]
      have hfeas' : IsFeasibleSeq G P i₀ T W' := by
        refine ⟨List.nodup_append.mpr ⟨hfeas.1, List.nodup_singleton v, fun a ha b hb heq ↦
            hv_notW (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩, fun a ha b hb hadj ↦ ?_, fun k hk ↦ ?_⟩
        · simp only [W', List.mem_append, List.mem_singleton] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hfeas.2.1 a ha b hb hadj
          · exact hv_nadjW a ha hadj.symm
          · exact hv_nadjW b hb hadj
          · exact G.loopless.irrefl _ hadj
        · rw [hW'_len] at hk
          by_cases hklt : k < W.length
          · rw [htake_eq k hklt.le, List.getElem_append_left hklt]; exact hfeas.2.2 k hklt
          · have hkeq : k = W.length := by omega
            subst hkeq; rw [htake_eq W.length le_rfl, show W'[W.length] = v by simp [W']]
            exact ⟨⟨i_v, hi_v_C, hv_P⟩, hv_nadjC,
              ⟨i_x, hi_x_notC, x₀, Finset.mem_inter.mpr ⟨hx₀T, hx₀P⟩, hvx₀⟩⟩
      have hwt_lt : haxellWeight G P i₀ T W' < w := by
        rw [← hw]
        refine haxellWeight_lt_of_prefix_lt m _ _ W.length hlt_len (fun k hk ↦ ?_) ?_
          (fun k _ ↦ hdig_bound T W' k)
        · simp only [haxellDigit, hk, show k < W'.length by omega, ↓reduceIte]
          rw [htake_eq (k + 1) hk]
        · simp only [haxellDigit, lt_irrefl, show W.length < W'.length by omega, ↓reduceIte]
          have : #(haxellC G P i₀ T W' (W.length + 1)) ≤ m := Finset.card_le_univ _
          omega
      exact ih _ hwt_lt T W' rfl hT hfeas'
    · push Not at hnbrT
      rcases haxell_insert_free P hdisj i₀ W.length T W v rfl hT hfeas hvU hv_nadjW hnbrT with
          hdone | ⟨T', W', k₀, hT', hfeas', hk₀, hpre, hlt⟩
      · exact hdone
      · exact ih _ (hw ▸ haxellWeight_lt_of_prefix_lt m _ _ k₀ (lt_trans hk₀ hlt_len) hpre hlt
          fun k _ ↦ hdig_bound T' W' k) T' W' rfl hT' hfeas'

private lemma haxell_fin_of_not_dominated [DecidableEq V] {G : SimpleGraph V} :
    ∀ (m : ℕ) (P : Fin m → Finset V),
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) →
      (∀ (S : Finset (Fin m)) (X : Finset V), X ⊆ S.biUnion P →
        (#X : ℤ) ≤ 2 * ((#S : ℤ) - 1) → ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x) →
      ∃ I : Finset V, IsFullTrans G P I := by
  classical
  intro m
  induction m with
  | zero => intro P _ _; exact ⟨∅, by simp, by simp, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro P hdisj hdom
    let P' : Fin n → Finset V := fun i ↦ P i.castSucc
    have hdom' : ∀ (S : Finset (Fin n)) (X : Finset V), X ⊆ S.biUnion P' →
        (#X : ℤ) ≤ 2 * ((#S : ℤ) - 1) → ¬ ∀ v ∈ S.biUnion P', ∃ x ∈ X, G.Adj v x := by
      intro S X hX_sub hX_card
      let S' : Finset (Fin (n + 1)) := S.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
      have hbi : S'.biUnion P = S.biUnion P' := by
        ext v; simp [S', P']
      have hcard : #S' = #S := Finset.card_map _
      rw [← hbi] at hX_sub ⊢
      exact hdom S' X hX_sub (hcard ▸ hX_card)
    obtain ⟨T, hT_ind, hT_sub, hT_card⟩ := ih P'
      (fun i j hij ↦ hdisj (fun h ↦ hij (Fin.castSucc_injective n h))) hdom'
    have hT_sub' : ∀ x ∈ T, ∃ i : Fin (n + 1), i ≠ Fin.last n ∧ x ∈ P i := fun x hx ↦
      let ⟨j, hj⟩ := hT_sub x hx; ⟨j.castSucc, Fin.castSucc_ne_last j, hj⟩
    refine haxell_augment_of_not_dominated P hdisj hdom (Fin.last n) _ T [] rfl
      ⟨hT_ind, hT_sub', Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          let ⟨_, hi_ne, hxi⟩ := hT_sub' x (Finset.mem_inter.mp hx).1
          Finset.disjoint_left.mp (hdisj hi_ne) hxi (Finset.mem_inter.mp hx).2,
        fun i hi ↦ let ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hi; hj ▸ hT_card j⟩
      ⟨List.nodup_nil, by simp, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩

private lemma haxell_fin_pos_of_not_dominated [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} (hm : 1 ≤ m) (P : Fin m → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hdom : ∀ (S : Finset (Fin m)) (X : Finset V), X ⊆ S.biUnion P →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - 1) → ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x) :
    ∃ I : Finset V, IsFullTrans G P I := by
  have hi₀ : 0 < m := hm
  obtain ⟨v₀, _⟩ : (P ⟨0, hi₀⟩).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hdom {⟨0, hi₀⟩} ∅ (Finset.empty_subset _) (by simp)
      (by simp [hemp])
  exact haxell_fin_of_not_dominated m P hdisj hdom

/-- **Haxell's independent transversal theorem under subset domination**: if `(P i)_{i : Fin m}` is
a family of pairwise disjoint finite vertex sets in `G` such that for every `S : Finset (Fin m)`,
`S.biUnion P` is not dominated in `G` by any subset `X ⊆ S.biUnion P` of cardinality at most
`2 * (#S - 1)`, then `G` admits an independent set `I` of cardinality `m` meeting every part `P i`
in exactly one vertex. -/
theorem exists_isIndepSet_inter_card_eq_one_of_not_dominated [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (P : Fin m → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hdom : ∀ (S : Finset (Fin m)) (X : Finset V), X ⊆ S.biUnion P →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - 1) → ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = m ∧ ∀ i : Fin m, #(I ∩ P i) = 1 := by
  classical
  obtain ⟨I, hI_ind, hI_sub, hI_inter⟩ := haxell_fin_of_not_dominated m P hdisj hdom
  have hI_eq : I = Finset.univ.biUnion (fun i ↦ I ∩ P i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    exact ⟨fun hx ↦ let ⟨i, hxi⟩ := hI_sub x hx; ⟨i, hx, hxi⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hI_card : #I = m := by
    rw [hI_eq, Finset.card_biUnion (fun i _ j _ hij ↦
        (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right),
      Finset.sum_congr rfl fun i _ ↦ hI_inter i, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨I, hI_ind, hI_card, hI_inter⟩

end HaxellDomination

/-! ### 3. Defect Independent Transversals via Clique Padding -/

section DefectTransversal

private def padGraph {V : Type*} (G : SimpleGraph V) (k m : ℕ) :
    SimpleGraph (V ⊕ (Fin k × Fin m)) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ p.2 ≠ q.2
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact G.loopless.irrefl _ h
    · exact h.2 rfl⟩

private def padParts {V : Type*} [DecidableEq V] {m : ℕ} (P : Fin m → Finset V) (k : ℕ)
    (j : Fin m) : Finset (V ⊕ (Fin k × Fin m)) :=
  (P j).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.univ : Finset (Fin k)).map
      ⟨fun t ↦ Sum.inr (t, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩

private lemma inl_mem_padParts {V : Type*} [DecidableEq V] {m : ℕ} (P : Fin m → Finset V)
    (k : ℕ) (j : Fin m) (v : V) :
    Sum.inl v ∈ padParts P k j ↔ v ∈ P j := by
  simp [padParts]

private lemma inr_mem_padParts {V : Type*} [DecidableEq V] {m : ℕ} (P : Fin m → Finset V)
    (k : ℕ) (j : Fin m) (t : Fin k) (j' : Fin m) :
    Sum.inr (t, j') ∈ padParts P k j ↔ j' = j := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hL | hR
    · rcases Finset.mem_map.mp hL with ⟨_, _, h'⟩
      exact nomatch h'
    · rcases Finset.mem_map.mp hR with ⟨_, _, h'⟩
      exact (Prod.mk.inj (Sum.inr.inj h')).2.symm
  · rintro rfl
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩)

private lemma inl_mem_biUnion_padParts {V : Type*} [DecidableEq V] {m : ℕ} (P : Fin m → Finset V)
    (k : ℕ) (S : Finset (Fin m)) (v : V) :
    Sum.inl v ∈ S.biUnion (padParts P k) ↔ v ∈ S.biUnion P := by
  simp [inl_mem_padParts]

private lemma inr_mem_biUnion_padParts {V : Type*} [DecidableEq V] {m : ℕ} (P : Fin m → Finset V)
    (k : ℕ) (S : Finset (Fin m)) (t : Fin k) (j : Fin m) :
    Sum.inr (t, j) ∈ S.biUnion (padParts P k) ↔ j ∈ S := by
  simp [inr_mem_padParts]

private lemma card_sum_prod_eq {V : Type*} [DecidableEq V] {k m : ℕ}
    (Y : Finset (V ⊕ (Fin k × Fin m))) :
    #Y = #(Y.preimage Sum.inl Sum.inl_injective.injOn) +
      ∑ t : Fin k, #(Finset.univ.filter fun j : Fin m ↦ Sum.inr (t, j) ∈ Y) := by
  let Y_V : Finset V := Y.preimage Sum.inl Sum.inl_injective.injOn
  let Y_R : Fin k → Finset (Fin m) := fun t ↦ Finset.univ.filter fun j ↦ Sum.inr (t, j) ∈ Y
  let fL : V ↪ V ⊕ (Fin k × Fin m) := ⟨Sum.inl, Sum.inl_injective⟩
  let fR : Fin k → (Fin m ↪ V ⊕ (Fin k × Fin m)) := fun t ↦
    ⟨fun j ↦ Sum.inr (t, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hY_eq : Y = Y_V.map fL ∪ Finset.univ.biUnion (fun t ↦ (Y_R t).map (fR t)) := by
    ext z
    rcases z with v | ⟨t, j⟩
    · simp [Y_V, fL, fR]
    · constructor
      · intro hz
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_univ t, Finset.mem_map.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hz⟩, rfl⟩⟩)
      · intro hz
        rcases Finset.mem_union.mp hz with hL | hR
        · rcases Finset.mem_map.mp hL with ⟨_, _, h'⟩
          exact nomatch h'
        · rcases Finset.mem_biUnion.mp hR with ⟨t', _, ht'⟩
          rcases Finset.mem_map.mp ht' with ⟨j', hj', h'⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h')
          exact (Finset.mem_filter.mp hj').2
  have hdisj_LR : Disjoint (Y_V.map fL) (Finset.univ.biUnion fun t ↦ (Y_R t).map (fR t)) := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    rcases Finset.mem_map.mp hzL with ⟨v, _, rfl⟩
    rcases Finset.mem_biUnion.mp hzR with ⟨t, _, hzt⟩
    rcases Finset.mem_map.mp hzt with ⟨j, _, hj⟩
    exact nomatch hj
  have hdisj_R :
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun t ↦ (Y_R t).map (fR t)) := by
    intro t₁ _ t₂ _ ht₁₂
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_map.mp hz₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_map.mp hz₂ with ⟨j₂, _, hj⟩
    exact ht₁₂ (Prod.mk.inj (Sum.inr.inj hj)).1.symm
  calc #Y = #(Y_V.map fL ∪ Finset.univ.biUnion fun t ↦ (Y_R t).map (fR t)) :=
        congrArg Finset.card hY_eq
    _ = #(Y_V.map fL) + #(Finset.univ.biUnion fun t ↦ (Y_R t).map (fR t)) :=
        Finset.card_union_of_disjoint hdisj_LR
    _ = #Y_V + ∑ t : Fin k, #(Y_R t) := by
        rw [Finset.card_map, Finset.card_biUnion hdisj_R]
        simp only [Finset.card_map]

private lemma padGraph_not_dominated {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {m r : ℕ} (hm : r ≤ m) (P : Fin m → Finset V)
    (hdom : ∀ (S : Finset (Fin m)) (X : Finset V), X ⊆ S.biUnion P →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - (m : ℤ) + (r : ℤ) - 1) →
      ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x) :
    ∀ (S : Finset (Fin m)) (X : Finset (V ⊕ (Fin (m - r) × Fin m))),
      X ⊆ S.biUnion (padParts P (m - r)) → (#X : ℤ) ≤ 2 * ((#S : ℤ) - 1) →
      ¬ ∀ z ∈ S.biUnion (padParts P (m - r)), ∃ x ∈ X, (padGraph G (m - r) m).Adj z x := by
  set k := m - r
  intro S X hX_sub hX_card hX_dom
  rcases lt_trichotomy #S 1 with hS0 | hS1 | hS2
  · omega
  · have hX0 : X = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hX0
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hmr : m = r := by omega
      refine hdom S ∅ (Finset.empty_subset _) (by simp [hS1, hmr]) fun v hv ↦ ?_
      have hv' : Sum.inl v ∈ S.biUnion (padParts P k) := (inl_mem_biUnion_padParts P k S v).mpr hv
      obtain ⟨x, hx, _⟩ := hX_dom _ hv'
      exact (Finset.notMem_empty _ hx).elim
    · have hz₀ : Sum.inr (⟨0, hk_pos⟩, j₀) ∈ S.biUnion (padParts P k) :=
        (inr_mem_biUnion_padParts P k S ⟨0, hk_pos⟩ j₀).mpr hj₀
      obtain ⟨x, hx, _⟩ := hX_dom _ hz₀
      exact Finset.notMem_empty _ hx
  · set X_V : Finset V := X.preimage Sum.inl Sum.inl_injective.injOn
    set X_R : Fin k → Finset (Fin m) := fun t ↦ Finset.univ.filter fun j ↦ Sum.inr (t, j) ∈ X
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have hXR_ge : ∀ t : Fin k, 2 ≤ #(X_R t) := fun t ↦ by
      have hz₀ : Sum.inr (t, j₀) ∈ S.biUnion (padParts P k) :=
        (inr_mem_biUnion_padParts P k S t j₀).mpr hj₀
      obtain ⟨x₁, hx₁, hadj₁⟩ := hX_dom _ hz₀
      rcases x₁ with v₁ | ⟨t₁, j₁⟩
      · exact False.elim hadj₁
      · obtain ⟨rfl, hj₀₁⟩ : t = t₁ ∧ j₀ ≠ j₁ := hadj₁
        have hj₁_S : j₁ ∈ S := (inr_mem_biUnion_padParts P k S t j₁).mp (hX_sub hx₁)
        have hz₁ : Sum.inr (t, j₁) ∈ S.biUnion (padParts P k) :=
          (inr_mem_biUnion_padParts P k S t j₁).mpr hj₁_S
        obtain ⟨x₂, hx₂, hadj₂⟩ := hX_dom _ hz₁
        rcases x₂ with v₂ | ⟨t₂, j₂⟩
        · exact False.elim hadj₂
        · obtain ⟨rfl, hj₁₂⟩ : t = t₂ ∧ j₁ ≠ j₂ := hadj₂
          exact Finset.one_lt_card.mpr
            ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩,
             j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩, hj₁₂⟩
    have hsum_R : 2 * k ≤ ∑ t : Fin k, #(X_R t) :=
      calc 2 * k = ∑ _t : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ t : Fin k, #(X_R t) := Finset.sum_le_sum fun t _ ↦ hXR_ge t
    have hX_decomp : #X = #X_V + ∑ t : Fin k, #(X_R t) := card_sum_prod_eq X
    have hXV_sub : X_V ⊆ S.biUnion P := fun v hv ↦
      (inl_mem_biUnion_padParts P k S v).mp (hX_sub (Finset.mem_preimage.mp hv))
    have hXV_card : (#X_V : ℤ) ≤ 2 * ((#S : ℤ) - (m : ℤ) + (r : ℤ) - 1) := by omega
    refine hdom S X_V hXV_sub hXV_card fun v hv ↦ ?_
    obtain ⟨x, hx, hadj⟩ := hX_dom (Sum.inl v) ((inl_mem_biUnion_padParts P k S v).mpr hv)
    rcases x with y | _
    · exact ⟨y, Finset.mem_preimage.mpr hx, hadj⟩
    · exact False.elim hadj

/-- Let `1 ≤ r ≤ m` and let `(P i)_{i : Fin m}` be a partition of the vertex set of a finite simple
graph `G`. If for every `S : Finset (Fin m)`, the union `S.biUnion P` is not dominated in `G` by
any subset `X ⊆ S.biUnion P` of cardinality at most `2 * (#S - m + r - 1)`, then `G` contains an
independent set `I` with `r ≤ #I` and `#(I ∩ P i) ≤ 1` for every `i : Fin m`. -/
theorem exists_isIndepSet_transversal_of_not_dominated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m r : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) (P : Fin m → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (hdom : ∀ (S : Finset (Fin m)) (X : Finset V), X ⊆ S.biUnion P →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - (m : ℤ) + (r : ℤ) - 1) →
      ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ r ≤ #I ∧ ∀ i : Fin m, #(I ∩ P i) ≤ 1 := by
  classical
  set k := m - r
  let P' := padParts P k
  have hdisj' : Pairwise fun i j ↦ Disjoint (P' i) (P' j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    rcases z with v | ⟨t, j'⟩
    · exact Finset.disjoint_left.mp (hdisj hij)
        ((inl_mem_padParts P k i v).mp hzi) ((inl_mem_padParts P k j v).mp hzj)
    · exact hij (((inr_mem_padParts P k i t j').mp hzi).symm.trans
        ((inr_mem_padParts P k j t j').mp hzj))
  have hcov' : Finset.univ.biUnion P' = Finset.univ := by
    ext z
    simp only [Finset.mem_univ, iff_true]
    rcases z with v | ⟨t, j⟩
    · rw [inl_mem_biUnion_padParts, hcov]
      exact Finset.mem_univ v
    · rw [inr_mem_biUnion_padParts]
      exact Finset.mem_univ j
  obtain ⟨I', hI'_ind, _, hI'_inter⟩ :=
    haxell_fin_pos_of_not_dominated (hr.trans hm) P' hdisj' (padGraph_not_dominated G hm P hdom)
  have hI'_eq : I' = Finset.univ.biUnion (fun j ↦ I' ∩ P' j) := by
    calc I' = I' ∩ Finset.univ := (Finset.inter_univ I').symm
      _ = I' ∩ Finset.univ.biUnion P' := by rw [hcov']
      _ = Finset.univ.biUnion (fun j ↦ I' ∩ P' j) := Finset.inter_biUnion _ _ _
  have hI'_card : #I' = m := by
    rw [hI'_eq, Finset.card_biUnion (fun i _ j _ hij ↦
        (hdisj' hij).mono Finset.inter_subset_right Finset.inter_subset_right),
      Finset.sum_congr rfl fun j _ ↦ hI'_inter j, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin]
  set I : Finset V := I'.preimage Sum.inl Sum.inl_injective.injOn
  set I_R : Fin k → Finset (Fin m) := fun t ↦ Finset.univ.filter fun j ↦ Sum.inr (t, j) ∈ I'
  have hIR_le : ∀ t : Fin k, #(I_R t) ≤ 1 := fun t ↦
    Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
      by_contra hj₁₂
      exact hI'_ind (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
        (fun h ↦ hj₁₂ (Prod.mk.inj (Sum.inr.inj h)).2) ⟨rfl, hj₁₂⟩
  have hsum_IR : ∑ t : Fin k, #(I_R t) ≤ k :=
    (Finset.sum_le_sum fun t _ ↦ hIR_le t).trans_eq (by simp)
  have hdecomp : #I' = #I + ∑ t : Fin k, #(I_R t) := card_sum_prod_eq I'
  refine ⟨I, fun u hu v hv huv hadj ↦ hI'_ind
      (Finset.mem_preimage.mp (Finset.mem_coe.mp hu))
      (Finset.mem_preimage.mp (Finset.mem_coe.mp hv))
      (fun h ↦ huv (Sum.inl.inj h)) hadj, by omega, fun j ↦ ?_⟩
  have hmap_sub : (I ∩ P j).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ I' ∩ P' j := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨v, hv, rfl⟩
    obtain ⟨hvI, hvP⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_preimage.mp hvI, (inl_mem_padParts P k j v).mpr hvP⟩
  exact (Finset.card_map _).symm.le.trans ((Finset.card_le_card hmap_sub).trans (hI'_inter j).le)

/-- `Finpartition` formulation of the defect independent transversal theorem: given `1 ≤ r` and a
partition `P : Finpartition (Finset.univ : Finset V)` with `r ≤ #P.parts`, if no union
`S.biUnion id` over `S ⊆ P.parts` is dominated in `G` by a subset `X ⊆ S.biUnion id` of cardinality
at most `2 * (#S - #P.parts + r - 1)`, then `G` contains an independent set `I` of exact cardinality
`r` meeting each part of `P` in at most one vertex. -/
theorem exists_isIndepSet_finpartition_of_not_dominated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {r : ℕ} (P : Finpartition (Finset.univ : Finset V))
    (hr : 1 ≤ r) (hm : r ≤ #P.parts)
    (hdom : ∀ S : Finset (Finset V), S ⊆ P.parts → ∀ X : Finset V, X ⊆ S.biUnion id →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - (#P.parts : ℤ) + (r : ℤ) - 1) →
      ¬ ∀ v ∈ S.biUnion id, ∃ x ∈ X, G.Adj v x) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = r ∧ ∀ A ∈ P.parts, #(I ∩ A) ≤ 1 := by
  let e : Fin #P.parts ≃ ↥P.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe P.parts)).symm
  let Q : Fin #P.parts → Finset V := fun i ↦ (e i).1
  have hQ_inj : Function.Injective Q := fun i j h ↦ e.injective (Subtype.ext h)
  have hdisj : Pairwise fun i j ↦ Disjoint (Q i) (Q j) :=
    fun i j hij ↦ P.disjoint (e i).2 (e j).2 (fun h ↦ hij (hQ_inj h))
  have hcov : Finset.univ.biUnion Q = Finset.univ := by
    have hmap : Finset.univ.map ⟨Q, hQ_inj⟩ = P.parts := by
      ext A
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hA ↦ ⟨e.symm ⟨A, hA⟩, by simp [Q]⟩⟩
    calc Finset.univ.biUnion Q = (Finset.univ.map ⟨Q, hQ_inj⟩).biUnion id := by
          ext v; simp
      _ = P.parts.biUnion id := by rw [hmap]
      _ = Finset.univ := P.biUnion_parts
  have hdom_Q : ∀ (S : Finset (Fin #P.parts)) (X : Finset V), X ⊆ S.biUnion Q →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - (#P.parts : ℤ) + (r : ℤ) - 1) →
      ¬ ∀ v ∈ S.biUnion Q, ∃ x ∈ X, G.Adj v x := by
    intro S X hX_sub hX_card
    let S' : Finset (Finset V) := S.map ⟨Q, hQ_inj⟩
    have hS'_sub : S' ⊆ P.parts := by
      intro A hA
      rcases Finset.mem_map.mp hA with ⟨i, _, rfl⟩
      exact (e i).2
    have hbi : S'.biUnion id = S.biUnion Q := by ext v; simp [S']
    have hcard : #S' = #S := Finset.card_map _
    rw [← hbi] at hX_sub ⊢
    exact hdom S' hS'_sub X hX_sub (hcard ▸ hX_card)
  obtain ⟨I₁, hI₁_ind, hI₁_card, hI₁_inter⟩ :=
    exists_isIndepSet_transversal_of_not_dominated G hr hm Q hdisj hcov hdom_Q
  obtain ⟨I, hsub, hcard⟩ := Finset.exists_subset_card_eq hI₁_card
  refine ⟨I, hI₁_ind.mono (Finset.coe_subset.mpr hsub), hcard, fun A hA ↦ ?_⟩
  have hQ_eq : Q (e.symm ⟨A, hA⟩) = A := by simp [Q]
  calc #(I ∩ A) ≤ #(I₁ ∩ A) := Finset.card_le_card (Finset.inter_subset_inter_right hsub)
    _ = #(I₁ ∩ Q (e.symm ⟨A, hA⟩)) := by rw [hQ_eq]
    _ ≤ 1 := hI₁_inter _

end DefectTransversal

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def fourPartMatchingGraph : SimpleGraph (Fin 8) where
  Adj a b := (a.val + 4) % 8 = b.val
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private def fourPartMatchingParts (i : Fin 4) : Finset (Fin 8) :=
  {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}

/-- Intended-domain non-vacuity witness at `m = 4, r = 3` (`r < m` strictly): on the `8`-vertex
`4`-partite `1`-regular matching graph with parts `{0, 1}, {2, 3}, {4, 5}, {6, 7}` and edges
`0 ~ 4`, `1 ~ 5`, `2 ~ 6`, `3 ~ 7`, all hypotheses of
`exists_isIndepSet_transversal_of_not_dominated` hold jointly and yield an independent transversal
of size at least `3`. -/
theorem fourPartMatching_transversal_witness :
    ∃ (G : SimpleGraph (Fin 8)) (P : Fin 4 → Finset (Fin 8)),
      (∃ u v : Fin 8, G.Adj u v) ∧
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = Finset.univ ∧
      (∀ (S : Finset (Fin 4)) (X : Finset (Fin 8)), X ⊆ S.biUnion P →
        (#X : ℤ) ≤ 2 * ((#S : ℤ) - (4 : ℤ) + (3 : ℤ) - 1) →
        ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x) ∧
      ∃ I : Finset (Fin 8), G.IsIndepSet (I : Set (Fin 8)) ∧ 3 ≤ #I ∧
        ∀ i : Fin 4, #(I ∩ P i) ≤ 1 := by
  classical
  let G := fourPartMatchingGraph
  let P := fourPartMatchingParts
  have hedge : ∃ u v : Fin 8, G.Adj u v := ⟨0, 4, rfl⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [P, fourPartMatchingParts, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      at hvi hvj
    exact hij (Fin.ext (by omega))
  have hcov : Finset.univ.biUnion P = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨⟨v.val / 2, by omega⟩, ?_⟩
    simp only [P, fourPartMatchingParts, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hpart_card : ∀ i : Fin 4, #(P i) = 2 := fun i ↦ by
    dsimp only [P, fourPartMatchingParts]
    rw [Finset.card_pair]
    simp [Fin.ext_iff]
  have hdeg_le : ∀ x : Fin 8, #(Finset.univ.filter fun v ↦ G.Adj x v) ≤ 1 := fun x ↦
    Finset.card_le_one.mpr fun u hu w hw ↦ by
      have hxu : (x.val + 4) % 8 = u.val := (Finset.mem_filter.mp hu).2
      have hxw : (x.val + 4) % 8 = w.val := (Finset.mem_filter.mp hw).2
      exact Fin.ext (by omega)
  have hdom : ∀ (S : Finset (Fin 4)) (X : Finset (Fin 8)), X ⊆ S.biUnion P →
      (#X : ℤ) ≤ 2 * ((#S : ℤ) - (4 : ℤ) + (3 : ℤ) - 1) →
      ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x := by
    intro S X _ hX_card hX_dom
    have hU_card : #(S.biUnion P) = 2 * #S := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij),
        Finset.sum_congr rfl fun i _ ↦ hpart_card i, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsub_nbr : S.biUnion P ⊆ X.biUnion (fun x ↦ Finset.univ.filter fun v ↦ G.Adj x v) := by
      intro v hv
      obtain ⟨x, hx, hadj⟩ := hX_dom v hv
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩⟩
    have hle : #(S.biUnion P) ≤ #X :=
      (Finset.card_le_card hsub_nbr).trans <| Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun x _ ↦ hdeg_le x).trans_eq (by simp)
    omega
  exact ⟨G, P, hedge, hdisj, hcov, hdom,
    exists_isIndepSet_transversal_of_not_dominated G (by omega) (by omega) P hdisj hcov hdom⟩

private def completeBipartiteTwoTwo : SimpleGraph (Fin 4) where
  Adj a b := a.val < 2 ↔ 2 ≤ b.val
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private def completeBipartiteTwoTwoParts : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

/-- Sharpness witness on $K_{2, 2}$ at `m = r = 2`: there exist a simple graph `G` on `Fin 4`
(namely $K_{2, 2}$) and a `2`-partition `P` into parts of size `2` such that no subset
`X ⊆ S.biUnion P` of cardinality strictly less than `2 * (#S - 1)` dominates `S.biUnion P`, a
subset of cardinality `2 = 2 * (2 - 1)` dominates `Finset.univ`, and no independent transversal of
size `2` exists. -/
theorem completeBipartite_two_two_sharpness_not_dominated :
    ∃ (G : SimpleGraph (Fin 4)) (P : Fin 2 → Finset (Fin 4)),
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = Finset.univ ∧
      (∀ i : Fin 2, #(P i) = 2) ∧
      (∀ (S : Finset (Fin 2)) (X : Finset (Fin 4)), X ⊆ S.biUnion P →
        (#X : ℤ) ≤ 2 * ((#S : ℤ) - 1) - 1 → ¬ ∀ v ∈ S.biUnion P, ∃ x ∈ X, G.Adj v x) ∧
      (∃ X : Finset (Fin 4), #X = 2 ∧ ∀ v ∈ (Finset.univ : Finset (Fin 4)), ∃ x ∈ X, G.Adj v x) ∧
      ¬ ∃ I : Finset (Fin 4), G.IsIndepSet (I : Set (Fin 4)) ∧ 2 ≤ #I ∧
        ∀ i : Fin 2, #(I ∩ P i) ≤ 1 := by
  let G := completeBipartiteTwoTwo
  let P := completeBipartiteTwoTwoParts
  have hcov : Finset.univ.biUnion P = Finset.univ := by
    ext v
    fin_cases v <;> simp [P, completeBipartiteTwoTwoParts]
  refine ⟨G, P, ?_, hcov, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · decide
    · decide
    · exact absurd rfl hij
  · intro i
    fin_cases i <;> decide
  · intro S X _ hX_card hdom
    have hS_le : #S ≤ 2 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 2)
    have hX_le : #X ≤ 1 := by omega
    have hS2 : #S = 2 := by omega
    have hS_eq : S = Finset.univ := Finset.eq_univ_of_card S hS2
    subst hS_eq
    rw [hcov] at hdom
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hX_le with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hdom
      obtain ⟨x, hx, _⟩ := hdom 0 (Finset.mem_univ 0)
      exact Finset.notMem_empty x hx
    · obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨x, hx, hadj⟩ := hdom x₀ (Finset.mem_univ x₀)
      exact G.loopless.irrefl x₀ (Finset.mem_singleton.mp hx ▸ hadj)
  · refine ⟨{0, 2}, by decide, fun v _ ↦ ?_⟩
    by_cases hv : v.val < 2
    · exact ⟨2, by decide, by change v.val < 2 ↔ 2 ≤ (2 : Fin 4).val; omega⟩
    · exact ⟨0, by decide, by change v.val < 2 ↔ 2 ≤ (0 : Fin 4).val; omega⟩
  · rintro ⟨I, hI_ind, hI_card, hI_inter⟩
    have hI_eq : I = (I ∩ P 0) ∪ (I ∩ P 1) := by
      ext v
      fin_cases v <;> simp [P, completeBipartiteTwoTwoParts]
    have hle : #I ≤ #(I ∩ P 0) + #(I ∩ P 1) :=
      (congrArg Finset.card hI_eq).le.trans (Finset.card_union_le _ _)
    have h0_le := hI_inter 0
    have h1_le := hI_inter 1
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #(I ∩ P 0))
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #(I ∩ P 1))
    obtain ⟨huI, huP⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvI, hvP⟩ := Finset.mem_inter.mp hv
    have hu_lt : u.val < 2 := by
      simp only [P, completeBipartiteTwoTwoParts, Finset.mem_insert, Finset.mem_singleton] at huP
      rcases huP with rfl | rfl <;> decide
    have hv_ge : 2 ≤ v.val := by
      simp only [P, completeBipartiteTwoTwoParts, Finset.mem_insert, Finset.mem_singleton] at hvP
      rcases hvP with rfl | rfl <;> decide
    have huv : u ≠ v := fun h ↦ by subst h; omega
    exact hI_ind huI hvI huv (by change u.val < 2 ↔ 2 ≤ v.val; omega)

end Witnesses

end SimpleGraph
