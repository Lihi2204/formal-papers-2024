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
public import Papers.arxiv_2410_10194.GridSort
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incidence Coloring and $D$-Dimensional Grid Routing (Section 2.3)

This module formalizes:
1. **Lemma `lem:colourclasses`** (`exists_matching_partition_incidence`): greedy partition of the
   qubit–check incidence pairs of any code with max check weight $\omega$ and max qubit degree
   $\delta$ into at most $\omega \delta + 1$ matchings.
2. The $D$-dimensional hypercubic grid graph `gridGraph d m H` on `[m]^d × [H + 1]` (`d = D - 1`).
3. **Lemma `lem:Ddimrouting`** (`exists_edgeDisjoint_grid_routing`, for all $D \ge 3$):
   for every $D \ge 3$ (`d = D - 1 ≥ 2`), $m \ge 1$, and $l \le m^{D-1}$, with explicit constant
   $c_D = 3(2D - 3)$, any two injections `q s : Fin l → (Fin (D - 1) → Fin m)` admit $l$ pairwise
   edge-disjoint walks in `gridGraph (D - 1) m (c_D * m)` from `(q i, 0)` to `(s i, Fin.last _)` of
   length at most `4 * c_D * m`.

The $D = 2$ counterexample (`not_exists_edgeDisjoint_grid_routing_dim2_two`) and sharp $D = 2$
repair (`exists_edgeDisjoint_grid_routing_dim2_half`) live in `RoutingDim2.lean`.

## Main definitions

* `Papers.arxiv_2410_10194.GridVertex`, `Papers.arxiv_2410_10194.gridGraph`: hypercubic grid
  graph `[m]^d × [H + 1]`.
* `Papers.arxiv_2410_10194.thompsonConst`: explicit height constant $c_D = 3(2D - 3)$.

## Main results

* `Papers.arxiv_2410_10194.exists_matching_partition_incidence` (**Lemma `lem:colourclasses`**).
* `Papers.arxiv_2410_10194.exists_edgeDisjoint_grid_routing` (**Lemma `lem:Ddimrouting`** for
  $D \ge 3$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 2.3
(lines 616–640).
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

/-! ### 1. Lemma `lem:colourclasses`: Greedy matching partition of qubit–check incidences -/

/-- **Lemma `lem:colourclasses`** (`main.tex`:632–639): given a stabilizer code `C` with max check
weight `ω` and max qubit degree `δ`, the set of incidence pairs `(q, s)` with
`q ∈ (C.check s).support` can be colored with `ω * δ + 1` colors so that no two distinct incidence
pairs of the same color share a qubit or a check. -/
theorem exists_matching_partition_incidence {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) {ω δ : ℕ}
    (hω : C.HasMaxWeight ω) (hδ : C.HasMaxDegree δ) :
    ∃ col : ι × κ → Fin (ω * δ + 1),
      ∀ (q₁ q₂ : ι) (s₁ s₂ : κ),
        q₁ ∈ (C.check s₁).support → q₂ ∈ (C.check s₂).support →
        (q₁, s₁) ≠ (q₂, s₂) → (q₁ = q₂ ∨ s₁ = s₂) →
        col (q₁, s₁) ≠ col (q₂, s₂) := by
  classical
  let S : Finset (ι × κ) := Finset.univ.filter fun p : ι × κ ↦ p.1 ∈ (C.check p.2).support
  suffices h : ∀ A : Finset (ι × κ), A ⊆ S →
      ∃ col : ι × κ → Fin (ω * δ + 1),
        ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → (p₁.1 = p₂.1 ∨ p₁.2 = p₂.2) → col p₁ ≠ col p₂ by
    obtain ⟨col, hcol⟩ := h S (Finset.Subset.refl S)
    refine ⟨col, fun q₁ q₂ s₁ s₂ h1 h2 hne hsh ↦ ?_⟩
    exact hcol (q₁, s₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      (q₂, s₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩) hne hsh
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert p A hpA ih =>
    intro hsub
    have hpS : p ∈ S := hsub (Finset.mem_insert_self p A)
    have hAS : A ⊆ S := Finset.Subset.trans (Finset.subset_insert p A) hsub
    obtain ⟨col, hcol⟩ := ih hAS
    let nbrs : Finset (ι × κ) := A.filter fun r ↦ r.1 = p.1 ∨ r.2 = p.2
    have hnbrs_le : nbrs.card ≤ ω * δ := by
      let N1 : Finset (ι × κ) := A.filter fun r ↦ r.1 = p.1
      let N2 : Finset (ι × κ) := A.filter fun r ↦ r.2 = p.2
      have hNsub : nbrs ⊆ N1 ∪ N2 := by
        intro r hr
        obtain ⟨hrA, hor⟩ := Finset.mem_filter.mp hr
        rcases hor with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrA, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrA, h2⟩)
      have hp_sup : p.1 ∈ (C.check p.2).support := (Finset.mem_filter.mp hpS).2
      have hN1_card : N1.card ≤ δ - 1 := by
        have hinj : N1.card ≤ ((Finset.univ.filter fun s : κ ↦
            p.1 ∈ (C.check s).support).erase p.2).card := by
          refine Finset.card_le_card_of_injOn Prod.snd (fun r hr ↦ ?_) (fun r₁ h1 r₂ h2 heq ↦ ?_)
          · rw [Finset.mem_coe] at hr ⊢
            obtain ⟨hrA, hr1⟩ := Finset.mem_filter.mp hr
            have hrS : r ∈ S := hAS hrA
            have hrsup : r.1 ∈ (C.check r.2).support := (Finset.mem_filter.mp hrS).2
            refine Finset.mem_erase.mpr ⟨fun hs ↦ hpA ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hr1 ▸ hrsup⟩⟩
            have : r = p := Prod.ext hr1 hs
            exact this ▸ hrA
          · rw [Finset.mem_coe] at h1 h2
            exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
        have hmem : p.2 ∈ Finset.univ.filter fun s : κ ↦ p.1 ∈ (C.check s).support :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_sup⟩
        rw [Finset.card_erase_of_mem hmem, ← PresentedStabilizerCode.qubitDegree_eq] at hinj
        have hle := hδ.degree_le p.1
        omega
      have hN2_card : N2.card ≤ ω - 1 := by
        have hinj : N2.card ≤ ((C.check p.2).support.erase p.1).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun r hr ↦ ?_) (fun r₁ h1 r₂ h2 heq ↦ ?_)
          · rw [Finset.mem_coe] at hr ⊢
            obtain ⟨hrA, hr2⟩ := Finset.mem_filter.mp hr
            have hrS : r ∈ S := hAS hrA
            have hrsup : r.1 ∈ (C.check r.2).support := (Finset.mem_filter.mp hrS).2
            refine Finset.mem_erase.mpr ⟨fun hq ↦ hpA ?_, hr2 ▸ hrsup⟩
            have : r = p := Prod.ext hq hr2
            exact this ▸ hrA
          · rw [Finset.mem_coe] at h1 h2
            exact Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        rw [Finset.card_erase_of_mem hp_sup, ← PauliOp.weight_def] at hinj
        have hle := hω.weight_le p.2
        omega
      have hωpos : 1 ≤ ω := by
        have h1 : 1 ≤ (C.check p.2).weight := by
          rw [PauliOp.weight_def]; exact Finset.card_pos.mpr ⟨p.1, hp_sup⟩
        exact h1.trans (hω.weight_le p.2)
      have hδpos : 1 ≤ δ := by
        have h1 : 1 ≤ C.qubitDegree p.1 := by
          rw [PresentedStabilizerCode.qubitDegree_eq]
          exact Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_sup⟩⟩
        exact h1.trans (hδ.degree_le p.1)
      have hcard_le : nbrs.card ≤ (δ - 1) + (ω - 1) :=
        ((Finset.card_le_card hNsub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add hN1_card hN2_card)
      have hprod : (δ - 1) + (ω - 1) ≤ ω * δ := by
        have : 0 ≤ (ω - 1) * (δ - 1) := Nat.zero_le _
        have hmul : (ω - 1) * (δ - 1) + ω + δ = ω * δ + 1 := by
          zify [hωpos, hδpos]; ring
        omega
      exact hcard_le.trans hprod
    have hex_col : ∃ c : Fin (ω * δ + 1), c ∉ nbrs.image col := by
      have hlt : (nbrs.image col).card < (Finset.univ : Finset (Fin (ω * δ + 1))).card := by
        calc (nbrs.image col).card
          _ ≤ nbrs.card := Finset.card_image_le
          _ ≤ ω * δ := hnbrs_le
          _ < ω * δ + 1 := Nat.lt_succ_self _
          _ = (Finset.univ : Finset (Fin (ω * δ + 1))).card := by simp
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hex_col
    refine ⟨fun x ↦ if x = p then c else col x, ?_⟩
    intro p₁ h1 p₂ h2 hne hsh
    rw [Finset.mem_insert] at h1 h2
    rcases h1 with h1eq | h1A <;> rcases h2 with h2eq | h2A
    · exact (hne (h1eq.trans h2eq.symm)).elim
    · subst h1eq
      have h2ne : p₂ ≠ p₁ := hne.symm
      simp only [↓reduceIte, h2ne]
      intro hceq
      apply hc
      refine Finset.mem_image.mpr ⟨p₂, Finset.mem_filter.mpr ⟨h2A, ?_⟩, hceq.symm⟩
      exact hsh.imp Eq.symm Eq.symm
    · subst h2eq
      simp only [hne, ↓reduceIte]
      intro hceq
      exact hc (Finset.mem_image.mpr ⟨p₁, Finset.mem_filter.mpr ⟨h1A, hsh⟩, hceq⟩)
    · have h1ne : p₁ ≠ p := fun h ↦ hpA (h ▸ h1A)
      have h2ne : p₂ ≠ p := fun h ↦ hpA (h ▸ h2A)
      simp only [h1ne, h2ne, ↓reduceIte]
      exact hcol p₁ h1A p₂ h2A hne hsh

/-! ### 2. The $D$-dimensional hypercubic grid graph `gridGraph d m H` -/

/-- Vertex set `[m]^d × [H + 1]` of a `(d + 1)`-dimensional hypercubic grid of base side `m` and
height `H` (`H + 1` layers `0, …, H`). -/
abbrev GridVertex (d m H : ℕ) := (Fin d → Fin m) × Fin (H + 1)

/-- Cardinality of the `(d + 1)`-dimensional hypercubic grid vertex set. -/
theorem card_gridVertex (d m H : ℕ) : Fintype.card (GridVertex d m H) = m ^ d * (H + 1) := by
  simp [GridVertex]

/-- Adjacency on `GridVertex d m H`: $\ell^1$-distance equal to `1`. -/
def gridAdj {d m H : ℕ} (u v : GridVertex d m H) : Prop :=
  (u.2 = v.2 ∧ ∃ k : Fin d,
    ((u.1 k).val + 1 = (v.1 k).val ∨ (v.1 k).val + 1 = (u.1 k).val) ∧
    ∀ j : Fin d, j ≠ k → u.1 j = v.1 j) ∨
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))

/-- The `(d + 1)`-dimensional hypercubic grid graph `[m]^d × [H + 1]`. -/
def gridGraph (d m H : ℕ) : SimpleGraph (GridVertex d m H) where
  Adj := gridAdj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hz, k, hstep, hoth⟩ | ⟨hx, hstep⟩
    · left; exact ⟨hz.symm, k, hstep.symm, fun j hj ↦ (hoth j hj).symm⟩
    · right; exact ⟨hx.symm, hstep.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hstep, _⟩ | ⟨_, hstep⟩ <;> omega⟩

/-- Adjacency in `gridGraph d m H` equals `gridAdj`. -/
theorem gridGraph_adj_iff {d m H : ℕ} {u v : GridVertex d m H} :
    (gridGraph d m H).Adj u v ↔ gridAdj u v := by rfl

/-- Explicit $\ell^1$-distance-one characterization of `gridAdj`. -/
theorem gridAdj_iff {d m H : ℕ} {u v : GridVertex d m H} :
    gridAdj u v ↔
      (u.2 = v.2 ∧ ∃ k : Fin d,
        ((u.1 k).val + 1 = (v.1 k).val ∨ (v.1 k).val + 1 = (u.1 k).val) ∧
        ∀ j : Fin d, j ≠ k → u.1 j = v.1 j) ∨
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) := by rfl

theorem gridAdj_horiz {d m H : ℕ} {x y : Fin d → Fin m} {z : Fin (H + 1)} (k : Fin d)
    (hstep : (x k).val + 1 = (y k).val ∨ (y k).val + 1 = (x k).val)
    (hoth : ∀ j : Fin d, j ≠ k → x j = y j) :
    (gridGraph d m H).Adj (x, z) (y, z) :=
  Or.inl ⟨rfl, k, hstep, hoth⟩

theorem gridAdj_vert {d m H : ℕ} (x : Fin d → Fin m) {z₁ z₂ : Fin (H + 1)}
    (hstep : z₁.val + 1 = z₂.val ∨ z₂.val + 1 = z₁.val) :
    (gridGraph d m H).Adj (x, z₁) (x, z₂) :=
  Or.inr ⟨rfl, hstep⟩

/-- Every vertex of `gridGraph d m H` has at most `2 * (d + 1)` incident edges. -/
theorem gridGraph_degree_le (d m H : ℕ) [DecidableRel (gridGraph d m H).Adj]
    (u : GridVertex d m H) :
    (Finset.univ.filter fun v : GridVertex d m H ↦ (gridGraph d m H).Adj u v).card ≤
      2 * (d + 1) := by
  classical
  let Hnbr : Fin d → Finset (GridVertex d m H) := fun k ↦
    (if h : (u.1 k).val + 1 < m then {(Function.update u.1 k ⟨(u.1 k).val + 1, h⟩, u.2)} else ∅) ∪
    (if h : 0 < (u.1 k).val then {(Function.update u.1 k ⟨(u.1 k).val - 1, by omega⟩, u.2)} else ∅)
  let Vnbr : Finset (GridVertex d m H) :=
    (if h : u.2.val + 1 < H + 1 then {(u.1, ⟨u.2.val + 1, h⟩)} else ∅) ∪
    (if h : 0 < u.2.val then {(u.1, ⟨u.2.val - 1, by omega⟩)} else ∅)
  have hsub : (Finset.univ.filter fun v : GridVertex d m H ↦ (gridGraph d m H).Adj u v) ⊆
      (Finset.univ.biUnion Hnbr) ∪ Vnbr := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hz, k, hstep, hoth⟩ | ⟨hx, hstep⟩
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩)
      rcases hstep with hp | hm
      · refine Finset.mem_union_left _ ?_
        have hlt : (u.1 k).val + 1 < m := hp ▸ (v.1 k).isLt
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
        refine Prod.ext (funext fun j ↦ ?_) hz.symm
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]; exact Fin.ext hp.symm
        · simp only [Function.update_of_ne hjk]; exact (hoth j hjk).symm
      · refine Finset.mem_union_right _ ?_
        have hpos : 0 < (u.1 k).val := by omega
        simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
        refine Prod.ext (funext fun j ↦ ?_) hz.symm
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]; exact Fin.ext (by dsimp only; omega)
        · simp only [Function.update_of_ne hjk]; exact (hoth j hjk).symm
    · refine Finset.mem_union_right _ ?_
      rcases hstep with hp | hm
      · refine Finset.mem_union_left _ ?_
        have hlt : u.2.val + 1 < H + 1 := hp ▸ v.2.isLt
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
        exact Prod.ext hx.symm (Fin.ext hp.symm)
      · refine Finset.mem_union_right _ ?_
        have hpos : 0 < u.2.val := by omega
        simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
        exact Prod.ext hx.symm (Fin.ext (by dsimp only; omega))
  have hH : (Finset.univ.biUnion Hnbr).card ≤ 2 * d := by
    calc (Finset.univ.biUnion Hnbr).card
      _ ≤ ∑ k : Fin d, (Hnbr k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin d, 2 := Finset.sum_le_sum fun k _ ↦ by
          refine (Finset.card_union_le _ _).trans ?_
          have c1 : (if h : (u.1 k).val + 1 < m then
              ({(Function.update u.1 k ⟨(u.1 k).val + 1, h⟩, u.2)} :
                Finset (GridVertex d m H)) else ∅).card ≤ 1 := by split_ifs <;> simp
          have c2 : (if h : 0 < (u.1 k).val then
              ({(Function.update u.1 k ⟨(u.1 k).val - 1, by omega⟩, u.2)} :
                Finset (GridVertex d m H)) else ∅).card ≤ 1 := by split_ifs <;> simp
          omega
      _ = 2 * d := by simp [mul_comm]
  have hV : Vnbr.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have c1 : (if h : u.2.val + 1 < H + 1 then
        ({(u.1, ⟨u.2.val + 1, h⟩)} : Finset (GridVertex d m H)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have c2 : (if h : 0 < u.2.val then
        ({(u.1, ⟨u.2.val - 1, by omega⟩)} : Finset (GridVertex d m H)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)

/-! ### 3. Thompson's $D$-dimensional routing lemma (`lem:Ddimrouting`, $D \ge 3$) -/

/-- Explicit universal height constant $c_D = 3 (2 D - 3)$ for Thompson's $D$-dimensional routing
theorem ($D \ge 3$). -/
def thompsonConst (D : ℕ) : ℕ := 3 * (2 * D - 3)

/-- Unfolding lemma for `thompsonConst`. -/
theorem thompsonConst_eq (D : ℕ) : thompsonConst D = 3 * (2 * D - 3) := by rfl

/-- Helper: extend any pair of injections `q s : Fin l → α` on a finite type `α` to a permutation
`π : Equiv.Perm α` satisfying `∀ i, π (q i) = s i`. -/
private lemma exists_perm_extending {α : Type*} [Finite α] {l : ℕ}
    (q s : Fin l → α) (hq : Function.Injective q) (hs : Function.Injective s) :
    ∃ π : Equiv.Perm α, ∀ i : Fin l, π (q i) = s i := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let Rq : Finset α := Finset.univ.image q
  let Rs : Finset α := Finset.univ.image s
  have hcard : (Finset.univ \ Rq).card = (Finset.univ \ Rs).card := by
    simp only [Finset.card_sdiff, Finset.inter_univ, Rq, Rs,
      Finset.card_image_of_injective _ hq, Finset.card_image_of_injective _ hs]
  let eRem : {x : α // x ∉ Rq} ≃ {y : α // y ∉ Rs} :=
    ((Equiv.subtypeEquivRight fun x ↦ by simp [Finset.mem_sdiff]).trans
      ((Finset.univ \ Rq).equivFin.trans
        ((Equiv.cast (by rw [hcard])).trans (Finset.univ \ Rs).equivFin.symm))).trans
      (Equiv.subtypeEquivRight fun y ↦ by simp [Finset.mem_sdiff])
  let eQ : Fin l ≃ {x : α // x ∈ Rq} :=
    { toFun := fun i ↦ ⟨q i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      invFun := fun x ↦ (Finset.mem_image.mp x.2).choose
      left_inv := fun i ↦ hq
        ((Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).choose_spec.2)
      right_inv := fun x ↦ Subtype.ext ((Finset.mem_image.mp x.2).choose_spec.2) }
  let eS : Fin l ≃ {y : α // y ∈ Rs} :=
    { toFun := fun i ↦ ⟨s i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun i ↦ hs
        ((Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext ((Finset.mem_image.mp y.2).choose_spec.2) }
  let π : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ Rq)).symm.trans
      ((Equiv.sumCongr (eQ.symm.trans eS) eRem).trans (Equiv.sumCompl (· ∈ Rs)))
  refine ⟨π, fun i ↦ ?_⟩
  have hmem : q i ∈ Rq := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simp only [π, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl]
  have h1 : eQ.symm ⟨q i, hmem⟩ = i := eQ.symm_apply_apply i
  rw [h1]; rfl

/-- Three-class row partition on `Fin m` (`m ≥ 2`) with disjoint adjacent helper partners. -/
private def inRowClass (m : ℕ) (c : Fin 3) (r : Fin m) : Bool :=
  if c.val = 0 then decide (r.val % 2 = 0 ∧ r.val + 1 < m)
  else if c.val = 1 then decide (r.val % 2 = 1)
  else decide (r.val % 2 = 0 ∧ r.val + 1 = m)

private def rowPartner (m : ℕ) (hm : 2 ≤ m) (c : Fin 3) (r : Fin m) : Fin m :=
  if h0 : c.val = 0 ∧ r.val + 1 < m then ⟨r.val + 1, h0.2⟩
  else if h1 : 0 < r.val then ⟨r.val - 1, by omega⟩
  else ⟨1, by omega⟩

private lemma inRowClass_partner_false {m : ℕ} (hm : 2 ≤ m) (c : Fin 3) {r : Fin m}
    (hr : inRowClass m c r = true) : inRowClass m c (rowPartner m hm c r) = false := by
  fin_cases c
  · simp only [inRowClass, ↓reduceIte, decide_eq_true_eq] at hr
    have h0 : (0 : ℕ) = 0 ∧ r.val + 1 < m := ⟨rfl, hr.2⟩
    dsimp only [rowPartner, inRowClass]
    rw [dite_eq_left_of_eq_true (eq_true h0)]
    simp only [↓reduceIte, decide_eq_false_iff_not]; omega
  · simp only [inRowClass, one_ne_zero, ↓reduceIte, decide_eq_true_eq] at hr
    have h0 : ¬ ((1 : ℕ) = 0 ∧ r.val + 1 < m) := by omega
    have h1 : 0 < r.val := by omega
    dsimp only [rowPartner, inRowClass]
    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
    simp only [one_ne_zero, ↓reduceIte, decide_eq_false_iff_not]; omega
  · simp only [inRowClass, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      decide_eq_true_eq] at hr
    have h0 : ¬ ((2 : ℕ) = 0 ∧ r.val + 1 < m) := by omega
    have h1 : 0 < r.val := by omega
    dsimp only [rowPartner, inRowClass]
    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      decide_eq_false_iff_not]; omega

private lemma rowPartner_adj {m : ℕ} (hm : 2 ≤ m) (c : Fin 3) {r : Fin m}
    (hr : inRowClass m c r = true) :
    r.val + 1 = (rowPartner m hm c r).val ∨ (rowPartner m hm c r).val + 1 = r.val := by
  fin_cases c
  · simp only [inRowClass, ↓reduceIte, decide_eq_true_eq] at hr
    have h0 : (0 : ℕ) = 0 ∧ r.val + 1 < m := ⟨rfl, hr.2⟩
    dsimp only [rowPartner]
    rw [dite_eq_left_of_eq_true (eq_true h0)]; left; rfl
  · simp only [inRowClass, one_ne_zero, ↓reduceIte, decide_eq_true_eq] at hr
    have h0 : ¬ ((1 : ℕ) = 0 ∧ r.val + 1 < m) := by omega
    have h1 : 0 < r.val := by omega
    dsimp only [rowPartner]
    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
    right; dsimp only; omega
  · simp only [inRowClass, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      decide_eq_true_eq] at hr
    have h0 : ¬ ((2 : ℕ) = 0 ∧ r.val + 1 < m) := by omega
    have h1 : 0 < r.val := by omega
    dsimp only [rowPartner]
    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
    right; dsimp only; omega

private lemma rowPartner_injOn {m : ℕ} (hm : 2 ≤ m) (c : Fin 3) {r₁ r₂ : Fin m}
    (h1 : inRowClass m c r₁ = true) (h2 : inRowClass m c r₂ = true)
    (heq : rowPartner m hm c r₁ = rowPartner m hm c r₂) : r₁ = r₂ := by
  have hval := congrArg Fin.val heq
  fin_cases c
  · simp only [inRowClass, ↓reduceIte, decide_eq_true_eq] at h1 h2
    have c1 : (0 : ℕ) = 0 ∧ r₁.val + 1 < m := ⟨rfl, h1.2⟩
    have c2 : (0 : ℕ) = 0 ∧ r₂.val + 1 < m := ⟨rfl, h2.2⟩
    dsimp only [rowPartner] at hval
    rw [dite_eq_left_of_eq_true (eq_true c1), dite_eq_left_of_eq_true (eq_true c2)] at hval
    exact Fin.ext (by dsimp only at hval; omega)
  · simp only [inRowClass, one_ne_zero, ↓reduceIte, decide_eq_true_eq] at h1 h2
    have c1 : ¬ ((1 : ℕ) = 0 ∧ r₁.val + 1 < m) := by omega
    have c2 : ¬ ((1 : ℕ) = 0 ∧ r₂.val + 1 < m) := by omega
    have p1 : 0 < r₁.val := by omega
    have p2 : 0 < r₂.val := by omega
    dsimp only [rowPartner] at hval
    rw [dite_eq_right_of_eq_false (eq_false c1), dite_eq_left_of_eq_true (eq_true p1),
      dite_eq_right_of_eq_false (eq_false c2), dite_eq_left_of_eq_true (eq_true p2)] at hval
    exact Fin.ext (by dsimp only at hval; omega)
  · simp only [inRowClass, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      decide_eq_true_eq] at h1 h2
    exact Fin.ext (by omega)

private lemma roundPerm_self_apply {m t : ℕ} (R : ParityRound m t) (a : Fin m) :
    roundPerm R (roundPerm R a) = a := by
  have hsq : roundPerm R * roundPerm R = 1 := by
    have h1 : (roundPerm R)⁻¹ * roundPerm R = 1 := inv_mul_cancel _
    rwa [roundPerm_inv] at h1
  calc roundPerm R (roundPerm R a)
    _ = (roundPerm R * roundPerm R) a := rfl
    _ = (1 : Equiv.Perm (Fin m)) a := by rw [hsq]
    _ = a := rfl

/-- Realize ONE parallel adjacent-swap layer `z → z + 1` on axis `k` (using helper axis `k' ≠ k`
and row class `c : Fin 3`) by pairwise edge-disjoint walks of length `≤ 4` using ONLY horizontal
edges at level `z` and vertical edges `(φ x, z) — (φ x, z + 1)`. -/
private lemma exists_layer_walks {d m H : ℕ} (hm : 2 ≤ m) (k k' : Fin d) (hkk' : k' ≠ k)
    (c : Fin 3) (t : ℕ) (z : Fin H)
    (R : (Fin d → Fin m) → ParityRound m t)
    (hR_line : ∀ x y : Fin d → Fin m, (∀ j : Fin d, j ≠ k → x j = y j) → R x = R y) :
    let φ : Equiv.Perm (Fin d → Fin m) :=
      { toFun := fun x ↦
          if inRowClass m c (x k') = true then Function.update x k (roundPerm (R x) (x k))
          else x
        invFun := fun x ↦
          if inRowClass m c (x k') = true then Function.update x k (roundPerm (R x) (x k))
          else x
        left_inv := fun x ↦ by
          by_cases hc : inRowClass m c (x k') = true
          · simp only [hc, ↓reduceIte]
            have hupd_k' : Function.update x k (roundPerm (R x) (x k)) k' = x k' :=
              Function.update_of_ne hkk' _ _
            have hR_eq : R (Function.update x k (roundPerm (R x) (x k))) = R x :=
              hR_line _ _ fun j hj ↦ Function.update_of_ne hj _ _
            simp only [hupd_k', hc, ↓reduceIte, hR_eq, Function.update_self, Function.update_idem]
            rw [roundPerm_self_apply, Function.update_eq_self]
          · simp [hc]
        right_inv := fun x ↦ by
          by_cases hc : inRowClass m c (x k') = true
          · simp only [hc, ↓reduceIte]
            have hupd_k' : Function.update x k (roundPerm (R x) (x k)) k' = x k' :=
              Function.update_of_ne hkk' _ _
            have hR_eq : R (Function.update x k (roundPerm (R x) (x k))) = R x :=
              hR_line _ _ fun j hj ↦ Function.update_of_ne hj _ _
            simp only [hupd_k', hc, ↓reduceIte, hR_eq, Function.update_self, Function.update_idem]
            rw [roundPerm_self_apply, Function.update_eq_self]
          · simp [hc] }
    ∃ w : ∀ x : Fin d → Fin m, (gridGraph d m H).Walk (x, z.castSucc) (φ x, z.succ),
      (∀ x, (w x).length ≤ 4) ∧
      (∀ x e, e ∈ (w x).edges →
        (∃ u v : Fin d → Fin m, e = s((u, z.castSucc), (v, z.castSucc))) ∨
        e = s((φ x, z.castSucc), (φ x, z.succ))) ∧
      (∀ x₁ x₂ : Fin d → Fin m, x₁ ≠ x₂ → ∀ e, ¬ (e ∈ (w x₁).edges ∧ e ∈ (w x₂).edges)) := by
  intro φ
  let G := gridGraph d m H
  -- Construct `w x` explicitly in the 3 cases (length 1, 2, or 4).
  let w : ∀ x : Fin d → Fin m, G.Walk (x, z.castSucc) (φ x, z.succ) := fun x ↦
    if hc : inRowClass m c (x k') = true then
      if hact : (R x).act (x k) = true then
        have hstep : (x k).val + 1 = (φ x k).val := by
          simp only [φ, Equiv.coe_fn_mk, hc, ↓reduceIte, Function.update_self,
            roundPerm_apply_of_act _ hact]
        have hadj1 : G.Adj (x, z.castSucc) (φ x, z.castSucc) :=
          gridAdj_horiz k (Or.inl hstep) fun j hj ↦ by
            simp only [φ, Equiv.coe_fn_mk, hc, ↓reduceIte, Function.update_of_ne hj]
        SimpleGraph.Walk.cons hadj1
          (SimpleGraph.Walk.cons (gridAdj_vert (φ x) (Or.inl rfl)) SimpleGraph.Walk.nil)
      else if hprev : 0 < (x k).val ∧ (R x).act ⟨(x k).val - 1, by omega⟩ = true then
        let r' := rowPartner m hm c (x k')
        let x' := Function.update x k' r'
        let y' := Function.update (φ x) k' r'
        have hadj1 : G.Adj (x, z.castSucc) (x', z.castSucc) :=
          gridAdj_horiz k' (by simpa [x'] using rowPartner_adj hm c hc) fun j hj ↦
            (Function.update_of_ne hj _ _).symm
        have hstep2 : (y' k).val + 1 = (x' k).val := by
          have hk_ne : k ≠ k' := hkk'.symm
          simp only [x', y', Function.update_of_ne hk_ne, φ, Equiv.coe_fn_mk, hc, ↓reduceIte,
            Function.update_self, roundPerm_apply_of_pred_act _ hprev.1 hprev.2]
          omega
        have hadj2 : G.Adj (x', z.castSucc) (y', z.castSucc) :=
          gridAdj_horiz k (Or.inr hstep2) fun j hj ↦ by
            by_cases hjk' : j = k'
            · subst hjk'; simp [x', y']
            · simp [x', y', Function.update_of_ne hjk', φ, hc, Function.update_of_ne hj]
        have hφk' : φ x k' = x k' := by simp [φ, hc, Function.update_of_ne hkk']
        have hadj3 : G.Adj (y', z.castSucc) (φ x, z.castSucc) :=
          gridAdj_horiz k' (by
            have := rowPartner_adj hm c hc
            simpa [y', hφk'] using this.symm) fun j hj ↦
              Function.update_of_ne hj _ _
        SimpleGraph.Walk.cons hadj1
          (SimpleGraph.Walk.cons hadj2
            (SimpleGraph.Walk.cons hadj3
              (SimpleGraph.Walk.cons (gridAdj_vert (φ x) (Or.inl rfl)) SimpleGraph.Walk.nil)))
      else
        have hfix : φ x = x := by
          simp only [φ, Equiv.coe_fn_mk, hc, ↓reduceIte, roundPerm_apply_fixed _ hact hprev,
            Function.update_eq_self]
        SimpleGraph.Walk.cons
          (show G.Adj (x, z.castSucc) (φ x, z.succ) by rw [hfix]; exact gridAdj_vert x (Or.inl rfl))
          SimpleGraph.Walk.nil
    else
      have hfix : φ x = x := by simp [φ, hc]
      SimpleGraph.Walk.cons
        (show G.Adj (x, z.castSucc) (φ x, z.succ) by rw [hfix]; exact gridAdj_vert x (Or.inl rfl))
        SimpleGraph.Walk.nil
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x; dsimp only [w]; split_ifs <;> simp
  · intro x e he
    dsimp only [w] at he
    split_ifs at he with hc hact hprev
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨x, φ x, rfl⟩
      · exact Or.inr rfl
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr rfl
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      have hfix : φ x = x := by
        simp only [φ, Equiv.coe_fn_mk, hc, ↓reduceIte, roundPerm_apply_fixed _ hact hprev,
          Function.update_eq_self]
      rw [hfix] at he ⊢; exact Or.inr he
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      have hfix : φ x = x := by simp [φ, hc]
      rw [hfix] at he ⊢; exact Or.inr he
  · -- Edge disjointness across `x₁ ≠ x₂`!
    -- Classify every edge `e ∈ (w x).edges` by its horizontal type and prove `x` is uniquely
    -- determined by `e`!
    suffices huniq : ∀ x₁ x₂ : Fin d → Fin m, ∀ e,
        e ∈ (w x₁).edges → e ∈ (w x₂).edges → x₁ = x₂ by
      intro x₁ x₂ hne e ⟨h1, h2⟩; exact hne (huniq x₁ x₂ e h1 h2)
    -- Helper: recover `(r_act, base_others, tag)` from any horizontal edge!
    have hnot_horiz_vert : ∀ u v a : Fin d → Fin m,
        s((u, z.castSucc), (v, z.castSucc)) ≠ s((a, z.castSucc), (a, z.succ)) := by
      intro u v a heq
      have hmem : (a, z.succ) ∈ s((u, z.castSucc), (v, z.castSucc)) :=
        heq ▸ Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hmem with h1 | h2
      · have := congrArg (fun p : GridVertex d m H ↦ p.2.val) h1; simp at this
      · have := congrArg (fun p : GridVertex d m H ↦ p.2.val) h2; simp at this
    -- For every `x`, characterize the horizontal edges in `(w x).edges`!
    -- Each horizontal edge `s((u, z), (v, z))` has:
    -- • Case A (`hact`): `inRowClass m c (u k') = true ∧ inRowClass m c (v k') = true`, and
    --   `{u, v} = {x, φ x}` with `x k < φ x k`, so `x = argmin_k {u, v}`!
    -- • Case B1 (`hprev`, edge 1): `u k' = x k'` (active), `v k' = partner (x k')` (inactive),
    --   and `u = x`, so `x` is the UNIQUE endpoint with `inRowClass = true`!
    -- • Case B2 (`hprev`, edge 2): `inRowClass m c (u k') = false ∧ inRowClass m c (v k') = false`,
    --   and `{u, v} = {x', y'}` with `y' k < x' k`, so `x' = argmax_k {u, v}`, recovering `x` via
    --   injectivity of `rowPartner`!
    -- • Case B3 (`hprev`, edge 3): `u k' = partner (x k')` (inactive), `v k' = x k'` (active),
    --   and `v = φ x`, so `φ x` is the unique active endpoint, and `x = φ⁻¹ (φ x)`!
    -- Wait: can Case B1 of `x₁` equal Case B3 of `x₂`?!
    -- In Case B1 of `x₁`, the active endpoint is `x₁` (which satisfies `hprev`, so
    -- `R.act (x₁ k - 1) = true`, hence `R.act (x₁ k) = false`!).
    -- In Case B3 of `x₂`, the active endpoint is `φ x₂` (which has `(φ x₂) k = x₂ k - 1`, so
    -- `R.act ((φ x₂) k) = true`!!).
    -- THEY HAVE OPPOSITE `R.act` AT THE ACTIVE ENDPOINT, SO CASE B1 AND CASE B3 CAN NEVER COLLIDE!
    -- Classify `e` into 5 disjoint signatures that uniquely recover `x`.
    have htag : ∀ x : Fin d → Fin m, ∀ e ∈ (w x).edges,
        (e = s((φ x, z.castSucc), (φ x, z.succ))) ∨
        (∃ a b : Fin d → Fin m, e = s((a, z.castSucc), (b, z.castSucc)) ∧
          inRowClass m c (a k') = true ∧ inRowClass m c (b k') = true ∧
          (a k).val + 1 = (b k).val ∧ a = x) ∨
        (∃ a b : Fin d → Fin m, e = s((a, z.castSucc), (b, z.castSucc)) ∧
          inRowClass m c (a k') = false ∧ inRowClass m c (b k') = false ∧
          (a k).val + 1 = (b k).val ∧ b = Function.update x k' (rowPartner m hm c (x k')) ∧
          inRowClass m c (x k') = true) ∨
        (∃ a b : Fin d → Fin m, e = s((a, z.castSucc), (b, z.castSucc)) ∧
          inRowClass m c (a k') = true ∧ inRowClass m c (b k') = false ∧
          (R a).act (a k) = false ∧ a = x) ∨
        (∃ a b : Fin d → Fin m, e = s((a, z.castSucc), (b, z.castSucc)) ∧
          inRowClass m c (a k') = true ∧ inRowClass m c (b k') = false ∧
          (R a).act (a k) = true ∧ a = φ x) := by
      intro x e he
      dsimp only [w] at he
      split_ifs at he with hc hact hprev
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · right; left
          refine ⟨x, φ x, rfl, hc, ?_, ?_, rfl⟩
          · simp [φ, hc, Function.update_of_ne hkk']
          · simp [φ, hc, roundPerm_apply_of_act _ hact]
        · exact Or.inl rfl
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        have hp_false : inRowClass m c (rowPartner m hm c (x k')) = false :=
          inRowClass_partner_false hm c hc
        rcases he with rfl | rfl | rfl | rfl
        · right; right; right; left
          refine ⟨x, Function.update x k' (rowPartner m hm c (x k')), rfl, hc, ?_, ?_, rfl⟩
          · simp [hp_false]
          · exact Bool.eq_false_iff.mpr hact
        · right; right; left
          refine ⟨Function.update (φ x) k' (rowPartner m hm c (x k')),
            Function.update x k' (rowPartner m hm c (x k')), Sym2.eq_swap, ?_, ?_, ?_, rfl, hc⟩
          · simp [hp_false]
          · simp [hp_false]
          · have hk_ne : k ≠ k' := hkk'.symm
            simp only [Function.update_of_ne hk_ne, φ, Equiv.coe_fn_mk, hc, ↓reduceIte,
              Function.update_self, roundPerm_apply_of_pred_act _ hprev.1 hprev.2]
            omega
        · right; right; right; right
          refine ⟨φ x, Function.update (φ x) k' (rowPartner m hm c (x k')), Sym2.eq_swap, ?_, ?_,
            ?_, rfl⟩
          · simp [φ, hc, Function.update_of_ne hkk']
          · simp [hp_false]
          · have hReq : R (φ x) = R x := hR_line _ _ fun j hj ↦ by
              simp [φ, hc, Function.update_of_ne hj]
            rw [hReq]
            simp only [φ, Equiv.coe_fn_mk, hc, ↓reduceIte, Function.update_self,
              roundPerm_apply_of_pred_act _ hprev.1 hprev.2]
            exact hprev.2
        · exact Or.inl rfl
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        have hfix : φ x = x := by
          simp only [φ, Equiv.coe_fn_mk, hc, ↓reduceIte, roundPerm_apply_fixed _ hact hprev,
            Function.update_eq_self]
        rw [hfix] at he ⊢; exact Or.inl he
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        have hfix : φ x = x := by simp [φ, hc]
        rw [hfix] at he ⊢; exact Or.inl he
    -- Helper: extract endpoints from `s((a₁, z), (b₁, z)) = s((a₂, z), (b₂, z))`.
    have hsym2_eq : ∀ a₁ b₁ a₂ b₂ : Fin d → Fin m,
        s((a₁, z.castSucc), (b₁, z.castSucc)) = s((a₂, z.castSucc), (b₂, z.castSucc)) →
        (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
      intro a₁ b₁ a₂ b₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
      · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
    intro x₁ x₂ e h1 h2
    rcases htag x₁ e h1 with hv1 | ⟨a₁, b₁, he1, ha1, hb1, hk1, hx1⟩ |
        ⟨a₁, b₁, he1, ha1, hb1, hk1, hb1x, hx1c⟩ |
        ⟨a₁, b₁, he1, ha1, hb1, hact1, hx1⟩ | ⟨a₁, b₁, he1, ha1, hb1, hact1, hx1⟩ <;>
      rcases htag x₂ e h2 with hv2 | ⟨a₂, b₂, he2, ha2, hb2, hk2, hx2⟩ |
        ⟨a₂, b₂, he2, ha2, hb2, hk2, hb2x, hx2c⟩ |
        ⟨a₂, b₂, he2, ha2, hb2, hact2, hx2⟩ | ⟨a₂, b₂, he2, ha2, hb2, hact2, hx2⟩
    -- Vertical vs Vertical:
    · have heq := hv1.symm.trans hv2
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact φ.injective (congrArg Prod.fst h)
      · exfalso; have := congrArg (fun p : GridVertex d m H ↦ p.2.val) h; simp at this
    -- Vertical vs Horizontal (4 cases):
    · exact (hnot_horiz_vert _ _ _ (he2.symm.trans hv1)).elim
    · exact (hnot_horiz_vert _ _ _ (he2.symm.trans hv1)).elim
    · exact (hnot_horiz_vert _ _ _ (he2.symm.trans hv1)).elim
    · exact (hnot_horiz_vert _ _ _ (he2.symm.trans hv1)).elim
    -- Horizontal vs Vertical (4 cases):
    · exact (hnot_horiz_vert _ _ _ (he1.symm.trans hv2)).elim
    -- Case A vs Case A:
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx1.symm.trans hx2
      · omega
    -- Case A vs Case B2, B1, B3 (all mismatched `inRowClass`!):
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (Bool.false_ne_true (ha2.symm.trans ha1)).elim
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact (Bool.false_ne_true (hb2.symm.trans hb1)).elim
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact (Bool.false_ne_true (hb2.symm.trans hb1)).elim
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim
    -- Case B2 vs Vertical, A:
    · exact (hnot_horiz_vert _ _ _ (he1.symm.trans hv2)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (Bool.false_ne_true (ha1.symm.trans ha2)).elim
      · exact (Bool.false_ne_true (ha1.symm.trans hb2)).elim
    -- Case B2 vs Case B2:
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hupd_eq := hb1x.symm.trans hb2x
        have hr_eq : rowPartner m hm c (x₁ k') = rowPartner m hm c (x₂ k') := by
          have := congrFun hupd_eq k'; simpa using this
        have hk'_eq : x₁ k' = x₂ k' := rowPartner_injOn hm c hx1c hx2c hr_eq
        funext j
        by_cases hjk' : j = k'
        · subst hjk'; exact hk'_eq
        · have := congrFun hupd_eq j; simpa [Function.update_of_ne hjk'] using this
      · omega
    -- Case B2 vs Case B1, B3:
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact (Bool.false_ne_true (ha1.symm.trans ha2)).elim
      · exact (Bool.false_ne_true (hb1.symm.trans ha2)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact (Bool.false_ne_true (ha1.symm.trans ha2)).elim
      · exact (Bool.false_ne_true (hb1.symm.trans ha2)).elim
    -- Case B1 vs Vertical, A, B2:
    · exact (hnot_horiz_vert _ _ _ (he1.symm.trans hv2)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (Bool.false_ne_true (hb1.symm.trans hb2)).elim
      · exact (Bool.false_ne_true (hb1.symm.trans ha2)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (Bool.false_ne_true (ha2.symm.trans ha1)).elim
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim
    -- Case B1 vs Case B1:
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hx1.symm.trans hx2
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim
    -- Case B1 vs Case B3 (contradicts `hact1` vs `hact2`!):
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (Bool.false_ne_true (hact1.symm.trans hact2)).elim
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim
    -- Case B3 vs Vertical, A, B2, B1:
    · exact (hnot_horiz_vert _ _ _ (he1.symm.trans hv2)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (Bool.false_ne_true (hb1.symm.trans hb2)).elim
      · exact (Bool.false_ne_true (hb1.symm.trans ha2)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (Bool.false_ne_true (ha2.symm.trans ha1)).elim
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (Bool.false_ne_true (hact2.symm.trans hact1)).elim
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim
    -- Case B3 vs Case B3:
    · rcases hsym2_eq _ _ _ _ (he1.symm.trans he2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact φ.injective (hx1.symm.trans hx2)
      · exact (Bool.false_ne_true (hb2.symm.trans ha1)).elim

/-- Compose `H` consecutive single-layer edge-disjoint routing steps into full walks from layer `0`
to layer `H`. -/
private lemma compose_layers {d m : ℕ} :
    ∀ (H : ℕ) (stepPerm : Fin H → Equiv.Perm (Fin d → Fin m))
      (stepWalk : ∀ (z : Fin H) (x : Fin d → Fin m),
        (gridGraph d m H).Walk (x, z.castSucc) (stepPerm z x, z.succ)),
      (∀ z x, (stepWalk z x).length ≤ 4) →
      (∀ z x e, e ∈ (stepWalk z x).edges →
        (∃ u v : Fin d → Fin m, e = s((u, z.castSucc), (v, z.castSucc))) ∨
        e = s((stepPerm z x, z.castSucc), (stepPerm z x, z.succ))) →
      (∀ z x₁ x₂, x₁ ≠ x₂ → ∀ e, ¬ (e ∈ (stepWalk z x₁).edges ∧ e ∈ (stepWalk z x₂).edges)) →
      let totalPerm : Equiv.Perm (Fin d → Fin m) :=
        (List.ofFn stepPerm).foldl (fun acc p ↦ p * acc) 1
      ∃ W : ∀ x : Fin d → Fin m, (gridGraph d m H).Walk (x, 0) (totalPerm x, Fin.last H),
        (∀ x, (W x).length ≤ 4 * H) ∧
        (∀ x₁ x₂, x₁ ≠ x₂ → ∀ e, ¬ (e ∈ (W x₁).edges ∧ e ∈ (W x₂).edges)) := by
  intro H stepPerm stepWalk hlen hedge hdisj
  let prefixPerm : ∀ h : ℕ, h ≤ H → Equiv.Perm (Fin d → Fin m) := fun h hh ↦
    (List.ofFn fun i : Fin h ↦ stepPerm ⟨i.val, by omega⟩).foldl (fun acc p ↦ p * acc) 1
  -- Build walks up to height `h ≤ H` by induction on `h`.
  have hbuild : ∀ (h : ℕ) (hh : h ≤ H),
      ∃ W : ∀ x : Fin d → Fin m, (gridGraph d m H).Walk (x, 0) (prefixPerm h hh x, ⟨h, by omega⟩),
        (∀ x, (W x).length ≤ 4 * h) ∧
        (∀ x e, e ∈ (W x).edges →
          ∃ z : Fin h,
            (∃ u v : Fin d → Fin m, e = s((u, ⟨z.val, by omega⟩), (v, ⟨z.val, by omega⟩))) ∨
            (∃ u : Fin d → Fin m, e = s((u, ⟨z.val, by omega⟩), (u, ⟨z.val + 1, by omega⟩)))) ∧
        (∀ x₁ x₂, x₁ ≠ x₂ → ∀ e, ¬ (e ∈ (W x₁).edges ∧ e ∈ (W x₂).edges)) := by
    intro h
    induction h with
    | zero =>
      intro _
      refine ⟨fun _ ↦ SimpleGraph.Walk.nil, fun _ ↦ Nat.zero_le _,
        fun _ _ he ↦ (List.not_mem_nil he).elim,
        fun _ _ _ _ ⟨h1, _⟩ ↦ List.not_mem_nil h1⟩
    | succ h ih =>
      intro hh
      obtain ⟨W, hWlen, hWedge, hWdisj⟩ := ih (by omega)
      let zh : Fin H := ⟨h, by omega⟩
      have hpref_succ : prefixPerm (h + 1) hh = stepPerm zh * prefixPerm h (by omega) := by
        dsimp only [prefixPerm]
        have hlist : (List.ofFn fun i : Fin (h + 1) ↦ stepPerm ⟨i.val, by omega⟩) =
            (List.ofFn fun i : Fin h ↦ stepPerm ⟨i.val, by omega⟩) ++ [stepPerm zh] := by
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp only [List.length_ofFn] at hk1
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
            by_cases hkh : k < h
            · simp [hkh]
            · have hke : k = h := by omega
              subst hke; simp [zh]
        rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let W' : ∀ x : Fin d → Fin m,
          (gridGraph d m H).Walk (x, 0) (prefixPerm (h + 1) hh x, ⟨h + 1, by omega⟩) :=
        fun x ↦
          ((W x).append (stepWalk zh (prefixPerm h (by omega) x))).copy rfl
            (Prod.ext (by rw [hpref_succ]; rfl) (Fin.ext rfl))
      refine ⟨W', ?_, ?_, ?_⟩
      · intro x
        simp only [W', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append]
        have := hWlen x
        have := hlen zh (prefixPerm h (by omega) x)
        omega
      · intro x e he
        simp only [W', SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append,
          List.mem_append] at he
        rcases he with h1 | h2
        · obtain ⟨z, hz⟩ := hWedge x e h1
          exact ⟨z.castSucc, hz⟩
        · refine ⟨⟨h, Nat.lt_succ_self h⟩, ?_⟩
          rcases hedge zh (prefixPerm h (by omega) x) e h2 with ⟨u, v, rfl⟩ | rfl
          · exact Or.inl ⟨u, v, rfl⟩
          · exact Or.inr ⟨_, rfl⟩
      · intro x₁ x₂ hne e ⟨h1, h2⟩
        simp only [W', SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append,
          List.mem_append] at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact hWdisj x₁ x₂ hne e ⟨h1a, h2a⟩
        · -- Layer `< h` edge cannot equal layer `h` edge!
          obtain ⟨z, hz⟩ := hWedge x₁ e h1a
          have hcontra : ∀ (u v a b : Fin d → Fin m) (z₁ z₂ z₃ z₄ : Fin (H + 1)),
              s((u, z₁), (v, z₂)) = s((a, z₃), (b, z₄)) →
              (z₁ = z₃ ∧ z₂ = z₄) ∨ (z₁ = z₄ ∧ z₂ = z₃) := by
            intro u v a b z₁ z₂ z₃ z₄ heq
            rcases Sym2.eq_iff.mp heq with ⟨p1, p2⟩ | ⟨p1, p2⟩
            · exact Or.inl ⟨congrArg Prod.snd p1, congrArg Prod.snd p2⟩
            · exact Or.inr ⟨congrArg Prod.snd p1, congrArg Prod.snd p2⟩
          rcases hz with ⟨u, v, he1⟩ | ⟨u, he1⟩ <;>
            rcases hedge zh (prefixPerm h (by omega) x₂) e h2b with ⟨a, b, he2⟩ | he2
          · rcases hcontra _ _ _ _ _ _ _ _ (he1.symm.trans he2) with ⟨p, _⟩ | ⟨p, _⟩ <;>
              (have := congrArg Fin.val p; simp [zh] at this; omega)
          · rcases hcontra _ _ _ _ _ _ _ _ (he1.symm.trans he2) with ⟨p, _⟩ | ⟨p, _⟩ <;>
              (have := congrArg Fin.val p; simp [zh] at this; omega)
          · rcases hcontra _ _ _ _ _ _ _ _ (he1.symm.trans he2) with ⟨p, _⟩ | ⟨p, _⟩ <;>
              (have := congrArg Fin.val p; simp [zh] at this; omega)
          · rcases hcontra _ _ _ _ _ _ _ _ (he1.symm.trans he2) with ⟨p, _⟩ | ⟨p, _⟩ <;>
              (have := congrArg Fin.val p; simp [zh] at this; omega)
        · obtain ⟨z, hz⟩ := hWedge x₂ e h2a
          have hcontra : ∀ (u v a b : Fin d → Fin m) (z₁ z₂ z₃ z₄ : Fin (H + 1)),
              s((u, z₁), (v, z₂)) = s((a, z₃), (b, z₄)) →
              (z₁ = z₃ ∧ z₂ = z₄) ∨ (z₁ = z₄ ∧ z₂ = z₃) := by
            intro u v a b z₁ z₂ z₃ z₄ heq
            rcases Sym2.eq_iff.mp heq with ⟨p1, p2⟩ | ⟨p1, p2⟩
            · exact Or.inl ⟨congrArg Prod.snd p1, congrArg Prod.snd p2⟩
            · exact Or.inr ⟨congrArg Prod.snd p1, congrArg Prod.snd p2⟩
          rcases hz with ⟨u, v, he2⟩ | ⟨u, he2⟩ <;>
            rcases hedge zh (prefixPerm h (by omega) x₁) e h1b with ⟨a, b, he1⟩ | he1
          · rcases hcontra _ _ _ _ _ _ _ _ (he2.symm.trans he1) with ⟨p, _⟩ | ⟨p, _⟩ <;>
              (have := congrArg Fin.val p; simp [zh] at this; omega)
          · rcases hcontra _ _ _ _ _ _ _ _ (he2.symm.trans he1) with ⟨p, _⟩ | ⟨p, _⟩ <;>
              (have := congrArg Fin.val p; simp [zh] at this; omega)
          · rcases hcontra _ _ _ _ _ _ _ _ (he2.symm.trans he1) with ⟨p, _⟩ | ⟨p, _⟩ <;>
              (have := congrArg Fin.val p; simp [zh] at this; omega)
          · rcases hcontra _ _ _ _ _ _ _ _ (he2.symm.trans he1) with ⟨p, _⟩ | ⟨p, _⟩ <;>
              (have := congrArg Fin.val p; simp [zh] at this; omega)
        · exact hdisj zh (prefixPerm h (by omega) x₁) (prefixPerm h (by omega) x₂)
            (fun heq ↦ hne ((prefixPerm h (by omega)).injective heq)) e ⟨h1b, h2b⟩
  obtain ⟨W, hWlen, _, hWdisj⟩ := hbuild H le_rfl
  exact ⟨fun x ↦ (W x).copy rfl (Prod.ext rfl (Fin.ext rfl)), hWlen, hWdisj⟩

/-- **Lemma `lem:Ddimrouting`** (`main.tex`:618–620, citing Thompson 1977; sharp statement for all
$D \ge 3$): for any dimension $D \ge 3$, side length $m \ge 1$, and any two injective terminal
assignments `q s : Fin l → (Fin (D - 1) → Fin m)`, there exist `l` pairwise edge-disjoint walks in
the $D$-dimensional hypercubic grid `gridGraph (D - 1) m (thompsonConst D * m)` from `(q i, 0)` to
`(s i, Fin.last _)` of length at most `4 * thompsonConst D * m`. -/
theorem exists_edgeDisjoint_grid_routing (D m l : ℕ) (hD : 3 ≤ D) (hm : 1 ≤ m)
    (q s : Fin l → (Fin (D - 1) → Fin m))
    (hq : Function.Injective q) (hs : Function.Injective s) :
    let H := thompsonConst D * m
    ∃ w : ∀ i : Fin l, (gridGraph (D - 1) m H).Walk (q i, 0) (s i, Fin.last H),
      (∀ i, (w i).length ≤ 4 * H) ∧
      (∀ i j : Fin l, i ≠ j → ∀ e, ¬ (e ∈ (w i).edges ∧ e ∈ (w j).edges)) := by
  intro H
  let d := D - 1
  have hd2 : 2 ≤ d := by omega
  have hH_eq : H = (2 * d - 1) * (3 * m) := by
    have h1 : 2 * D - 3 = 2 * d - 1 := by omega
    dsimp only [H, thompsonConst]; rw [h1]; ring
  obtain ⟨π, hπ⟩ := exists_perm_extending q s hq hs
  -- Handle `m = 1` directly: `Fin d → Fin 1` is a subsingleton, so straight vertical walks work.
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hqs : ∀ i : Fin l, q i = s i := fun i ↦ Subsingleton.elim _ _
    let vertWalk : ∀ (h : ℕ) (hh : h ≤ H) (x : Fin d → Fin 1),
        (gridGraph d 1 H).Walk (x, 0) (x, ⟨h, by omega⟩) := by
      intro h
      induction h with
      | zero => intro _ x; exact SimpleGraph.Walk.nil
      | succ h ih =>
        intro hh x
        exact (ih (by omega) x).append
          (SimpleGraph.Walk.cons (gridAdj_vert x (Or.inl rfl)) SimpleGraph.Walk.nil)
    have hvw_len : ∀ (h : ℕ) (hh : h ≤ H) (x : Fin d → Fin 1), (vertWalk h hh x).length = h := by
      intro h
      induction h with
      | zero => intro _ _; rfl
      | succ h ih => intro hh x; simp [vertWalk, ih (by omega) x]
    refine ⟨fun i ↦ (vertWalk H le_rfl (q i)).copy rfl (Prod.ext (hqs i) (Fin.ext rfl)), ?_, ?_⟩
    · intro i; rw [SimpleGraph.Walk.length_copy, hvw_len]; omega
    · intro i j hne; exfalso; exact hne (hq (Subsingleton.elim _ _))
  · -- `m ≥ 2`: factor `π` into `2 * d - 1` coordinate phases via `exists_coordPhase_decomp`,
    -- each realized by `3 * m` parallel adjacent-swap layers via `exists_oddEven_decomp`!
    obtain ⟨phases, hphases_ax, hphases_fold⟩ := exists_coordPhase_decomp d (by omega) m π
    -- For each phase `p : Fin (2 * d - 1)`, decompose every 1D line along axis `k_p` into `m`
    -- odd-even rounds!
    let axisOf (p : Fin (2 * d - 1)) : Fin d :=
      (phaseAxis d (by omega)).get (p.cast (length_phaseAxis d (by omega)).symm)
    let helperOf (k : Fin d) : Fin d :=
      if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hhelper_ne : ∀ k : Fin d, helperOf k ≠ k := by
      intro k; dsimp only [helperOf]
      split_ifs with h0
      · intro heq; have := congrArg Fin.val heq; simp [h0] at this
      · intro heq; have := congrArg Fin.val heq; exact h0 this.symm
    -- Extract the 1D permutation along `k = axisOf p` on the fiber of `x : Fin d → Fin m`.
    have hline_bij : ∀ (p : Fin (2 * d - 1)) (x : Fin d → Fin m),
        Function.Bijective
          (fun a : Fin m ↦ phases p (Function.update x (axisOf p) a) (axisOf p)) := by
      intro p x
      refine Finite.injective_iff_bijective.mp fun a₁ a₂ h ↦ ?_
      have hfull : phases p (Function.update x (axisOf p) a₁) =
          phases p (Function.update x (axisOf p) a₂) := by
        funext j
        by_cases hjk : j = axisOf p
        · subst hjk; exact h
        · rw [isCoordPhase_iff.mp (hphases_ax p) _ j hjk,
            isCoordPhase_iff.mp (hphases_ax p) _ j hjk,
            Function.update_of_ne hjk, Function.update_of_ne hjk]
      have hupd := (phases p).injective hfull
      have := congrFun hupd (axisOf p)
      simpa using this
    let linePerm (p : Fin (2 * d - 1)) (x : Fin d → Fin m) : Equiv.Perm (Fin m) :=
      Equiv.ofBijective _ (hline_bij p x)
    have hlinePerm_eq : ∀ (p : Fin (2 * d - 1)) (x y : Fin d → Fin m),
        (∀ j : Fin d, j ≠ axisOf p → x j = y j) → linePerm p x = linePerm p y := by
      intro p x y hoth
      ext a
      change (phases p (Function.update x (axisOf p) a) (axisOf p)).val =
        (phases p (Function.update y (axisOf p) a) (axisOf p)).val
      have hupd : Function.update x (axisOf p) a = Function.update y (axisOf p) a := by
        funext j; by_cases hjk : j = axisOf p
        · subst hjk; simp
        · simp [Function.update_of_ne hjk, hoth j hjk]
      rw [hupd]
    let lineRounds (p : Fin (2 * d - 1)) (x : Fin d → Fin m) :
        ∀ t : Fin m, ParityRound m t.val :=
      (exists_oddEven_decomp m (linePerm p x)).choose
    have hlineRounds_spec : ∀ p x,
        (List.ofFn fun t : Fin m ↦ roundPerm (lineRounds p x t)).foldl
          (fun acc r ↦ r * acc) 1 = linePerm p x :=
      fun p x ↦ (exists_oddEven_decomp m (linePerm p x)).choose_spec
    -- Index the `H = (2 * d - 1) * (3 * m)` layers as `(p, c, t)` where:
    -- `p = z / (3 * m)`, `c = (z % (3 * m)) / m`, `t = z % m`!
    let layerP (z : Fin H) : Fin (2 * d - 1) := ⟨z.val / (3 * m), by
      have hz : z.val < (2 * d - 1) * (3 * m) := hH_eq ▸ z.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
    let layerC (z : Fin H) : Fin 3 := ⟨(z.val % (3 * m)) / m, by
      have hlt : z.val % (3 * m) < 3 * m := Nat.mod_lt _ (by omega)
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
    let layerT (z : Fin H) : Fin m := ⟨z.val % m, Nat.mod_lt _ (by omega)⟩
    -- Build the layer permutation and single-layer edge-disjoint walks for every `z : Fin H`!
    let layerR (z : Fin H) (x : Fin d → Fin m) : ParityRound m (layerT z).val :=
      lineRounds (layerP z) x (layerT z)
    have hlayerR_line : ∀ (z : Fin H) (x y : Fin d → Fin m),
        (∀ j : Fin d, j ≠ axisOf (layerP z) → x j = y j) → layerR z x = layerR z y := by
      intro z x y hoth
      dsimp only [layerR]
      rw [show lineRounds (layerP z) x = lineRounds (layerP z) y by
        dsimp only [lineRounds]; rw [hlinePerm_eq (layerP z) x y hoth]]
    let layerData (z : Fin H) :=
      exists_layer_walks (H := H) hm2 (axisOf (layerP z)) (helperOf (axisOf (layerP z)))
        (hhelper_ne _) (layerC z) (layerT z).val z (layerR z) (hlayerR_line z)
    let stepPerm (z : Fin H) : Equiv.Perm (Fin d → Fin m) :=
      { toFun := fun x ↦
          if inRowClass m (layerC z) (x (helperOf (axisOf (layerP z)))) = true then
            Function.update x (axisOf (layerP z))
              (roundPerm (layerR z x) (x (axisOf (layerP z))))
          else x
        invFun := fun x ↦
          if inRowClass m (layerC z) (x (helperOf (axisOf (layerP z)))) = true then
            Function.update x (axisOf (layerP z))
              (roundPerm (layerR z x) (x (axisOf (layerP z))))
          else x
        left_inv := fun x ↦ by
          by_cases hc : inRowClass m (layerC z) (x (helperOf (axisOf (layerP z)))) = true
          · simp only [hc, ↓reduceIte]
            have hupd_k' : Function.update x (axisOf (layerP z))
                (roundPerm (layerR z x) (x (axisOf (layerP z)))) (helperOf (axisOf (layerP z))) =
                x (helperOf (axisOf (layerP z))) :=
              Function.update_of_ne (hhelper_ne _) _ _
            have hR_eq : layerR z (Function.update x (axisOf (layerP z))
                (roundPerm (layerR z x) (x (axisOf (layerP z))))) = layerR z x :=
              hlayerR_line z _ _ fun j hj ↦ Function.update_of_ne hj _ _
            simp only [hupd_k', hc, ↓reduceIte, hR_eq, Function.update_self, Function.update_idem]
            rw [roundPerm_self_apply, Function.update_eq_self]
          · simp [hc]
        right_inv := fun x ↦ by
          by_cases hc : inRowClass m (layerC z) (x (helperOf (axisOf (layerP z)))) = true
          · simp only [hc, ↓reduceIte]
            have hupd_k' : Function.update x (axisOf (layerP z))
                (roundPerm (layerR z x) (x (axisOf (layerP z)))) (helperOf (axisOf (layerP z))) =
                x (helperOf (axisOf (layerP z))) :=
              Function.update_of_ne (hhelper_ne _) _ _
            have hR_eq : layerR z (Function.update x (axisOf (layerP z))
                (roundPerm (layerR z x) (x (axisOf (layerP z))))) = layerR z x :=
              hlayerR_line z _ _ fun j hj ↦ Function.update_of_ne hj _ _
            simp only [hupd_k', hc, ↓reduceIte, hR_eq, Function.update_self, Function.update_idem]
            rw [roundPerm_self_apply, Function.update_eq_self]
          · simp [hc] }
    let stepWalk (z : Fin H) : ∀ x : Fin d → Fin m,
        (gridGraph d m H).Walk (x, z.castSucc) (stepPerm z x, z.succ) :=
      (layerData z).choose
    have hstepSpec : ∀ z,
        (∀ x, (stepWalk z x).length ≤ 4) ∧
        (∀ x e, e ∈ (stepWalk z x).edges →
          (∃ u v : Fin d → Fin m, e = s((u, z.castSucc), (v, z.castSucc))) ∨
          e = s((stepPerm z x, z.castSucc), (stepPerm z x, z.succ))) ∧
        (∀ x₁ x₂, x₁ ≠ x₂ → ∀ e, ¬ (e ∈ (stepWalk z x₁).edges ∧ e ∈ (stepWalk z x₂).edges)) :=
      fun z ↦ (layerData z).choose_spec
    obtain ⟨W, hWlen, hWdisj⟩ := compose_layers H stepPerm stepWalk
      (fun z ↦ (hstepSpec z).1) (fun z ↦ (hstepSpec z).2.1) (fun z ↦ (hstepSpec z).2.2)
    -- Show the composed permutation `(List.ofFn stepPerm).foldl ... 1` equals `π`.
    have htotal_eq : (List.ofFn stepPerm).foldl (fun acc p ↦ p * acc) 1 = π := by
      -- First prove: for each phase `p : Fin (2 * d - 1)`, the `3 * m` layers in block `p` compose
      -- to `phases p`!
      have hblock : ∀ p : Fin (2 * d - 1),
          (List.ofFn fun u : Fin (3 * m) ↦
            stepPerm ⟨p.val * (3 * m) + u.val, by
              rw [hH_eq]; have := p.isLt; have := u.isLt; nlinarith⟩).foldl
            (fun acc r ↦ r * acc) 1 = phases p := by
        intro p
        -- Split `Fin (3 * m)` into `3` color blocks of length `m`!
        have hcolor : ∀ (c : Fin 3) (x : Fin d → Fin m),
            ((List.ofFn fun t : Fin m ↦
              stepPerm ⟨p.val * (3 * m) + (c.val * m + t.val), by
                rw [hH_eq]; have := p.isLt; have := c.isLt; have := t.isLt; nlinarith⟩).foldl
              (fun acc r ↦ r * acc) (1 : Equiv.Perm (Fin d → Fin m))) x =
            if inRowClass m c (x (helperOf (axisOf p))) = true then phases p x else x := by
          intro c x
          -- Track intermediate state after `k ≤ m` rounds in color `c`!
          have hsub : ∀ (k : ℕ) (hk : k ≤ m),
              ((List.ofFn fun t : Fin k ↦
                stepPerm ⟨p.val * (3 * m) + (c.val * m + t.val), by
                  rw [hH_eq]; have := p.isLt; have := c.isLt; have := t.isLt; nlinarith⟩).foldl
                (fun acc r ↦ r * acc) (1 : Equiv.Perm (Fin d → Fin m))) x =
              if inRowClass m c (x (helperOf (axisOf p))) = true then
                Function.update x (axisOf p)
                  (((List.ofFn fun t : Fin k ↦
                    roundPerm (lineRounds p x ⟨t.val, by omega⟩)).foldl
                    (fun acc r ↦ r * acc) (1 : Equiv.Perm (Fin m))) (x (axisOf p)))
              else x := by
            intro k
            induction k with
            | zero =>
              intro _
              split_ifs <;> simp
            | succ k ihk =>
              intro hk
              let zk : Fin H := ⟨p.val * (3 * m) + (c.val * m + k), by
                rw [hH_eq]; have := p.isLt; have := c.isLt; nlinarith⟩
              have hPzk : layerP zk = p := by
                ext; dsimp only [layerP, zk]
                have hlt : c.val * m + k < 3 * m := by have := c.isLt; nlinarith
                rw [mul_comm p.val (3 * m), Nat.mul_add_div (by omega),
                  Nat.div_eq_of_lt hlt, add_zero]
              have hCzk : layerC zk = c := by
                ext; dsimp only [layerC, zk]
                have hmod : (p.val * (3 * m) + (c.val * m + k)) % (3 * m) = c.val * m + k := by
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := c.isLt; nlinarith)]
                rw [hmod, mul_comm c.val m, Nat.mul_add_div (by omega),
                  Nat.div_eq_of_lt (by omega), add_zero]
              have hTzk : layerT zk = ⟨k, by omega⟩ := by
                ext; dsimp only [layerT, zk]
                have h1 : p.val * (3 * m) + (c.val * m + k) = (p.val * 3 + c.val) * m + k := by ring
                rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              have hsplit1 :
                  (List.ofFn fun t : Fin (k + 1) ↦
                    stepPerm ⟨p.val * (3 * m) + (c.val * m + t.val), by
                      rw [hH_eq]; have := p.isLt; have := c.isLt; have := t.isLt; nlinarith⟩) =
                  (List.ofFn fun t : Fin k ↦
                    stepPerm ⟨p.val * (3 * m) + (c.val * m + t.val), by
                      rw [hH_eq]; have := p.isLt; have := c.isLt; have := t.isLt; nlinarith⟩) ++
                  [stepPerm zk] := by
                apply List.ext_getElem
                · simp
                · intro i hi1 hi2
                  simp only [List.length_ofFn] at hi1
                  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
                  by_cases hik : i < k
                  · simp [hik]
                  · have hie : i = k := by omega
                    subst hie; simp [zk]
              have hsplit2 :
                  (List.ofFn fun t : Fin (k + 1) ↦
                    roundPerm (lineRounds p x ⟨t.val, by omega⟩)) =
                  (List.ofFn fun t : Fin k ↦
                    roundPerm (lineRounds p x ⟨t.val, by omega⟩)) ++
                  [roundPerm (lineRounds p x ⟨k, by omega⟩)] := by
                apply List.ext_getElem
                · simp
                · intro i hi1 hi2
                  simp only [List.length_ofFn] at hi1
                  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
                  by_cases hik : i < k
                  · simp [hik]
                  · have hie : i = k := by omega
                    subst hie; simp
              rw [hsplit1, List.foldl_append, List.foldl_cons, List.foldl_nil,
                Equiv.Perm.mul_apply, ihk (by omega)]
              by_cases hc : inRowClass m c (x (helperOf (axisOf p))) = true
              · simp only [hc, ↓reduceIte]
                let y := Function.update x (axisOf p)
                  (((List.ofFn fun t : Fin k ↦
                    roundPerm (lineRounds p x ⟨t.val, by omega⟩)).foldl
                    (fun acc r ↦ r * acc) (1 : Equiv.Perm (Fin m))) (x (axisOf p)))
                have hy_k' : y (helperOf (axisOf p)) = x (helperOf (axisOf p)) :=
                  Function.update_of_ne (hhelper_ne _) _ _
                have hy_line : ∀ j, j ≠ axisOf p → y j = x j :=
                  fun j hj ↦ Function.update_of_ne hj _ _
                have hstep_y : stepPerm zk y =
                    Function.update y (axisOf p)
                      (roundPerm (lineRounds p x ⟨k, by omega⟩) (y (axisOf p))) := by
                  change (if inRowClass m (layerC zk) (y (helperOf (axisOf (layerP zk)))) = true
                    then Function.update y (axisOf (layerP zk))
                      (roundPerm (layerR zk y) (y (axisOf (layerP zk))))
                    else y) = _
                  rw [hPzk, hCzk, hy_k', hc]
                  simp only [↓reduceIte]
                  have hR_eq : roundPerm (layerR zk y) =
                      roundPerm (lineRounds p x ⟨k, by omega⟩) := by
                    dsimp only [layerR]
                    rw [hPzk, show lineRounds p y = lineRounds p x from by
                      dsimp only [lineRounds]; rw [hlinePerm_eq p y x hy_line]]
                    generalize hT : layerT zk = t'
                    rw [hTzk] at hT; subst hT; rfl
                  rw [hR_eq]
                rw [hstep_y, hsplit2, List.foldl_append, List.foldl_cons, List.foldl_nil]
                simp only [y, Function.update_idem, Function.update_self, Equiv.Perm.mul_apply]
              · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim,
                  ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
                change (if inRowClass m (layerC zk) (x (helperOf (axisOf (layerP zk)))) = true
                  then _ else x) = x
                rw [hPzk, hCzk, ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
          have h := hsub m le_rfl
          rw [h]
          split_ifs with hc
          · rw [hlineRounds_spec p x]
            funext j
            by_cases hjk : j = axisOf p
            · subst hjk
              simp only [Function.update_self, linePerm, Equiv.ofBijective_apply,
                Function.update_eq_self]
            · simp only [Function.update_of_ne hjk]
              exact (isCoordPhase_iff.mp (hphases_ax p) x j hjk).symm
          · rfl
        -- Combine the 3 color blocks `c = 0, 1, 2`: every `x` hits EXACTLY ONE class `c`!
        have h3 : (List.ofFn fun u : Fin (3 * m) ↦
              stepPerm ⟨p.val * (3 * m) + u.val, by
                rw [hH_eq]; have := p.isLt; have := u.isLt; nlinarith⟩) =
            (List.ofFn fun t : Fin m ↦
              stepPerm ⟨p.val * (3 * m) + (0 * m + t.val), by
                rw [hH_eq]; have := p.isLt; have := t.isLt; nlinarith⟩) ++
            (List.ofFn fun t : Fin m ↦
              stepPerm ⟨p.val * (3 * m) + (1 * m + t.val), by
                rw [hH_eq]; have := p.isLt; have := t.isLt; nlinarith⟩) ++
            (List.ofFn fun t : Fin m ↦
              stepPerm ⟨p.val * (3 * m) + (2 * m + t.val), by
                rw [hH_eq]; have := p.isLt; have := t.isLt; nlinarith⟩) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.length_ofFn] at hi1
            simp only [List.getElem_ofFn, List.getElem_append, List.length_append,
              List.length_ofFn]
            by_cases h1 : i < m
            · have h2 : i < m + m := by omega
              simp only [h2, h1, ↓reduceDIte, zero_mul, zero_add]
            · by_cases h2 : i < m + m
              · simp only [h2, h1, ↓reduceDIte, one_mul]
                congr 2; omega
              · simp only [h2, ↓reduceDIte]
                congr 2; omega
        rw [h3, List.foldl_append, List.foldl_append]
        have hfold_init : ∀ (l : List (Equiv.Perm (Fin d → Fin m)))
            (init : Equiv.Perm (Fin d → Fin m)),
            l.foldl (fun acc r ↦ r * acc) init = (l.foldl (fun acc r ↦ r * acc) 1) * init := by
          intro l
          induction l using List.reverseRecOn with
          | nil => intro _; simp
          | append_singleton l' a ihl =>
            intro init
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ihl, mul_assoc]
        rw [hfold_init _ ((List.ofFn _).foldl _ _), hfold_init _ ((List.ofFn _).foldl _ 1)]
        ext x j
        simp only [Equiv.Perm.mul_apply]
        have h0 := hcolor 0 x
        have h1 := hcolor 1
        have h2 := hcolor 2
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
        have hfix_k' : ∀ y : Fin d → Fin m,
            phases p y (helperOf (axisOf p)) = y (helperOf (axisOf p)) :=
          fun y ↦ isCoordPhase_iff.mp (hphases_ax p) y (helperOf (axisOf p)) (hhelper_ne _)
        let r := x (helperOf (axisOf p))
        by_cases hc0 : r.val % 2 = 0 ∧ r.val + 1 < m
        · have b0 : inRowClass m 0 r = true := by simp [inRowClass, hc0]
          have b1 : inRowClass m 1 r = false := by simp [inRowClass]; omega
          have b2 : inRowClass m 2 r = false := by simp [inRowClass]; omega
          rw [h0]; simp only [r, b0, ↓reduceIte]
          rw [h1, hfix_k']; simp only [r, b1, Bool.false_eq_true, ↓reduceIte]
          rw [h2, hfix_k']; simp only [r, b2, Bool.false_eq_true, ↓reduceIte]
        · by_cases hc1 : r.val % 2 = 1
          · have b0 : inRowClass m 0 r = false := by simp [inRowClass]; omega
            have b1 : inRowClass m 1 r = true := by simp [inRowClass, hc1]
            have b2 : inRowClass m 2 r = false := by simp [inRowClass]; omega
            rw [h0]; simp only [r, b0, Bool.false_eq_true, ↓reduceIte]
            rw [h1]; simp only [r, b1, ↓reduceIte]
            rw [h2, hfix_k']; simp only [r, b2, Bool.false_eq_true, ↓reduceIte]
          · have hc2 : r.val % 2 = 0 ∧ r.val + 1 = m := by have := r.isLt; omega
            have b0 : inRowClass m 0 r = false := by simp [inRowClass]; omega
            have b1 : inRowClass m 1 r = false := by simp [inRowClass]; omega
            have b2 : inRowClass m 2 r = true := by simp [inRowClass, hc2]
            rw [h0]; simp only [r, b0, Bool.false_eq_true, ↓reduceIte]
            rw [h1]; simp only [r, b1, Bool.false_eq_true, ↓reduceIte]
            rw [h2]; simp only [r, b2, ↓reduceIte]
      -- Combine the `2 * d - 1` phase blocks!
      have hphase_rec : ∀ (k : ℕ) (hk : k ≤ 2 * d - 1),
          (List.ofFn fun z : Fin (k * (3 * m)) ↦
            stepPerm ⟨z.val, by
              rw [hH_eq]; exact lt_of_lt_of_le z.isLt (Nat.mul_le_mul_right _ hk)⟩).foldl
            (fun acc r ↦ r * acc) 1 =
          (List.ofFn fun p : Fin k ↦ phases ⟨p.val, by omega⟩).foldl (fun acc r ↦ r * acc) 1 := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          let pk : Fin (2 * d - 1) := ⟨k, by omega⟩
          have hsp1 : (List.ofFn fun z : Fin ((k + 1) * (3 * m)) ↦
                stepPerm ⟨z.val, by
                  rw [hH_eq]; exact lt_of_lt_of_le z.isLt (Nat.mul_le_mul_right _ hk)⟩) =
              (List.ofFn fun z : Fin (k * (3 * m)) ↦
                stepPerm ⟨z.val, by
                  rw [hH_eq]; exact lt_of_lt_of_le z.isLt (Nat.mul_le_mul_right _ (by omega))⟩) ++
              (List.ofFn fun u : Fin (3 * m) ↦
                stepPerm ⟨pk.val * (3 * m) + u.val, by
                  rw [hH_eq]; have := pk.isLt; have := u.isLt; nlinarith⟩) := by
            apply List.ext_getElem
            · simp; ring
            · intro i hi1 hi2
              simp only [List.length_ofFn] at hi1
              simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
              by_cases hlt : i < k * (3 * m)
              · simp [hlt]
              · simp only [hlt, ↓reduceDIte]
                congr 2; dsimp [pk]; omega
          have hsp2 : (List.ofFn fun p : Fin (k + 1) ↦ phases ⟨p.val, by omega⟩) =
              (List.ofFn fun p : Fin k ↦ phases ⟨p.val, by omega⟩) ++ [phases pk] := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.length_ofFn] at hi1
              simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
              by_cases hlt : i < k
              · simp [hlt]
              · have hie : i = k := by omega
                subst hie; simp [pk]
          have hfold_init : ∀ (l : List (Equiv.Perm (Fin d → Fin m)))
              (init : Equiv.Perm (Fin d → Fin m)),
              l.foldl (fun acc r ↦ r * acc) init = (l.foldl (fun acc r ↦ r * acc) 1) * init := by
            intro l
            induction l using List.reverseRecOn with
            | nil => intro _; simp
            | append_singleton l' a ihl =>
              intro init
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
                List.foldl_append, List.foldl_cons, List.foldl_nil, ihl, mul_assoc]
          rw [hsp1, List.foldl_append, hfold_init, hblock pk, ihk (by omega),
            hsp2, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfull := hphase_rec (2 * d - 1) le_rfl
      rw [hphases_fold] at hfull
      have hlist_eq : (List.ofFn stepPerm) =
          (List.ofFn fun z : Fin ((2 * d - 1) * (3 * m)) ↦
            stepPerm ⟨z.val, by rw [hH_eq]; exact z.isLt⟩) := by
        apply List.ext_getElem
        · simp [hH_eq]
        · intro i hi1 hi2
          simp only [List.getElem_ofFn]
      rw [hlist_eq, hfull]
    refine ⟨fun i ↦ (W (q i)).copy rfl (Prod.ext (by rw [htotal_eq, hπ i]) rfl), ?_, ?_⟩
    · intro i; rw [SimpleGraph.Walk.length_copy]; exact hWlen (q i)
    · intro i j hne e ⟨h1, h2⟩
      rw [SimpleGraph.Walk.edges_copy] at h1 h2
      exact hWdisj (q i) (q j) (fun h ↦ hne (hq h)) e ⟨h1, h2⟩

end Papers.arxiv_2410_10194

end
