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

public import Papers.arxiv_2410_10194.Routing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Grid Routing: Counterexample at $D = 2$ and Sharp Half-Width Repair

This module accompanies `Routing.lean` with the two-dimensional ($D = 2$) boundary analysis of
**Lemma `lem:Ddimrouting`** (`main.tex`:618–620):

1. **Disproof of literal `lem:Ddimrouting` at $D = 2, m = 2, l = 2$**
   (`not_exists_edgeDisjoint_grid_routing_dim2_two`): a $\mathbb{Z}/2$-homology proof that for
   *every* height $H : \mathbb{N}$, there do not exist two edge-disjoint walks in
   `gridGraph 1 2 H` from `(0, 0)` to `(1, H)` and from `(1, 0)` to `(0, H)`.
2. **2D grid walk primitives** (`vertWalk1D`, `horizWalk1D`) and their length/edge/support
   characterizations, also reused by the 2D wire code construction (`LatticeWireCodes.lean`).
3. **Sharp $D = 2$ repair** (`exists_edgeDisjoint_grid_routing_dim2_half`): for $D = 2$ and any
   $l$ with $2 l \le m$, any two injections `q s : Fin l → (Fin 1 → Fin m)` admit $l$ pairwise
   edge-disjoint walks in `gridGraph 1 m (2 * l)` of length at most `2 * m + 2 * l`.

## Main definitions

* `Papers.arxiv_2410_10194.vertWalk1D`, `Papers.arxiv_2410_10194.horizWalk1D`: monotone
  vertical and horizontal walks in `gridGraph 1 m H`.

## Main results

* `Papers.arxiv_2410_10194.not_exists_edgeDisjoint_grid_routing_dim2_two`: refutation of literal
  **Lemma `lem:Ddimrouting`** at $D = 2, m = 2, l = 2$.
* `Papers.arxiv_2410_10194.exists_edgeDisjoint_grid_routing_dim2_half`: sharp $D = 2$ repair
  for $2l \le m$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 2.3
(lines 616–621); see `README.md` `## Formalization Notes`.
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2410_10194

/-! ### 1. Counterexample to literal `lem:Ddimrouting` at $D = 2, m = 2, l = 2$ -/

private def edgeParity {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (e : Sym2 V) : ZMod 2 :=
  (w.edges.count e : ZMod 2)

private lemma zmod2_add_self_r (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (zmod2_eq_zero_or_one x).resolve_left h

private lemma zmod2_add_one_eq_zero {x : ZMod 2} (h : x + 1 = 0) : x = 1 := by
  fin_cases x <;> first | rfl | exact absurd h (by decide)

private lemma zmod2_add_one_eq_one {x : ZMod 2} (h : x + 1 = 1) : x = 0 := by
  fin_cases x <;> first | rfl | exact absurd h (by decide)

private lemma sum_edgeParity_incident {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (a : V) :
    (∑ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ a ∈ e), edgeParity w e) =
      (if a = u then (1 : ZMod 2) else 0) + (if a = v then 1 else 0) := by
  induction w with
  | nil =>
    simp only [edgeParity, SimpleGraph.Walk.edges_nil, List.count_nil, Nat.cast_zero,
      Finset.sum_const_zero]
    exact (zmod2_add_self_r _).symm
  | @cons x y z hxy w' ih =>
    have hne : x ≠ y := G.ne_of_adj hxy
    have hpar : ∀ e : Sym2 V,
        edgeParity (SimpleGraph.Walk.cons hxy w') e =
          edgeParity w' e + (if e = s(x, y) then 1 else 0) := by
      intro e
      simp only [edgeParity, SimpleGraph.Walk.edges_cons, List.count_cons, Nat.cast_add]
      by_cases he : e = s(x, y)
      · subst he; simp
      · simp [he, beq_false_of_ne (Ne.symm he)]
    simp_rw [hpar]
    rw [Finset.sum_add_distrib, ih]
    have hdelta :
        (∑ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ a ∈ e),
          if e = s(x, y) then (1 : ZMod 2) else 0) =
        (if a = x then (1 : ZMod 2) else 0) + (if a = y then 1 else 0) := by
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
      by_cases hax : a = x
      · subst hax; simp [hne]
      · by_cases hay : a = y
        · subst hay; simp [hax]
        · simp [hax, hay]
    rw [hdelta]
    calc ((if a = y then (1 : ZMod 2) else 0) + (if a = z then 1 else 0)) +
            ((if a = x then 1 else 0) + (if a = y then 1 else 0))
      _ = ((if a = x then (1 : ZMod 2) else 0) + (if a = z then 1 else 0)) +
            ((if a = y then 1 else 0) + (if a = y then 1 else 0)) := by ring
      _ = (if a = x then (1 : ZMod 2) else 0) + (if a = z then 1 else 0) := by
          rw [zmod2_add_self_r, add_zero]

private lemma sum_edgeParity_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (S : Finset V) :
    (∑ e ∈ (Finset.univ.filter fun e : Sym2 V ↦
        (S.filter fun a ↦ a ∈ e).card = 1), edgeParity w e) =
      (if u ∈ S then (1 : ZMod 2) else 0) + (if v ∈ S then 1 else 0) := by
  have hsum :
      (∑ a ∈ S, ∑ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ a ∈ e), edgeParity w e) =
        (if u ∈ S then (1 : ZMod 2) else 0) + (if v ∈ S then 1 else 0) := by
    simp_rw [sum_edgeParity_incident]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [← hsum]
  have hswap :
      (∑ a ∈ S, ∑ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ a ∈ e), edgeParity w e) =
        ∑ e : Sym2 V, ((S.filter fun a ↦ a ∈ e).card : ZMod 2) * edgeParity w e := by
    calc (∑ a ∈ S, ∑ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ a ∈ e), edgeParity w e)
      _ = ∑ a ∈ S, ∑ e : Sym2 V, if a ∈ e then edgeParity w e else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_filter]
      _ = ∑ e : Sym2 V, ∑ a ∈ S, if a ∈ e then edgeParity w e else 0 := Finset.sum_comm
      _ = ∑ e : Sym2 V, ((S.filter fun a ↦ a ∈ e).card : ZMod 2) * edgeParity w e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hxy : x = y
    · subst hxy
      have h0 : edgeParity w s(x, x) = 0 := by
        have hnot : s(x, x) ∉ w.edges := fun hm ↦ by
          have hadj := SimpleGraph.Walk.edges_subset_edgeSet w hm
          exact G.loopless.irrefl x hadj
        simp [edgeParity, List.count_eq_zero.mpr hnot]
      rw [h0]; split_ifs <;> simp
    · have hsub : (S.filter fun a ↦ a ∈ s(x, y)) ⊆ {x, y} := by
        intro a ha; simp only [Finset.mem_filter, Sym2.mem_iff] at ha
        simpa [Finset.mem_insert, Finset.mem_singleton] using ha.2
      have hle : (S.filter fun a ↦ a ∈ s(x, y)).card ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      have hcases : (S.filter fun a ↦ a ∈ s(x, y)).card = 0 ∨
          (S.filter fun a ↦ a ∈ s(x, y)).card = 1 ∨
          (S.filter fun a ↦ a ∈ s(x, y)).card = 2 := by omega
      rcases hcases with hc | hc | hc
      · rw [hc]; simp
      · rw [hc]; simp
      · rw [hc]
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
        rw [h2, zero_mul]

/-- **Counterexample to literal Lemma `lem:Ddimrouting` at $D = 2, m = 2, l = 2$**
(`main.tex`:618–620): for EVERY height `H : ℕ`, there do NOT exist two edge-disjoint walks in the
2D grid `gridGraph 1 2 H` (`[2] × [H + 1]`) connecting `(0, 0) → (1, H)` and `(1, 0) → (0, H)`. -/
theorem not_exists_edgeDisjoint_grid_routing_dim2_two (H : ℕ) :
    let x0 : Fin 1 → Fin 2 := fun _ ↦ 0
    let x1 : Fin 1 → Fin 2 := fun _ ↦ 1
    ¬ ∃ (w0 : (gridGraph 1 2 H).Walk (x0, 0) (x1, Fin.last H))
        (w1 : (gridGraph 1 2 H).Walk (x1, 0) (x0, Fin.last H)),
        ∀ e : Sym2 (GridVertex 1 2 H), ¬ (e ∈ w0.edges ∧ e ∈ w1.edges) := by
  intro x0 x1 ⟨w0, w1, hdisj⟩
  have hxne : x0 ≠ x1 := fun h ↦ by
    have := congrFun h 0; simp [x0, x1] at this
  have hdisj_par : ∀ e : Sym2 (GridVertex 1 2 H),
      edgeParity w0 e = 1 → edgeParity w1 e = 0 := by
    intro e h0
    have hm0 : e ∈ w0.edges := by
      by_contra hnot
      have hc0 : w0.edges.count e = 0 := List.count_eq_zero.mpr hnot
      simp [edgeParity, hc0] at h0
    have hm1 : e ∉ w1.edges := fun hm1 ↦ hdisj e ⟨hm0, hm1⟩
    simp [edgeParity, List.count_eq_zero.mpr hm1]
  have hx_cases : ∀ x : Fin 1 → Fin 2, x = x0 ∨ x = x1 := by
    intro x
    have hx0 : x 0 = 0 ∨ x 0 = 1 := by
      have := (x 0).isLt
      rcases Nat.eq_zero_or_pos (x 0).val with h0 | hpos
      · left; exact Fin.ext h0
      · right; exact Fin.ext (by omega)
    rcases hx0 with h0 | h1
    · left; funext i; rw [Subsingleton.elim i 0]; exact h0
    · right; funext i; rw [Subsingleton.elim i 0]; exact h1
  let hEdge (z : Fin (H + 1)) : Sym2 (GridVertex 1 2 H) := s((x0, z), (x1, z))
  let v0Edge (z : Fin H) : Sym2 (GridVertex 1 2 H) := s((x0, z.castSucc), (x0, z.succ))
  let v1Edge (z : Fin H) : Sym2 (GridVertex 1 2 H) := s((x1, z.castSucc), (x1, z.succ))
  -- Incident edges of `(x0, z)` with nonzero parity in any walk of `gridGraph 1 2 H`.
  have hinc_eq : ∀ {u v : GridVertex 1 2 H} (w : (gridGraph 1 2 H).Walk u v) (z : Fin (H + 1)),
      (if (x0, z) = u then (1 : ZMod 2) else 0) + (if (x0, z) = v then 1 else 0) =
        edgeParity w (hEdge z) +
        (if hz0 : 0 < z.val then edgeParity w (v0Edge ⟨z.val - 1, by omega⟩) else 0) +
        (if hzH : z.val < H then edgeParity w (v0Edge ⟨z.val, hzH⟩) else 0) := by
    intro u v w z
    rw [← sum_edgeParity_incident w (x0, z)]
    let I : Finset (Sym2 (GridVertex 1 2 H)) :=
      {hEdge z} ∪
      (if hz0 : 0 < z.val then {v0Edge ⟨z.val - 1, by omega⟩} else ∅) ∪
      (if hzH : z.val < H then {v0Edge ⟨z.val, hzH⟩} else ∅)
    have hzero_out : ∀ e ∈ (Finset.univ.filter fun e : Sym2 (GridVertex 1 2 H) ↦ (x0, z) ∈ e),
        e ∉ I → edgeParity w e = 0 := by
      intro e he hnotI
      have hnot_w : e ∉ w.edges := by
        intro hmem
        apply hnotI
        have hadj := SimpleGraph.Walk.edges_subset_edgeSet w hmem
        have hinc : (x0, z) ∈ e := (Finset.mem_filter.mp he).2
        have hstep : ∀ a b : GridVertex 1 2 H,
            (gridGraph 1 2 H).Adj a b → a = (x0, z) → s(a, b) ∈ I := by
          intro a b hab ha
          subst ha
          rcases (gridGraph_adj_iff.trans gridAdj_iff).mp hab with ⟨hzb, _, _, _⟩ | ⟨hxb, hst⟩
          · rcases hx_cases b.1 with hb0 | hb1
            · exfalso; exact (gridGraph 1 2 H).loopless.irrefl (x0, z)
                (by convert hab using 1; exact Prod.ext hb0.symm hzb)
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              rw [Finset.mem_singleton]
              have : b = (x1, z) := Prod.ext hb1 hzb.symm
              rw [this]
          · rcases hst with hup | hdn
            · dsimp only at hup
              refine Finset.mem_union_right _ ?_
              have hzH : z.val < H := by have := b.2.isLt; omega
              simp only [hzH, ↓reduceDIte, Finset.mem_singleton]
              have hb_eq : b = (x0, (⟨z.val, hzH⟩ : Fin H).succ) :=
                Prod.ext hxb.symm (Fin.ext (by simp [hup]))
              rw [hb_eq]; rfl
            · dsimp only at hdn
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              have hz0 : 0 < z.val := by omega
              simp only [hz0, ↓reduceDIte, Finset.mem_singleton]
              have hb_eq : b = (x0, (⟨z.val - 1, by omega⟩ : Fin H).castSucc) :=
                Prod.ext hxb.symm (Fin.ext (by simp; omega))
              have hz_eq : z = (⟨z.val - 1, by omega⟩ : Fin H).succ := Fin.ext (by simp; omega)
              rw [hb_eq, Sym2.eq_swap]; congr 2
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at hadj
          rcases Sym2.mem_iff.mp hinc with ha | hb
          · exact hstep a b hadj ha.symm
          · rw [Sym2.eq_swap]; exact hstep b a hadj.symm hb.symm
      simp [edgeParity, List.count_eq_zero.mpr hnot_w]
    have hI_sub : I ⊆ Finset.univ.filter fun e : Sym2 (GridVertex 1 2 H) ↦ (x0, z) ∈ e := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [I, Finset.mem_union, Finset.mem_singleton] at he
      rcases he with (rfl | h1) | h2
      · exact Sym2.mem_mk_left _ _
      · split_ifs at h1 with hz0
        · rw [Finset.mem_singleton] at h1; rw [h1]
          have : (x0, z) = (x0, (⟨z.val - 1, by omega⟩ : Fin H).succ) :=
            Prod.ext rfl (Fin.ext (by simp; omega))
          rw [this]; exact Sym2.mem_mk_right _ _
        · exact (Finset.notMem_empty _ h1).elim
      · split_ifs at h2 with hzH
        · rw [Finset.mem_singleton] at h2; rw [h2]
          exact Sym2.mem_mk_left _ _
        · exact (Finset.notMem_empty _ h2).elim
    rw [← Finset.sum_subset hI_sub hzero_out]
    -- The three pieces of `I` are pairwise disjoint!
    have hd1 : Disjoint ({hEdge z} : Finset _)
        (if hz0 : 0 < z.val then {v0Edge ⟨z.val - 1, by omega⟩} else ∅) := by
      split_ifs with hz0
      · rw [Finset.disjoint_singleton]
        intro heq
        have hmem : (x1, z) ∈ v0Edge ⟨z.val - 1, by omega⟩ := heq ▸ Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · exact hxne (congrArg Prod.fst h1).symm
        · exact hxne (congrArg Prod.fst h2).symm
      · exact Finset.disjoint_empty_right _
    have hd2 : Disjoint (({hEdge z} : Finset _) ∪
        (if hz0 : 0 < z.val then {v0Edge ⟨z.val - 1, by omega⟩} else ∅))
        (if hzH : z.val < H then {v0Edge ⟨z.val, hzH⟩} else ∅) := by
      by_cases hzH : z.val < H
      · rw [dite_eq_left_of_eq_true (eq_true hzH), Finset.disjoint_union_left]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_singleton]
          intro heq
          have hmem : (x1, z) ∈ v0Edge ⟨z.val, hzH⟩ := heq ▸ Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp hmem with h1 | h2
          · exact hxne (congrArg Prod.fst h1).symm
          · exact hxne (congrArg Prod.fst h2).symm
        · by_cases hz0 : 0 < z.val
          · rw [dite_eq_left_of_eq_true (eq_true hz0), Finset.disjoint_singleton]
            intro heq
            have hmem : (x0, (⟨z.val - 1, by omega⟩ : Fin H).castSucc) ∈ v0Edge ⟨z.val, hzH⟩ :=
              heq ▸ Sym2.mem_mk_left _ _
            rcases Sym2.mem_iff.mp hmem with h1 | h2
            · have := congrArg (fun p : GridVertex 1 2 H ↦ p.2.val) h1; simp at this; omega
            · have := congrArg (fun p : GridVertex 1 2 H ↦ p.2.val) h2; simp at this
          · rw [dite_eq_right_of_eq_false (eq_false hz0)]
            exact Finset.disjoint_empty_left _
      · rw [dite_eq_right_of_eq_false (eq_false hzH)]
        exact Finset.disjoint_empty_right _
    dsimp only [I]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    congr 1
    · congr 1; split_ifs <;> simp
    · split_ifs <;> simp
  -- Cut equation at horizontal cut `S_z = {v | v.2 ≤ z}` for every `z : Fin H`.
  have hcut_eq : ∀ {u v : GridVertex 1 2 H} (w : (gridGraph 1 2 H).Walk u v) (z : Fin H),
      u.2.val ≤ z.val → z.val < v.2.val →
      edgeParity w (v0Edge z) + edgeParity w (v1Edge z) = 1 := by
    intro u v w z hu hv
    let S : Finset (GridVertex 1 2 H) := Finset.univ.filter fun p ↦ p.2.val ≤ z.val
    have hcut := sum_edgeParity_cut w S
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hvS : v ∉ S := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
    simp only [huS, hvS, ↓reduceIte, add_zero] at hcut
    rw [← hcut]
    let C : Finset (Sym2 (GridVertex 1 2 H)) := {v0Edge z, v1Edge z}
    have hC_sub : C ⊆ Finset.univ.filter fun e : Sym2 (GridVertex 1 2 H) ↦
        (S.filter fun a ↦ a ∈ e).card = 1 := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have heq : (S.filter fun a ↦ a ∈ v0Edge z) = {(x0, z.castSucc)} := by
          ext a
          dsimp only [S, v0Edge]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨ha, rfl | rfl⟩
            · rfl
            · simp at ha
          · rintro rfl; exact ⟨by simp, Or.inl rfl⟩
        rw [heq, Finset.card_singleton]
      · have heq : (S.filter fun a ↦ a ∈ v1Edge z) = {(x1, z.castSucc)} := by
          ext a
          dsimp only [S, v1Edge]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨ha, rfl | rfl⟩
            · rfl
            · simp at ha
          · rintro rfl; exact ⟨by simp, Or.inl rfl⟩
        rw [heq, Finset.card_singleton]
    have hzero_out : ∀ e ∈ (Finset.univ.filter fun e : Sym2 (GridVertex 1 2 H) ↦
        (S.filter fun a ↦ a ∈ e).card = 1), e ∉ C → edgeParity w e = 0 := by
      intro e he hnotC
      have hnot_w : e ∉ w.edges := by
        intro hmem
        apply hnotC
        have hadj := SimpleGraph.Walk.edges_subset_edgeSet w hmem
        have hstepC : ∀ a b : GridVertex 1 2 H,
            (gridGraph 1 2 H).Adj a b → a ∈ S → b ∉ S → s(a, b) ∈ C := by
          intro a b hab haS hbS
          have ha_le : a.2.val ≤ z.val := (Finset.mem_filter.mp haS).2
          have hb_gt : z.val < b.2.val := by
            by_contra hle; exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          rcases (gridGraph_adj_iff.trans gridAdj_iff).mp hab with
              ⟨hzab, _, _, _⟩ | ⟨hxab, hst⟩
          · exfalso; rw [hzab] at ha_le; omega
          · have ha2 : a.2 = z.castSucc := Fin.ext (by simp; omega)
            have hb2 : b.2 = z.succ := Fin.ext (by simp; omega)
            rcases hx_cases a.1 with ha0 | ha1
            · rw [Finset.mem_insert]
              left; have hae : a = (x0, z.castSucc) := Prod.ext ha0 ha2
              have hbe : b = (x0, z.succ) := Prod.ext (hxab.symm.trans ha0) hb2
              rw [hae, hbe]
            · rw [Finset.mem_insert, Finset.mem_singleton]
              right; have hae : a = (x1, z.castSucc) := Prod.ext ha1 ha2
              have hbe : b = (x1, z.succ) := Prod.ext (hxab.symm.trans ha1) hb2
              rw [hae, hbe]
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at hadj
          have hcard1 : (S.filter fun p ↦ p ∈ s(a, b)).card = 1 :=
            (Finset.mem_filter.mp he).2
          have hcross : (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
            have hne : a ≠ b := (gridGraph 1 2 H).ne_of_adj hadj
            by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
            · exfalso
              have : (S.filter fun p ↦ p ∈ s(a, b)) = {a, b} := by
                ext p; simp only [Finset.mem_filter, Sym2.mem_iff,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨_, h⟩; exact h
                · rintro (rfl | rfl) <;> exact ⟨‹_›, by simp⟩
              rw [this, Finset.card_pair hne] at hcard1; omega
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨hb, ha⟩
            · exfalso
              have : (S.filter fun p ↦ p ∈ s(a, b)) = ∅ := by
                ext p; simp only [Finset.mem_filter, Sym2.mem_iff,
                  Finset.notMem_empty, iff_false]
                rintro ⟨hp, rfl | rfl⟩ <;> contradiction
              rw [this, Finset.card_empty] at hcard1; omega
          rcases hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact hstepC a b hadj ha hb
          · rw [Sym2.eq_swap]; exact hstepC b a hadj.symm hb ha
      simp [edgeParity, List.count_eq_zero.mpr hnot_w]
    have hne_v : v0Edge z ≠ v1Edge z := by
      intro heq
      have hmem : (x0, z.castSucc) ∈ v1Edge z := heq ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hmem with h1 | h2
      · exact hxne (congrArg Prod.fst h1)
      · exact hxne (congrArg Prod.fst h2)
    rw [← Finset.sum_subset hC_sub hzero_out, Finset.sum_pair hne_v]
  -- Case split on `H = 0` vs `H ≥ 1`.
  rcases Nat.eq_zero_or_pos H with rfl | hHpos
  · have h0 := hinc_eq w0 0
    have h1 := hinc_eq w1 0
    have hne01 : (x0, (0 : Fin 1)) ≠ (x1, Fin.last 0) := fun h ↦ hxne (congrArg Prod.fst h)
    have hne10 : (x0, (0 : Fin 1)) ≠ (x1, (0 : Fin 1)) := fun h ↦ hxne (congrArg Prod.fst h)
    have heq_last : (x0, (0 : Fin 1)) = (x0, Fin.last 0) := rfl
    have hnot_pos0 : ¬ (0 < (0 : Fin 1).val) := by simp
    have hnot_lt0 : ¬ ((0 : Fin 1).val < 0) := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hne01 h).elim),
      dite_eq_right_of_eq_false (eq_false hnot_pos0),
      dite_eq_right_of_eq_false (eq_false hnot_lt0), add_zero, add_zero, add_zero] at h0
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne10 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h heq_last).elim),
      dite_eq_right_of_eq_false (eq_false hnot_pos0),
      dite_eq_right_of_eq_false (eq_false hnot_lt0), zero_add, add_zero, add_zero] at h1
    have hcontra := hdisj_par (hEdge 0) h0.symm
    rw [hcontra] at h1
    exact one_ne_zero h1
  · -- `H ≥ 1`: induct on `z < H` to prove `edgeParity w0 (v0Edge z) = 1` and `... w1 = 0`.
    have hind : ∀ k : ℕ, (hk : k < H) →
        edgeParity w0 (v0Edge ⟨k, hk⟩) = 1 ∧ edgeParity w1 (v0Edge ⟨k, hk⟩) = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 := hinc_eq w0 ⟨0, by omega⟩
        have h1 := hinc_eq w1 ⟨0, by omega⟩
        have hne_0_end0 : (x0, (⟨0, by omega⟩ : Fin (H + 1))) ≠ (x1, Fin.last H) :=
          fun h ↦ hxne (congrArg Prod.fst h)
        have hne_0_st1 : (x0, (⟨0, by omega⟩ : Fin (H + 1))) ≠ (x1, 0) :=
          fun h ↦ hxne (congrArg Prod.fst h)
        have hne_0_end1 : (x0, (⟨0, by omega⟩ : Fin (H + 1))) ≠ (x0, Fin.last H) := by
          intro h; have := congrArg (fun p : GridVertex 1 2 H ↦ p.2.val) h; simp at this; omega
        have heq_0_st0 : (x0, (⟨0, by omega⟩ : Fin (H + 1))) = (x0, 0) := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ (h heq_0_st0).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hne_0_end0 h).elim),
          dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero _)),
          dite_eq_left_of_eq_true (eq_true hk), add_zero, add_zero] at h0
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne_0_st1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hne_0_end1 h).elim),
          dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero _)),
          dite_eq_left_of_eq_true (eq_true hk), add_zero, add_zero] at h1
        have hw1_v0 : edgeParity w1 (v0Edge ⟨0, hk⟩) = 0 := by
          by_contra hne
          have h1v : edgeParity w1 (v0Edge ⟨0, hk⟩) = 1 := zmod2_eq_one_of_ne_zero hne
          have h1h : edgeParity w1 (hEdge ⟨0, by omega⟩) = 1 := by
            rw [h1v] at h1; exact zmod2_add_one_eq_zero h1.symm
          have h0v : edgeParity w0 (v0Edge ⟨0, hk⟩) = 0 := by
            by_contra hv0
            have := hdisj_par (v0Edge ⟨0, hk⟩) (zmod2_eq_one_of_ne_zero hv0)
            rw [h1v] at this; exact one_ne_zero this
          have h0h : edgeParity w0 (hEdge ⟨0, by omega⟩) = 0 := by
            by_contra hh0
            have := hdisj_par (hEdge ⟨0, by omega⟩) (zmod2_eq_one_of_ne_zero hh0)
            rw [h1h] at this; exact one_ne_zero this
          rw [h0v, h0h, add_zero] at h0; exact one_ne_zero h0
        have hcut1 := hcut_eq w1 ⟨0, hk⟩ (by simp) (by simp; omega)
        have hcut0 := hcut_eq w0 ⟨0, hk⟩ (by simp) (by simp; omega)
        rw [hw1_v0, zero_add] at hcut1
        have hw0_v1 : edgeParity w0 (v1Edge ⟨0, hk⟩) = 0 := by
          by_contra hv1
          have := hdisj_par (v1Edge ⟨0, hk⟩) (zmod2_eq_one_of_ne_zero hv1)
          rw [hcut1] at this; exact one_ne_zero this
        rw [hw0_v1, add_zero] at hcut0
        exact ⟨hcut0, hw1_v0⟩
      | succ k ih =>
        intro hk
        obtain ⟨ih0, ih1⟩ := ih (by omega)
        let zk : Fin (H + 1) := ⟨k + 1, by omega⟩
        have h0 := hinc_eq w0 zk
        have h1 := hinc_eq w1 zk
        have hne_st0 : (x0, zk) ≠ (x0, 0) := fun h ↦ by
          have := congrArg (fun p : GridVertex 1 2 H ↦ p.2.val) h; simp [zk] at this
        have hne_end0 : (x0, zk) ≠ (x1, Fin.last H) := fun h ↦ hxne (congrArg Prod.fst h)
        have hne_st1 : (x0, zk) ≠ (x1, 0) := fun h ↦ hxne (congrArg Prod.fst h)
        have hne_end1 : (x0, zk) ≠ (x0, Fin.last H) := fun h ↦ by
          have := congrArg (fun p : GridVertex 1 2 H ↦ p.2.val) h; simp [zk] at this; omega
        have hpos : 0 < zk.val := by dsimp [zk]; omega
        have hltH : zk.val < H := hk
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne_st0 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hne_end0 h).elim),
          dite_eq_left_of_eq_true (eq_true hpos),
          dite_eq_left_of_eq_true (eq_true hltH), add_zero] at h0
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne_st1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hne_end1 h).elim),
          dite_eq_left_of_eq_true (eq_true hpos),
          dite_eq_left_of_eq_true (eq_true hltH), add_zero] at h1
        have hprev_eq : (⟨zk.val - 1, by omega⟩ : Fin H) = ⟨k, by omega⟩ := by
          ext; dsimp [zk]
        rw [hprev_eq, ih0] at h0
        rw [hprev_eq, ih1, add_zero] at h1
        have hw1_v0 : edgeParity w1 (v0Edge ⟨k + 1, hk⟩) = 0 := by
          by_contra hne
          have h1v : edgeParity w1 (v0Edge ⟨k + 1, hk⟩) = 1 := zmod2_eq_one_of_ne_zero hne
          have h1h : edgeParity w1 (hEdge zk) = 1 := by
            rw [h1v] at h1; exact zmod2_add_one_eq_zero h1.symm
          have h0v : edgeParity w0 (v0Edge ⟨k + 1, hk⟩) = 0 := by
            by_contra hv0
            have := hdisj_par (v0Edge ⟨k + 1, hk⟩) (zmod2_eq_one_of_ne_zero hv0)
            rw [h1v] at this; exact one_ne_zero this
          have h0h : edgeParity w0 (hEdge zk) = 0 := by
            by_contra hh0
            have := hdisj_par (hEdge zk) (zmod2_eq_one_of_ne_zero hh0)
            rw [h1h] at this; exact one_ne_zero this
          rw [h0v, h0h, zero_add, add_zero] at h0; exact zero_ne_one h0
        have hcut1 := hcut_eq w1 ⟨k + 1, hk⟩ (by simp) (by simp; omega)
        have hcut0 := hcut_eq w0 ⟨k + 1, hk⟩ (by simp) (by simp; omega)
        rw [hw1_v0, zero_add] at hcut1
        have hw0_v1 : edgeParity w0 (v1Edge ⟨k + 1, hk⟩) = 0 := by
          by_contra hv1
          have := hdisj_par (v1Edge ⟨k + 1, hk⟩) (zmod2_eq_one_of_ne_zero hv1)
          rw [hcut1] at this; exact one_ne_zero this
        rw [hw0_v1, add_zero] at hcut0
        exact ⟨hcut0, hw1_v0⟩
    -- Final contradiction at top corner `(x0, Fin.last H)`.
    obtain ⟨hlast0, hlast1⟩ := hind (H - 1) (by omega)
    have h0 := hinc_eq w0 (Fin.last H)
    have h1 := hinc_eq w1 (Fin.last H)
    have hne_st0 : (x0, Fin.last H) ≠ (x0, 0) := fun h ↦ by
      have := congrArg (fun p : GridVertex 1 2 H ↦ p.2.val) h; simp at this; omega
    have hne_end0 : (x0, Fin.last H) ≠ (x1, Fin.last H) := fun h ↦ hxne (congrArg Prod.fst h)
    have hne_st1 : (x0, Fin.last H) ≠ (x1, 0) := fun h ↦ hxne (congrArg Prod.fst h)
    have hnot_lt : ¬ (Fin.last H).val < H := by simp
    have hpos_last : 0 < (Fin.last H).val := by simp [hHpos]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne_st0 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hne_end0 h).elim),
      dite_eq_left_of_eq_true (eq_true hpos_last),
      dite_eq_right_of_eq_false (eq_false hnot_lt), add_zero, add_zero] at h0
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne_st1 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      dite_eq_left_of_eq_true (eq_true hpos_last),
      dite_eq_right_of_eq_false (eq_false hnot_lt), zero_add, add_zero] at h1
    have hprev_last : (⟨(Fin.last H).val - 1, by omega⟩ : Fin H) = ⟨H - 1, by omega⟩ := by
      ext; simp
    rw [hprev_last, hlast0] at h0
    rw [hprev_last, hlast1, add_zero] at h1
    have hw0_h : edgeParity w0 (hEdge (Fin.last H)) = 1 := zmod2_add_one_eq_zero h0.symm
    have hcontra := hdisj_par (hEdge (Fin.last H)) hw0_h
    rw [hcontra] at h1
    exact one_ne_zero h1

/-! ### 2. Sharp $D = 2$ repair for $2 l \le m$ -/

private def vertWalk1DGo {m H : ℕ} (x : Fin 1 → Fin m) (z₁ : Fin (H + 1)) :
    (k : ℕ) → (hk : z₁.val + k ≤ H) → (gridGraph 1 m H).Walk (x, z₁) (x, ⟨z₁.val + k, by omega⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, hk =>
    (vertWalk1DGo x z₁ k (by omega)).append
      (SimpleGraph.Walk.cons (gridAdj_vert x (Or.inl rfl)) SimpleGraph.Walk.nil)

private lemma vertWalk1DGo_length {m H : ℕ} (x : Fin 1 → Fin m) (z₁ : Fin (H + 1)) :
    ∀ (k : ℕ) (hk : z₁.val + k ≤ H), (vertWalk1DGo x z₁ k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [vertWalk1DGo, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, vertWalk1DGo_length x z₁ k (by omega)]

private lemma vertWalk1DGo_edges {m H : ℕ} (x : Fin 1 → Fin m) (z₁ : Fin (H + 1)) :
    ∀ (k : ℕ) (hk : z₁.val + k ≤ H) (e : Sym2 (GridVertex 1 m H)),
      e ∈ (vertWalk1DGo x z₁ k hk).edges →
      ∃ t : ℕ, z₁.val ≤ t ∧ t < z₁.val + k ∧
        ∃ ht : t + 1 < H + 1, e = s((x, ⟨t, by omega⟩), (x, ⟨t + 1, ht⟩))
  | 0, _, _, h => by simp [vertWalk1DGo] at h
  | k + 1, hk, e, he => by
    simp only [vertWalk1DGo, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with hprev | rfl
    · obtain ⟨t, h1, h2, ht, heq⟩ := vertWalk1DGo_edges x z₁ k (by omega) e hprev
      exact ⟨t, h1, by omega, ht, heq⟩
    · exact ⟨z₁.val + k, by omega, by omega, by omega, rfl⟩

/-- Vertical walk in `gridGraph 1 m H` along column `x` from `z₁` to `z₂` (`z₁ ≤ z₂`). -/
def vertWalk1D {m H : ℕ} (x : Fin 1 → Fin m) (z₁ z₂ : Fin (H + 1)) (hle : z₁.val ≤ z₂.val) :
    (gridGraph 1 m H).Walk (x, z₁) (x, z₂) :=
  (vertWalk1DGo x z₁ (z₂.val - z₁.val) (by have := z₂.isLt; omega)).copy rfl
    (Prod.ext rfl (Fin.ext (by dsimp only; omega)))

/-- Length of `vertWalk1D x z₁ z₂ hle` equals `z₂ - z₁`. -/
theorem vertWalk1D_length {m H : ℕ} (x : Fin 1 → Fin m) (z₁ z₂ : Fin (H + 1))
    (hle : z₁.val ≤ z₂.val) : (vertWalk1D x z₁ z₂ hle).length = z₂.val - z₁.val := by
  dsimp only [vertWalk1D]
  rw [SimpleGraph.Walk.length_copy, vertWalk1DGo_length]

/-- Every edge of `vertWalk1D x z₁ z₂ hle` is a vertical edge on column `x` in `[z₁, z₂)`. -/
theorem vertWalk1D_edges {m H : ℕ} (x : Fin 1 → Fin m) (z₁ z₂ : Fin (H + 1))
    (hle : z₁.val ≤ z₂.val) {e : Sym2 (GridVertex 1 m H)}
    (he : e ∈ (vertWalk1D x z₁ z₂ hle).edges) :
    ∃ t : ℕ, z₁.val ≤ t ∧ t < z₂.val ∧
      ∃ ht : t + 1 < H + 1, e = s((x, ⟨t, by omega⟩), (x, ⟨t + 1, ht⟩)) := by
  dsimp only [vertWalk1D] at he
  rw [SimpleGraph.Walk.edges_copy] at he
  obtain ⟨t, h1, h2, ht, heq⟩ :=
    vertWalk1DGo_edges x z₁ (z₂.val - z₁.val) (by have := z₂.isLt; omega) e he
  exact ⟨t, h1, by omega, ht, heq⟩

private lemma vertWalk1DGo_support_count_le {m H : ℕ} (x : Fin 1 → Fin m) (z₁ : Fin (H + 1))
    (v : GridVertex 1 m H) :
    ∀ (k : ℕ) (hk : z₁.val + k ≤ H),
      (vertWalk1DGo x z₁ k hk).support.count v ≤
        if v.1 = x ∧ z₁.val ≤ v.2.val ∧ v.2.val ≤ z₁.val + k then 1 else 0
  | 0, _ => by
    simp only [vertWalk1DGo, SimpleGraph.Walk.support_nil, List.count_cons, List.count_nil,
      Nat.add_zero]
    by_cases hv : v = (x, z₁)
    · subst hv; simp
    · have hne : (x, z₁) ≠ v := Ne.symm hv
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.zero_le _
  | k + 1, hk => by
    dsimp only [vertWalk1DGo]
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.count_append, List.count_cons,
      List.count_nil, Nat.zero_add]
    have ih := vertWalk1DGo_support_count_le x z₁ v k (by omega)
    by_cases hv : v = (x, ⟨z₁.val + (k + 1), by omega⟩)
    · rw [hv] at ih ⊢
      simp only [beq_self_eq_true, ↓reduceIte, true_and] at ih ⊢
      have hnot : ¬ (z₁.val ≤ z₁.val + (k + 1) ∧ z₁.val + (k + 1) ≤ z₁.val + k) := by omega
      have hok : z₁.val ≤ z₁.val + (k + 1) ∧ z₁.val + (k + 1) ≤ z₁.val + (k + 1) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at ih
      rw [ite_eq_left_iff.mpr fun h ↦ (h hok).elim]
      omega
    · have hne : (x, (⟨z₁.val + (k + 1), by omega⟩ : Fin (H + 1))) ≠ v := Ne.symm hv
      rw [beq_false_of_ne hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih.trans (by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
        · exact Nat.zero_le _
        · exact le_rfl)

/-- Every vertex in `vertWalk1D x z₁ z₂ hle` lies on column `x` and is visited at most once. -/
theorem vertWalk1D_support_count_le {m H : ℕ} (x : Fin 1 → Fin m) (z₁ z₂ : Fin (H + 1))
    (hle : z₁.val ≤ z₂.val) (v : GridVertex 1 m H) :
    (vertWalk1D x z₁ z₂ hle).support.count v ≤ if v.1 = x then 1 else 0 := by
  dsimp only [vertWalk1D]
  rw [SimpleGraph.Walk.support_copy]
  exact (vertWalk1DGo_support_count_le x z₁ v _ _).trans (by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · exact Nat.zero_le _
    · exact le_rfl)

private def horizWalk1DGo {m H : ℕ} (z : Fin (H + 1)) (x : Fin m) :
    (k : ℕ) → (hk : x.val + k < m) →
      (gridGraph 1 m H).Walk (fun _ ↦ x, z) (fun _ ↦ ⟨x.val + k, hk⟩, z)
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, hk =>
    (horizWalk1DGo z x k (by omega)).append
      (SimpleGraph.Walk.cons
        (gridAdj_horiz 0 (Or.inl rfl) fun j hj ↦ (hj (Subsingleton.elim j 0)).elim)
        SimpleGraph.Walk.nil)

private lemma horizWalk1DGo_length {m H : ℕ} (z : Fin (H + 1)) (x : Fin m) :
    ∀ (k : ℕ) (hk : x.val + k < m), (horizWalk1DGo z x k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [horizWalk1DGo, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, horizWalk1DGo_length z x k (by omega)]

private lemma horizWalk1DGo_edges {m H : ℕ} (z : Fin (H + 1)) (x : Fin m) :
    ∀ (k : ℕ) (hk : x.val + k < m) (e : Sym2 (GridVertex 1 m H)),
      e ∈ (horizWalk1DGo z x k hk).edges →
      ∃ u v : Fin 1 → Fin m, e = s((u, z), (v, z))
  | 0, _, _, h => by simp [horizWalk1DGo] at h
  | k + 1, hk, e, he => by
    simp only [horizWalk1DGo, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h1 | rfl
    · exact horizWalk1DGo_edges z x k (by omega) e h1
    · exact ⟨_, _, rfl⟩

/-- Horizontal walk in `gridGraph 1 m H` at height `z` from `a` to `b`. -/
def horizWalk1D {m H : ℕ} (z : Fin (H + 1)) (a b : Fin 1 → Fin m) :
    (gridGraph 1 m H).Walk (a, z) (b, z) :=
  if h : (a 0).val ≤ (b 0).val then
    (horizWalk1DGo z (a 0) ((b 0).val - (a 0).val) (by have := (b 0).isLt; omega)).copy
      (Prod.ext (funext fun j ↦ by rw [Subsingleton.elim j 0]) rfl)
      (Prod.ext (funext fun j ↦ by rw [Subsingleton.elim j 0]; ext; dsimp only; omega) rfl)
  else
    ((horizWalk1DGo z (b 0) ((a 0).val - (b 0).val) (by have := (a 0).isLt; omega)).reverse).copy
      (Prod.ext (funext fun j ↦ by rw [Subsingleton.elim j 0]; ext; dsimp only; omega) rfl)
      (Prod.ext (funext fun j ↦ by rw [Subsingleton.elim j 0]) rfl)

/-- Length of `horizWalk1D z a b` is at most `m`. -/
theorem horizWalk1D_length {m H : ℕ} (z : Fin (H + 1)) (a b : Fin 1 → Fin m) :
    (horizWalk1D z a b).length ≤ m := by
  dsimp only [horizWalk1D]
  split_ifs with h
  · rw [SimpleGraph.Walk.length_copy, horizWalk1DGo_length]; have := (b 0).isLt; omega
  · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse, horizWalk1DGo_length]
    have := (a 0).isLt; omega

/-- Every edge of `horizWalk1D z a b` is a horizontal edge at height `z`. -/
theorem horizWalk1D_edges {m H : ℕ} (z : Fin (H + 1)) (a b : Fin 1 → Fin m)
    {e : Sym2 (GridVertex 1 m H)} (he : e ∈ (horizWalk1D z a b).edges) :
    ∃ u v : Fin 1 → Fin m, e = s((u, z), (v, z)) := by
  dsimp only [horizWalk1D] at he
  split_ifs at he with h
  · rw [SimpleGraph.Walk.edges_copy] at he; exact horizWalk1DGo_edges z _ _ _ e he
  · rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact horizWalk1DGo_edges z _ _ _ e he

private lemma horizWalk1DGo_support_count_le {m H : ℕ} (z : Fin (H + 1)) (x : Fin m)
    (v : GridVertex 1 m H) :
    ∀ (k : ℕ) (hk : x.val + k < m),
      (horizWalk1DGo z x k hk).support.count v ≤
        if v.2 = z ∧ x.val ≤ (v.1 0).val ∧ (v.1 0).val ≤ x.val + k then 1 else 0
  | 0, _ => by
    simp only [horizWalk1DGo, SimpleGraph.Walk.support_nil, List.count_cons, List.count_nil,
      Nat.add_zero]
    by_cases hv : v = (fun _ ↦ x, z)
    · subst hv; simp
    · have hne : (fun _ : Fin 1 ↦ x, z) ≠ v := Ne.symm hv
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.zero_le _
  | k + 1, hk => by
    dsimp only [horizWalk1DGo]
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.count_append, List.count_cons,
      List.count_nil, Nat.zero_add]
    have ih := horizWalk1DGo_support_count_le z x v k (by omega)
    by_cases hv : v = (fun _ ↦ ⟨x.val + (k + 1), hk⟩, z)
    · rw [hv] at ih ⊢
      simp only [beq_self_eq_true, ↓reduceIte, true_and] at ih ⊢
      have hnot : ¬ (x.val ≤ x.val + (k + 1) ∧ x.val + (k + 1) ≤ x.val + k) := by omega
      have hok : x.val ≤ x.val + (k + 1) ∧ x.val + (k + 1) ≤ x.val + (k + 1) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at ih
      rw [ite_eq_left_iff.mpr fun h ↦ (h hok).elim]
      omega
    · have hne : (fun _ : Fin 1 ↦ (⟨x.val + (k + 1), hk⟩ : Fin m), z) ≠ v := Ne.symm hv
      rw [beq_false_of_ne hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih.trans (by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
        · exact Nat.zero_le _
        · exact le_rfl)

/-- Every vertex in `horizWalk1D z a b` lies on row `z` within `[min a b, max a b]` and is
visited at most once. -/
theorem horizWalk1D_support_count_le {m H : ℕ} (z : Fin (H + 1)) (a b : Fin 1 → Fin m)
    (v : GridVertex 1 m H) :
    (horizWalk1D z a b).support.count v ≤
      if v.2 = z ∧ min (a 0).val (b 0).val ≤ (v.1 0).val ∧
        (v.1 0).val ≤ max (a 0).val (b 0).val then 1 else 0 := by
  dsimp only [horizWalk1D]
  by_cases h : (a 0).val ≤ (b 0).val
  · rw [dite_eq_left_of_eq_true (eq_true h), SimpleGraph.Walk.support_copy]
    exact (horizWalk1DGo_support_count_le z (a 0) v _ _).trans (by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, by omega, by omega⟩ h2
      · exact Nat.zero_le _
      · exact le_rfl)
  · rw [dite_eq_right_of_eq_false (eq_false h), SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_reverse, List.count_reverse]
    exact (horizWalk1DGo_support_count_le z (b 0) v _ _).trans (by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, by omega, by omega⟩ h2
      · exact Nat.zero_le _
      · exact le_rfl)

/-- **Sharp $D = 2$ routing repair** (`main.tex`:618–620): in 2D (`gridGraph 1 m (2 * l)`),
whenever `2 * l ≤ m`, any two injective terminal assignments `q s : Fin l → (Fin 1 → Fin m)` admit
`l` pairwise edge-disjoint walks from `(q i, 0)` to `(s i, Fin.last (2 * l))` of length at most
`2 * m + 2 * l`. -/
theorem exists_edgeDisjoint_grid_routing_dim2_half (m l : ℕ) (hl : 2 * l ≤ m)
    (q s : Fin l → (Fin 1 → Fin m))
    (hq : Function.Injective q) (hs : Function.Injective s) :
    let H := 2 * l
    ∃ w : ∀ i : Fin l, (gridGraph 1 m H).Walk (q i, 0) (s i, Fin.last H),
      (∀ i, (w i).length ≤ 2 * m + 2 * l) ∧
      (∀ i j : Fin l, i ≠ j → ∀ e, ¬ (e ∈ (w i).edges ∧ e ∈ (w j).edges)) := by
  intro H
  let Rq : Finset (Fin 1 → Fin m) := Finset.univ.image q
  let Rs : Finset (Fin 1 → Fin m) := Finset.univ.image s
  let Iin : Finset (Fin l) := Finset.univ.filter fun i ↦ s i ∈ Rq
  let Free : Finset (Fin 1 → Fin m) := Finset.univ \ (Rq ∪ Rs)
  have hcard_le : Iin.card ≤ Free.card := by
    have hcard_univ : (Finset.univ : Finset (Fin 1 → Fin m)).card = m := by simp
    have hcard_Rq : Rq.card = l := by
      rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
    have hcard_Rs : Rs.card = l := by
      rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]
    have hcard_inter : (Rq ∩ Rs).card = Iin.card := by
      refine Finset.card_bij (fun y _ ↦ (Finset.mem_image.mp (Finset.mem_inter.mp ‹_›).2).choose)
        ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyq, hys⟩ := Finset.mem_inter.mp hy
        have hspec := (Finset.mem_image.mp hys).choose_spec.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.symm ▸ hyq⟩
      · intro y₁ h1 y₂ h2 heq
        have h1s := (Finset.mem_image.mp (Finset.mem_inter.mp h1).2).choose_spec.2
        have h2s := (Finset.mem_image.mp (Finset.mem_inter.mp h2).2).choose_spec.2
        rw [← h1s, ← h2s, heq]
      · intro i hi
        have hiq : s i ∈ Rq := (Finset.mem_filter.mp hi).2
        have his : s i ∈ Rs := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        refine ⟨s i, Finset.mem_inter.mpr ⟨hiq, his⟩, ?_⟩
        exact hs ((Finset.mem_image.mp his).choose_spec.2)
    have hunion : (Rq ∪ Rs).card + (Rq ∩ Rs).card = Rq.card + Rs.card :=
      Finset.card_union_add_card_inter Rq Rs
    have hfree : Free.card = m - (Rq ∪ Rs).card := by
      simp only [Free, Finset.card_sdiff, Finset.inter_univ, hcard_univ]
    omega
  -- Choose an injection `embFree : Iin → Free`.
  let embFree : {i : Fin l // i ∈ Iin} → {y : Fin 1 → Fin m // y ∈ Free} :=
    fun x ↦ Free.equivFin.symm ⟨(Iin.equivFin x).val, lt_of_lt_of_le (Iin.equivFin x).isLt hcard_le⟩
  have hembFree_inj : Function.Injective embFree := fun a b h ↦ by
    have h1 : (Iin.equivFin a).val = (Iin.equivFin b).val :=
      @congrArg (Fin Free.card) ℕ _ _ Fin.val (Free.equivFin.symm.injective h)
    exact Iin.equivFin.injective (Fin.ext h1)
  -- Define intermediate column `mid i`: equals `s i` if `s i ∉ Rq`, else `embFree i ∈ Free`.
  let mid : Fin l → (Fin 1 → Fin m) := fun i ↦
    if h : i ∈ Iin then (embFree ⟨i, h⟩).1 else s i
  have hmid_inj : Function.Injective mid := by
    intro i j heq
    by_cases hi : i ∈ Iin <;> by_cases hj : j ∈ Iin
    · simp only [mid, hi, hj, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hembFree_inj (Subtype.ext heq))
    · exfalso
      simp only [mid, hi, hj, ↓reduceDIte] at heq
      have hfree := (embFree ⟨i, hi⟩).2
      rw [heq] at hfree
      have hsj : s j ∈ Rs := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_sdiff.mp hfree).2 (Finset.mem_union_right _ hsj)
    · exfalso
      simp only [mid, hi, hj, ↓reduceDIte] at heq
      have hfree := (embFree ⟨j, hj⟩).2
      rw [← heq] at hfree
      have hsi : s i ∈ Rs := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_sdiff.mp hfree).2 (Finset.mem_union_right _ hsi)
    · simp only [mid, hi, hj, ↓reduceDIte] at heq; exact hs heq
  have hmid_not_Rq : ∀ i : Fin l, mid i ∉ Rq := by
    intro i
    by_cases hi : i ∈ Iin
    · simp only [mid, hi, ↓reduceDIte]
      intro hmem
      exact (Finset.mem_sdiff.mp (embFree ⟨i, hi⟩).2).2 (Finset.mem_union_left _ hmem)
    · simp only [mid, hi, ↓reduceDIte]
      intro hmem; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  -- Build each walk `w i`:
  -- • Down `q i` from `0` to `i`, horizontally on row `i` to `mid i`,
  -- • Down `mid i` from `i` to `l + i`, horizontally on row `l + i` to `s i`,
  -- • Down `s i` from `l + i` to `2 * l`.
  -- Notice when `i ∉ Iin`, `mid i = s i`, so `horizWalk1D (l + i) (mid i) (s i)` is `nil`!
  let w : ∀ i : Fin l, (gridGraph 1 m H).Walk (q i, 0) (s i, Fin.last H) := fun i ↦
    let z1 : Fin (H + 1) := ⟨i.val, by dsimp [H]; omega⟩
    let z2 : Fin (H + 1) := ⟨l + i.val, by dsimp [H]; omega⟩
    ((((vertWalk1D (q i) 0 z1 (show (0 : Fin (H + 1)).val ≤ z1.val by simp)).append
      (horizWalk1D z1 (q i) (mid i))).append
      (vertWalk1D (mid i) z1 z2 (by dsimp [z1, z2]; omega))).append
      (horizWalk1D z2 (mid i) (s i))).append
      (vertWalk1D (s i) z2 (Fin.last H) (by dsimp [z2, H]; omega))
  refine ⟨w, ?_, ?_⟩
  · intro i
    dsimp only [w]
    simp only [SimpleGraph.Walk.length_append, vertWalk1D_length, Fin.val_zero, Fin.val_last]
    have h1 := horizWalk1D_length (⟨i.val, by dsimp [H]; omega⟩ : Fin (H + 1)) (q i) (mid i)
    have h2 := horizWalk1D_length (⟨l + i.val, by dsimp [H]; omega⟩ : Fin (H + 1)) (mid i) (s i)
    omega
  · intro i j hne e ⟨he1, he2⟩
    -- Classify every edge `e ∈ (w i).edges` as horizontal at row `i` or `l + i`, or vertical at:
    -- • `(q i, [0, i))`,
    -- • `(mid i, [i, l + i))`,
    -- • `(s i, [l + i, 2*l))`!
    have hclass : ∀ (r : Fin l) (e : Sym2 (GridVertex 1 m H)), e ∈ (w r).edges →
        (∃ u v : Fin 1 → Fin m, e = s((u, ⟨r.val, by dsimp [H]; omega⟩),
          (v, ⟨r.val, by dsimp [H]; omega⟩))) ∨
        (∃ u v : Fin 1 → Fin m, e = s((u, ⟨l + r.val, by dsimp [H]; omega⟩),
          (v, ⟨l + r.val, by dsimp [H]; omega⟩))) ∨
        (∃ t : ℕ, t < r.val ∧ ∃ ht : t + 1 < H + 1,
          e = s((q r, ⟨t, by omega⟩), (q r, ⟨t + 1, ht⟩))) ∨
        (∃ t : ℕ, r.val ≤ t ∧ t < l + r.val ∧ ∃ ht : t + 1 < H + 1,
          e = s((mid r, ⟨t, by omega⟩), (mid r, ⟨t + 1, ht⟩))) ∨
        (∃ t : ℕ, l + r.val ≤ t ∧ t < H ∧ ∃ ht : t + 1 < H + 1,
          e = s((s r, ⟨t, by omega⟩), (s r, ⟨t + 1, ht⟩))) := by
      intro r e he
      dsimp only [w] at he
      simp only [SimpleGraph.Walk.edges_append, List.mem_append] at he
      rcases he with ((((h1 | h2) | h3) | h4) | h5)
      · obtain ⟨t, _, ht2, ht, heq⟩ := vertWalk1D_edges _ _ _ _ h1
        exact Or.inr (Or.inr (Or.inl ⟨t, ht2, ht, heq⟩))
      · obtain ⟨u, v, heq⟩ := horizWalk1D_edges _ _ _ h2
        exact Or.inl ⟨u, v, heq⟩
      · obtain ⟨t, ht1, ht2, ht, heq⟩ := vertWalk1D_edges _ _ _ _ h3
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht1, ht2, ht, heq⟩)))
      · obtain ⟨u, v, heq⟩ := horizWalk1D_edges _ _ _ h4
        exact Or.inr (Or.inl ⟨u, v, heq⟩)
      · obtain ⟨t, ht1, ht2, ht, heq⟩ := vertWalk1D_edges _ _ _ _ h5
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht1, ht2, ht, heq⟩)))
    have hhv : ∀ (u v c : Fin 1 → Fin m) (z t₁ t₂ : Fin (H + 1)),
        t₁.val + 1 = t₂.val → s((u, z), (v, z)) ≠ s((c, t₁), (c, t₂)) := by
      intro u v c z t₁ t₂ hstep heq
      rcases Sym2.eq_iff.mp heq with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · have h1 := congrArg (fun p : GridVertex 1 m H ↦ p.2.val) p1
        have h2 := congrArg (fun p : GridVertex 1 m H ↦ p.2.val) p2
        dsimp only at h1 h2; omega
      · have h1 := congrArg (fun p : GridVertex 1 m H ↦ p.2.val) p1
        have h2 := congrArg (fun p : GridVertex 1 m H ↦ p.2.val) p2
        dsimp only at h1 h2; omega
    have hhh : ∀ (u₁ v₁ u₂ v₂ : Fin 1 → Fin m) (z₁ z₂ : Fin (H + 1)),
        s((u₁, z₁), (v₁, z₁)) = s((u₂, z₂), (v₂, z₂)) → z₁.val = z₂.val := by
      intro u₁ v₁ u₂ v₂ z₁ z₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨p1, _⟩ | ⟨p1, _⟩ <;>
        exact congrArg (fun p : GridVertex 1 m H ↦ p.2.val) p1
    have hvv : ∀ (c₁ c₂ : Fin 1 → Fin m) (t₁ t₂ : ℕ) (h1 : t₁ + 1 < H + 1) (h2 : t₂ + 1 < H + 1),
        s((c₁, (⟨t₁, by omega⟩ : Fin (H + 1))), (c₁, (⟨t₁ + 1, h1⟩ : Fin (H + 1)))) =
        s((c₂, (⟨t₂, by omega⟩ : Fin (H + 1))), (c₂, (⟨t₂ + 1, h2⟩ : Fin (H + 1)))) →
        c₁ = c₂ ∧ t₁ = t₂ := by
      intro c₁ c₂ t₁ t₂ h1 h2 heq
      rcases Sym2.eq_iff.mp heq with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact ⟨congrArg Prod.fst p1, congrArg (fun p : GridVertex 1 m H ↦ p.2.val) p1⟩
      · exfalso
        have a := congrArg (fun p : GridVertex 1 m H ↦ p.2.val) p1
        have b := congrArg (fun p : GridVertex 1 m H ↦ p.2.val) p2
        dsimp only at a b; omega
    have hmid_ne_s : ∀ a b : Fin l, a ≠ b → mid a ≠ s b := by
      intro a b hab heq
      by_cases ha : a ∈ Iin
      · simp only [mid, ha, ↓reduceDIte] at heq
        have hfree := (embFree ⟨a, ha⟩).2
        rw [heq] at hfree
        exact (Finset.mem_sdiff.mp hfree).2 (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))
      · simp only [mid, ha, ↓reduceDIte] at heq; exact hab (hs heq)
    rcases hclass i e he1 with ⟨u₁, v₁, he1⟩ | ⟨u₁, v₁, he1⟩ | ⟨t₁, ht1b, h1, he1⟩ |
        ⟨t₁, ht1a, ht1b, h1, he1⟩ | ⟨t₁, ht1a, ht1b, h1, he1⟩ <;>
      rcases hclass j e he2 with ⟨u₂, v₂, he2⟩ | ⟨u₂, v₂, he2⟩ | ⟨t₂, ht2b, h2, he2⟩ |
        ⟨t₂, ht2a, ht2b, h2, he2⟩ | ⟨t₂, ht2a, ht2b, h2, he2⟩
    · exact hne (Fin.ext (hhh _ _ _ _ _ _ (he1.symm.trans he2)))
    · have := hhh _ _ _ _ _ _ (he1.symm.trans he2); dsimp only at this; omega
    · exact hhv _ _ _ _ _ _ rfl (he1.symm.trans he2)
    · exact hhv _ _ _ _ _ _ rfl (he1.symm.trans he2)
    · exact hhv _ _ _ _ _ _ rfl (he1.symm.trans he2)
    · have := hhh _ _ _ _ _ _ (he1.symm.trans he2); dsimp only at this; omega
    · have := hhh _ _ _ _ _ _ (he1.symm.trans he2); dsimp only at this
      exact hne (Fin.ext (by omega))
    · exact hhv _ _ _ _ _ _ rfl (he1.symm.trans he2)
    · exact hhv _ _ _ _ _ _ rfl (he1.symm.trans he2)
    · exact hhv _ _ _ _ _ _ rfl (he1.symm.trans he2)
    · exact hhv _ _ _ _ _ _ rfl (he2.symm.trans he1)
    · exact hhv _ _ _ _ _ _ rfl (he2.symm.trans he1)
    · obtain ⟨hc, _⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2); exact hne (hq hc)
    · obtain ⟨hc, _⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2)
      exact hmid_not_Rq j (hc ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · obtain ⟨_, ht⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2); omega
    · exact hhv _ _ _ _ _ _ rfl (he2.symm.trans he1)
    · exact hhv _ _ _ _ _ _ rfl (he2.symm.trans he1)
    · obtain ⟨hc, _⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2)
      exact hmid_not_Rq i (hc.symm ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    · obtain ⟨hc, _⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2); exact hne (hmid_inj hc)
    · obtain ⟨hc, _⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2); exact hmid_ne_s i j hne hc
    · exact hhv _ _ _ _ _ _ rfl (he2.symm.trans he1)
    · exact hhv _ _ _ _ _ _ rfl (he2.symm.trans he1)
    · obtain ⟨_, ht⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2); omega
    · obtain ⟨hc, _⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2); exact hmid_ne_s j i hne.symm hc.symm
    · obtain ⟨hc, _⟩ := hvv _ _ _ _ _ _ (he1.symm.trans he2); exact hne (hs hc)

end Papers.arxiv_2410_10194

end
