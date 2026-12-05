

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

public import Papers.arxiv_2403_13742.Defs

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.Positivity
import Papers.arxiv_2403_13742.Decomposition
import Papers.arxiv_2403_13742.Transversal

/-!
# Minimum-Degree Clique–Path Ramsey Theorem and the $r = 2$ Conjecture Case

This module formalizes Section 4 (proof of Theorem 1.1) and the $r = 2$ case of Conjecture 1.3 of
Aragão–Marciano–Mendonça, *Degree conditions for Ramsey goodness of paths* (`arXiv:2403.13742`):

1. **Theorem 1.1**: For all $r, t \in \mathbb{N}$ and every finite graph $G$ on
   $n \ge (r - 1)(t - 1) + 1$ vertices with minimum degree $\delta(G) \ge n - \lceil t / 2 \rceil$,
   $G \to (K_r, P_t)$ (`SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`), proved by
   induction on $r$ combining Ore's Hamiltonian path theorem at $r = 2$, red-neighborhood degree
   inheritance, the $P_t$-free blue component decomposition (`Decomposition.lean`), and the defect
   independent transversal theorem (`Transversal.lean`) applied to $G^c$.
2. **Exact Ramsey-number specialization**: Reformulation of Theorem 1.1 at $n \ge R(K_r, P_t)$
   (`SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_card_eq_edgeRamseyNumber₂`) using
   Chvátal's formula $R(K_r, P_t) = (t - 1)(r - 1) + 1$ (`Defs.lean`).
3. **Conjecture 1.3 at $r = 2$**: Complete proof of
   `SimpleGraph.CliquePathMinDegreeConjectureAt 2`
   (`SimpleGraph.cliquePathMinDegreeConjectureAt_two`) via `SimpleGraph.ceil_div_mul_eq_sub_div`
   and Proposition 5.1 (`SimpleGraph.pathGraph_ceil_isContained_of_minDegree`).
4. **Intended-domain non-vacuity witness**: Concrete $7$-vertex graph obtained by deleting a
   $3$-edge matching from $K_7$ at $r = 3, t = 4$ ($n = 7 = (3 - 1)(4 - 1) + 1$, $\delta(G) = 5 =
   7 - \lceil 4 / 2 \rceil$, $G \ne \top$), jointly satisfying all hypotheses of
   `isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`
   (`SimpleGraph.sevenVertexMatchingCompl_clique_three_path_four_witness`).

## Main declarations

* `SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`: Theorem 1.1.
* `SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_card_eq_edgeRamseyNumber₂`: Ramsey-number
  form of Theorem 1.1 for $1 \le r$ and $1 \le t$.
* `SimpleGraph.cliquePathMinDegreeConjectureAt_two`: proof of Conjecture 1.3
  at $r = 2$.
* `SimpleGraph.sevenVertexMatchingCompl_clique_three_path_four_witness`: non-complete $7$-vertex
  intended-domain witness at $r = 3, t = 4$.

## Source correspondence

Source file: `main.tex`:
* Lines 200–210 and 407–469 (`\label{thm:Kr}`, Theorem 1.1 and its proof in Section 4) —
  `SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`,
  `SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_card_eq_edgeRamseyNumber₂`,
  `SimpleGraph.sevenVertexMatchingCompl_clique_three_path_four_witness`.
* Lines 230–237 (`\label{conj:main}` at $r = 2$) —
  `SimpleGraph.cliquePathMinDegreeConjectureAt_two`.

## Formalization Notes

None (note that Section 4 invokes Lemma 4.1 on $B$ at $d = t$, where for $t \in \{2, 3\}$ the
all-$d$ component decomposition `exists_finpartition_connectedComponent_isHamiltonian_walk` from
`Decomposition.lean` supplies the exact size bounds $\lfloor t / 2 \rfloor + 1 \le |A_i| \le t - 1$
and component isolation without needing Hamiltonian cycles on $2$-vertex parts).
-/

public section

open scoped Finset

namespace SimpleGraph

universe u

/-! ### 1. Arithmetic, Two-Color Edge-Labeling, and Subgraph Containment Helpers -/

private lemma natCeil_div_two (t : ℕ) : ⌈(t : ℚ) / 2⌉₊ = (t + 1) / 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · set m := (t + 1) / 2
    have hm_pos : m ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hm_pos]
    constructor
    · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 2)]
      have hlt : (m - 1) * 2 < t := by omega
      exact_mod_cast hlt
    · rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2)]
      have hle : t ≤ m * 2 := by omega
      exact_mod_cast hle

private lemma pathGraph_isContained_of_le {a b : ℕ} (h : a ≤ b) : pathGraph a ⊑ pathGraph b :=
  ⟨⟨⟨Fin.castLE h, fun hab ↦ by simpa [pathGraph_adj] using hab⟩, Fin.castLE_injective h⟩⟩

private lemma top_two_isContained_of_adj {V : Type*} {H : SimpleGraph V} {u v : V}
    (hadj : H.Adj u v) : (⊤ : SimpleGraph (Fin 2)) ⊑ H := by
  have huv : u ≠ v := H.ne_of_adj hadj
  refine ⟨⟨⟨fun i ↦ if i = 0 then u else v, fun {a b} hab ↦ ?_⟩, fun a b h ↦ ?_⟩⟩
  · fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hab
  · fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h huv
    · exact absurd h.symm huv
    · rfl

private lemma labelGraph_zero_or_one_of_adj {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) {u v : V} (hadj : G.Adj u v) :
    (C.labelGraph 0).Adj u v ∨ (C.labelGraph 1).Adj u v := by
  match hc : C ⟨s(u, v), hadj⟩ with
  | 0 => exact Or.inl ((EdgeLabeling.labelGraph_adj u v).mpr ⟨hadj, hc⟩)
  | 1 => exact Or.inr ((EdgeLabeling.labelGraph_adj u v).mpr ⟨hadj, hc⟩)

private lemma labelGraph_one_eq_of_forall_not_zero {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) (hno : ∀ u v : V, ¬ (C.labelGraph 0).Adj u v) :
    C.labelGraph 1 = G := by
  ext u v
  exact ⟨fun h ↦ C.labelGraph_le h,
    fun h ↦ (labelGraph_zero_or_one_of_adj C h).resolve_left (hno u v)⟩

private lemma degree_labelGraph_zero_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)) (u : V) :
    (C.labelGraph 0).degree u + (C.labelGraph 1).degree u = G.degree u := by
  classical
  have hunion :
      (C.labelGraph 0).neighborFinset u ∪ (C.labelGraph 1).neighborFinset u =
        G.neighborFinset u := by
    ext v
    simp only [Finset.mem_union, mem_neighborFinset]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ C.labelGraph_le h0) (fun h1 ↦ C.labelGraph_le h1),
      fun h ↦ labelGraph_zero_or_one_of_adj C h⟩
  have hdisj :
      Disjoint ((C.labelGraph 0).neighborFinset u) ((C.labelGraph 1).neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hv0 hv1
    obtain ⟨h0, hc0⟩ := hv0
    obtain ⟨_, hc1⟩ := hv1
    exact zero_ne_one (hc0.symm.trans hc1)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma degree_induce_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : ↥(S : Set V)) :
    G.degree v.1 - (Fintype.card V - #S) ≤ (G.induce (S : Set V)).degree v := by
  classical
  have hmap :
      ((G.induce (S : Set V)).neighborFinset v).map (Function.Embedding.subtype _) =
        G.neighborFinset v.1 ∩ S := by
    ext w
    simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coe_subtype, Subtype.exists,
      Finset.mem_coe, induce_adj, Finset.mem_inter]
    exact ⟨fun ⟨_, hwS, hadj, rfl⟩ ↦ ⟨hadj, hwS⟩, fun ⟨hadj, hwS⟩ ↦ ⟨w, hwS, hadj, rfl⟩⟩
  have hsub : G.neighborFinset v.1 ⊆ (G.neighborFinset v.1 ∩ S) ∪ (Finset.univ \ S) := by
    intro w hw
    by_cases hwS : w ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwS⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩)
  have hle : G.degree v.1 ≤ #(G.neighborFinset v.1 ∩ S) + (Fintype.card V - #S) := by
    calc G.degree v.1 = #(G.neighborFinset v.1) := (G.card_neighborFinset_eq_degree v.1).symm
      _ ≤ #((G.neighborFinset v.1 ∩ S) ∪ (Finset.univ \ S)) := Finset.card_le_card hsub
      _ ≤ #(G.neighborFinset v.1 ∩ S) + #(Finset.univ \ S) := Finset.card_union_le _ _
      _ = #(G.neighborFinset v.1 ∩ S) + (Fintype.card V - #S) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hind : (G.induce (S : Set V)).degree v = #(G.neighborFinset v.1 ∩ S) := by
    rw [← card_neighborFinset_eq_degree, ← hmap, Finset.card_map]
  omega

private lemma labelGraph_pullback_induce {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) (S : Set V) (k : Fin 2) :
    (C.pullback (Embedding.induce (G := G) S).toHom).labelGraph k =
      (C.labelGraph k).induce S := by
  ext x y
  simp only [EdgeLabeling.labelGraph_adj, induce_adj, EdgeLabeling.pullback_apply]
  rfl

private lemma top_succ_isContained_of_induce {V : Type*} {H : SimpleGraph V} {S : Finset V}
    {u : V} (hS : ∀ x ∈ S, H.Adj u x) {r' : ℕ}
    (hcont : (⊤ : SimpleGraph (Fin r')) ⊑ H.induce (S : Set V)) :
    (⊤ : SimpleGraph (Fin (r' + 1))) ⊑ H := by
  obtain ⟨f⟩ := hcont
  let g : Fin (r' + 1) → V := Fin.cases u (fun i ↦ (f i).1)
  have hg_inj : Function.Injective g := by
    intro a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab
    · rfl
    · change u = (f j).1 at hab
      exact absurd (hab ▸ hS (f j).1 (f j).2) (H.loopless.irrefl u)
    · change (f i).1 = u at hab
      exact absurd (hab.symm ▸ hS (f i).1 (f i).2) (H.loopless.irrefl u)
    · change (f i).1 = (f j).1 at hab
      exact congrArg Fin.succ (f.injective (Subtype.ext hab))
  refine ⟨⟨⟨g, fun {a b} ↦ ?_⟩, hg_inj⟩⟩
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab
  · exact absurd rfl hab
  · exact hS (f j).1 (f j).2
  · exact (hS (f i).1 (f i).2).symm
  · have hij : i ≠ j := fun h ↦ hab (congrArg Fin.succ h)
    exact f.toHom.map_adj hij

/-! ### 2. Clique–Path Minimum-Degree Ramsey Theorem -/

private lemma isEdgeRamsey₂_completeGraph_pathGraph_aux {t : ℕ} (ht : 2 ≤ t) :
    ∀ (r : ℕ), 2 ≤ r →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (r - 1) * (t - 1) + 1 ≤ Fintype.card V →
        Fintype.card V - ⌈(t : ℚ) / 2⌉₊ ≤ G.minDegree →
        G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro V _ G _ hn hdeg
    classical
    rw [isEdgeRamsey₂_iff]
    intro C
    by_cases hred : ∃ u v : V, (C.labelGraph 0).Adj u v
    · obtain ⟨u, v, hadjR⟩ := hred
      exact Or.inl (top_two_isContained_of_adj hadjR)
    · push Not at hred
      right
      rw [labelGraph_one_eq_of_forall_not_zero C hred]
      set n := Fintype.card V
      have htn : t ≤ n := by omega
      have hceil : ⌈(t : ℚ) / 2⌉₊ = (t + 1) / 2 := natCeil_div_two t
      have hmin_ge : n / 2 ≤ G.minDegree := by omega
      have hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → n - 1 ≤ G.degree u + G.degree v := by
        intro u v _ _
        have hu := hmin_ge.trans (G.minDegree_le_degree u)
        have hv := hmin_ge.trans (G.minDegree_le_degree v)
        omega
      obtain ⟨u, v, p, hp⟩ := exists_isHamiltonian_walk_of_ore (by omega : 1 ≤ Fintype.card V) hore
      have hplen : p.length + 1 = n := by
        have hpeq := hp.length_eq
        omega
      have hpath_n : pathGraph n ⊑ G := hplen ▸ hp.isPath.isContained_pathGraph
      exact (pathGraph_isContained_of_le htn).trans hpath_n
  | succ r' hr' ih =>
    intro V _ G _ hn hdeg
    classical
    rw [Nat.add_sub_cancel] at hn
    rw [isEdgeRamsey₂_iff]
    intro C
    by_cases hblue : pathGraph t ⊑ C.labelGraph 1
    · exact Or.inr hblue
    · left
      let R := C.labelGraph 0
      let B := C.labelGraph 1
      set n := Fintype.card V
      have hceil : ⌈(t : ℚ) / 2⌉₊ = (t + 1) / 2 := natCeil_div_two t
      have htn : t ≤ n := by
        have h1 : 1 * (t - 1) ≤ r' * (t - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      by_cases hhigh : ∃ u : V, n - t + 1 ≤ R.degree u
      · obtain ⟨u, hu_deg⟩ := hhigh
        let S : Finset V := R.neighborFinset u
        have hS_card : #S = R.degree u := R.card_neighborFinset_eq_degree u
        have hS_lb : (r' - 1) * (t - 1) + 1 ≤ #S := by
          have hsplit : (r' - 1) * (t - 1) + (t - 1) = r' * (t - 1) := by
            calc (r' - 1) * (t - 1) + (t - 1) = (r' - 1 + 1) * (t - 1) := by ring
              _ = r' * (t - 1) := by rw [Nat.sub_add_cancel (by omega)]
          omega
        have hS_pos : 0 < #S := by omega
        have : Nonempty ↥(S : Set V) := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hS_pos
          exact ⟨⟨x, hx⟩⟩
        let G' := G.induce (S : Set V)
        have hcard_S : Fintype.card ↥(S : Set V) = #S := by
          rw [← Set.toFinset_card, Finset.toFinset_coe]
        have hS_le_n : #S ≤ n := Finset.card_le_univ S
        have hG'_min : Fintype.card ↥(S : Set V) - ⌈(t : ℚ) / 2⌉₊ ≤ G'.minDegree := by
          rw [hcard_S]
          refine le_minDegree_of_forall_le_degree G' _ fun v ↦ ?_
          have hv_ind : G.degree v.1 - (n - #S) ≤ G'.degree v := degree_induce_ge G S v
          have hv_G := hdeg.trans (G.minDegree_le_degree v.1)
          omega
        have hG'_n : (r' - 1) * (t - 1) + 1 ≤ Fintype.card ↥(S : Set V) := by
          rwa [hcard_S]
        let emb : Copy G' G := (Embedding.induce (G := G) (S : Set V)).toCopy
        let C' : G'.EdgeLabeling (Fin 2) := C.pullback emb.toHom
        rcases isEdgeRamsey₂_iff.mp (ih G' hG'_n hG'_min) C' with hred' | hblue'
        · rw [labelGraph_pullback_induce C (S : Set V) 0] at hred'
          exact top_succ_isContained_of_induce (fun x hx ↦ (R.mem_neighborFinset u x).mp hx) hred'
        · exact (hblue (hblue'.trans (emb.isContained_labelGraph_pullback C 1))).elim
      · push Not at hhigh
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < n)
        have hB_min : t / 2 ≤ B.minDegree := by
          refine le_minDegree_of_forall_le_degree B _ fun u ↦ ?_
          have hsum : R.degree u + B.degree u = G.degree u := degree_labelGraph_zero_add_one C u
          have huG := hdeg.trans (G.minDegree_le_degree u)
          have huR : R.degree u ≤ n - t := Nat.lt_succ_iff.mp (hhigh u)
          omega
        have hB_free : (pathGraph t).Free B := hblue
        obtain ⟨P, hP⟩ :=
          exists_finpartition_connectedComponent_isHamiltonian_walk (by omega : 1 ≤ t) hB_free
            hB_min
        have hcomp : ∀ A ∈ P.parts, ∃ C_B : B.ConnectedComponent, (A : Set V) = C_B.supp :=
          fun A hA ↦ (hP A hA).2.2.1
        have hub_parts : ∀ A ∈ P.parts, #A ≤ t - 1 := fun A hA ↦ (hP A hA).2.1
        have hm_ge : r' + 1 ≤ #P.parts := by
          have hsum_ub : n ≤ #P.parts * (t - 1) := by
            calc n = ∑ A ∈ P.parts, #A := by simpa [n] using P.sum_card_parts.symm
              _ ≤ ∑ _ ∈ P.parts, (t - 1) := Finset.sum_le_sum hub_parts
              _ = #P.parts * (t - 1) := by rw [Finset.sum_const, smul_eq_mul]
          by_contra hlt_m
          have hm_le : #P.parts ≤ r' := by omega
          have hmul : #P.parts * (t - 1) ≤ r' * (t - 1) := Nat.mul_le_mul_right _ hm_le
          omega
        have hcompl_deg : ∀ x : V, Gᶜ.degree x ≤ ⌈(t : ℚ) / 2⌉₊ - 1 := fun x ↦ by
          have hsum_c : Gᶜ.degree x + G.degree x = n - 1 := by
            rw [degree_compl]
            have := G.degree_lt_card_verts x
            omega
          have hxG := hdeg.trans (G.minDegree_le_degree x)
          omega
        have hdom_compl : ∀ S : Finset (Finset V), S ⊆ P.parts →
            ∀ X : Finset V, X ⊆ S.biUnion id →
              (#X : ℤ) ≤ 2 * ((#S : ℤ) - (#P.parts : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1) →
              ¬ ∀ v ∈ S.biUnion id, ∃ x ∈ X, Gᶜ.Adj v x := by
          intro S hS_sub X _ hX_card hX_dom
          let Sc : Finset (Finset V) := P.parts \ S
          have hS_Sc : #S + #Sc = #P.parts := by
            rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
              Finset.union_sdiff_of_subset hS_sub]
          have hSc_le : #Sc ≤ r' := by omega
          have hX_le : #X ≤ 2 * (r' - #Sc) := by omega
          have hU_union : S.biUnion id ∪ Sc.biUnion id = Finset.univ := by
            calc S.biUnion id ∪ Sc.biUnion id = (S ∪ Sc).biUnion id := by
                  ext v
                  simp only [Finset.mem_union, Finset.mem_biUnion, id_eq]
                  exact ⟨fun h ↦ h.elim (fun ⟨a, ha, hv⟩ ↦ ⟨a, Or.inl ha, hv⟩)
                      fun ⟨a, ha, hv⟩ ↦ ⟨a, Or.inr ha, hv⟩,
                    fun ⟨a, ha, hv⟩ ↦ ha.elim (fun hS ↦ Or.inl ⟨a, hS, hv⟩)
                      fun hSc ↦ Or.inr ⟨a, hSc, hv⟩⟩
              _ = P.parts.biUnion id := by rw [Finset.union_sdiff_of_subset hS_sub]
              _ = Finset.univ := P.biUnion_parts
          have hSc_ub : #(Sc.biUnion id) ≤ #Sc * (t - 1) :=
            Finset.card_biUnion_le.trans <|
              (Finset.sum_le_sum fun A hA ↦ hub_parts A (Finset.sdiff_subset hA)).trans_eq
                (by rw [Finset.sum_const, smul_eq_mul])
          have hn_le_split : n ≤ #(S.biUnion id) + #Sc * (t - 1) := by
            have h1 : n ≤ #(S.biUnion id) + #(Sc.biUnion id) := by
              calc n = #(Finset.univ : Finset V) := Finset.card_univ.symm
                _ = #(S.biUnion id ∪ Sc.biUnion id) := by rw [hU_union]
                _ ≤ #(S.biUnion id) + #(Sc.biUnion id) := Finset.card_union_le _ _
            omega
          have hdom_sub : S.biUnion id ⊆ X.biUnion (fun x ↦ Gᶜ.neighborFinset x) := by
            intro v hv
            obtain ⟨x, hx, hadj⟩ := hX_dom v hv
            exact Finset.mem_biUnion.mpr ⟨x, hx, (Gᶜ.mem_neighborFinset x v).mpr hadj.symm⟩
          have hdom_ub : #(S.biUnion id) ≤ #X * (⌈(t : ℚ) / 2⌉₊ - 1) := by
            calc #(S.biUnion id) ≤ #(X.biUnion fun x ↦ Gᶜ.neighborFinset x) :=
                  Finset.card_le_card hdom_sub
              _ ≤ ∑ x ∈ X, #(Gᶜ.neighborFinset x) := Finset.card_biUnion_le
              _ = ∑ x ∈ X, Gᶜ.degree x :=
                  Finset.sum_congr rfl fun x _ ↦ Gᶜ.card_neighborFinset_eq_degree x
              _ ≤ ∑ _ ∈ X, (⌈(t : ℚ) / 2⌉₊ - 1) := Finset.sum_le_sum fun x _ ↦ hcompl_deg x
              _ = #X * (⌈(t : ℚ) / 2⌉₊ - 1) := by rw [Finset.sum_const, smul_eq_mul]
          have htwo_ceil : 2 * (⌈(t : ℚ) / 2⌉₊ - 1) ≤ t - 1 := by omega
          have hprod_ub : #(S.biUnion id) ≤ (r' - #Sc) * (t - 1) := by
            calc #(S.biUnion id) ≤ #X * (⌈(t : ℚ) / 2⌉₊ - 1) := hdom_ub
              _ ≤ (2 * (r' - #Sc)) * (⌈(t : ℚ) / 2⌉₊ - 1) := Nat.mul_le_mul_right _ hX_le
              _ = (r' - #Sc) * (2 * (⌈(t : ℚ) / 2⌉₊ - 1)) := by ring
              _ ≤ (r' - #Sc) * (t - 1) := Nat.mul_le_mul_left _ htwo_ceil
          have hsum_eq : (r' - #Sc) * (t - 1) + #Sc * (t - 1) = r' * (t - 1) := by
            calc (r' - #Sc) * (t - 1) + #Sc * (t - 1) = (r' - #Sc + #Sc) * (t - 1) := by ring
              _ = r' * (t - 1) := by rw [Nat.sub_add_cancel hSc_le]
          omega
        obtain ⟨I, hI_ind, hI_card, hI_inter⟩ :=
          exists_isIndepSet_finpartition_of_not_dominated Gᶜ P (by omega : 1 ≤ r' + 1) hm_ge
            hdom_compl
        let eI : Fin (r' + 1) ≃ ↥I :=
          (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI_card)).symm
        refine ⟨⟨⟨fun i ↦ (eI i).1, fun {i j} hij ↦ ?_⟩,
          fun i j h ↦ eI.injective (Subtype.ext h)⟩⟩
        set u := (eI i).1
        set v := (eI j).1
        have huI : u ∈ I := (eI i).2
        have hvI : v ∈ I := (eI j).2
        have huv : u ≠ v := fun h ↦ hij (eI.injective (Subtype.ext h))
        have hadjG : G.Adj u v := by
          by_contra hnotG
          exact hI_ind huI hvI huv ⟨huv, hnotG⟩
        obtain ⟨A, hA, huA⟩ := P.exists_mem (Finset.mem_univ u)
        obtain ⟨A', hA', hvA'⟩ := P.exists_mem (Finset.mem_univ v)
        have hAA' : A ≠ A' := by
          rintro rfl
          have htwo : 2 ≤ #(I ∩ A) := Finset.one_lt_card.mpr
            ⟨u, Finset.mem_inter.mpr ⟨huI, huA⟩, v, Finset.mem_inter.mpr ⟨hvI, hvA'⟩, huv⟩
          have hone := hI_inter A hA
          omega
        have hnotB : ¬ B.Adj u v := not_adj_of_mem_parts_of_ne hcomp hA hA' hAA' huA hvA'
        exact (labelGraph_zero_or_one_of_adj C hadjG).resolve_right hnotB

/-- For all `r, t : ℕ` and every finite simple graph `G` on `V` satisfying
`(r - 1) * (t - 1) + 1 ≤ Fintype.card V` and `Fintype.card V - ⌈(t : ℚ) / 2⌉₊ ≤ G.minDegree`,
`G` is two-color edge-Ramsey for `(K_r, P_t)`. -/
theorem isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ}
    (hn : (r - 1) * (t - 1) + 1 ≤ Fintype.card V)
    (hdeg : Fintype.card V - ⌈(t : ℚ) / 2⌉₊ ≤ G.minDegree) :
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
  rcases r with _ | _ | r₀
  · rw [isEdgeRamsey₂_iff]
    exact fun _ ↦ Or.inl ⟨⟨⟨Fin.elim0, fun {x} ↦ Fin.elim0 x⟩, fun x ↦ Fin.elim0 x⟩⟩
  · rw [isEdgeRamsey₂_iff]
    exact fun _ ↦ Or.inl ⟨⟨⟨fun _ ↦ v₀,
      fun {x y} (hxy : x ≠ y) ↦ absurd (Fin.ext (by omega)) hxy⟩,
      fun x y _ ↦ Fin.ext (by omega)⟩⟩
  · rcases t with _ | _ | t₀
    · rw [isEdgeRamsey₂_iff]
      exact fun _ ↦ Or.inr ⟨⟨⟨Fin.elim0, fun {x} ↦ Fin.elim0 x⟩, fun x ↦ Fin.elim0 x⟩⟩
    · rw [isEdgeRamsey₂_iff]
      refine fun _ ↦ Or.inr ⟨⟨⟨fun _ ↦ v₀, fun {x y} hxy ↦ ?_⟩,
        fun x y _ ↦ Fin.ext (by omega)⟩⟩
      rw [pathGraph_adj] at hxy
      omega
    · exact isEdgeRamsey₂_completeGraph_pathGraph_aux (by omega) (r₀ + 2) (by omega) G hn hdeg

/-- For `1 ≤ r` and `1 ≤ t`, every finite graph `G` on at least
`edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t)` vertices with minimum degree at least
`Fintype.card V - ⌈(t : ℚ) / 2⌉₊` is two-color edge-Ramsey for `(K_r, P_t)`. -/
theorem isEdgeRamsey₂_completeGraph_pathGraph_of_card_eq_edgeRamseyNumber₂ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hn : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) ≤ Fintype.card V)
    (hdeg : Fintype.card V - ⌈(t : ℚ) / 2⌉₊ ≤ G.minDegree) :
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin r)) (pathGraph t) := by
  rw [edgeRamseyNumber₂_completeGraph_pathGraph ht hr, Nat.mul_comm] at hn
  exact isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree G hn hdeg

/-! ### 3. Minimum-Degree Clique–Path Ramsey Conjecture at `r = 2` -/

/-- The minimum-degree clique–path Ramsey conjecture `CliquePathMinDegreeConjectureAt r` holds at
`r = 2`: for all `t, k : ℕ` and every finite graph `G` on `n` vertices with
`(t - 1) * k < n ≤ (t - 1) * (k + 1)` and
`n - ⌈(k / (k + 1)) * ⌈n / 1⌉₊⌉₊ ≤ G.minDegree`, `G` is two-color edge-Ramsey for `(K_2, P_t)`. -/
theorem cliquePathMinDegreeConjectureAt_two : CliquePathMinDegreeConjectureAt 2 := by
  rw [cliquePathMinDegreeConjectureAt_iff]
  intro V _ G _ t k hn_gt hn_le hdeg
  set n := Fintype.card V
  have hn_pos : 0 < n := by omega
  have hceil1 : ⌈(n : ℚ) / (((2 : ℕ) : ℚ) - 1)⌉₊ = n := by norm_num
  have hdeg' : n / (k + 1) ≤ G.minDegree := by
    rw [hceil1, ceil_div_mul_eq_sub_div n k] at hdeg
    have hdiv_le : n / (k + 1) ≤ n := Nat.div_le_self n (k + 1)
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hn_pos
    have hv₀ := G.minDegree_le_degree v₀
    have hlt := G.degree_lt_card_verts v₀
    simp only [Nat.zero_add, Nat.div_one] at hdeg'
    omega
  · rw [isEdgeRamsey₂_iff]
    intro C
    by_cases hred : ∃ u v : V, (C.labelGraph 0).Adj u v
    · obtain ⟨u, v, hadjR⟩ := hred
      exact Or.inl (top_two_isContained_of_adj hadjR)
    · push Not at hred
      right
      rw [labelGraph_one_eq_of_forall_not_zero C hred]
      have hpath := pathGraph_ceil_isContained_of_minDegree hk_pos hdeg'
      have ht_le : t ≤ ⌈(n : ℚ) / k⌉₊ := by
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · exact Nat.zero_le _
        · have hlt_ceil : t - 1 < ⌈(n : ℚ) / k⌉₊ := by
            rw [Nat.lt_ceil, lt_div_iff₀ (by positivity : (0 : ℚ) < (k : ℚ))]
            have hnat : (t - 1) * k < n := by simpa using hn_gt
            exact_mod_cast hnat
          omega
      exact (pathGraph_isContained_of_le ht_le).trans hpath

/-! ### 4. Intended-Domain Non-Vacuity Witness on `Fin 7` (`r = 3, t = 4`) -/

private def sevenVertexMatchingCompl : SimpleGraph (Fin 7) where
  Adj u v := u.val / 2 ≠ v.val / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance : DecidableRel sevenVertexMatchingCompl.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val / 2 ≠ v.val / 2))

/-- Intended-domain non-vacuity witness at `r = 3, t = 4`: on `Fin 7` (`7 = (3 - 1) * (4 - 1) + 1`),
the graph obtained by deleting the `3`-edge matching `{{0, 1}, {2, 3}, {4, 5}}` from `K_7` is
strictly sparser than `⊤`, has exact minimum degree `5 = 7 - ⌈(4 : ℚ) / 2⌉₊`, and satisfies all
hypotheses of `isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`, hence arrows `(K_3, P_4)`. -/
theorem sevenVertexMatchingCompl_clique_three_path_four_witness :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj),
      G ≠ ⊤ ∧
      Fintype.card (Fin 7) = (3 - 1) * (4 - 1) + 1 ∧
      G.minDegree = Fintype.card (Fin 7) - ⌈(4 : ℚ) / 2⌉₊ ∧
      G.minDegree = 5 ∧
      G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3)) (pathGraph 4) := by
  let G := sevenVertexMatchingCompl
  have hne_top : G ≠ ⊤ := by
    intro htop
    have hadj : G.Adj 0 1 := by
      rw [htop]
      exact (by decide : (0 : Fin 7) ≠ 1)
    exact absurd hadj (by decide)
  have hcard : Fintype.card (Fin 7) = (3 - 1) * (4 - 1) + 1 := by decide
  have hceil4 : ⌈(4 : ℚ) / 2⌉₊ = 2 := by simpa using natCeil_div_two 4
  have hmin5 : G.minDegree = 5 := by
    refine le_antisymm ?_ (le_minDegree_of_forall_le_degree G 5 fun v ↦ ?_)
    · exact (G.minDegree_le_degree 0).trans_eq (by decide)
    · fin_cases v <;> decide
  have hmin_eq : G.minDegree = Fintype.card (Fin 7) - ⌈(4 : ℚ) / 2⌉₊ := by
    rw [hmin5, Fintype.card_fin, hceil4]
  exact ⟨G, inferInstance, hne_top, hcard, hmin_eq, hmin5,
    isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree G hcard.symm.le hmin_eq.symm.le⟩

end SimpleGraph
