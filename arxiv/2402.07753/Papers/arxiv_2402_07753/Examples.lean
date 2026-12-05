module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fonseca Faraj, Ernestine Großmann,
   Felix Joos, Thomas Möller, Christian Schulz, "Engineering Weighted Connectivity Augmentation
   Algorithms", arXiv:2402.07753, https://arxiv.org/abs/2402.07753. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07753.LocalSearchAnalysis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Paper Examples and Non-Vacuity Witnesses

This module formalizes both concrete worked examples from Faraj, Großmann, Joos, Möller, and
Schulz, *Engineering Weighted Connectivity Augmentation Algorithms* (`arXiv:2402.07753`),
providing unconditional, intended-domain, non-degenerate joint-hypothesis witnesses for the
main definitions and theorems:

- **Figure 1 (`fig:cactus-contraction`, `main.tex:214-271`)**: the 7-vertex unweighted graph
  `fig1Graph` (`λ = 2`), its 4-vertex weighted cactus `fig1Cactus` (one tree edge of weight `2`
  plus a 3-cycle of edges of weight `1`), and the contraction map `fig1Map`, verified to satisfy
  `IsCactusRepresentation (simpleGraphWeight fig1Graph) fig1Cactus 2 fig1Map`, together with
  end-to-end witnesses for Theorem 1 (`cactus_solution_is_valid_simple_wcap`), Theorem 3
  (`DisposableCheckInstance`), and the exact ILP.
- **Figure 2 (`fig:example`, `main.tex:460-556`)**: the 8-vertex cycle cactus `fig2Cactus = C_8`
  with unit link costs, its 7-link initial spanning tree `fig2MST`, the 5-link inclusion-minimal
  `MSTConnect` solution `fig2MSTConnectSol` obtained by dropping the two disposable links, the
  exact `LS(3)` improving alternating-path swap `[1, 6, 2, 5]` (`L_out = {s(6, 1), s(5, 2)}`,
  `L_in = {s(6, 2)}`), the resulting globally optimal 4-link augmentation `fig2OptimalSol`
  (proved optimal over all valid augmentations), and a concrete `UnitCostLSInstance 3 4` witness.
-/

namespace Papers.arxiv_2402_07753

open Cslib.WeightedCut

public section

/-! ### Figure 1 (`fig:cactus-contraction`, `main.tex:214-271`) -/

section Figure1

/-- Undirected edge list of the 7-vertex graph in Figure 1 (`main.tex:232-242`), indexing TikZ
vertices `1..7` as `0..6`. -/
@[expose] def fig1EdgePairs : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (1, 4), (2, 4), (3, 4), (3, 5), (3, 6), (5, 6)]

/-- Computable adjacency indicator for `fig1Graph`. -/
@[expose] def fig1AdjBool (u v : Fin 7) : Bool :=
  (u, v) ∈ fig1EdgePairs || (v, u) ∈ fig1EdgePairs

/-- The 7-vertex unweighted simple graph `G` from Figure 1 (`main.tex:214-271`). -/
@[expose] def fig1Graph : SimpleGraph (Fin 7) where
  Adj u v := fig1AdjBool u v = true
  symm := ⟨fun u v h => by
    simp only [fig1AdjBool, Bool.or_eq_true] at h ⊢
    exact Or.symm h⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

/-- Decidability of adjacency in `fig1Graph`. -/
instance instDecidableRelFig1Graph : DecidableRel fig1Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (fig1AdjBool u v = true))

/-- Edge list of the 4-vertex cactus `C` in Figure 1 (`main.tex:262-265`), indexing TikZ
vertices `8..11` as `0..3` (tree edge `0-1`, triangle `1-2-3`). -/
@[expose] def fig1CactusPairs : List (Fin 4 × Fin 4) :=
  [(0, 1), (1, 2), (1, 3), (2, 3)]

/-- Computable adjacency indicator for `fig1Cactus`. -/
@[expose] def fig1CactusAdjBool (u v : Fin 4) : Bool :=
  (u, v) ∈ fig1CactusPairs || (v, u) ∈ fig1CactusPairs

/-- The 4-vertex cactus graph `C` from Figure 1 (`main.tex:252-265`). -/
@[expose] def fig1Cactus : SimpleGraph (Fin 4) where
  Adj u v := fig1CactusAdjBool u v = true
  symm := ⟨fun u v h => by
    simp only [fig1CactusAdjBool, Bool.or_eq_true] at h ⊢
    exact Or.symm h⟩
  loopless := ⟨fun u => by fin_cases u <;> decide⟩

/-- Decidability of adjacency in `fig1Cactus`. -/
instance instDecidableRelFig1Cactus : DecidableRel fig1Cactus.Adj :=
  fun u v => inferInstanceAs (Decidable (fig1CactusAdjBool u v = true))

/-- Contraction map `Π : Fin 7 → Fin 4` encoded by vertex colors in Figure 1
(`main.tex:219-225, 252-255`): orange `0 ↦ 0`, blue `1, 2, 3, 4 ↦ 1`, pink `5 ↦ 2`, black `6 ↦ 3`.
-/
@[expose] def fig1Map : Fin 7 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 3

/-- Vertex `0` of `fig1Cactus` has degree `1`, so no cycle can contain `0`. -/
private theorem fig1Cactus_zero_not_mem_cycle {v : Fin 4} {c : fig1Cactus.Walk v v}
    (hc : c.IsCycle) : (0 : Fin 4) ∉ c.support := by
  intro h0
  let c' := c.rotate 0 h0
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate h0).mpr hc
  have h1 : fig1Cactus.Adj 0 c'.snd := c'.adj_snd hc'.not_nil
  have h2 : fig1Cactus.Adj 0 c'.penultimate := by
    have hrev := c'.reverse.adj_snd hc'.reverse.not_nil
    simpa [SimpleGraph.Walk.snd_reverse] using hrev
  have hsnd1 : c'.snd = 1 := by
    generalize c'.snd = x at h1
    fin_cases x <;> first | rfl | exact absurd h1 (by decide)
  have hpen1 : c'.penultimate = 1 := by
    generalize c'.penultimate = x at h2
    fin_cases x <;> first | rfl | exact absurd h2 (by decide)
  have hnd_e : c'.edges.Nodup := hc'.edges_nodup
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  cases hce : c' with
  | nil => exact absurd hce hc'.ne_nil
  | @cons _ v1 _ _ p1 =>
    have hv1 : v1 = 1 := by rw [← hsnd1]; simp [hce]
    rw [hce, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd_e
    have hlen_p1 : 2 ≤ p1.length := by rw [hce, SimpleGraph.Walk.length_cons] at hlen; omega
    have hp1_ne : p1.edges ≠ [] := by
      intro h; have hl := p1.length_edges; rw [h, List.length_nil] at hl; omega
    have hrev_eq : c'.reverse.edges = p1.edges.reverse ++ [s(0, v1)] := by
      rw [SimpleGraph.Walk.edges_reverse, hce, SimpleGraph.Walk.edges_cons, List.reverse_cons]
    have hrev_cons : ∃ tl, c'.reverse.edges = s(0, (1 : Fin 4)) :: tl := by
      have hpen : (1 : Fin 4) = c'.reverse.snd := by
        rw [← hpen1]; exact (SimpleGraph.Walk.snd_reverse c').symm
      rw [hpen]
      cases hr : c'.reverse with
      | nil => exact absurd hr hc'.reverse.ne_nil
      | cons _ p2 => exact ⟨p2.edges, by simp⟩
    rcases hrev_cons with ⟨tl, htl⟩
    cases hpr : p1.edges.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hpr) hp1_ne
    | cons e0 es0 =>
      rw [hpr, List.cons_append, htl] at hrev_eq
      have he0 : s(0, (1 : Fin 4)) = e0 := (List.cons.inj hrev_eq).1
      have hmem : e0 ∈ p1.edges := by
        rw [← List.mem_reverse, hpr]; exact List.mem_cons_self
      rw [← he0, ← hv1] at hmem
      exact hnd_e.1 hmem

/-- Every cycle in `fig1Cactus` has edge set equal to the triangle `{s(1,2), s(1,3), s(2,3)}`. -/
private theorem fig1Cactus_cycle_edgeSet_eq {v : Fin 4} {c : fig1Cactus.Walk v v}
    (hc : c.IsCycle) :
    c.edgeSet = ({s(1, 2), s(1, 3), s(2, 3)} : Set (Sym2 (Fin 4))) := by
  have hsub : c.edges.toFinset ⊆ ({s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
    intro e he
    rw [List.mem_toFinset] at he
    have hedge : e ∈ fig1Cactus.edgeSet := c.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y =>
      have hx0 : x ≠ 0 := fun h => fig1Cactus_zero_not_mem_cycle hc
        (h ▸ c.fst_mem_support_of_mem_edges he)
      have hy0 : y ≠ 0 := fun h => fig1Cactus_zero_not_mem_cycle hc
        (h ▸ c.snd_mem_support_of_mem_edges he)
      have hadj : fig1Cactus.Adj x y := hedge
      fin_cases x <;> fin_cases y <;>
        first | exact absurd rfl hx0 | exact absurd rfl hy0 |
                exact absurd hadj (by decide) | decide
  have hcard : 3 ≤ c.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
    exact hc.three_le_length
  have hcard3 : ({s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
  have heq_fin : c.edges.toFinset = {s(1, 2), s(1, 3), s(2, 3)} :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  ext e
  have hmem : e ∈ c.edgeSet ↔ e ∈ c.edges.toFinset := by simp [SimpleGraph.Walk.edgeSet]
  rw [hmem, heq_fin]
  simp

/-- `fig1Cactus` is a cactus graph. -/
theorem fig1Cactus_isCactus : IsCactus fig1Cactus where
  connected := by
    refine ⟨fun u v => ?_⟩
    have hr : ∀ x : Fin 4, fig1Cactus.Reachable 1 x := by
      intro x; fin_cases x
      · exact (show fig1Cactus.Adj 1 0 by decide).reachable
      · exact SimpleGraph.Reachable.refl 1
      · exact (show fig1Cactus.Adj 1 2 by decide).reachable
      · exact (show fig1Cactus.Adj 1 3 by decide).reachable
    exact (hr u).symm.trans (hr v)
  cycles_inter_subsingleton := fun _ _ p q hp hq hne => by
    exfalso
    exact hne (by rw [fig1Cactus_cycle_edgeSet_eq hp, fig1Cactus_cycle_edgeSet_eq hq])

/-- Edge `s(0, 1)` of `fig1Cactus` is a tree edge (bridge, weight `2`, doubled weight `4`). -/
theorem fig1Cactus_isTreeEdge_01 : IsTreeEdge fig1Cactus s(0, 1) := by
  rw [isTreeEdge_iff_no_cycle]
  refine ⟨by decide, fun u p hp hmem => ?_⟩
  exact fig1Cactus_zero_not_mem_cycle hp (p.fst_mem_support_of_mem_edges hmem)

/-- The triangle `1 - 2 - 3 - 1` in `fig1Cactus`. -/
private def fig1Triangle : fig1Cactus.Walk 1 1 :=
  SimpleGraph.Walk.cons (by decide : fig1Cactus.Adj 1 2)
    (SimpleGraph.Walk.cons (by decide : fig1Cactus.Adj 2 3)
      (SimpleGraph.Walk.cons (by decide : fig1Cactus.Adj 3 1) SimpleGraph.Walk.nil))

private theorem fig1Triangle_isCycle : fig1Triangle.IsCycle := by
  refine ⟨⟨⟨by decide⟩, by decide⟩, by decide⟩

/-- The cactus doubled edge weights of `fig1Cactus` (`k = 2`): `4` on `s(0, 1)` and `2` on the
triangle edges `s(1, 2), s(1, 3), s(2, 3)`. -/
private def fig1CactusWeightFn (u v : Fin 4) : ℕ :=
  if s(u, v) = s(0, 1) then 4
  else if fig1Cactus.Adj u v then 2
  else 0

private theorem cactusWeightDoubled_fig1Cactus (u v : Fin 4) :
    cactusWeightDoubled fig1Cactus 2 u v = fig1CactusWeightFn u v := by
  unfold fig1CactusWeightFn
  by_cases h01 : s(u, v) = s(0, 1)
  · simp only [h01, ↓reduceIte]
    have hadj : fig1Cactus.Adj u v := by
      have : s(u, v) ∈ fig1Cactus.edgeSet := h01 ▸ (by decide : s(0, 1) ∈ fig1Cactus.edgeSet)
      exact this
    have hbr : fig1Cactus.IsBridge s(u, v) := by
      rw [h01, SimpleGraph.isBridge_iff_forall_cycle_notMem (by decide : fig1Cactus.Adj 0 1)]
      intro w p hp hmem
      exact fig1Cactus_zero_not_mem_cycle hp (p.fst_mem_support_of_mem_edges hmem)
    exact cactusWeightDoubled_of_bridge hadj hbr
  · simp only [h01, ↓reduceIte]
    by_cases hadj : fig1Cactus.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hnb : ¬ fig1Cactus.IsBridge s(u, v) := by
        intro hb
        have hmem : s(u, v) ∈ fig1Triangle.edges := by
          fin_cases u <;> fin_cases v <;>
            first | exact absurd (by decide) h01 | exact absurd hadj (by decide) | decide
        exact (SimpleGraph.isBridge_iff_forall_cycle_notMem hadj).mp hb
          fig1Triangle fig1Triangle_isCycle hmem
      exact cactusWeightDoubled_of_not_bridge hadj hnb
    · simp only [hadj, ↓reduceIte]
      exact cactusWeightDoubled_eq_zero_of_not_adj hadj

private def fig1CactusCutWeight (A : Finset (Fin 4)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, fig1CactusWeightFn u v

private theorem cutWeight_fig1Cactus_eq (A : Finset (Fin 4)) :
    cutWeight (cactusWeightDoubled fig1Cactus 2) A = fig1CactusCutWeight A := by
  unfold cutWeight fig1CactusCutWeight
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact cactusWeightDoubled_fig1Cactus u v

/-- Computable cut weight of `fig1Graph`. -/
private def fig1GraphCutWeight (A : Finset (Fin 7)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, if fig1AdjBool u v then 1 else 0

private theorem cutWeight_fig1Graph_eq (A : Finset (Fin 7)) :
    cutWeight (simpleGraphWeight fig1Graph) A = fig1GraphCutWeight A := by
  unfold cutWeight fig1GraphCutWeight
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : fig1Graph.Adj u v
  · have hb : fig1AdjBool u v = true := h
    rw [simpleGraphWeight_apply_of_adj h, hb]
    rfl
  · have hb : fig1AdjBool u v = false := Bool.eq_false_iff.mpr h
    rw [simpleGraphWeight_apply_of_not_adj h, hb]
    rfl

/-- The `K_4` clique `{1, 2, 3, 4}` in `fig1Graph` cannot be split by any cut of weight `≤ 2`:
splitting a `K_4` into `s` and `4 - s` vertices (`1 ≤ s ≤ 3`) already crosses at least
`s * (4 - s) ≥ 3` clique edges. -/
private theorem fig1Graph_cut_monochromatic_K4 {A : Finset (Fin 7)}
    (hcut : cutWeight (simpleGraphWeight fig1Graph) A ≤ 2) :
    let K : Finset (Fin 7) := {1, 2, 3, 4}
    K ⊆ A ∨ Disjoint K A := by
  set K : Finset (Fin 7) := {1, 2, 3, 4}
  set S := K ∩ A
  set T := K \ A
  have hST_card : S.card + T.card = 4 := by
    have h1 := Finset.card_sdiff_add_card_inter K A
    have hK4 : K.card = 4 := by decide
    change (K ∩ A).card + (K \ A).card = 4
    omega
  have hge_prod : S.card * T.card ≤ cutWeight (simpleGraphWeight fig1Graph) A := by
    rw [cutWeight_fig1Graph_eq]
    unfold fig1GraphCutWeight
    have hS_sub : S ⊆ A := Finset.inter_subset_right
    have hT_sub : T ⊆ Finset.univ \ A := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
    have h1 : ∑ u ∈ S, ∑ v ∈ T, (if fig1AdjBool u v then 1 else 0) ≤
        ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, (if fig1AdjBool u v then 1 else 0) := by
      calc
        ∑ u ∈ S, ∑ v ∈ T, (if fig1AdjBool u v then 1 else 0)
            ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ A, (if fig1AdjBool u v then 1 else 0) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset hT_sub
        _ ≤ ∑ u ∈ A, ∑ v ∈ Finset.univ \ A, (if fig1AdjBool u v then 1 else 0) :=
              Finset.sum_le_sum_of_subset hS_sub
    have h2 : ∑ u ∈ S, ∑ v ∈ T, (if fig1AdjBool u v then 1 else 0) = S.card * T.card := by
      have hadj : ∀ u ∈ S, ∀ v ∈ T, fig1AdjBool u v = true := by
        intro u hu v hv
        have huK : u ∈ ({1, 2, 3, 4} : Finset (Fin 7)) := (Finset.mem_inter.mp hu).1
        have hvK : v ∈ ({1, 2, 3, 4} : Finset (Fin 7)) := (Finset.mem_sdiff.mp hv).1
        have hne : u ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ (Finset.mem_inter.mp hu).2)
        have hK4 : ∀ a b : Fin 7, a ∈ ({1, 2, 3, 4} : Finset (Fin 7)) →
            b ∈ ({1, 2, 3, 4} : Finset (Fin 7)) → a ≠ b → fig1AdjBool a b = true := by decide
        exact hK4 u v huK hvK hne
      calc
        ∑ u ∈ S, ∑ v ∈ T, (if fig1AdjBool u v then 1 else 0)
            = ∑ u ∈ S, ∑ _v ∈ T, 1 := Finset.sum_congr rfl fun u hu =>
                Finset.sum_congr rfl fun v hv => by simp [hadj u hu v hv]
        _ = S.card * T.card := by simp
    omega
  have hor : S.card = 0 ∨ T.card = 0 := by
    by_contra h
    push Not at h
    have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero h.1
    have hT1 : 1 ≤ T.card := Nat.pos_of_ne_zero h.2
    have h3 : 3 ≤ S.card * T.card := by
      have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · rw [h1]; omega
      · rw [h2]; omega
      · rw [h3]; omega
    omega
  rcases hor with hS0 | hT0
  · right
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hS0)
  · left
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hT0)

/-- Any cut of `fig1Graph` keeping `{1, 2, 3, 4}` monochromatic is the exact pullback of some
cut `c : Finset (Fin 4)` along `fig1Map`. -/
private theorem exists_pullback_of_monochromatic_K4 {A : Finset (Fin 7)}
    (hmono : ({1, 2, 3, 4} : Finset (Fin 7)) ⊆ A ∨ Disjoint ({1, 2, 3, 4} : Finset (Fin 7)) A) :
    ∃ c : Finset (Fin 4), pullbackCut fig1Map c = A := by
  refine ⟨A.image fig1Map, ?_⟩
  ext v
  rw [mem_pullbackCut]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hwA, hmap⟩
    by_cases hv : v ∈ ({1, 2, 3, 4} : Finset (Fin 7))
    · have hw : w ∈ ({1, 2, 3, 4} : Finset (Fin 7)) := by
        fin_cases v <;> fin_cases w <;>
          first | exact absurd hv (by decide) | exact absurd hmap (by decide) | decide
      rcases hmono with hsub | hdisj
      · exact hsub hv
      · exact absurd hwA (Finset.disjoint_left.mp hdisj hw)
    · have hvw : v = w := by
        fin_cases v <;> fin_cases w <;>
          first | exact absurd (by decide) hv | exact absurd hmap (by decide) | rfl
      exact hvw ▸ hwA
  · intro hvA
    exact ⟨v, hvA, rfl⟩

/-- Exact cut-weight identity on all 16 pullbacks along `fig1Map` (checked on `Finset (Fin 4)`). -/
private theorem fig1Graph_cutWeight_pullback (c : Finset (Fin 4)) :
    2 * fig1GraphCutWeight (Finset.univ.filter fun v => fig1Map v ∈ c) = fig1CactusCutWeight c := by
  revert c
  decide

/-- **Figure 1 (`fig:cactus-contraction`, `main.tex:214-271`)**: `fig1Cactus` with `k = 2` and
contraction `fig1Map` is an exact cactus representation of `fig1Graph`. -/
theorem fig1_isCactusRepresentation :
    IsCactusRepresentation (simpleGraphWeight fig1Graph) fig1Cactus 2 fig1Map := by
  have hpb_eq : ∀ c : Finset (Fin 4),
      pullbackCut fig1Map c = Finset.univ.filter fun v => fig1Map v ∈ c := fun c => by
    ext v; simp [mem_pullbackCut]
  have hminG : minCut (simpleGraphWeight fig1Graph) = 2 := by
    apply le_antisymm
    · have hnt : IsNonTrivialCut ({0} : Finset (Fin 7)) :=
        ⟨Finset.singleton_nonempty 0, by decide⟩
      have hle := minCut_le_cutWeight (simpleGraphWeight fig1Graph) hnt
      rw [cutWeight_fig1Graph_eq] at hle
      exact hle.trans (by decide)
    · rw [le_minCut_iff (by decide : 2 ≤ Fintype.card (Fin 7))]
      intro A hnt
      by_contra hlt
      have hle2 : cutWeight (simpleGraphWeight fig1Graph) A ≤ 2 := by omega
      obtain ⟨c, rfl⟩ := exists_pullback_of_monochromatic_K4 (fig1Graph_cut_monochromatic_K4 hle2)
      rw [hpb_eq, cutWeight_fig1Graph_eq] at hlt
      have hnt' : (Finset.univ.filter fun v => fig1Map v ∈ c).Nonempty ∧
          Finset.univ.filter (fun v => fig1Map v ∈ c) ≠ Finset.univ := by
        rw [← hpb_eq]; exact hnt
      have hall : ∀ d : Finset (Fin 4),
          (Finset.univ.filter fun v => fig1Map v ∈ d).Nonempty →
          Finset.univ.filter (fun v => fig1Map v ∈ d) ≠ Finset.univ →
          2 ≤ fig1GraphCutWeight (Finset.univ.filter fun v => fig1Map v ∈ d) := by decide
      have := hall c hnt'.1 hnt'.2
      omega
  have hminC : minCut (cactusWeightDoubled fig1Cactus 2) = 4 := by
    simpa using minCut_cactusWeightDoubled fig1Cactus_isCactus
      (by decide : 2 ≤ Fintype.card (Fin 4)) 2
  refine ⟨fig1Cactus_isCactus, by omega, hminG, ?_, ?_⟩
  · intro c hc
    rw [mem_minCuts_iff, hminC, cutWeight_fig1Cactus_eq] at hc
    rw [mem_minCuts_iff, hminG, hpb_eq, cutWeight_fig1Graph_eq]
    change ((Finset.univ.filter fun v => fig1Map v ∈ c).Nonempty ∧
      Finset.univ.filter (fun v => fig1Map v ∈ c) ≠ Finset.univ) ∧
      fig1GraphCutWeight (Finset.univ.filter fun v => fig1Map v ∈ c) = 2
    change (c.Nonempty ∧ c ≠ Finset.univ) ∧ fig1CactusCutWeight c = 4 at hc
    revert c hc
    decide
  · intro A hA
    rw [mem_minCuts_iff, hminG] at hA
    obtain ⟨c, hc_pb⟩ := exists_pullback_of_monochromatic_K4
      (fig1Graph_cut_monochromatic_K4 hA.2.le)
    refine ⟨c, ?_, hc_pb⟩
    rw [mem_minCuts_iff, hminC, cutWeight_fig1Cactus_eq]
    have hnt_c : IsNonTrivialCut c := isNonTrivialCut_of_pullbackCut fig1Map (hc_pb.symm ▸ hA.1)
    rw [← hc_pb, hpb_eq, cutWeight_fig1Graph_eq] at hA
    have hc_wt : fig1CactusCutWeight c = 4 := by
      have := fig1Graph_cutWeight_pullback c
      omega
    exact ⟨hnt_c, hc_wt⟩

/-- Explicit link lift for Figure 1 mapping cactus links `{s(0, 2), s(0, 3), s(0, 1)}` back to
`L = {s(0, 5), s(0, 6), s(0, 3)}` (all disjoint from `fig1Graph.edgeSet`). -/
private def fig1Lift : Sym2 (Fin 4) → Sym2 (Fin 7) :=
  Sym2.lift ⟨fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 2 => s(0, 5)
    | 0, 3 => s(0, 6)
    | _, _ => s(0, 3),
    fun a b => by simp only [Nat.min_comm, Nat.max_comm]⟩

/-- **Joint non-vacuity witness for Theorem 1 (`thm:sol`) and Exact ILP (`eq:ilp`) on Figure 1**:
augmenting `fig1Cactus` with `S_c = {s(0, 2), s(0, 3)}` lifts via `fig1Map` to the 2-link simple
augmentation `S_G = {s(0, 5), s(0, 6)}` of `fig1Graph`, raising its edge connectivity from `2` to
at least `3`. -/
theorem fig1_theorem1_and_ilp_witness :
    let L : Finset (Sym2 (Fin 7)) := {s(0, 5), s(0, 6), s(0, 3)}
    let S : Finset (Sym2 (Fin 7)) := {s(0, 5), s(0, 6)}
    IsValidSimpleWCAP fig1Graph L S ∧
    fig1Graph.IsEdgeConnected 2 ∧
    (fig1Graph ⊔ linkSimpleGraph S).IsEdgeConnected 3 ∧
    IsILPFeasible (simpleGraphWeight fig1Graph) L (indicatorOfFinset S) := by
  let L : Finset (Sym2 (Fin 7)) := {s(0, 5), s(0, 6), s(0, 3)}
  let S : Finset (Sym2 (Fin 7)) := {s(0, 5), s(0, 6)}
  let Sc : Finset (Sym2 (Fin 4)) := {s(0, 2), s(0, 3)}
  have hSc_sub : Sc ⊆ cactusLinks fig1Map L := by
    intro e he
    rw [mem_cactusLinks_iff]
    have hcases : e = s(0, 2) ∨ e = s(0, 3) := by simpa [Sc] using he
    rcases hcases with rfl | rfl
    · exact ⟨⟨s(0, 5), by decide, by decide⟩, by decide⟩
    · exact ⟨⟨s(0, 6), by decide, by decide⟩, by decide⟩
  have hSc : IsValidWCAP (cactusWeightDoubled fig1Cactus 2) (cactusLinks fig1Map L) Sc 2 := by
    have hminC : minCut (cactusWeightDoubled fig1Cactus 2) = 4 := by
      simpa using minCut_cactusWeightDoubled fig1Cactus_isCactus
        (by decide : 2 ≤ Fintype.card (Fin 4)) 2
    rw [isValidWCAP_iff_coversAllMinCuts (by decide : 2 ≤ Fintype.card (Fin 4))
      (cactusWeightDoubled fig1Cactus 2) hSc_sub (by decide) (by omega),
      coversAllMinCuts_iff]
    intro c hc
    rw [mem_minCuts_iff, hminC, cutWeight_fig1Cactus_eq] at hc
    change (c.Nonempty ∧ c ≠ Finset.univ) ∧ fig1CactusCutWeight c = 4 at hc
    have hex : ∃ l ∈ Sc,
        Sym2.lift ⟨fun u v => decide ((u ∈ c ∧ v ∉ c) ∨ (v ∈ c ∧ u ∉ c)),
          fun _ _ => by simp [or_comm]⟩ l = true := by
      revert c hc
      decide
    rcases hex with ⟨l, hl, hcov⟩
    refine ⟨l, hl, ?_⟩
    induction l using Sym2.ind with
    | _ u v =>
      rw [linkCoversCut_mk_iff]
      simpa [and_comm] using hcov
  have hlift : IsLinkLift fig1Map L (fun _ => (1 : ℝ)) fig1Lift := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rw [mem_cactusLinks_iff] at he
      rcases he with ⟨⟨l, hl, rfl⟩, hnd⟩
      revert l hl hnd
      decide
    · intro e he
      rw [mem_cactusLinks_iff] at he
      rcases he with ⟨⟨l, hl, rfl⟩, hnd⟩
      revert l hl hnd
      decide
    · intro e _ _ _ _
      exact le_rfl
  have hdisj : ∀ l ∈ L, l ∉ fig1Graph.edgeSet := by
    intro l hl
    have hcases : l = s(0, 5) ∨ l = s(0, 6) ∨ l = s(0, 3) := by simpa [L] using hl
    rcases hcases with rfl | rfl | rfl <;> decide
  have hImg : Sc.image fig1Lift = S := by decide
  have hvalid0 := cactus_solution_is_valid_simple_wcap (by decide : 2 ≤ Fintype.card (Fin 7))
    (by decide : 2 ≤ Fintype.card (Fin 4)) fig1_isCactusRepresentation hdisj hlift hSc
  have hvalid : IsValidSimpleWCAP fig1Graph L S := hImg ▸ hvalid0.1
  have hec2 : fig1Graph.IsEdgeConnected 2 := by
    change fig1Graph.IsEdgeConnected ((2 : ℕ) : ℕ∞)
    rw [isEdgeConnected_iff_le_minCut (by decide : 2 ≤ Fintype.card (Fin 7)) fig1Graph 2]
    exact fig1_isCactusRepresentation.minCut_eq.ge
  have hec3 : (fig1Graph ⊔ linkSimpleGraph S).IsEdgeConnected 3 := by
    have h3 := hvalid.edgeConnected_succ
    rw [fig1_isCactusRepresentation.minCut_eq] at h3
    simpa using h3
  have hilp : IsILPFeasible (simpleGraphWeight fig1Graph) L (indicatorOfFinset S) := by
    have hcovG : CoversAllMinCuts (simpleGraphWeight fig1Graph) S :=
      (isValidSimpleWCAP_iff_coversAllMinCuts (by decide : 2 ≤ Fintype.card (Fin 7)) fig1Graph
        hvalid.subset hvalid.no_diag hdisj).mp hvalid
    have hbin : ∀ l ∈ L, indicatorOfFinset S l = 0 ∨ indicatorOfFinset S l = 1 := fun l _ => by
      rw [indicatorOfFinset_apply]; split_ifs <;> simp
    rw [isILPFeasible_iff_coversAllMinCuts (simpleGraphWeight fig1Graph) hbin,
      ilpSupport_indicatorOfFinset hvalid.subset]
    exact hcovG
  exact ⟨hvalid, hec2, hec3, hilp⟩

/-- **Joint non-vacuity witness for Theorem 3 (`DisposableCheckInstance`) on Figure 1**:
the spanning tree `F` with edges `{s(0, 2), s(0, 3), s(1, 2)}` on `fig1Cactus` has link `s(1, 2)`
disposable while keeping `{s(0, 2), s(0, 3)}` valid. -/
noncomputable def fig1DisposableWitness : DisposableCheckInstance where
  n := 4
  C := fig1Cactus
  decC := instDecidableRelFig1Cactus
  hC := fig1Cactus_isCactus
  k := 2
  hk := by omega
  F := linkSimpleGraph {s(0, 2), s(0, 3), s(1, 2)}
  decF := Classical.decRel _
  hF := by
    classical
    set E : Finset (Sym2 (Fin 4)) := {s(0, 2), s(0, 3), s(1, 2)}
    have hconn : (linkSimpleGraph E).Connected := by
      refine ⟨fun u v => ?_⟩
      have hr : ∀ x : Fin 4, (linkSimpleGraph E).Reachable 0 x := by
        intro x; fin_cases x
        · exact SimpleGraph.Reachable.refl 0
        · exact (((linkSimpleGraph_adj E 0 2).mpr (by decide)).reachable).trans
            (((linkSimpleGraph_adj E 2 1).mpr (by decide)).reachable)
        · exact ((linkSimpleGraph_adj E 0 2).mpr (by decide)).reachable
        · exact ((linkSimpleGraph_adj E 0 3).mpr (by decide)).reachable
      exact (hr u).symm.trans (hr v)
    have hedge : (linkSimpleGraph E).edgeFinset = E := by
      ext e; rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ x y => rw [SimpleGraph.mem_edgeSet, linkSimpleGraph_adj]; revert x y; decide
    have hcard : Nat.card ↑(linkSimpleGraph E).edgeSet + 1 = Nat.card (Fin 4) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
      change (linkSimpleGraph E).edgeFinset.card + 1 = Fintype.card (Fin 4)
      rw [hedge]; decide
    exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩).isAcyclic
  S := {s(0, 2), s(0, 3), s(1, 2)}
  hSF := by
    classical
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y => rw [SimpleGraph.mem_edgeSet, linkSimpleGraph_adj]; revert x y he; decide
  u := 1
  v := 2
  huv := by decide

end Figure1

/-! ### Figure 2 (`fig:example`, `main.tex:460-556`) -/

section Figure2

/-- The 8-cycle cactus `C_8` from Figure 2 (`main.tex:482`), mapping angles
`0°, 45°, 90°, 135°, 180°, 225°, 270°, 315°` to `0, 1, 2, 3, 4, 5, 6, 7`. -/
abbrev fig2Cactus : SimpleGraph (Fin 8) := cycleGraph 8

/-- Complete link set `K_8` (all 28 non-diagonal pairs on `Fin 8`, `main.tex:476-480`). -/
@[expose] def fig2AllLinks : Finset (Sym2 (Fin 8)) :=
  (Finset.univ : Finset (Sym2 (Fin 8))).filter fun e => ¬ e.IsDiag

/-- Uniform unit cost `c(l) = 1` from Figure 2 (`main.tex:461`: *"All links have weight 1"*). -/
def fig2UnitCost (_ : Sym2 (Fin 8)) : ℝ := 1

/-- Initial 7-edge spanning tree `L_MST` from Figure 2 (`main.tex:508-514`). -/
@[expose] def fig2MST : Finset (Sym2 (Fin 8)) :=
  {s(4, 0), s(1, 3), s(5, 7), s(6, 1), s(5, 2), s(5, 1), s(0, 6)}

/-- 5-link `MSTConnect` solution from Figure 2 (`main.tex:517-521`), obtained after dropping the
two disposable links `s(5, 1)` (`225°–45°`) and `s(0, 6)` (`0°–270°`). -/
@[expose] def fig2MSTConnectSol : Finset (Sym2 (Fin 8)) :=
  {s(4, 0), s(1, 3), s(5, 7), s(6, 1), s(5, 2)}

/-- Optimal 4-link augmentation from Figure 2 (`main.tex:493-496`), obtained from
`fig2MSTConnectSol` via the `LS(3)` alternating-path swap `[1, 6, 2, 5]`. -/
@[expose] def fig2OptimalSol : Finset (Sym2 (Fin 8)) :=
  {s(4, 0), s(1, 3), s(5, 7), s(6, 2)}

/-- `fig2Cactus` is a cactus graph. -/
theorem fig2Cactus_isCactus : IsCactus fig2Cactus := cycleGraph_isCactus (by omega)

/-- All 28 rooted arc intervals `(a, b)` with `1 ≤ a ≤ b ≤ 7` in `C_8`. -/
private def fig2RootedArcs : List (ℕ × ℕ) :=
  (List.range 7).flatMap fun a => (List.range (7 - a)).map fun d => (a + 1, a + 1 + d)

private def fig2ArcFinset (ab : ℕ × ℕ) : Finset (Fin 8) :=
  (Finset.univ : Finset (Fin 8)).filter fun v => ab.1 ≤ v.val ∧ v.val ≤ ab.2

private def fig2LinkCoversArcBool (ab : ℕ × ℕ) : Sym2 (Fin 8) → Bool :=
  Sym2.lift ⟨fun u v =>
    decide (((ab.1 ≤ u.val ∧ u.val ≤ ab.2) ∧ ¬ (ab.1 ≤ v.val ∧ v.val ≤ ab.2)) ∨
            ((ab.1 ≤ v.val ∧ v.val ≤ ab.2) ∧ ¬ (ab.1 ≤ u.val ∧ u.val ≤ ab.2))),
    fun _ _ => by simp [or_comm]⟩

private theorem fig2LinkCoversArcBool_eq_true (ab : ℕ × ℕ) (l : Sym2 (Fin 8)) :
    fig2LinkCoversArcBool ab l = true ↔ LinkCoversCut (fig2ArcFinset ab) l := by
  induction l using Sym2.ind with
  | _ u v =>
    rw [linkCoversCut_mk_iff]
    simp only [fig2LinkCoversArcBool, Sym2.lift_mk, decide_eq_true_eq, fig2ArcFinset,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private theorem cactusWeightDoubled_fig2 (u v : Fin 8) :
    cactusWeightDoubled fig2Cactus 2 u v = if fig2Cactus.Adj u v then 2 else 0 := by
  by_cases h : fig2Cactus.Adj u v
  · simp only [h, ↓reduceIte]
    have hnb : ¬ fig2Cactus.IsBridge s(u, v) := by
      obtain ⟨w, p, hp, hmem⟩ :=
        (isCycleEdge_iff_exists_cycle fig2Cactus s(u, v)).mp
          (cycleGraph_isCycleEdge (n := 8) (by omega) h)
      intro hb
      exact (SimpleGraph.isBridge_iff_forall_cycle_notMem h).mp hb p hp hmem
    exact cactusWeightDoubled_of_not_bridge h hnb
  · simp only [h, ↓reduceIte]
    exact cactusWeightDoubled_eq_zero_of_not_adj h

private def fin8Next (i : Fin 8) : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩

private def fin8Prev (i : Fin 8) : Fin 8 := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by omega)⟩

/-- Each directed cycle edge `(i, fin8Next i)` contributes `2` iff it crosses `A`. -/
private def fig2CrossEdge (A : Finset (Fin 8)) (i : Fin 8) : Prop :=
  (i ∈ A ∧ fin8Next i ∉ A) ∨ (i ∉ A ∧ fin8Next i ∈ A)

private instance (A : Finset (Fin 8)) (i : Fin 8) : Decidable (fig2CrossEdge A i) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private theorem cutWeight_fig2_eq_card_cross (A : Finset (Fin 8)) :
    cutWeight (cactusWeightDoubled fig2Cactus 2) A =
      2 * (Finset.univ.filter (fig2CrossEdge A)).card := by
  have hsum : cutWeight (cactusWeightDoubled fig2Cactus 2) A =
      ∑ u : Fin 8, ∑ v : Fin 8, if u ∈ A ∧ v ∉ A ∧ fig2Cactus.Adj u v then 2 else 0 := by
    unfold cutWeight
    have hA : ∑ u : Fin 8, ∑ v : Fin 8, (if u ∈ A ∧ v ∉ A ∧ fig2Cactus.Adj u v then 2 else 0) =
        ∑ u ∈ A, ∑ v : Fin 8, if u ∈ A ∧ v ∉ A ∧ fig2Cactus.Adj u v then 2 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      intro u _ hu
      refine Finset.sum_eq_zero fun v _ => by simp [hu]
    rw [hA]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hB : ∑ v : Fin 8, (if u ∈ A ∧ v ∉ A ∧ fig2Cactus.Adj u v then 2 else 0) =
        ∑ v ∈ Finset.univ \ A, if u ∈ A ∧ v ∉ A ∧ fig2Cactus.Adj u v then 2 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ A))]
      intro v _ hv
      have hvA : v ∈ A := by simpa using hv
      simp [hvA]
    rw [hB]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    rw [cactusWeightDoubled_fig2 u v]
    simp [hu, hvA]
  rw [hsum]
  have hrow : ∀ i : Fin 8,
      ∑ v : Fin 8, (if i ∈ A ∧ v ∉ A ∧ fig2Cactus.Adj i v then 2 else 0) =
      (if i ∈ A ∧ fin8Next i ∉ A then 2 else 0) + (if i ∈ A ∧ fin8Prev i ∉ A then 2 else 0) := by
    intro i
    have hsub : {fin8Next i, fin8Prev i} ⊆ (Finset.univ : Finset (Fin 8)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · have hne : fin8Next i ≠ fin8Prev i := by fin_cases i <;> decide
      rw [Finset.sum_pair hne]
      have h1 : fig2Cactus.Adj i (fin8Next i) := by fin_cases i <;> decide
      have h2 : fig2Cactus.Adj i (fin8Prev i) := by fin_cases i <;> decide
      simp [h1, h2]
    · intro v _ hv
      have hna : ¬ fig2Cactus.Adj i v := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        fin_cases i <;> fin_cases v <;>
          first | exact absurd rfl hv.1 | exact absurd rfl hv.2 | decide
      simp [hna]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hbij : ∑ i : Fin 8, (if i ∈ A ∧ fin8Prev i ∉ A then 2 else 0) =
      ∑ i : Fin 8, (if i ∉ A ∧ fin8Next i ∈ A then 2 else 0) := by
    refine Fintype.sum_equiv ⟨fin8Prev, fin8Next, fun i => by fin_cases i <;> decide,
      fun i => by fin_cases i <;> decide⟩ _ _ fun i => ?_
    have hpn : fin8Next (fin8Prev i) = i := by fin_cases i <;> decide
    simp [hpn, and_comm]
  rw [hbij, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin 8,
      (if i ∈ A ∧ fin8Next i ∉ A then 2 else 0) + (if i ∉ A ∧ fin8Next i ∈ A then 2 else 0) =
      if fig2CrossEdge A i then 2 else 0 := by
    intro i
    unfold fig2CrossEdge
    by_cases h1 : i ∈ A <;> by_cases h2 : fin8Next i ∈ A <;> simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.mul_comm]

/-- **Pure combinatorial characterization of the 28 rooted minimum cuts of `C_8`**: a nonempty
subset `A ⊆ Fin 8 \ {0}` has cut weight `4` iff `A = fig2ArcFinset ab` for some
`ab ∈ fig2RootedArcs`, avoiding any exponential `Finset (Fin 8)` enumeration. -/
private theorem fig2_rootedMinCuts_iff (A : Finset (Fin 8)) :
    A ∈ rootedMinCuts (cactusWeightDoubled fig2Cactus 2) (0 : Fin 8) ↔
      ∃ ab ∈ fig2RootedArcs, A = fig2ArcFinset ab := by
  have hmin : minCut (cactusWeightDoubled fig2Cactus 2) = 4 := by
    simpa using minCut_cactusWeightDoubled fig2Cactus_isCactus
      (by decide : 2 ≤ Fintype.card (Fin 8)) 2
  rw [mem_rootedMinCuts_iff, mem_minCuts_iff, hmin, cutWeight_fig2_eq_card_cross]
  constructor
  · rintro ⟨⟨⟨hne, _⟩, hwt⟩, h0⟩
    have hcard2 : (Finset.univ.filter (fig2CrossEdge A)).card = 2 := by omega
    let a : Fin 8 := A.min' hne
    let b : Fin 8 := A.max' hne
    have haA : a ∈ A := Finset.min'_mem A hne
    have hbA : b ∈ A := Finset.max'_mem A hne
    have ha_pos : 1 ≤ a.val := by
      have : a ≠ 0 := fun h => h0 (h ▸ haA)
      omega
    have hab : a.val ≤ b.val := Finset.min'_le A b hbA
    let eL : Fin 8 := ⟨a.val - 1, by omega⟩
    let eR : Fin 8 := b
    have heL : eL ∈ Finset.univ.filter (fig2CrossEdge A) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Or.inr ⟨?_, ?_⟩⟩
      · intro hmem
        have hle : a ≤ eL := Finset.min'_le A eL hmem
        have : a.val ≤ a.val - 1 := hle
        omega
      · have heq : fin8Next eL = a := by
          ext; dsimp only [fin8Next, eL]
          have : a.val - 1 + 1 = a.val := by omega
          rw [this, Nat.mod_eq_of_lt a.isLt]
        rwa [heq]
    have heR : eR ∈ Finset.univ.filter (fig2CrossEdge A) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Or.inl ⟨hbA, ?_⟩⟩
      intro hmem
      by_cases hb7 : b.val = 7
      · have h0eq : fin8Next b = 0 := by ext; simp [fin8Next, hb7]
        exact h0 (h0eq ▸ hmem)
      · have hle := Finset.le_max' A _ hmem
        have hlt : b.val + 1 < 8 := by omega
        have : (b.val + 1) % 8 ≤ b.val := hle
        rw [Nat.mod_eq_of_lt hlt] at this
        omega
    have heLR_ne : eL ≠ eR := by
      intro h
      have : a.val - 1 = b.val := congrArg Fin.val h
      omega
    have hArc : A = fig2ArcFinset (a.val, b.val) := by
      ext v
      simp only [fig2ArcFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        exact ⟨Finset.min'_le A v hv, Finset.le_max' A v hv⟩
      · rintro ⟨hlo, hhi⟩
        by_contra hvA
        let holes : Finset (Fin 8) :=
          Finset.univ.filter fun w => a.val ≤ w.val ∧ w.val ≤ b.val ∧ w ∉ A
        have hholes_ne : holes.Nonempty :=
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlo, hhi, hvA⟩⟩
        let c := holes.min' hholes_ne
        have hc_mem := Finset.mem_filter.mp (Finset.min'_mem holes hholes_ne)
        have hca : a.val < c.val := by
          have : a ≠ c := fun h => hc_mem.2.2.2 (by change c ∈ A; rw [← h]; exact haA)
          have : a.val ≤ c.val := hc_mem.2.1
          omega
        let eM : Fin 8 := ⟨c.val - 1, by omega⟩
        have heM_inA : eM ∈ A := by
          by_contra hnot
          have heM_hole : eM ∈ holes := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp only [eM]; omega, by dsimp only [eM]; omega, hnot⟩
          have := Finset.min'_le holes eM heM_hole
          have : c.val ≤ c.val - 1 := this
          omega
        have heM_cross : eM ∈ Finset.univ.filter (fig2CrossEdge A) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Or.inl ⟨heM_inA, ?_⟩⟩
          have heq : fin8Next eM = c := by
            ext; dsimp only [fin8Next, eM]
            have : c.val - 1 + 1 = c.val := by omega
            rw [this, Nat.mod_eq_of_lt c.isLt]
          rw [heq]
          exact hc_mem.2.2.2
        have heM_ne_L : eM ≠ eL := fun h => by
          have : c.val - 1 = a.val - 1 := congrArg Fin.val h; omega
        have heM_ne_R : eM ≠ eR := fun h => by
          have : c.val - 1 = b.val := congrArg Fin.val h; omega
        have hsub3 : ({eM, eL, eR} : Finset (Fin 8)) ⊆ Finset.univ.filter (fig2CrossEdge A) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact heM_cross
          · exact heL
          · exact heR
        have h3 := Finset.card_le_card hsub3
        have h3eq : ({eM, eL, eR} : Finset (Fin 8)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [heM_ne_L, heM_ne_R]),
            Finset.card_pair heLR_ne]
        omega
    refine ⟨(a.val, b.val), ?_, hArc⟩
    unfold fig2RootedArcs
    rw [List.mem_flatMap]
    refine ⟨a.val - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨b.val - a.val, List.mem_range.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  · rintro ⟨ab, hab, rfl⟩
    have hab_bounds : 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 7 := by
      unfold fig2RootedArcs at hab
      rw [List.mem_flatMap] at hab
      rcases hab with ⟨a, ha, h2⟩
      rw [List.mem_map] at h2
      rcases h2 with ⟨d, hd, rfl⟩
      rw [List.mem_range] at ha hd
      dsimp; omega
    have h0 : (0 : Fin 8) ∉ fig2ArcFinset ab := by
      simp [fig2ArcFinset]; omega
    have hne : (fig2ArcFinset ab).Nonempty := by
      refine ⟨⟨ab.1, by omega⟩, ?_⟩
      simp [fig2ArcFinset, hab_bounds.2.1]
    have hnu : fig2ArcFinset ab ≠ Finset.univ := fun h => h0 (h ▸ Finset.mem_univ 0)
    have hcross_eq : Finset.univ.filter (fig2CrossEdge (fig2ArcFinset ab)) =
        {⟨ab.1 - 1, by omega⟩, ⟨ab.2, by omega⟩} := by
      have hmem_arc : ∀ x : Fin 8, x ∈ fig2ArcFinset ab ↔ ab.1 ≤ x.val ∧ x.val ≤ ab.2 :=
        fun x => by simp [fig2ArcFinset]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, fig2CrossEdge, hmem_arc, Fin.ext_iff]
      have hi := i.isLt
      have hnxt : (fin8Next i).val = (i.val + 1) % 8 := rfl
      rw [hnxt]
      by_cases hi7 : i.val = 7
      · rw [hi7]; omega
      · have hmod : (i.val + 1) % 8 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    have hne2 : (⟨ab.1 - 1, by omega⟩ : Fin 8) ≠ ⟨ab.2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨⟨⟨hne, hnu⟩, ?_⟩, h0⟩
    rw [hcross_eq, Finset.card_pair hne2]

private def fig2IsValidListBool (S : Finset (Sym2 (Fin 8))) (Slist : List (Sym2 (Fin 8))) : Bool :=
  decide (S ⊆ fig2AllLinks) &&
    fig2RootedArcs.all fun ab => Slist.any (fig2LinkCoversArcBool ab)

private theorem fig2_isValidWCAP_iff_list {S : Finset (Sym2 (Fin 8))}
    {Slist : List (Sym2 (Fin 8))} (hSlist : ∀ l, l ∈ Slist ↔ l ∈ S) :
    IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks S 2 ↔
      fig2IsValidListBool S Slist = true := by
  unfold fig2IsValidListBool
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp_rw [List.any_eq_true, hSlist, fig2LinkCoversArcBool_eq_true]
  constructor
  · intro hS
    refine ⟨hS.subset, fun ab hab => ?_⟩
    have hcov := (isValidWCAP_iff_coversAllMinCuts (by decide : 2 ≤ Fintype.card (Fin 8))
      (cactusWeightDoubled fig2Cactus 2) hS.subset hS.no_diag (by omega)).mp hS
    rw [coversAllMinCuts_iff_rooted (isMultigraph_cactusWeightDoubled fig2Cactus 2) (0 : Fin 8) S]
      at hcov
    exact hcov (fig2ArcFinset ab) ((fig2_rootedMinCuts_iff _).mpr ⟨ab, hab, rfl⟩)
  · rintro ⟨hsub, hcov⟩
    have hnd : ∀ l ∈ S, ¬ l.IsDiag := fun l hl => by
      have := hsub hl
      simp only [fig2AllLinks, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    rw [isValidWCAP_iff_coversAllMinCuts (by decide : 2 ≤ Fintype.card (Fin 8))
      (cactusWeightDoubled fig2Cactus 2) hsub hnd (by omega),
      coversAllMinCuts_iff_rooted (isMultigraph_cactusWeightDoubled fig2Cactus 2) (0 : Fin 8) S]
    intro A hA
    obtain ⟨ab, hab, rfl⟩ := (fig2_rootedMinCuts_iff A).mp hA
    exact hcov ab hab

/-- **Figure 2 (`fig:example`, `main.tex:460-556`) full pipeline verification**:
1. `fig2MST` (7 links) is a valid augmentation of `C_8`;
2. Dropping `s(5, 1)` and then `s(0, 6)` preserves validity, yielding the inclusion-minimal
   5-link `MSTConnect` solution `fig2MSTConnectSol` (no single link is disposable);
3. The length-3 alternating path `p = [1, 6, 2, 5]` (`45°–270°–90°–225°`) is a valid
   `IsSwapCandidate` for `LS(3)` on `fig2MSTConnectSol`, transforming it into `fig2OptimalSol`
   of strictly lower cost `4 < 5`;
4. `fig2OptimalSol` is **globally optimal**: every valid WCAP augmentation `S` of `C_8` has
   cardinality at least `4` (and hence unit cost `≥ 4`). -/
theorem fig2_pipeline_and_optimality :
    IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks fig2MST 2 ∧
    IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks (fig2MST.erase s(5, 1)) 2 ∧
    (fig2MST.erase s(5, 1)).erase s(0, 6) = fig2MSTConnectSol ∧
    IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks fig2MSTConnectSol 2 ∧
    (∀ l ∈ fig2MSTConnectSol,
      ¬ IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks
        (fig2MSTConnectSol.erase l) 2) ∧
    (IsSwapCandidate fig2Cactus 2 fig2AllLinks fig2MSTConnectSol fig2UnitCost 3
        (swapIn fig2MSTConnectSol [1, 6, 2, 5]) (swapOut fig2MSTConnectSol [1, 6, 2, 5]) ∧
      applySwap fig2MSTConnectSol (swapIn fig2MSTConnectSol [1, 6, 2, 5])
        (swapOut fig2MSTConnectSol [1, 6, 2, 5]) = fig2OptimalSol) ∧
    IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks fig2OptimalSol 2 ∧
    setCost fig2UnitCost fig2OptimalSol = 4 ∧
    setCost fig2UnitCost fig2OptimalSol < setCost fig2UnitCost fig2MSTConnectSol ∧
    ∀ S, IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks S 2 →
      setCost fig2UnitCost fig2OptimalSol ≤ setCost fig2UnitCost S := by
  have hMST : IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks fig2MST 2 :=
    (fig2_isValidWCAP_iff_list
      (Slist := [s(4, 0), s(1, 3), s(5, 7), s(6, 1), s(5, 2), s(5, 1), s(0, 6)])
      (fun l => by simp [fig2MST])).mpr (by decide)
  have hDrop1 : IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks
      (fig2MST.erase s(5, 1)) 2 :=
    (fig2_isValidWCAP_iff_list
      (Slist := [s(4, 0), s(1, 3), s(5, 7), s(6, 1), s(5, 2), s(0, 6)])
      (fun l => by revert l; decide)).mpr (by decide)
  have hDropEq : (fig2MST.erase s(5, 1)).erase s(0, 6) = fig2MSTConnectSol := by decide
  have hSol5 : IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks fig2MSTConnectSol 2 :=
    (fig2_isValidWCAP_iff_list
      (Slist := [s(4, 0), s(1, 3), s(5, 7), s(6, 1), s(5, 2)])
      (fun l => by simp [fig2MSTConnectSol])).mpr (by decide)
  have hMin5 : ∀ l ∈ fig2MSTConnectSol,
      ¬ IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks
        (fig2MSTConnectSol.erase l) 2 := by
    intro l hl
    have hcases : l = s(4, 0) ∨ l = s(1, 3) ∨ l = s(5, 7) ∨ l = s(6, 1) ∨ l = s(5, 2) := by
      simpa [fig2MSTConnectSol] using hl
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [fig2_isValidWCAP_iff_list (Slist := [s(1, 3), s(5, 7), s(6, 1), s(5, 2)])
        (fun e => by revert e; decide)]; decide
    · rw [fig2_isValidWCAP_iff_list (Slist := [s(4, 0), s(5, 7), s(6, 1), s(5, 2)])
        (fun e => by revert e; decide)]; decide
    · rw [fig2_isValidWCAP_iff_list (Slist := [s(4, 0), s(1, 3), s(6, 1), s(5, 2)])
        (fun e => by revert e; decide)]; decide
    · rw [fig2_isValidWCAP_iff_list (Slist := [s(4, 0), s(1, 3), s(5, 7), s(5, 2)])
        (fun e => by revert e; decide)]; decide
    · rw [fig2_isValidWCAP_iff_list (Slist := [s(4, 0), s(1, 3), s(5, 7), s(6, 1)])
        (fun e => by revert e; decide)]; decide
  have hOpt : IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks fig2OptimalSol 2 :=
    (fig2_isValidWCAP_iff_list
      (Slist := [s(4, 0), s(1, 3), s(5, 7), s(6, 2)])
      (fun l => by simp [fig2OptimalSol])).mpr (by decide)
  have hSwapEq : applySwap fig2MSTConnectSol (swapIn fig2MSTConnectSol [1, 6, 2, 5])
      (swapOut fig2MSTConnectSol [1, 6, 2, 5]) = fig2OptimalSol := by decide
  have hCand : IsSwapCandidate fig2Cactus 2 fig2AllLinks fig2MSTConnectSol fig2UnitCost 3
      (swapIn fig2MSTConnectSol [1, 6, 2, 5]) (swapOut fig2MSTConnectSol [1, 6, 2, 5]) := by
    refine ⟨⟨[1, 6, 2, 5], ?_, rfl, rfl⟩, ?_, ?_⟩
    · refine ⟨by decide, by decide, by decide, ⟨true, ?_⟩⟩
      rw [pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_cons_cons, pathEdges_singleton]
      simp only [isAltEdgeSeq_cons]
      refine ⟨by decide, by decide, by decide, isAltEdgeSeq_nil _ _ false⟩
    · rw [isImprovingSwap_iff, setCost_eq_sum, setCost_eq_sum]
      have h1 : (swapIn fig2MSTConnectSol [1, 6, 2, 5]).card = 1 := by decide
      have h2 : (swapOut fig2MSTConnectSol [1, 6, 2, 5]).card = 2 := by decide
      simp [fig2UnitCost, h1, h2]
    · exact isNonTrivialSwap_of_isValidWCAP (by decide : 2 ≤ Fintype.card (Fin 8))
        fig2Cactus_isCactus 2 (by simpa [hSwapEq] using hOpt)
  have hCost4 : setCost fig2UnitCost fig2OptimalSol = 4 := by
    rw [setCost_eq_sum]
    have h4 : fig2OptimalSol.card = 4 := by decide
    simp [fig2UnitCost, h4]
  have hCost5 : setCost fig2UnitCost fig2MSTConnectSol = 5 := by
    rw [setCost_eq_sum]
    have h5 : fig2MSTConnectSol.card = 5 := by decide
    simp [fig2UnitCost, h5]
  have hGlobalOpt : ∀ S, IsValidWCAP (cactusWeightDoubled fig2Cactus 2) fig2AllLinks S 2 →
      setCost fig2UnitCost fig2OptimalSol ≤ setCost fig2UnitCost S := by
    intro S hS
    have hcov := (isValidWCAP_iff_coversAllMinCuts (by decide : 2 ≤ Fintype.card (Fin 8))
      (cactusWeightDoubled fig2Cactus 2) hS.subset hS.no_diag (by omega)).mp hS
    rw [coversAllMinCuts_iff] at hcov
    have hmin : minCut (cactusWeightDoubled fig2Cactus 2) = 4 := by
      simpa using minCut_cactusWeightDoubled fig2Cactus_isCactus
        (by decide : 2 ≤ Fintype.card (Fin 8)) 2
    have hinc : ∀ v : Fin 8, ∃ l ∈ S, v ∈ l := by
      intro v
      have hv_cut : ({v} : Finset (Fin 8)) ∈ minCuts (cactusWeightDoubled fig2Cactus 2) := by
        rw [mem_minCuts_iff, hmin, cutWeight_fig2_eq_card_cross]
        refine ⟨⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩, ?_⟩
        fin_cases v <;> decide
      obtain ⟨l, hlS, hcross⟩ := hcov {v} hv_cut
      refine ⟨l, hlS, ?_⟩
      induction l using Sym2.ind with
      | _ x y =>
        rw [linkCoversCut_mk_iff] at hcross
        simp only [Finset.mem_singleton] at hcross
        rcases hcross with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Sym2.mem_mk_left x y
        · exact Sym2.mem_mk_right x y
    have hcard8 : 8 ≤ 2 * S.card := by
      have hsub : (Finset.univ : Finset (Fin 8)) ⊆
          S.biUnion fun l => (Finset.univ : Finset (Fin 8)).filter (· ∈ l) := by
        intro v _
        rw [Finset.mem_biUnion]
        obtain ⟨l, hlS, hvl⟩ := hinc v
        exact ⟨l, hlS, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvl⟩⟩
      have hle2 : ∀ l : Sym2 (Fin 8),
          ((Finset.univ : Finset (Fin 8)).filter (· ∈ l)).card ≤ 2 := by
        intro l
        induction l using Sym2.ind with
        | _ x y =>
          have hs : (Finset.univ : Finset (Fin 8)).filter (· ∈ s(x, y)) ⊆ {x, y} := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            exact hz
          exact (Finset.card_le_card hs).trans Finset.card_le_two
      calc
        8 = (Finset.univ : Finset (Fin 8)).card := by decide
        _ ≤ (S.biUnion fun l => (Finset.univ : Finset (Fin 8)).filter (· ∈ l)).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ l ∈ S, ((Finset.univ : Finset (Fin 8)).filter (· ∈ l)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ S, 2 := Finset.sum_le_sum fun l _ => hle2 l
        _ = 2 * S.card := by simp [Nat.mul_comm]
    rw [hCost4, setCost_eq_sum]
    simp only [fig2UnitCost, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4le : (4 : ℕ) ≤ S.card := by omega
    exact_mod_cast h4le
  refine ⟨hMST, hDrop1, hDropEq, hSol5, hMin5, ⟨hCand, hSwapEq⟩, hOpt, hCost4, ?_, hGlobalOpt⟩
  linarith

/-- **Joint non-vacuity witness for Theorem 4 (`UnitCostLSInstance 3 4`) on Figure 2**:
`fig2Cactus` (`C_8`) with unit link costs, complete link pool `fig2AllLinks` (`28 ≤ 4 · 8`), and
initial `MSTConnect` solution `fig2MSTConnectSol` (`5 ≤ 8`). -/
def fig2UnitCostLSWitness : UnitCostLSInstance 3 4 where
  n := 8
  hn := by omega
  C := fig2Cactus
  decC := instDecidableRelCycleGraph 8
  hC := fig2Cactus_isCactus
  k_conn := 2
  hk := by omega
  Lc := fig2AllLinks
  L' := fig2AllLinks
  hL'_sub := Finset.Subset.refl _
  hL'_nd := fun l hl => by revert l hl; decide
  cost := fig2UnitCost
  hcost := fun _ _ => by simp [fig2UnitCost]
  S₀ := fig2MSTConnectSol
  hS₀ := fig2_pipeline_and_optimality.2.2.2.1
  hU_le := by decide
  c₀ := 1
  hc₀ := by norm_num
  huniform := fun _ _ => rfl
  hS₀_card := by decide

end Figure2

end

end Papers.arxiv_2402_07753
