/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.InfiniteEulerian.Characterization
public import PaperLib.Computability.TuringDegree.ErshovCompleteness
public import Papers.arxiv_2409_03113.EulerianGeneral
public import Papers.arxiv_2409_03113.EulerianOneEndAutomata
public import Papers.arxiv_2409_03113.SeparationTailFamilies

import PaperLib.Combinatorics.Graph.Degree

/-!
# Complexity of Infinite Eulerian Trails on One-Ended Graphs (Section 5, Theorem 5.2)

Formalizes Theorem 5.2 (`\label{thm:eulerian-path-1end}`, `main.tex`,
L1059–L1065 and L1827–L2009) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **One-way Eulerian trails on one-ended highly computable multigraphs**: the problem is
   $2$-c.e. (d.c.e., $\Sigma^{-1}_2$) many-one complete (`isNCEPred_two_oneWayEulerian_of_oneEnd`,
   `isNCEManyOneComplete_eulerOneEndOneWayMulti`,
   `isNCEManyOneComplete_uniqueOddDegreeMultiUniform`).
2. **Two-way Eulerian trails on one-ended highly computable multigraphs**: the problem is
   $\Pi^0_1$ many-one complete (`isPi_empty_one_twoWayEulerian_of_oneEnd`,
   `isPiManyOneComplete_eulerOneEndTwoWayMulti`, `isPiManyOneComplete_evenDegreeMultiUniform`).
3. **Automatic one-ended graphs (arbitrary degrees)**: both the one-way and two-way Eulerian
   trail problems are decidable on automatic presentations of connected one-ended simple graphs,
   even without assuming local finiteness (`oneWay_iff_automatic_decide`,
   `twoWay_iff_automatic_decide`, `computable_decideOneWayEulerianAutomatic`,
   `computable_decideTwoWayEulerianAutomatic`), via Lemma 5.4 (`lemma_5_4_automatic`).

## Source correspondence

* `main.tex`:
  - Section 5, Theorem 5.2 (`\label{thm:eulerian-path-1end}`, L1059–L1065, proof L1827–L2009):
    `oneWayEulerian_oneEnd_iff_uniqueOddDegree`, `isNCEPred_two_oneWayEulerian_of_oneEnd`,
    `eulerOneEndOneWayMulti`, `isUniformlyHighlyComputableMulti_eulerOneEndOneWayMulti`,
    `connected_eulerOneEndOneWayMulti`, `ends_eulerOneEndOneWayMulti_eq_one`,
    `hasOneWayEulerianTrail_eulerOneEndOneWayMulti_iff`,
    `isNCEManyOneComplete_eulerOneEndOneWayMulti`,
    `isNCEManyOneComplete_uniqueOddDegreeMultiUniform`,
    `twoWayEulerian_oneEnd_iff_evenDegree`, `isPi_empty_one_twoWayEulerian_of_oneEnd`,
    `eulerOneEndTwoWayMulti`, `isUniformlyHighlyComputableMulti_eulerOneEndTwoWayMulti`,
    `connected_eulerOneEndTwoWayMulti`, `ends_eulerOneEndTwoWayMulti_eq_one`,
    `hasTwoWayEulerianTrail_eulerOneEndTwoWayMulti_iff`,
    `isPiManyOneComplete_eulerOneEndTwoWayMulti`,
    `isPiManyOneComplete_evenDegreeMultiUniform`,
    `oneWay_iff_automatic_decide`, `twoWay_iff_automatic_decide`,
    `computable_decideOneWayEulerianAutomatic`, `computable_decideTwoWayEulerianAutomatic`,
    `theorem_5_2_one_end`.
  - Section 5, Lemma 5.4 (`\label{lem:automatic}`, L2003–L2005): imported from
    `Papers.arxiv_2409_03113.EulerianOneEndAutomata` (`lemma_5_4_automatic`).

## Formalization Notes

None.
-/

public section

universe u

open Encodable Denumerable Set TauCeti.ArithmeticalHierarchy TauCeti.Approximation
open PaperLib PaperLib.Approximation
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Shared Weighted-Ray Multigraph Infrastructure -/

section WeightedRayMultiGraph

private lemma connected_natRayGraph : Computability.natRayGraph.Connected := by
  have h0 : ∀ n : ℕ, Computability.natRayGraph.Reachable 0 n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      exact ih.trans ((Computability.natRayGraph_adj_iff k (k + 1)).mpr (.inl rfl)).reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma locallyFinite_natRayGraph : Nonempty Computability.natRayGraph.LocallyFinite := by
  classical
  refine ⟨fun x ↦ ?_⟩
  refine (({x - 1, x + 1} : Finset ℕ).finite_toSet.subset fun y hy ↦ ?_).fintype
  rw [SimpleGraph.mem_neighborSet, Computability.natRayGraph_adj_iff] at hy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma endCount_natRayGraph : Computability.natRayGraph.endCount = 1 := by
  classical
  apply le_antisymm
  · refine (endCount_le_of_finset_components (J := Unit) Computability.natRayGraph fun K ↦ ?_).trans
      (by simp)
    let M := K.sup id + 1
    have hnotK : ∀ n : ℕ, M ≤ n → n ∉ (K : Set ℕ) := fun n hn hK ↦ by
      have hle : n ≤ K.sup id := Finset.le_sup (f := id) hK
      omega
    let C₀ : Computability.natRayGraph.ComponentCompl (K : Set ℕ) :=
      Computability.natRayGraph.componentComplMk (hnotK M le_rfl)
    refine ⟨fun _ ↦ C₀, ?_⟩
    have htail : ∀ d : ℕ, M + d ∈ C₀ := by
      intro d
      induction d with
      | zero => exact Computability.natRayGraph.componentComplMk_mem _
      | succ k ih =>
        refine SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (hnotK _ (by omega)) ?_
        rw [Computability.natRayGraph_adj_iff]
        exact .inl (by omega)
    refine (Set.finite_Iio M).subset fun n hn ↦ ?_
    by_contra hlt
    have hge : M ≤ n := Nat.le_of_not_lt hlt
    have hmem : n ∈ C₀ := by
      simpa [Nat.add_sub_of_le hge] using htail (n - M)
    exact hn.2 (Set.mem_iUnion.mpr ⟨(), hmem⟩)
  · have hG : (Graph.ofSimpleGraph Computability.natRayGraph).Connected :=
      Graph.connected_iff_toSimpleGraph_connected.mpr
        ((SimpleGraph.Iso.connected_iff (Graph.toSimpleGraphOfSimpleGraphIso _)).mpr
          connected_natRayGraph)
    have hE : E(Graph.ofSimpleGraph Computability.natRayGraph).Infinite :=
      hG.infinite_edgeSet_of_infinite_vertexSet (by simp [Set.infinite_univ])
    obtain ⟨hloc⟩ := locallyFinite_natRayGraph
    have hlocG : ∀ x ∈ V(Graph.ofSimpleGraph Computability.natRayGraph),
        ((Graph.ofSimpleGraph Computability.natRayGraph).incidenceSet x).Finite := fun x _ ↦ by
      rw [Graph.incidenceSet_ofSimpleGraph]
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ (SimpleGraph.incidenceSetEquivNeighborSet
        Computability.natRayGraph x).symm)
    have h1 := hG.one_le_edgeEndCount hE
    rw [Graph.edgeEndCount_eq_endCount_of_locallyFinite hlocG, Graph.endCount_def,
      SimpleGraph.Iso.endCount_eq (Graph.toSimpleGraphOfSimpleGraphIso _)] at h1
    exact h1

private def rayMultiGraph (w : ℕ → ℕ) : NatMultiGraph where
  verts := Set.univ
  mult u v := if u + 1 = v then w u else if v + 1 = u then w v else 0
  mult_symm u v := by
    by_cases h1 : u + 1 = v <;> by_cases h2 : v + 1 = u <;> simp [h1, h2]
    omega
  mem_of_mult_pos _ := ⟨Set.mem_univ _, Set.mem_univ _⟩

private lemma rayMultiGraph_verts (w : ℕ → ℕ) : (rayMultiGraph w).verts = Set.univ := rfl

private lemma rayMultiGraph_mult_self (w : ℕ → ℕ) (v : ℕ) : (rayMultiGraph w).mult v v = 0 := by
  change (if v + 1 = v then w v else if v + 1 = v then w v else 0) = 0
  simp

private lemma rayMultiGraph_mult_pos_iff {w : ℕ → ℕ} (hw : ∀ s, 0 < w s) (u v : ℕ) :
    0 < (rayMultiGraph w).mult u v ↔ Computability.natRayGraph.Adj u v := by
  rw [Computability.natRayGraph_adj_iff]
  change 0 < (if u + 1 = v then w u else if v + 1 = u then w v else 0) ↔ _
  by_cases h1 : u + 1 = v
  · simp [h1, hw u]
  · by_cases h2 : v + 1 = u
    · simp [h1, h2, hw v]
    · simp [h1, h2]

private lemma rayMultiGraph_incidenceSet_finite (w : ℕ → ℕ) (v : ℕ) :
    ((rayMultiGraph w).toGraph.incidenceSet v).Finite := by
  rw [NatMultiGraph.incidenceSet_toGraph_eq]
  refine (({v - 1, v + 1} : Finset ℕ).finite_toSet.biUnion fun u _ ↦
    (Set.finite_lt_nat ((rayMultiGraph w).mult v u)).image (fun k ↦ (s(v, u), k))).subset ?_
  rintro e he
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp he
  obtain ⟨k, hk, rfl⟩ := hu
  have hpos : 0 < (rayMultiGraph w).mult v u := Nat.zero_lt_of_lt hk
  have huMem : u ∈ ({v - 1, v + 1} : Finset ℕ) := by
    change 0 < (if v + 1 = u then w v else if u + 1 = v then w u else 0) at hpos
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hpos <;> omega
  exact Set.mem_biUnion huMem ⟨k, hk, rfl⟩

private lemma rayMultiGraph_degree_zero (w : ℕ → ℕ) :
    (rayMultiGraph w).toGraph.degree 0 = w 0 := by
  have hB : ∀ u ≥ 2, (rayMultiGraph w).mult 0 u = 0 := fun u hu ↦ by
    change (if 0 + 1 = u then w 0 else if u + 1 = 0 then w u else 0) = 0
    have h1 : 0 + 1 ≠ u := by omega
    simp [h1]
  rw [NatMultiGraph.degree_toGraph_eq_sum (rayMultiGraph w) 0 hB]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  change (if (0 : ℕ) = 0 then 2 else 1) * (rayMultiGraph w).mult 0 0 +
      (if (1 : ℕ) = 0 then 2 else 1) * (rayMultiGraph w).mult 0 1 = w 0
  rw [rayMultiGraph_mult_self]
  change 0 + 1 * (if 0 + 1 = 1 then w 0 else if 1 + 1 = 0 then w 1 else 0) = w 0
  simp

private lemma rayMultiGraph_degree_succ (w : ℕ → ℕ) (s : ℕ) :
    (rayMultiGraph w).toGraph.degree (s + 1) = w s + w (s + 1) := by
  have hB : ∀ u ≥ s + 3, (rayMultiGraph w).mult (s + 1) u = 0 := fun u hu ↦ by
    change (if s + 1 + 1 = u then w (s + 1) else if u + 1 = s + 1 then w u else 0) = 0
    have h1 : s + 1 + 1 ≠ u := by omega
    have h2 : u ≠ s := by omega
    simp [h1, h2]
  rw [NatMultiGraph.degree_toGraph_eq_sum (rayMultiGraph w) (s + 1) hB]
  let S : Finset ℕ := {s, s + 2}
  have hsub : S ⊆ Finset.range (s + 3) := fun u hu ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_range]; omega
  have hzero : ∀ u ∈ Finset.range (s + 3), u ∉ S →
      (if u = s + 1 then 2 else 1) * (rayMultiGraph w).mult (s + 1) u = 0 := fun u _ hu ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have hm : (rayMultiGraph w).mult (s + 1) u = 0 := by
      change (if s + 1 + 1 = u then w (s + 1) else if u + 1 = s + 1 then w u else 0) = 0
      have h1 : s + 1 + 1 ≠ u := by omega
      have h2 : u ≠ s := by omega
      simp [h1, h2]
    simp [hm]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega : s ≠ s + 2)]
  have hne1 : s ≠ s + 1 := by omega
  have hne2 : s + 2 ≠ s + 1 := by omega
  simp only [hne1, hne2, ↓reduceIte, one_mul]
  change (if s + 1 + 1 = s then w (s + 1) else if s + 1 = s + 1 then w s else 0) +
      (if s + 1 + 1 = s + 2 then w (s + 1) else if s + 2 + 1 = s + 1 then w (s + 2) else 0) =
      w s + w (s + 1)
  have h1 : s + 1 + 1 ≠ s := by omega
  simp [h1]

private def rayMultiGraphToSimpleIso {w : ℕ → ℕ} (hw : ∀ s, 0 < w s) :
    (rayMultiGraph w).toGraph.toSimpleGraph ≃g Computability.natRayGraph where
  toEquiv :=
    { toFun := fun u ↦ u.1
      invFun := fun v ↦ ⟨v, (rayMultiGraph w).vertexSet_toGraph ▸ Set.mem_univ _⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, Graph.toSimpleGraph_adj, Graph.Adj,
      NatMultiGraph.toGraph_isLink]
    constructor
    · intro h
      have hpos : 0 < (rayMultiGraph w).mult u.1 v.1 :=
        (rayMultiGraph_mult_pos_iff hw u.1 v.1).mpr h
      have hne : u ≠ v := fun heq ↦ by
        have h1 : u.1 = v.1 := congrArg Subtype.val heq
        rw [h1, rayMultiGraph_mult_self] at hpos; exact Nat.lt_irrefl 0 hpos
      exact ⟨hne, (s(u.1, v.1), 0), rfl, hpos⟩
    · rintro ⟨_, _, _, hlt⟩
      exact (rayMultiGraph_mult_pos_iff hw u.1 v.1).mp (Nat.zero_lt_of_lt hlt)

private lemma rayMultiGraph_connected {w : ℕ → ℕ} (hw : ∀ s, 0 < w s) :
    (rayMultiGraph w).toGraph.Connected :=
  Graph.connected_iff_toSimpleGraph_connected.mpr
    ((SimpleGraph.Iso.connected_iff (rayMultiGraphToSimpleIso hw)).mpr connected_natRayGraph)

private lemma rayMultiGraph_ends_eq_one {w : ℕ → ℕ} (hw : ∀ s, 0 < w s) :
    (rayMultiGraph w).ends = 1 := by
  have hloc : ∀ v ∈ V((rayMultiGraph w).toGraph),
      ((rayMultiGraph w).toGraph.incidenceSet v).Finite :=
    fun v _ ↦ rayMultiGraph_incidenceSet_finite w v
  rw [NatMultiGraph.ends_def, Graph.edgeEndCount_eq_endCount_of_locallyFinite hloc,
    Graph.endCount_def, SimpleGraph.Iso.endCount_eq (rayMultiGraphToSimpleIso hw),
    endCount_natRayGraph]

private lemma isUniformlyHighlyComputableMulti_rayMultiGraph {W : ℕ → ℕ → ℕ}
    (hW : Computable₂ W) :
    IsUniformlyHighlyComputableMulti (fun e ↦ rayMultiGraph (W e)) := by
  refine (isUniformlyHighlyComputableMulti_def _).mpr ⟨?_, ?_, ?_, fun e v _ ↦ ?_⟩
  · exact ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true,
      funext fun _ ↦ by simp [rayMultiGraph_verts]⟩
  · have hE : Computable fun p : ℕ × ℕ × ℕ ↦ p.1 := Computable.fst
    have hU : Computable fun p : ℕ × ℕ × ℕ ↦ p.2.1 := Computable.fst.comp Computable.snd
    have hV : Computable fun p : ℕ × ℕ × ℕ ↦ p.2.2 := Computable.snd.comp Computable.snd
    have hb1 : Computable fun p : ℕ × ℕ × ℕ ↦ (p.2.1 + 1 == p.2.2) :=
      (Primrec.beq.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to_comp
    have hb2 : Computable fun p : ℕ × ℕ × ℕ ↦ (p.2.2 + 1 == p.2.1) :=
      (Primrec.beq.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)).to_comp
    have hWu : Computable fun p : ℕ × ℕ × ℕ ↦ W p.1 p.2.1 := hW.comp hE hU
    have hWv : Computable fun p : ℕ × ℕ × ℕ ↦ W p.1 p.2.2 := hW.comp hE hV
    refine (Computable.cond hb1 hWu (Computable.cond hb2 hWv (Computable.const 0))).of_eq fun p ↦ ?_
    change cond (p.2.1 + 1 == p.2.2) (W p.1 p.2.1)
        (cond (p.2.2 + 1 == p.2.1) (W p.1 p.2.2) 0) =
      if p.2.1 + 1 = p.2.2 then W p.1 p.2.1 else if p.2.2 + 1 = p.2.1 then W p.1 p.2.2 else 0
    by_cases h1 : p.2.1 + 1 = p.2.2 <;> by_cases h2 : p.2.2 + 1 = p.2.1 <;> simp [h1, h2]
  · have hE : Computable fun p : ℕ × ℕ ↦ p.1 := Computable.fst
    have hV : Computable fun p : ℕ × ℕ ↦ p.2 := Computable.snd
    have hb0 : Computable fun p : ℕ × ℕ ↦ (p.2 == 0) :=
      (Primrec.beq.comp Primrec.snd (Primrec.const 0)).to_comp
    have hW0 : Computable fun p : ℕ × ℕ ↦ W p.1 0 := hW.comp hE (Computable.const 0)
    have hWprev : Computable fun p : ℕ × ℕ ↦ W p.1 (p.2 - 1) :=
      hW.comp hE (Primrec.pred.to_comp.comp hV)
    have hWcur : Computable fun p : ℕ × ℕ ↦ W p.1 p.2 := hW.comp hE hV
    have hsum : Computable fun p : ℕ × ℕ ↦ W p.1 (p.2 - 1) + W p.1 p.2 :=
      Primrec.nat_add.to_comp.comp hWprev hWcur
    refine (Computable.cond hb0 hW0 hsum).of_eq fun ⟨e, v⟩ ↦ ?_
    cases v with
    | zero => exact (rayMultiGraph_degree_zero (W e)).symm
    | succ s =>
      change W e (s + 1 - 1) + W e (s + 1) = (rayMultiGraph (W e)).toGraph.degree (s + 1)
      rw [Nat.add_sub_cancel]
      exact (rayMultiGraph_degree_succ (W e) s).symm
  · exact rayMultiGraph_incidenceSet_finite (W e) v

end WeightedRayMultiGraph

/-! ### 2. Part 1 of Theorem 5.2: One-Way Eulerian Trails on 1-Ended Multigraphs -/

section OneEndOneWay

/-- On any realized connected 1-ended locally finite multigraph, `uniqueOddDegreeMultiUniformPred`
decides existence of a one-way infinite Eulerian trail. -/
theorem oneWayEulerian_oneEnd_iff_uniqueOddDegree {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected) (hend : M.ends = 1) :
    uniqueOddDegreeMultiUniformPred c ↔ M.toGraph.HasOneWayEulerianTrail := by
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  rw [uniqueOddDegreeMultiUniformPred_iff hc,
    Graph.hasOneWayEulerianTrail_iff_of_locallyFinite hconn hloc,
    ← NatMultiGraph.ends_def M, hend]
  exact ⟨fun h ↦ ⟨Set.to_countable _, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- For any uniformly highly computable family of connected 1-ended multigraphs, the one-way
Eulerian trail index set is $2$-c.e. (d.c.e.). -/
theorem isNCEPred_two_oneWayEulerian_of_oneEnd {F : ℕ → NatMultiGraph}
    (hF : IsUniformlyHighlyComputableMulti F)
    (hconn : ∀ e, (F e).toGraph.Connected)
    (hend : ∀ e, (F e).ends = 1) :
    Computability.IsNCEPred 2 (fun e ↦ (F e).toGraph.HasOneWayEulerianTrail) := by
  obtain ⟨code, hcode, hreal⟩ := hF.exists_computable_multiCode
  exact (isNCEPred_two_uniqueOddDegreeMultiUniform.preimage hcode).of_eq fun e ↦
    oneWayEulerian_oneEnd_iff_uniqueOddDegree (hreal e) (hconn e) (hend e)

private noncomputable def dceApprox : ℕ → ℕ → Bool :=
  (isNCE_iff.mp Computability.isNCE_two_dceCompleteSet).choose

private lemma computable₂_dceApprox : Computable₂ dceApprox :=
  (isNCE_iff.mp Computability.isNCE_two_dceCompleteSet).choose_spec.1

private lemma dceApprox_zero (e : ℕ) : dceApprox 0 e = false :=
  (isNCE_iff.mp Computability.isNCE_two_dceCompleteSet).choose_spec.2.1 e

private lemma converges_dceApprox :
    Converges (fun s x ↦ cond (dceApprox s x) (1 : ℕ) 0)
      (Computability.dceCompleteSet.indicator 1) :=
  (isNCE_iff.mp Computability.isNCE_two_dceCompleteSet).choose_spec.2.2.1

private lemma hasMindChangeBound_dceApprox :
    HasMindChangeBound dceApprox (fun _ ↦ 2) :=
  (isNCE_iff.mp Computability.isNCE_two_dceCompleteSet).choose_spec.2.2.2

private noncomputable def eulerOneEndOneWayWeight (e s : ℕ) : ℕ :=
  if dceApprox s e then 1 else 2

private lemma eulerOneEndOneWayWeight_pos (e s : ℕ) : 0 < eulerOneEndOneWayWeight e s := by
  unfold eulerOneEndOneWayWeight; split_ifs <;> omega

/-- Uniformly highly computable family of connected 1-ended locally finite multigraphs on `ℕ`
whose edge multiplicities alternate between `2` and `1` according to a $2$-mind-change
approximation of `Computability.dceCompleteSet`. -/
noncomputable def eulerOneEndOneWayMulti (e : ℕ) : NatMultiGraph :=
  rayMultiGraph (eulerOneEndOneWayWeight e)

/-- The vertex set of `eulerOneEndOneWayMulti e` is `Set.univ`. -/
theorem eulerOneEndOneWayMulti_verts (e : ℕ) :
    (eulerOneEndOneWayMulti e).verts = Set.univ := by
  rw [eulerOneEndOneWayMulti, rayMultiGraph_verts]

/-- `(eulerOneEndOneWayMulti e)` is uniformly highly computable. -/
theorem isUniformlyHighlyComputableMulti_eulerOneEndOneWayMulti :
    IsUniformlyHighlyComputableMulti eulerOneEndOneWayMulti := by
  have hW : Computable₂ eulerOneEndOneWayWeight :=
    Computable.cond (computable₂_dceApprox.comp Computable.snd Computable.fst)
      (Computable.const 1) (Computable.const 2) |>.of_eq fun ⟨e, s⟩ ↦ by
        cases h : dceApprox s e <;> simp [eulerOneEndOneWayWeight, h]
  exact isUniformlyHighlyComputableMulti_rayMultiGraph hW

/-- Every `eulerOneEndOneWayMulti e` is connected. -/
theorem connected_eulerOneEndOneWayMulti (e : ℕ) :
    (eulerOneEndOneWayMulti e).toGraph.Connected :=
  rayMultiGraph_connected (eulerOneEndOneWayWeight_pos e)

/-- Every `eulerOneEndOneWayMulti e` is 1-ended. -/
theorem ends_eulerOneEndOneWayMulti_eq_one (e : ℕ) :
    (eulerOneEndOneWayMulti e).ends = 1 :=
  rayMultiGraph_ends_eq_one (eulerOneEndOneWayWeight_pos e)

private lemma odd_degree_eulerOneEndOneWayMulti_zero (e : ℕ) :
    ¬ Odd ((eulerOneEndOneWayMulti e).toGraph.degree 0) := by
  change ¬ Odd ((rayMultiGraph (eulerOneEndOneWayWeight e)).toGraph.degree 0)
  rw [rayMultiGraph_degree_zero, eulerOneEndOneWayWeight, dceApprox_zero]
  simp [Nat.odd_iff]

private lemma odd_degree_eulerOneEndOneWayMulti_succ_iff (e s : ℕ) :
    Odd ((eulerOneEndOneWayMulti e).toGraph.degree (s + 1)) ↔
      s ∈ mindChangeStages dceApprox e := by
  change Odd ((rayMultiGraph (eulerOneEndOneWayWeight e)).toGraph.degree (s + 1)) ↔ _
  rw [rayMultiGraph_degree_succ, mem_mindChangeStages_iff]
  unfold eulerOneEndOneWayWeight
  cases h1 : dceApprox s e <;> cases h2 : dceApprox (s + 1) e <;> simp [Nat.odd_iff]

private lemma unique_odd_degree_eulerOneEndOneWayMulti_iff (e : ℕ) :
    (∃! v, v ∈ V((eulerOneEndOneWayMulti e).toGraph) ∧
      Odd ((eulerOneEndOneWayMulti e).toGraph.degree v)) ↔
      e ∈ Computability.dceCompleteSet := by
  have hfin : (mindChangeStages dceApprox e).Finite :=
    hasMindChangeBound_dceApprox.finite_mindChangeStages e
  have hle : (mindChangeStages dceApprox e).ncard ≤ 2 :=
    hasMindChangeBound_dceApprox.ncard_mindChangeStages_le e
  have huniq_iff :
      (∃! v, v ∈ V((eulerOneEndOneWayMulti e).toGraph) ∧
        Odd ((eulerOneEndOneWayMulti e).toGraph.degree v)) ↔
        (mindChangeStages dceApprox e).ncard = 1 := by
    rw [Set.ncard_eq_one]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, huniq⟩
      cases v with
      | zero => exact False.elim (odd_degree_eulerOneEndOneWayMulti_zero e hv)
      | succ s =>
        refine ⟨s, Set.ext fun t ↦ ?_⟩
        rw [Set.mem_singleton_iff, ← odd_degree_eulerOneEndOneWayMulti_succ_iff]
        refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ hv⟩
        exact Nat.succ_injective (huniq (t + 1)
          ⟨(eulerOneEndOneWayMulti e).vertexSet_toGraph ▸ Set.mem_univ _, ht⟩)
    · rintro ⟨s, hs⟩
      refine ⟨s + 1,
        ⟨(eulerOneEndOneWayMulti e).vertexSet_toGraph ▸ Set.mem_univ _,
          (odd_degree_eulerOneEndOneWayMulti_succ_iff e s).mpr (by rw [hs]; rfl)⟩,
        fun v ⟨_, hv⟩ ↦ ?_⟩
      cases v with
      | zero => exact False.elim (odd_degree_eulerOneEndOneWayMulti_zero e hv)
      | succ t =>
        have ht : t ∈ mindChangeStages dceApprox e :=
          (odd_degree_eulerOneEndOneWayMulti_succ_iff e t).mp hv
        rw [hs, Set.mem_singleton_iff] at ht
        rw [ht]
  rw [huniq_iff]
  obtain ⟨s₀, hs₀⟩ := converges_iff_forall_exists.mp converges_dceApprox e
  let S := max s₀ (hfin.toFinset.sup id + 1)
  have hS_conv : cond (dceApprox S e) (1 : ℕ) 0 =
      Computability.dceCompleteSet.indicator 1 e := hs₀ S (le_max_left _ _)
  have hS_iff : dceApprox S e = true ↔ e ∈ Computability.dceCompleteSet := by
    by_cases hmem : e ∈ Computability.dceCompleteSet <;> cases hb : dceApprox S e <;>
      simp [hmem, hb] at hS_conv ⊢
  have hS_sub : mindChangeStages dceApprox e ⊆ Set.Iio S := fun s hs ↦ by
    have hsup : s ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hs)
    exact lt_of_le_of_lt hsup (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hS_card : mindChangesUpTo dceApprox S e = (mindChangeStages dceApprox e).ncard := by
    rw [mindChangesUpTo_def, Set.inter_eq_left.mpr hS_sub]
  rw [← hS_iff, eq_true_iff_odd_mindChangesUpTo_of_zero_eq_false (dceApprox_zero e) S, hS_card]
  constructor
  · intro h1; rw [h1]; exact ⟨0, rfl⟩
  · rintro ⟨k, hk⟩; omega

/-- `eulerOneEndOneWayMulti e` admits a one-way Eulerian trail iff
`e ∈ Computability.dceCompleteSet`. -/
theorem hasOneWayEulerianTrail_eulerOneEndOneWayMulti_iff (e : ℕ) :
    (eulerOneEndOneWayMulti e).toGraph.HasOneWayEulerianTrail ↔
      e ∈ Computability.dceCompleteSet := by
  have hloc := ((isUniformlyHighlyComputableMulti_def _).mp
    isUniformlyHighlyComputableMulti_eulerOneEndOneWayMulti).2.2.2 e
  rw [Graph.hasOneWayEulerianTrail_iff_of_locallyFinite
    (connected_eulerOneEndOneWayMulti e) hloc,
    ← NatMultiGraph.ends_def (eulerOneEndOneWayMulti e),
    ends_eulerOneEndOneWayMulti_eq_one e,
    unique_odd_degree_eulerOneEndOneWayMulti_iff e]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨Set.to_countable _, rfl, h⟩⟩

/-- The one-way Eulerian trail index set of the 1-ended highly computable family
`(eulerOneEndOneWayMulti e)` is $2$-c.e. (d.c.e.) many-one complete. -/
theorem isNCEManyOneComplete_eulerOneEndOneWayMulti :
    Computability.IsNCEManyOneComplete 2
      (fun e ↦ (eulerOneEndOneWayMulti e).toGraph.HasOneWayEulerianTrail) := by
  refine (Computability.isNCEManyOneComplete_congr_manyOneEquiv ?_).mp
    Computability.isNCEManyOneComplete_two_dceCompleteSet
  exact ⟨⟨id, Computable.id, fun e ↦ (hasOneWayEulerianTrail_eulerOneEndOneWayMulti_iff e).symm⟩,
    ⟨id, Computable.id, hasOneWayEulerianTrail_eulerOneEndOneWayMulti_iff⟩⟩

/-- The uniform code predicate `uniqueOddDegreeMultiUniformPred` is $2$-c.e. (d.c.e.) many-one
complete. -/
theorem isNCEManyOneComplete_uniqueOddDegreeMultiUniform :
    Computability.IsNCEManyOneComplete 2 uniqueOddDegreeMultiUniformPred := by
  obtain ⟨code, hcode, hreal⟩ :=
    isUniformlyHighlyComputableMulti_eulerOneEndOneWayMulti.exists_computable_multiCode
  refine Computability.isNCEManyOneComplete_two_dceCompleteSet.of_manyOneReducible
    isNCEPred_two_uniqueOddDegreeMultiUniform ⟨code, hcode, fun e ↦ ?_⟩
  rw [oneWayEulerian_oneEnd_iff_uniqueOddDegree (hreal e)
    (connected_eulerOneEndOneWayMulti e) (ends_eulerOneEndOneWayMulti_eq_one e),
    hasOneWayEulerianTrail_eulerOneEndOneWayMulti_iff]

end OneEndOneWay

/-! ### 3. Part 2 of Theorem 5.2: Two-Way Eulerian Trails on 1-Ended Multigraphs -/

section OneEndTwoWay

/-- On any realized connected 1-ended locally finite multigraph, `evenDegreeMultiUniformPred`
decides existence of a two-way infinite Eulerian trail. -/
theorem twoWayEulerian_oneEnd_iff_evenDegree {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected) (hend : M.ends = 1) :
    evenDegreeMultiUniformPred c ↔ M.toGraph.HasTwoWayEulerianTrail := by
  have hloc := ((realizesMultiCode_def c M).mp hc).2.2.2
  rw [evenDegreeMultiUniformPred_iff hc, Graph.isEven_def,
    Graph.hasTwoWayEulerianTrail_iff_of_edgeEndCount_eq_one hconn
      (NatMultiGraph.ends_def M ▸ hend)]
  constructor
  · intro heven
    exact ⟨Set.to_countable _, fun x hx _ ↦ (heven x hx).2⟩
  · rintro ⟨_, heven⟩ x hx
    exact ⟨hloc x hx, heven x hx (hloc x hx)⟩

/-- For any uniformly highly computable family of connected 1-ended multigraphs, the two-way
Eulerian trail index set is $\Pi^0_1$. -/
theorem isPi_empty_one_twoWayEulerian_of_oneEnd {F : ℕ → NatMultiGraph}
    (hF : IsUniformlyHighlyComputableMulti F)
    (hconn : ∀ e, (F e).toGraph.Connected)
    (hend : ∀ e, (F e).ends = 1) :
    IsPi ∅ 1 (fun e ↦ (F e).toGraph.HasTwoWayEulerianTrail) := by
  obtain ⟨code, hcode, hreal⟩ := hF.exists_computable_multiCode
  exact Computability.isPi_of_manyOneReducible
    ⟨code, hcode, fun e ↦ (twoWayEulerian_oneEnd_iff_evenDegree (hreal e) (hconn e) (hend e)).symm⟩
    isPi_empty_one_evenDegreeMultiUniform

private def eulerOneEndTwoWayWeight (e s : ℕ) : ℕ :=
  if haltsAt e (s + 1) then 1 else 2

private lemma eulerOneEndTwoWayWeight_pos (e s : ℕ) : 0 < eulerOneEndTwoWayWeight e s := by
  unfold eulerOneEndTwoWayWeight; split_ifs <;> omega

/-- Uniformly highly computable family of connected 1-ended locally finite multigraphs on `ℕ`
whose edge `(s, s + 1)` has multiplicity `1` if program `e` halts on `e` for the first time at
stage `s + 1`, and multiplicity `2` otherwise. -/
def eulerOneEndTwoWayMulti (e : ℕ) : NatMultiGraph :=
  rayMultiGraph (eulerOneEndTwoWayWeight e)

/-- The vertex set of `eulerOneEndTwoWayMulti e` is `Set.univ`. -/
theorem eulerOneEndTwoWayMulti_verts (e : ℕ) :
    (eulerOneEndTwoWayMulti e).verts = Set.univ := by
  rw [eulerOneEndTwoWayMulti, rayMultiGraph_verts]

/-- `(eulerOneEndTwoWayMulti e)` is uniformly highly computable. -/
theorem isUniformlyHighlyComputableMulti_eulerOneEndTwoWayMulti :
    IsUniformlyHighlyComputableMulti eulerOneEndTwoWayMulti := by
  have hhalts : Primrec fun p : ℕ × ℕ ↦ haltsAt p.1 (p.2 + 1) :=
    primrec_haltsAt.comp (Primrec.fst.pair (Primrec.succ.comp Primrec.snd))
  have hW : Computable₂ eulerOneEndTwoWayWeight :=
    (Primrec.cond hhalts (Primrec.const 1) (Primrec.const 2)).to_comp.of_eq fun ⟨e, s⟩ ↦ by
      cases h : haltsAt e (s + 1) <;> simp [eulerOneEndTwoWayWeight, h]
  exact isUniformlyHighlyComputableMulti_rayMultiGraph hW

/-- Every `eulerOneEndTwoWayMulti e` is connected. -/
theorem connected_eulerOneEndTwoWayMulti (e : ℕ) :
    (eulerOneEndTwoWayMulti e).toGraph.Connected :=
  rayMultiGraph_connected (eulerOneEndTwoWayWeight_pos e)

/-- Every `eulerOneEndTwoWayMulti e` is 1-ended. -/
theorem ends_eulerOneEndTwoWayMulti_eq_one (e : ℕ) :
    (eulerOneEndTwoWayMulti e).ends = 1 :=
  rayMultiGraph_ends_eq_one (eulerOneEndTwoWayWeight_pos e)

private lemma haltsAt_one_eq_false (e : ℕ) : haltsAt e 1 = false := by
  by_contra h
  have h2 := two_le_of_haltsAt (Bool.eq_true_of_not_eq_false h)
  omega

/-- `eulerOneEndTwoWayMulti e` admits a two-way Eulerian trail iff
`e ∉ Nat.Partrec.diagonalHaltingSet`. -/
theorem hasTwoWayEulerianTrail_eulerOneEndTwoWayMulti_iff (e : ℕ) :
    (eulerOneEndTwoWayMulti e).toGraph.HasTwoWayEulerianTrail ↔
      e ∉ Nat.Partrec.diagonalHaltingSet := by
  have hloc := ((isUniformlyHighlyComputableMulti_def _).mp
    isUniformlyHighlyComputableMulti_eulerOneEndTwoWayMulti).2.2.2 e
  rw [Graph.hasTwoWayEulerianTrail_iff_of_edgeEndCount_eq_one
    (connected_eulerOneEndTwoWayMulti e)
    (NatMultiGraph.ends_def (eulerOneEndTwoWayMulti e) ▸ ends_eulerOneEndTwoWayMulti_eq_one e)]
  constructor
  · rintro ⟨_, heven⟩ hmem
    obtain ⟨k, hk⟩ := exists_haltsAt_iff.mpr hmem
    have hk2 : 2 ≤ k := two_le_of_haltsAt hk
    have hk_next : haltsAt e (k + 1) = false := by
      by_contra h
      have heq := haltsAt_unique hk (Bool.eq_true_of_not_eq_false h)
      omega
    have hk_even := heven k
      ((eulerOneEndTwoWayMulti e).vertexSet_toGraph ▸ Set.mem_univ k)
      (hloc k ((eulerOneEndTwoWayMulti e).vertexSet_toGraph ▸ Set.mem_univ k))
    have hdeg : (eulerOneEndTwoWayMulti e).toGraph.degree k = 3 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq]
      change (rayMultiGraph (eulerOneEndTwoWayWeight e)).toGraph.degree ((k - 1) + 1) = 3
      rw [rayMultiGraph_degree_succ]
      unfold eulerOneEndTwoWayWeight
      rw [← hk_eq, hk, hk_next]
      rfl
    rw [hdeg] at hk_even
    rcases hk_even with ⟨m, hm⟩
    omega
  · intro hnot
    refine ⟨Set.to_countable _, fun v _ _ ↦ ?_⟩
    have hno : ∀ s, haltsAt e s = false := fun s ↦ by
      by_contra h
      exact hnot (exists_haltsAt_iff.mp ⟨s, Bool.eq_true_of_not_eq_false h⟩)
    cases v with
    | zero =>
      change Even ((rayMultiGraph (eulerOneEndTwoWayWeight e)).toGraph.degree 0)
      rw [rayMultiGraph_degree_zero, eulerOneEndTwoWayWeight, haltsAt_one_eq_false]
      exact ⟨1, rfl⟩
    | succ s =>
      change Even ((rayMultiGraph (eulerOneEndTwoWayWeight e)).toGraph.degree (s + 1))
      rw [rayMultiGraph_degree_succ, eulerOneEndTwoWayWeight, eulerOneEndTwoWayWeight,
        hno (s + 1), hno (s + 2)]
      exact ⟨2, rfl⟩

/-- The two-way Eulerian trail index set of the 1-ended highly computable family
`(eulerOneEndTwoWayMulti e)` is $\Pi^0_1$ many-one complete. -/
theorem isPiManyOneComplete_eulerOneEndTwoWayMulti :
    Computability.IsPiManyOneComplete ∅ 1
      (fun e ↦ (eulerOneEndTwoWayMulti e).toGraph.HasTwoWayEulerianTrail) := by
  refine (Computability.isPiManyOneComplete_congr_manyOneEquiv ?_).mp
    Computability.isPiManyOneComplete_compl_diagonalHaltingSet
  exact ⟨⟨id, Computable.id, fun e ↦ (hasTwoWayEulerianTrail_eulerOneEndTwoWayMulti_iff e).symm⟩,
    ⟨id, Computable.id, hasTwoWayEulerianTrail_eulerOneEndTwoWayMulti_iff⟩⟩

/-- The uniform code predicate `evenDegreeMultiUniformPred` is $\Pi^0_1$ many-one complete. -/
theorem isPiManyOneComplete_evenDegreeMultiUniform :
    Computability.IsPiManyOneComplete ∅ 1 evenDegreeMultiUniformPred := by
  obtain ⟨code, hcode, hreal⟩ :=
    isUniformlyHighlyComputableMulti_eulerOneEndTwoWayMulti.exists_computable_multiCode
  refine Computability.isPiManyOneComplete_compl_diagonalHaltingSet.of_manyOneReducible
    isPi_empty_one_evenDegreeMultiUniform ⟨code, hcode, fun e ↦ ?_⟩
  rw [twoWayEulerian_oneEnd_iff_evenDegree (hreal e)
    (connected_eulerOneEndTwoWayMulti e) (ends_eulerOneEndTwoWayMulti_eq_one e),
    hasTwoWayEulerianTrail_eulerOneEndTwoWayMulti_iff]
  rfl

end OneEndTwoWay

/-! ### 4. Part 3 of Theorem 5.2: Automatic One-Ended Graphs (Arbitrary Degrees) -/

section AutomaticOneEnd

private lemma countable_edgeSet_of_automaticPresentation {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : Computability.AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : Computability.IsAutomaticPresentation G P h) :
    E(Graph.ofSimpleGraph G).Countable := by
  have : Countable V := hP.surjective.countable
  exact Set.to_countable _

private lemma finite_incidenceSet_of_odd_degree {α β : Type*} {G : Graph α β} {x : α}
    (hodd : Odd (G.degree x)) : (G.incidenceSet x).Finite := by
  by_contra hinf
  have htop : G.eDegree x = ⊤ := Graph.eDegree_eq_top_of_infinite hinf
  have hzero : G.degree x = 0 := by rw [Graph.degree_def, htop]; rfl
  rw [hzero] at hodd
  exact Nat.not_odd_zero hodd

private lemma infinite_incidenceSet_iff_eDegree_eq_top {α β : Type*} (G : Graph α β) (x : α) :
    (G.incidenceSet x).Infinite ↔ G.eDegree x = ⊤ := by
  rw [Set.Infinite, Graph.finite_incidenceSet_iff_eDegree_ne_top, not_not]

/-- On any connected 1-ended automatic simple graph (without assuming local finiteness),
`decideAutomaticSentence` on `oneWayEulerianDegreeSentence` decides existence of a one-way
infinite Eulerian trail. -/
theorem oneWay_iff_automatic_decide {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : Computability.AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : Computability.IsAutomaticPresentation G P h)
    (hconn : (Graph.ofSimpleGraph G).Connected)
    (hend : (Graph.ofSimpleGraph G).edgeEndCount = 1) :
    decideAutomaticSentence P Computability.oneWayEulerianDegreeSentence = true ↔
      (Graph.ofSimpleGraph G).HasOneWayEulerianTrail := by
  rw [decideAutomaticSentence_eq_true_iff hP,
    Computability.realize_oneWayEulerianDegreeSentence_iff,
    Graph.hasOneWayEulerianTrail_iff_satisfiesEulerOne hconn,
    Graph.satisfiesEulerOne_def]
  have hcnt : E(Graph.ofSimpleGraph G).Countable :=
    countable_edgeSet_of_automaticPresentation hP
  have hV : ∀ v : V, v ∈ V(Graph.ofSimpleGraph G) := fun _ ↦ by simp
  simp only [hconn, hcnt, hend, true_and]
  refine or_congr ?_ ?_
  · refine existsUnique_congr fun v ↦ ?_
    exact ⟨fun hodd ↦ ⟨hV v, finite_incidenceSet_of_odd_degree hodd, hodd⟩,
      fun ⟨_, _, hodd⟩ ↦ hodd⟩
  · refine and_congr ?_ ?_
    · refine exists_congr fun v ↦ ?_
      rw [← infinite_incidenceSet_iff_eDegree_eq_top]
      exact ⟨fun hinf ↦ ⟨hV v, hinf⟩, fun ⟨_, hinf⟩ ↦ hinf⟩
    · refine forall_congr' fun v ↦ ?_
      rw [← infinite_incidenceSet_iff_eDegree_eq_top]
      exact ⟨fun h _ hfin ↦ h.resolve_left (not_not.mpr hfin),
        fun h ↦ by by_cases hfin : ((Graph.ofSimpleGraph G).incidenceSet v).Finite
                   · exact .inr (h (hV v) hfin)
                   · exact .inl hfin⟩

/-- On any connected 1-ended automatic simple graph (without assuming local finiteness),
`decideAutomaticSentence` on `twoWayEulerianDegreeSentence` decides existence of a two-way
infinite Eulerian trail. -/
theorem twoWay_iff_automatic_decide {V : Type u} {G : SimpleGraph V} {k : ℕ}
    {P : Computability.AutomaticPresentationCode k}
    {h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V}
    (hP : Computability.IsAutomaticPresentation G P h)
    (hconn : (Graph.ofSimpleGraph G).Connected)
    (hend : (Graph.ofSimpleGraph G).edgeEndCount = 1) :
    decideAutomaticSentence P Computability.twoWayEulerianDegreeSentence = true ↔
      (Graph.ofSimpleGraph G).HasTwoWayEulerianTrail := by
  rw [decideAutomaticSentence_eq_true_iff hP,
    Computability.realize_twoWayEulerianDegreeSentence_iff,
    Graph.hasTwoWayEulerianTrail_iff_of_edgeEndCount_eq_one hconn hend]
  have hcnt : E(Graph.ofSimpleGraph G).Countable :=
    countable_edgeSet_of_automaticPresentation hP
  have hV : ∀ v : V, v ∈ V(Graph.ofSimpleGraph G) := fun _ ↦ by simp
  simp only [hcnt, true_and]
  refine forall_congr' fun v ↦ ?_
  rw [← infinite_incidenceSet_iff_eDegree_eq_top]
  exact ⟨fun h _ hfin ↦ h.resolve_left (not_not.mpr hfin),
    fun h ↦ by by_cases hfin : ((Graph.ofSimpleGraph G).incidenceSet v).Finite
               · exact .inr (h (hV v) hfin)
               · exact .inl hfin⟩

/-- Uniform computability of the automatic one-way Eulerian decision procedure on bundled
automatic graph presentations. -/
theorem computable_decideOneWayEulerianAutomatic :
    Computable (fun s : Σ k : ℕ, Computability.AutomaticPresentationCode k ↦
      decideAutomaticSentence s.2 Computability.oneWayEulerianDegreeSentence) :=
  computable_decideAutomaticSentence_const Computability.oneWayEulerianDegreeSentence

/-- Uniform computability of the automatic two-way Eulerian decision procedure on bundled
automatic graph presentations. -/
theorem computable_decideTwoWayEulerianAutomatic :
    Computable (fun s : Σ k : ℕ, Computability.AutomaticPresentationCode k ↦
      decideAutomaticSentence s.2 Computability.twoWayEulerianDegreeSentence) :=
  computable_decideAutomaticSentence_const Computability.twoWayEulerianDegreeSentence

end AutomaticOneEnd

/-! ### 5. Bundled One-Ended Eulerian Complexity Theorem -/

/-- Classification of infinite Eulerian trails on connected one-ended graphs:
1. On connected one-ended locally finite highly computable multigraphs, the one-way infinite
   Eulerian trail problem is $2$-c.e. (d.c.e.) many-one complete.
2. On connected one-ended locally finite highly computable multigraphs, the two-way infinite
   Eulerian trail problem is $\Pi^0_1$ many-one complete.
3. On connected one-ended automatic simple graphs (of arbitrary, not necessarily finite degrees),
   both the one-way and two-way infinite Eulerian trail problems are uniformly decidable from
   automatic presentations. -/
theorem theorem_5_2_one_end :
    (Computability.IsNCEManyOneComplete 2 uniqueOddDegreeMultiUniformPred ∧
      (∀ (F : ℕ → NatMultiGraph), IsUniformlyHighlyComputableMulti F →
        (∀ e, (F e).toGraph.Connected) → (∀ e, (F e).ends = 1) →
        Computability.IsNCEPred 2 (fun e ↦ (F e).toGraph.HasOneWayEulerianTrail)) ∧
      (IsUniformlyHighlyComputableMulti eulerOneEndOneWayMulti ∧
        (∀ e, (eulerOneEndOneWayMulti e).toGraph.Connected) ∧
        (∀ e, (eulerOneEndOneWayMulti e).ends = 1) ∧
        Computability.IsNCEManyOneComplete 2
          (fun e ↦ (eulerOneEndOneWayMulti e).toGraph.HasOneWayEulerianTrail))) ∧
    (Computability.IsPiManyOneComplete ∅ 1 evenDegreeMultiUniformPred ∧
      (∀ (F : ℕ → NatMultiGraph), IsUniformlyHighlyComputableMulti F →
        (∀ e, (F e).toGraph.Connected) → (∀ e, (F e).ends = 1) →
        IsPi ∅ 1 (fun e ↦ (F e).toGraph.HasTwoWayEulerianTrail)) ∧
      (IsUniformlyHighlyComputableMulti eulerOneEndTwoWayMulti ∧
        (∀ e, (eulerOneEndTwoWayMulti e).toGraph.Connected) ∧
        (∀ e, (eulerOneEndTwoWayMulti e).ends = 1) ∧
        Computability.IsPiManyOneComplete ∅ 1
          (fun e ↦ (eulerOneEndTwoWayMulti e).toGraph.HasTwoWayEulerianTrail))) ∧
    ((∃ decideOne : (Σ k : ℕ, Computability.AutomaticPresentationCode k) → Bool,
        Computable decideOne ∧
        ∀ {V : Type u} (G : SimpleGraph V) (k : ℕ)
          (P : Computability.AutomaticPresentationCode k)
          (h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V),
          Computability.IsAutomaticPresentation G P h →
          (Graph.ofSimpleGraph G).Connected →
          (Graph.ofSimpleGraph G).edgeEndCount = 1 →
          (decideOne ⟨k, P⟩ = true ↔ (Graph.ofSimpleGraph G).HasOneWayEulerianTrail)) ∧
      (∃ decideTwo : (Σ k : ℕ, Computability.AutomaticPresentationCode k) → Bool,
        Computable decideTwo ∧
        ∀ {V : Type u} (G : SimpleGraph V) (k : ℕ)
          (P : Computability.AutomaticPresentationCode k)
          (h : {w : List (Fin k) // P.domainDFA.evalBool w = true} → V),
          Computability.IsAutomaticPresentation G P h →
          (Graph.ofSimpleGraph G).Connected →
          (Graph.ofSimpleGraph G).edgeEndCount = 1 →
          (decideTwo ⟨k, P⟩ = true ↔ (Graph.ofSimpleGraph G).HasTwoWayEulerianTrail))) :=
  ⟨⟨isNCEManyOneComplete_uniqueOddDegreeMultiUniform,
      fun _ hF hconn hend ↦ isNCEPred_two_oneWayEulerian_of_oneEnd hF hconn hend,
      ⟨isUniformlyHighlyComputableMulti_eulerOneEndOneWayMulti,
        connected_eulerOneEndOneWayMulti,
        ends_eulerOneEndOneWayMulti_eq_one,
        isNCEManyOneComplete_eulerOneEndOneWayMulti⟩⟩,
    ⟨isPiManyOneComplete_evenDegreeMultiUniform,
      fun _ hF hconn hend ↦ isPi_empty_one_twoWayEulerian_of_oneEnd hF hconn hend,
      ⟨isUniformlyHighlyComputableMulti_eulerOneEndTwoWayMulti,
        connected_eulerOneEndTwoWayMulti,
        ends_eulerOneEndTwoWayMulti_eq_one,
        isPiManyOneComplete_eulerOneEndTwoWayMulti⟩⟩,
    ⟨⟨fun s ↦ decideAutomaticSentence s.2 Computability.oneWayEulerianDegreeSentence,
        computable_decideOneWayEulerianAutomatic,
        fun _ _ _ _ hP hconn hend ↦ oneWay_iff_automatic_decide hP hconn hend⟩,
      ⟨fun s ↦ decideAutomaticSentence s.2 Computability.twoWayEulerianDegreeSentence,
        computable_decideTwoWayEulerianAutomatic,
        fun _ _ _ _ hP hconn hend ↦ twoWay_iff_automatic_decide hP hconn hend⟩⟩⟩

end Papers.arxiv_2409_03113
