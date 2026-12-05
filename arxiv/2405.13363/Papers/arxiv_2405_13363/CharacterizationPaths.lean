module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Choi, Hojin Chu, Suh-Ryung Kim,
   "Competition-common enemy graphs of degree-bounded digraphs", arXiv:2405.13363,
   https://arxiv.org/abs/2405.13363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Competition
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2405_13363.Defs

import Papers.arxiv_2405_13363.Preliminaries
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Characterization of `⟨2, 2⟩`-CCE Graphs: Paths, Cycles, and Sums (`arXiv:2405.13363v1`)

Section 3 building blocks for the characterization of `⟨2, 2⟩`-CCE graphs: arc-reversal
symmetry (`prop:reverse_property`), impossibility of nontrivial single paths (`lem:a path`),
cycles (`lem:a cycle`), disjoint unions (`lem:union`), two- and three-path unions (`prop:Pm,Pn`,
`prop:Pm,Pm,Pn`, `prop:Pl,Pm,Pn`), and all-path-component graphs (`lem:only path components`),
inside `namespace Papers.arxiv_2405_13363`, under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2405_13363
open SimpleGraph

section ReverseAndSinglePath
variable {V : Type*}

/-- **Proposition `prop:reverse_property`**: any property `P` satisfied by every `⟨2, 2⟩`-digraph
realizing `G` as its CCE graph is also satisfied by `D.reverse`. -/
theorem forall_reverse_of_isDegreeBounded_cceGraph {G : SimpleGraph V} {P : Digraph V → Prop}
    (hP : ∀ D : Digraph V, D.IsDegreeBounded 2 2 → D.cceGraph = G → P D)
    {D : Digraph V} (hD : D.IsDegreeBounded 2 2) (hG : D.cceGraph = G) :
    P D.reverse :=
  hP D.reverse hD.reverse (by simp [hG])

private def pathGraph_self_copy {m : ℕ} {D : Digraph (Fin m)} (hG : D.cceGraph = pathGraph m) :
    Copy (pathGraph m) D.cceGraph where
  toHom := ⟨id, fun hadj ↦ hG ▸ hadj⟩
  injective' := Function.injective_id

private lemma cceGraph_pathGraph_end_zero_adj {m : ℕ} {D : Digraph (Fin m)}
    (hG : D.cceGraph = pathGraph m) (hm : 1 ≤ m) {w : Fin m}
    (hw : D.cceGraph.Adj ⟨0, by omega⟩ w) : w.val = 1 := by
  rw [hG, pathGraph_adj] at hw
  change (0 : ℕ) + 1 = w.val ∨ w.val + 1 = 0 at hw
  omega

private lemma cceGraph_pathGraph_end_last_adj {m : ℕ} {D : Digraph (Fin m)}
    (hG : D.cceGraph = pathGraph m) (hm : 2 ≤ m) {z : Fin m}
    (hz : D.cceGraph.Adj ⟨m - 1, by omega⟩ z) : z.val = m - 2 := by
  rw [hG, pathGraph_adj] at hz
  change (m - 1) + 1 = z.val ∨ z.val + 1 = m - 1 at hz
  have hzm := z.isLt
  omega

private lemma ne_zero_and_ne_last_imp_interior {m : ℕ} (hm : 3 ≤ m) {z : Fin m}
    (hz0 : z ≠ ⟨0, by omega⟩) (hzm : z ≠ ⟨m - 1, by omega⟩) :
    0 < z.val ∧ z.val + 1 < m := by
  have hz0' : z.val ≠ 0 := fun h ↦ hz0 (Fin.ext h)
  have hzm' : z.val ≠ m - 1 := fun h ↦ hzm (Fin.ext h)
  omega

private lemma exists_ne_mem_of_ncard_ge_two {α : Type*} {S : Set α} (hfin : S.Finite)
    (hle : 2 ≤ S.ncard) (a : α) (ha : a ∈ S) : ∃ b ∈ S, b ≠ a := by
  have hdiff : (S \ {a}).ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one ha hfin
  have hpos : 0 < (S \ {a}).ncard := by omega
  obtain ⟨b, hb⟩ := (Set.ncard_pos (hfin.subset Set.sdiff_subset)).mp hpos
  exact ⟨b, hb.1, hb.2⟩

/-- **Lemma `lem:a path`**: no nontrivial path graph `pathGraph m` (`2 ≤ m`) is a `⟨2, 2⟩`-CCE
graph. -/
theorem not_isBoundedCCEGraph_pathGraph {m : ℕ} (hm : 2 ≤ m) :
    ¬ (pathGraph m).IsBoundedCCEGraph 2 2 := by
  rw [isBoundedCCEGraph_iff]
  rintro ⟨D, hD, hG⟩
  by_cases hm2 : m = 2
  · subst hm2
    have hadj : D.cceGraph.Adj 0 1 := by rw [hG, pathGraph_adj]; simp
    obtain ⟨_, ⟨x, hx0, hx1⟩, -⟩ := (Digraph.cceGraph_adj D 0 1).mp hadj
    fin_cases x
    · exact hD.isLoopless.not_adj_self 0 hx0
    · exact hD.isLoopless.not_adj_self 1 hx1
  · have hm3 : 3 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    let v : Copy (pathGraph m) D.cceGraph := pathGraph_self_copy hG
    have h0fin : (⟨0, by omega⟩ : Fin m) = 0 := Fin.ext (by simp)
    have h1fin : (⟨1, by omega⟩ : Fin m) = 1 :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)])
    have h01 : D.cceGraph.Adj 0 1 := by
      rw [hG, pathGraph_adj]; left; simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hx_adj := adj_uniqueCommonPrey_of_cceGraph_adj h01
    let x := uniqueCommonPrey D 0 1
    have hx0 : x ≠ 0 := fun h ↦ hD.isLoopless.not_adj_self 0 (by
      have h1 := hx_adj.1; change D.Adj 0 x at h1; rwa [h] at h1)
    have hx1 : x ≠ 1 := fun h ↦ hD.isLoopless.not_adj_self 1 (by
      have h2 := hx_adj.2; change D.Adj 1 x at h2; rwa [h] at h2)
    have hx_ge : 2 ≤ x.val := by
      have h0' : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext (by simp [h]))
      have h1' : x.val ≠ 1 := fun h ↦
        hx1 (Fin.ext (by simp [h, Nat.mod_eq_of_lt (by omega : 1 < m)]))
      omega
    let t : ℕ := x.val
    have htm : t < m := x.isLt
    have hprey : uniqueCommonPrey D (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = v ⟨t, htm⟩ := by
      change uniqueCommonPrey D ⟨0, by omega⟩ ⟨1, by omega⟩ = ⟨t, htm⟩
      rw [h0fin, h1fin]
    have h0_self := uniqueCommonPrey_and_pred_eq_of_pathGraph_self_direct hD v hm3 hx_ge htm
      hprey (i := 0) (by omega) (by omega) (by omega) htm (by omega)
    have h0t : D.Adj 0 ⟨t, htm⟩ := by
      rw [← h0fin]
      exact h0_self.2.1
    have h1t : D.Adj ⟨1, by omega⟩ ⟨t, htm⟩ := h0_self.2.2.1
    have h0t1 : D.Adj 0 ⟨t - 1, by omega⟩ := by
      rw [← h0fin]
      exact h0_self.2.2.2.2
    have hn1t1 : ¬ D.Adj ⟨1, by omega⟩ ⟨t - 1, by omega⟩ := by
      intro h1t1
      have huniq := existsUnique_commonPrey_of_pathGraph hD v hm3 (i := 0) (by omega)
      have heq : (⟨t, htm⟩ : Fin m) = ⟨t - 1, by omega⟩ :=
        huniq.unique ⟨h0t, h1t⟩ ⟨h0t1, h1t1⟩
      have := congrArg Fin.val heq
      dsimp at this
      omega
    have ht1_deg : 2 ≤ (D.cceGraph.neighborSet (v ⟨t - 1, by omega⟩)).ncard :=
      two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v (i := t - 1) (by omega)
        (by omega)
    have ht1_in : (D.inNeighborSet ⟨t - 1, by omega⟩).ncard = 2 :=
      ncard_inNeighborSet_eq_two_of_two_le_ncard_cceGraph hD ht1_deg
    obtain ⟨w, hw_mem, hw0⟩ := exists_ne_mem_of_ncard_ge_two
      (hD.inNeighborSet_finite ⟨t - 1, by omega⟩) (by omega) 0
      ((Digraph.mem_inNeighborSet_iff).mpr h0t1)
    have hw_adj : D.Adj w ⟨t - 1, by omega⟩ := (Digraph.mem_inNeighborSet_iff).mp hw_mem
    have hwn0 : ¬ D.cceGraph.Adj 0 w := by
      intro hadj
      have hw1 := cceGraph_pathGraph_end_zero_adj hG (by omega) (h0fin ▸ hadj)
      exact hn1t1 ((Fin.ext hw1 : w = ⟨1, by omega⟩) ▸ hw_adj)
    have hw_le1 := (ncard_cceGraph_neighborSet_le_one_of_commonPrey_not_adj hD h0t1 hw_adj
      hw0.symm hwn0).2
    have hw_last : w = ⟨m - 1, by omega⟩ := by
      by_contra hne
      have hw0' : w ≠ ⟨0, by omega⟩ := fun h ↦ hw0 (h.trans h0fin)
      have hint := ne_zero_and_ne_last_imp_interior hm3 hw0' hne
      have hw_ge2 := two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v
        (i := w.val) hint.1 hint.2
      change 2 ≤ (D.cceGraph.neighborSet w).ncard at hw_ge2
      omega
    have hlast_t1 : D.Adj ⟨m - 1, by omega⟩ ⟨t - 1, by omega⟩ := hw_last ▸ hw_adj
    have hpred_of_last : ∀ k : ℕ, (hk0 : 0 < k) → (hkm : k + 1 < m) →
        D.Adj ⟨k, by omega⟩ ⟨m - 1, by omega⟩ → ¬ D.Adj ⟨k, by omega⟩ ⟨m - 2, by omega⟩ →
        ∃ y : Fin m, D.Adj y 0 ∧ D.Adj y ⟨m - 1, by omega⟩ := by
      intro k hk0 hkm hk_last hk_m2
      have hk_deg : 2 ≤ (D.cceGraph.neighborSet (v ⟨k, by omega⟩)).ncard :=
        two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v (i := k) hk0 hkm
      have hk_out : (D.outNeighborSet ⟨k, by omega⟩).ncard = 2 :=
        ncard_outNeighborSet_eq_two_of_two_le_ncard_cceGraph hD hk_deg
      obtain ⟨z, hz_mem, hz_ne⟩ := exists_ne_mem_of_ncard_ge_two
        (hD.outNeighborSet_finite ⟨k, by omega⟩) (by omega) ⟨m - 1, by omega⟩
        ((Digraph.mem_outNeighborSet_iff).mpr hk_last)
      have hz_adj : D.Adj ⟨k, by omega⟩ z := (Digraph.mem_outNeighborSet_iff).mp hz_mem
      have hz_nadj : ¬ D.cceGraph.Adj ⟨m - 1, by omega⟩ z := fun hadj ↦
        hk_m2 ((Fin.ext (cceGraph_pathGraph_end_last_adj hG (by omega) hadj) :
          z = ⟨m - 2, by omega⟩) ▸ hz_adj)
      have hz_le1 := (ncard_cceGraph_neighborSet_le_one_of_commonPred_not_adj hD hk_last
        hz_adj hz_ne.symm hz_nadj).2
      have hz0 : z = 0 := by
        by_contra hne0
        have hint := ne_zero_and_ne_last_imp_interior hm3 (fun h ↦ hne0 (h.trans h0fin)) hz_ne
        have hz_ge2 := two_le_ncard_cceGraph_neighborSet_pathGraph_interior hD v
          (i := z.val) hint.1 hint.2
        change 2 ≤ (D.cceGraph.neighborSet z).ncard at hz_ge2
        omega
      exact ⟨⟨k, by omega⟩, hz0 ▸ hz_adj, hk_last⟩
    have hpred_0_last : ∃ y : Fin m, D.Adj y 0 ∧ D.Adj y ⟨m - 1, by omega⟩ := by
      by_cases ht_lt : t < m - 1
      · let i : ℕ := m - 1 - t
        have hti : t + i < m := by omega
        have hti1 : t + i - 1 < m := by omega
        have hi_self := uniqueCommonPrey_and_pred_eq_of_pathGraph_self_direct hD v hm3 hx_ge htm
          hprey (i := i) (by omega) (by omega) (by omega) hti hti1
        have hfin_last : (⟨t + i, hti⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hfin_m2 : (⟨t + i - 1, hti1⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        refine hpred_of_last (i + 1) (by omega) (by omega) (hfin_last ▸ hi_self.2.2.1) ?_
        intro hi1_m2
        have heq : (⟨m - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
          (existsUnique_commonPrey_of_pathGraph hD v hm3 (i := i) (by omega)).unique
            ⟨hfin_last ▸ hi_self.2.1, hfin_last ▸ hi_self.2.2.1⟩
            ⟨hfin_m2 ▸ hi_self.2.2.2.2, hi1_m2⟩
        have := congrArg Fin.val heq; dsimp at this; omega
      · have htm1 : t = m - 1 := by omega
        exact hpred_of_last 1 (by omega) hm3
          ((show (⟨t, htm⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext htm1) ▸ h1t)
          ((Fin.ext (by dsimp; omega) : (⟨t - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩) ▸ hn1t1)
    have h0_last_cce : D.cceGraph.Adj 0 ⟨m - 1, by omega⟩ :=
      (Digraph.cceGraph_adj D 0 ⟨m - 1, by omega⟩).mpr
        ⟨fun h ↦ by
          have hv := congrArg Fin.val h
          simp only [Fin.val_zero] at hv
          omega,
          ⟨⟨t - 1, by omega⟩, h0t1, hlast_t1⟩, hpred_0_last⟩
    rw [hG, pathGraph_adj] at h0_last_cce
    simp only [Fin.val_zero] at h0_last_cce
    omega

end ReverseAndSinglePath

section CyclesAndDisjointPathUnions

/-- **Lemma `lem:a cycle`**: every cycle graph `cycleGraph m` (`3 ≤ m`) is a `⟨2, 2⟩`-CCE graph. -/
theorem isBoundedCCEGraph_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).IsBoundedCCEGraph 2 2 :=
  cyclicShiftDigraph_isBoundedCCE (t := 1) le_rfl hm

/-- **Lemma `lem:union`**: the disjoint union of two `⟨2, 2⟩`-CCE graphs is a `⟨2, 2⟩`-CCE graph.
-/
theorem isBoundedCCEGraph_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsBoundedCCEGraph 2 2) (hH : H.IsBoundedCCEGraph 2 2) :
    (G ⊕g H).IsBoundedCCEGraph 2 2 :=
  hG.sum hH

private lemma cyclicShiftDigraph_sub_cceGraph_le {N s : ℕ} (hm : 3 ≤ N)
    {D : Digraph (Fin N)} (hle : D ≤ cyclicShiftDigraph N s) :
    D.cceGraph ≤ cycleGraph N :=
  (Digraph.cceGraph_mono hle).trans_eq (cyclicShiftDigraph_cceGraph_eq hm s)

private lemma eq_zero_of_eq_add {N : ℕ} [NeZero N] {a b : Fin N} (h : a = a + b) : b = 0 :=
  add_left_cancel (h.symm.trans (add_zero a).symm)

private lemma cyclicShiftDigraph_sub_cceGraph_adj_add_one {N s : ℕ} [NeZero N] (hN : 3 ≤ N)
    {D : Digraph (Fin N)} (hle : D ≤ cyclicShiftDigraph N s) (i : Fin N) :
    D.cceGraph.Adj i (i + 1) ↔
      let s' : Fin N := ⟨s % N, Nat.mod_lt s (NeZero.pos N)⟩
      D.Adj i (i + s' + 1) ∧ D.Adj (i + 1) (i + s' + 1) ∧
        D.Adj (i - s') i ∧ D.Adj (i - s') (i + 1) := by
  let s' : Fin N := ⟨s % N, Nat.mod_lt s (NeZero.pos N)⟩
  have h10 : (1 : Fin N) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < N)] at hv
  have h20 : (2 : Fin N) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < N)] at hv
  have h2_eq : (1 : Fin N) + 1 = 2 := by
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N)]
  rw [Digraph.cceGraph_adj]
  refine ⟨fun ⟨_, ⟨x, hix, hi1x⟩, ⟨y, hyi, hyi1⟩⟩ ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  · have hix' := (cyclicShiftDigraph_adj_iff_fin s i x).mp (hle hix)
    have hi1x' := (cyclicShiftDigraph_adj_iff_fin s (i + 1) x).mp (hle hi1x)
    have hyi' := (cyclicShiftDigraph_adj_iff_fin s y i).mp (hle hyi)
    have hyi1' := (cyclicShiftDigraph_adj_iff_fin s y (i + 1)).mp (hle hyi1)
    have hx : x = i + s' + 1 := by
      rcases hix' with rfl | rfl <;> rcases hi1x' with h | h
      · exfalso; apply h10
        rw [add_right_comm i 1 s'] at h
        exact eq_zero_of_eq_add h
      · exfalso; apply h20
        have h' : i + s' = i + s' + 2 := h.trans (by rw [← h2_eq]; abel)
        exact eq_zero_of_eq_add h'
      · exact rfl
      · exfalso; apply h10
        have h' : i + s' + 1 = i + s' + 1 + 1 := h.trans (by abel)
        exact eq_zero_of_eq_add h'
    have hy : y = i - s' := by
      rcases hyi' with h | h <;> rcases hyi1' with h' | h'
      · exfalso; apply h10
        exact eq_zero_of_eq_add (h'.symm.trans (congrArg (· + 1) h))
      · exact eq_sub_of_add_eq h.symm
      · exfalso; apply h20
        exact eq_zero_of_eq_add (by rw [← h2_eq]; exact h'.symm.trans (by rw [h]; abel))
      · exfalso; apply h10
        exact eq_zero_of_eq_add (h'.symm.trans (congrArg (· + 1) h))
    exact ⟨hx ▸ hix, hx ▸ hi1x, hy ▸ hyi, hy ▸ hyi1⟩
  · refine ⟨fun h ↦ h10 (eq_zero_of_eq_add h),
      ⟨i + s' + 1, h1, h2⟩, ⟨i - s', h3, h4⟩⟩

private lemma cyclicShiftDigraph_four_self {N s : ℕ} [NeZero N] (i : Fin N) :
    let s' : Fin N := ⟨s % N, Nat.mod_lt s (NeZero.pos N)⟩
    (cyclicShiftDigraph N s).Adj i (i + s' + 1) ∧
      (cyclicShiftDigraph N s).Adj (i + 1) (i + s' + 1) ∧
      (cyclicShiftDigraph N s).Adj (i - s') i ∧
      (cyclicShiftDigraph N s).Adj (i - s') (i + 1) := by
  dsimp only
  simp only [cyclicShiftDigraph_adj_iff_fin]
  refine ⟨.inr trivial, .inl (by abel), .inl (by abel), .inr (by abel)⟩

private lemma eraseArc_shift_four_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (s' : Fin N) (H : Digraph (Fin N)) (a i : Fin N) :
    ((H.eraseArc a (a + s')).Adj i (i + s' + 1) ∧
      (H.eraseArc a (a + s')).Adj (i + 1) (i + s' + 1) ∧
      (H.eraseArc a (a + s')).Adj (i - s') i ∧
      (H.eraseArc a (a + s')).Adj (i - s') (i + 1)) ↔
      ((H.Adj i (i + s' + 1) ∧ H.Adj (i + 1) (i + s' + 1) ∧
        H.Adj (i - s') i ∧ H.Adj (i - s') (i + 1)) ∧
        i + 1 ≠ a ∧ i ≠ a + s') := by
  have h10 : (1 : Fin N) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < N)] at hv
  simp only [Digraph.eraseArc_adj]
  have hne1 : ¬ (i = a ∧ i + s' + 1 = a + s') := by
    rintro ⟨rfl, h⟩
    exact h10 (eq_zero_of_eq_add h.symm)
  have hne4 : ¬ (i - s' = a ∧ i + 1 = a + s') := by
    rintro ⟨hsub, hadd⟩
    have hi : i = a + s' := eq_add_of_sub_eq hsub
    rw [hi] at hadd
    exact h10 (eq_zero_of_eq_add hadd.symm)
  have heq2 : ¬ (i + 1 = a ∧ i + s' + 1 = a + s') ↔ i + 1 ≠ a :=
    ⟨fun h h1 ↦ h ⟨h1, by rw [← h1]; abel⟩, fun h ⟨h1, _⟩ ↦ h h1⟩
  have heq3 : ¬ (i - s' = a ∧ i = a + s') ↔ i ≠ a + s' :=
    ⟨fun h hi ↦ h ⟨by rw [hi]; abel, hi⟩, fun h ⟨_, hi⟩ ↦ h hi⟩
  simp only [hne1, hne4, heq2, heq3, not_false_eq_true, and_true]
  tauto

private lemma cyclicShiftDigraph_erase_cceGraph_iff {N s : ℕ} [NeZero N] (hN : 3 ≤ N)
    {D : Digraph (Fin N)} (hle : D ≤ cyclicShiftDigraph N s)
    (P : Fin N → Prop)
    (hP : ∀ i : Fin N,
      (let s' : Fin N := ⟨s % N, Nat.mod_lt s (NeZero.pos N)⟩
       D.Adj i (i + s' + 1) ∧ D.Adj (i + 1) (i + s' + 1) ∧
         D.Adj (i - s') i ∧ D.Adj (i - s') (i + 1)) ↔ P i)
    (u v : Fin N) :
    D.cceGraph.Adj u v ↔ (v = u + 1 ∧ P u) ∨ (u = v + 1 ∧ P v) := by
  have hspec := cyclicShiftDigraph_sub_cceGraph_adj_add_one hN hle
  refine ⟨fun hadj ↦ ?_, fun hor ↦ ?_⟩
  · have hcyc := cyclicShiftDigraph_sub_cceGraph_le hN hle hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with rfl | rfl
    · exact .inl ⟨rfl, (hP u).mp ((hspec u).mp hadj)⟩
    · exact .inr ⟨rfl, (hP v).mp ((hspec v).mp hadj.symm)⟩
  · rcases hor with ⟨rfl, hPu⟩ | ⟨rfl, hPv⟩
    · exact (hspec u).mpr ((hP u).mpr hPu)
    · exact ((hspec v).mpr ((hP v).mpr hPv)).symm

private lemma fin_add_one_val {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    (i + 1).val = (i.val + 1) % N := by
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N)]

private lemma fin_add_one_eq_zero_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    i + 1 = 0 ↔ i.val = N - 1 := by
  rw [Fin.ext_iff, fin_add_one_val hN]
  have hi := i.isLt
  by_cases hlt : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt]; change i.val + 1 = 0 ↔ i.val = N - 1; omega
  · have : i.val = N - 1 := by omega
    rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self]; simp

private lemma fin_add_one_eq_val_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N) {m : ℕ}
    (hm0 : 1 ≤ m) (hmN : m < N) (i : Fin N) :
    i + 1 = ⟨m, hmN⟩ ↔ i.val = m - 1 := by
  rw [Fin.ext_iff, fin_add_one_val hN]
  have hi := i.isLt
  by_cases hlt : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt]; change i.val + 1 = m ↔ i.val = m - 1; omega
  · have : i.val = N - 1 := by omega
    rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self]; change 0 = m ↔ _; omega

private def finSumTwoEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) where
  toFun := Sum.elim (fun x ↦ ⟨x.val, by omega⟩) (fun y ↦ ⟨m + y.val, by omega⟩)
  invFun k := if h : k.val < m then .inl ⟨k.val, h⟩ else .inr ⟨k.val - m, by omega⟩
  left_inv x := by
    cases x with
    | inl x => simp [x.isLt]
    | inr y =>
      have h : ¬ (m + y.val < m) := by omega
      simp [h]
  right_inv k := by
    by_cases h : k.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private def finSumThreeLeftEquiv (l m n : ℕ) :
    (Fin l ⊕ Fin m) ⊕ Fin n ≃ Fin (l + m + n) where
  toFun
    | .inl (.inl x) => ⟨x.val, by omega⟩
    | .inl (.inr y) => ⟨l + y.val, by omega⟩
    | .inr z => ⟨l + m + z.val, by omega⟩
  invFun k :=
    if h1 : k.val < l then .inl (.inl ⟨k.val, h1⟩)
    else if h2 : k.val < l + m then .inl (.inr ⟨k.val - l, by omega⟩)
    else .inr ⟨k.val - (l + m), by omega⟩
  left_inv x := by
    rcases x with (x | y) | z
    · simp [x.isLt]
    · have h1 : ¬ (l + y.val < l) := by omega
      have h2 : l + y.val < l + m := by have := y.isLt; omega
      simp [h1, h2]
    · have h1 : ¬ (l + m + z.val < l) := by omega
      have h2 : ¬ (l + m + z.val < l + m) := by omega
      simp [h1, h2]
  right_inv k := by
    by_cases h1 : k.val < l
    · simp [h1]
    · by_cases h2 : k.val < l + m
      · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega
      · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega

private lemma pathGraph_sum_iso_helper {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (pathGraph m ⊕g pathGraph n).IsBoundedCCEGraph 2 2 := by
  let N := m + n
  have hN : 3 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  let s := m - 1
  have hs1 : 1 ≤ s := by omega
  have hs2 : s + 2 ≤ N := by omega
  let D₀ := cyclicShiftDigraph N s
  let s' : Fin N := ⟨s % N, Nat.mod_lt s (NeZero.pos N)⟩
  have hs'_val : s'.val = m - 1 := Nat.mod_eq_of_lt (by omega)
  let D := D₀.eraseArc 0 (0 + s')
  have hle : D ≤ D₀ := D₀.eraseArc_le 0 (0 + s')
  have hD : D.IsDegreeBounded 2 2 := (cyclicShiftDigraph_isDegreeBounded hs1 hs2).anti hle
  have h0s : (0 + s').val = m - 1 := by rw [zero_add, hs'_val]
  have hcce_spec : ∀ u v : Fin N,
      D.cceGraph.Adj u v ↔
        (v = u + 1 ∧ u.val ≠ m - 1 ∧ u.val ≠ N - 1) ∨
          (u = v + 1 ∧ v.val ≠ m - 1 ∧ v.val ≠ N - 1) := by
    intro u v
    refine cyclicShiftDigraph_erase_cceGraph_iff hN hle
      (fun u ↦ u.val ≠ m - 1 ∧ u.val ≠ N - 1) (fun i ↦ ?_) u v
    dsimp only
    rw [eraseArc_shift_four_iff (by omega : 2 ≤ N) s' D₀ 0 i]
    have hself := cyclicShiftDigraph_four_self (N := N) (s := s) i
    dsimp only at hself
    rw [Fin.ne_iff_vne, Fin.ne_iff_vne, h0s, ← Fin.ne_iff_vne,
      ne_eq, fin_add_one_eq_zero_iff (by omega : 2 ≤ N)]
    exact ⟨fun ⟨⟨_, _, _, _⟩, h1, h2⟩ ↦ ⟨h2, h1⟩,
      fun ⟨h2, h1⟩ ↦ ⟨⟨hself.1, hself.2.1, hself.2.2.1, hself.2.2.2⟩, h1, h2⟩⟩
  let e : Fin m ⊕ Fin n ≃ Fin N := finSumTwoEquiv m n
  have he_inl : ∀ x : Fin m, (e (.inl x)).val = x.val := fun _ ↦ rfl
  have he_inr : ∀ y : Fin n, (e (.inr y)).val = m + y.val := fun _ ↦ rfl
  let φ : (pathGraph m ⊕g pathGraph n) ≃g D.cceGraph :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        rcases x with x | x <;> rcases y with y | y <;>
          simp only [SimpleGraph.sum_adj, pathGraph_adj, hcce_spec, Fin.ext_iff,
            fin_add_one_val (by omega : 2 ≤ N), he_inl, he_inr]
        all_goals have hx := x.isLt; have hy := y.isLt
        · constructor
          · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;>
              [left; right] <;> rw [h, Nat.mod_eq_of_lt (by omega)]
          · rintro (h | h) <;> [left; right] <;>
              exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; exact h.symm, by omega, by omega⟩
        · refine ⟨fun h ↦ ?_, False.elim⟩
          rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;>
            rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega
        · refine ⟨fun h ↦ ?_, False.elim⟩
          rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;>
            rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega
        · constructor
          · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩) <;>
              [left; right] <;> rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega
          · rintro (h | h) <;> [left; right] <;>
              exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega, by omega⟩ }
  exact isBoundedCCEGraph_of_iso hD φ.symm

/-- **Proposition `prop:Pm,Pn`**: the disjoint union `pathGraph m ⊕g pathGraph n` (`1 ≤ m, n`)
is a `⟨2, 2⟩`-CCE graph. -/
theorem isBoundedCCEGraph_pathGraph_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (pathGraph m ⊕g pathGraph n).IsBoundedCCEGraph 2 2 := by
  by_cases hm2 : 2 ≤ m
  · exact pathGraph_sum_iso_helper hm2 hn
  · by_cases hn2 : 2 ≤ n
    · have hiso := SimpleGraph.Iso.sumComm (G := pathGraph m) (H := pathGraph n)
      exact (hiso.isBoundedCCEGraph_iff).mpr (pathGraph_sum_iso_helper hn2 hm)
    · have hm1 : m = 1 := by omega
      have hn1 : n = 1 := by omega
      subst hm1 hn1
      have hbot : (pathGraph 1 ⊕g pathGraph 1 : SimpleGraph (Fin 1 ⊕ Fin 1)) = ⊥ := by
        ext x y; cases x <;> cases y <;> simp [pathGraph_adj]
      rw [hbot]
      exact isBoundedCCEGraph_bot 2 2

/-- **Proposition `prop:Pm,Pm,Pn`**: the disjoint union `pathGraph m ⊕g pathGraph m ⊕g
pathGraph n` (`1 ≤ m, n`) is a `⟨2, 2⟩`-CCE graph. -/
theorem isBoundedCCEGraph_two_pathGraph_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (pathGraph m ⊕g pathGraph m ⊕g pathGraph n).IsBoundedCCEGraph 2 2 := by
  by_cases hm1 : m = 1
  · subst hm1
    have h1n := isBoundedCCEGraph_pathGraph_sum (m := 1) (n := n) le_rfl hn
    have h1 : (pathGraph 1).IsBoundedCCEGraph 2 2 := by
      have hb : (pathGraph 1 : SimpleGraph (Fin 1)) = ⊥ := by
        ext x y; simp [Subsingleton.elim x y]
      rw [hb]; exact isBoundedCCEGraph_bot 2 2
    have hiso : (pathGraph 1 ⊕g pathGraph 1) ⊕g pathGraph n ≃g
        pathGraph 1 ⊕g (pathGraph 1 ⊕g pathGraph n) :=
      { toEquiv := Equiv.sumAssoc (Fin 1) (Fin 1) (Fin n)
        map_rel_iff' := by
          intro x y
          rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
            simp [SimpleGraph.sum_adj] }
    exact (hiso.isBoundedCCEGraph_iff).mpr (h1.sum h1n)
  · have hm2 : 2 ≤ m := by omega
    let N := 2 * m + n
    have hN : 5 ≤ N := by omega
    have : NeZero N := ⟨by omega⟩
    let s := m - 1
    have hs1 : 1 ≤ s := by omega
    have hs2 : s + 2 ≤ N := by omega
    let D₀ := cyclicShiftDigraph N s
    let s' : Fin N := ⟨s % N, Nat.mod_lt s (NeZero.pos N)⟩
    have hs'_val : s'.val = m - 1 := Nat.mod_eq_of_lt (by omega)
    let a₁ : Fin N := ⟨m, by omega⟩
    let D := (D₀.eraseArc 0 (0 + s')).eraseArc a₁ (a₁ + s')
    have hle : D ≤ D₀ := (Digraph.eraseArc_le _ _ _).trans (D₀.eraseArc_le 0 (0 + s'))
    have hD : D.IsDegreeBounded 2 2 := (cyclicShiftDigraph_isDegreeBounded hs1 hs2).anti hle
    have h0s : (0 + s').val = m - 1 := by rw [zero_add, hs'_val]
    have ha1s : (a₁ + s').val = 2 * m - 1 := by
      have hlt : a₁.val + s'.val < N := by dsimp only [a₁]; omega
      rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
      dsimp only [a₁]
      omega
    have hcce_spec : ∀ u v : Fin N,
        D.cceGraph.Adj u v ↔
          (v = u + 1 ∧ u.val ≠ m - 1 ∧ u.val ≠ 2 * m - 1 ∧ u.val ≠ N - 1) ∨
            (u = v + 1 ∧ v.val ≠ m - 1 ∧ v.val ≠ 2 * m - 1 ∧ v.val ≠ N - 1) := by
      intro u v
      refine cyclicShiftDigraph_erase_cceGraph_iff (by omega : 3 ≤ N) hle
        (fun u ↦ u.val ≠ m - 1 ∧ u.val ≠ 2 * m - 1 ∧ u.val ≠ N - 1)
        (fun i ↦ ?_) u v
      dsimp only
      rw [eraseArc_shift_four_iff (by omega : 2 ≤ N) s' (D₀.eraseArc 0 (0 + s')) a₁ i,
        eraseArc_shift_four_iff (by omega : 2 ≤ N) s' D₀ 0 i]
      have hself := cyclicShiftDigraph_four_self (N := N) (s := s) i
      dsimp only at hself
      have ha₁_iff : i + 1 ≠ a₁ ↔ i.val ≠ m - 1 := by
        rw [ne_eq, ne_eq, fin_add_one_eq_val_iff (by omega : 2 ≤ N) (by omega) (by omega)]
      have h0_iff : i + 1 ≠ 0 ↔ i.val ≠ N - 1 := by
        rw [ne_eq, ne_eq, fin_add_one_eq_zero_iff (by omega : 2 ≤ N)]
      have hs0_iff : i ≠ 0 + s' ↔ i.val ≠ m - 1 := by rw [Fin.ne_iff_vne, h0s]
      have hsa₁_iff : i ≠ a₁ + s' ↔ i.val ≠ 2 * m - 1 := by rw [Fin.ne_iff_vne, ha1s]
      rw [ha₁_iff, h0_iff, hs0_iff, hsa₁_iff]
      exact ⟨fun ⟨⟨⟨_, _, _, _⟩, hN1, hm1'⟩, hm1'', h2m1⟩ ↦ ⟨hm1', h2m1, hN1⟩,
        fun ⟨hm1', h2m1, hN1⟩ ↦ ⟨⟨⟨hself.1, hself.2.1, hself.2.2.1, hself.2.2.2⟩,
          hN1, hm1'⟩, hm1', h2m1⟩⟩
    let e : (Fin m ⊕ Fin m) ⊕ Fin n ≃ Fin N :=
      (finSumThreeLeftEquiv m m n).trans (finCongr (by omega : m + m + n = N))
    have he_inl_inl : ∀ x : Fin m, (e (.inl (.inl x))).val = x.val := fun _ ↦ rfl
    have he_inl_inr : ∀ y : Fin m, (e (.inl (.inr y))).val = m + y.val := fun _ ↦ rfl
    have he_inr : ∀ z : Fin n, (e (.inr z)).val = 2 * m + z.val := by
      intro z; change m + m + z.val = 2 * m + z.val; omega
    let φ : (pathGraph m ⊕g pathGraph m ⊕g pathGraph n) ≃g D.cceGraph :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
            simp only [SimpleGraph.sum_adj, pathGraph_adj, hcce_spec, Fin.ext_iff,
              fin_add_one_val (by omega : 2 ≤ N), he_inl_inl, he_inl_inr, he_inr]
          all_goals have hx := x.isLt; have hy := y.isLt
          all_goals
            try exact ⟨fun h ↦ by
              rcases h with ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ <;>
                rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega, False.elim⟩
          · constructor
            · rintro (⟨h, _, _, _⟩ | ⟨h, _, _, _⟩) <;>
                [left; right] <;> rw [h, Nat.mod_eq_of_lt (by omega)]
            · rintro (h | h) <;> [left; right] <;>
                exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; exact h.symm,
                  by omega, by omega, by omega⟩
          · constructor
            · rintro (⟨h, _, _, _⟩ | ⟨h, _, _, _⟩) <;>
                [left; right] <;> rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega
            · rintro (h | h) <;> [left; right] <;>
                exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega, by omega, by omega⟩
          · constructor
            · rintro (⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩) <;>
                [left; right] <;> rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega
            · rintro (h | h) <;> [left; right] <;>
                exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega, by omega, by omega⟩ }
    exact isBoundedCCEGraph_of_iso hD φ.symm

end CyclesAndDisjointPathUnions


section ThreePathsAndPathComponents

private lemma mod_eq_lin {a k N : ℕ} (ha : a < N) (hk : k < N) :
    (a + k < N ∧ (a + k) % N = a + k) ∨ (N ≤ a + k ∧ (a + k) % N = a + k - N) := by
  by_cases hlt : a + k < N
  · exact .inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
  · exact .inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩

private def uIdx (l : ℕ) {m : ℕ} : Fin l ⊕ Fin m → ℕ
  | .inl x => x.val
  | .inr j => l + j.val

private lemma uIdx_lt (l m : ℕ) (x : Fin l ⊕ Fin m) : uIdx l x < l + m := by
  cases x with
  | inl x => have := x.isLt; simp [uIdx]; omega
  | inr j => have := j.isLt; simp [uIdx]

private def vIdx (m n : ℕ) : Fin m ⊕ Fin n → ℕ
  | .inl j => n + (m - 1 - j.val)
  | .inr z => z.val

private lemma vIdx_lt (m n : ℕ) (x : Fin m ⊕ Fin n) : vIdx m n x < n + m := by
  cases x with
  | inl j => have := j.isLt; simp [vIdx]; omega
  | inr z => have := z.isLt; simp [vIdx]; omega

private def d3Adj (l m : ℕ) (x y : Fin l ⊕ Fin m) : Prop :=
  let a := uIdx l x
  let b := uIdx l y
  (b = (a + l - 1) % (l + m) ∧ ¬ (l ≤ a ∧ a ≤ m)) ∨
    (b = (a + l) % (l + m) ∧ ¬ (l ≤ a ∧ a ≤ m - 1))

private def d4Adj (l m n : ℕ) (x y : Fin m ⊕ Fin n) : Prop :=
  let a := vIdx m n x
  let b := vIdx m n y
  (b = (a + (m - l)) % (n + m) ∧ ¬ (n ≤ a ∧ a ≤ n + l - 1)) ∨
    (b = (a + (m - l + 1)) % (n + m) ∧ ¬ (n ≤ a ∧ a ≤ n + l - 2))

private def proj4 {l m n : ℕ} : (Fin l ⊕ Fin m) ⊕ Fin n → Option (Fin m ⊕ Fin n)
  | .inl (.inl _) => none
  | .inl (.inr j) => some (.inl j)
  | .inr z => some (.inr z)

private def dGlued (l m n : ℕ) : Digraph ((Fin l ⊕ Fin m) ⊕ Fin n) where
  Adj x y :=
    (match x, y with | .inl x', .inl y' => d3Adj l m x' y' | _, _ => False) ∨
    (match proj4 x, proj4 y with
      | some x', some y' => d4Adj l m n x' y'
      | _, _ => False)

private lemma d3Adj_lin {l m : ℕ} (hl : 2 ≤ l) (hlm : l < m) {x y : Fin l ⊕ Fin m}
    (h : d3Adj l m x y) :
    let a := uIdx l x
    let b := uIdx l y
    (a < l ∧ (b = a + l - 1 ∨ b = a + l)) ∨
      (a = m ∧ b = 0) ∨
      (m < a ∧ (b = a - m - 1 ∨ b = a - m)) := by
  have ha := uIdx_lt l m x
  rcases h with ⟨hb, hno⟩ | ⟨hb, hno⟩
  · rw [show uIdx l x + l - 1 = uIdx l x + (l - 1) by omega] at hb
    rcases mod_eq_lin ha (by omega : l - 1 < l + m) with ⟨hlt, hm⟩ | ⟨hle, hm⟩ <;>
      rw [hm] at hb
    · left; exact ⟨by omega, .inl (by omega)⟩
    · right; right; exact ⟨by omega, .inl (by omega)⟩
  · rcases mod_eq_lin ha (by omega : l < l + m) with ⟨hlt, hm⟩ | ⟨hle, hm⟩ <;>
      rw [hm] at hb
    · left; exact ⟨by omega, .inr (by omega)⟩
    · by_cases ham : uIdx l x = m
      · right; left; exact ⟨ham, by omega⟩
      · right; right; exact ⟨by omega, .inr (by omega)⟩

private lemma d4Adj_lin {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n)
    {x y : Fin m ⊕ Fin n} (h : d4Adj l m n x y) :
    let a := vIdx m n x
    let b := vIdx m n y
    (a < n ∧ (b = a + (m - l) ∨ b = a + (m - l + 1))) ∨
      (a = n + l - 1 ∧ b = 0) ∨
      (n + l ≤ a ∧ (b = a - (n + l) ∨ b = a - (n + l) + 1)) := by
  have ha := vIdx_lt m n x
  rcases h with ⟨hb, hno⟩ | ⟨hb, hno⟩
  · rcases mod_eq_lin ha (by omega : m - l < n + m) with ⟨hlt, hm⟩ | ⟨hle, hm⟩ <;>
      rw [hm] at hb
    · left; exact ⟨by omega, .inl (by omega)⟩
    · right; right; exact ⟨by omega, .inl (by omega)⟩
  · rcases mod_eq_lin ha (by omega : m - l + 1 < n + m) with ⟨hlt, hm⟩ | ⟨hle, hm⟩ <;>
      rw [hm] at hb
    · left; exact ⟨by omega, .inr (by omega)⟩
    · by_cases han : vIdx m n x = n + l - 1
      · right; left; exact ⟨han, by omega⟩
      · right; right; exact ⟨by omega, .inr (by omega)⟩

private lemma dGlued_isLoopless {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n) :
    (dGlued l m n).IsLoopless := by
  intro x hx
  rcases x with (x | j) | z <;> rcases hx with hx | hx
  · rcases d3Adj_lin hl hlm hx with ⟨_, h | h⟩ | ⟨_, _⟩ | ⟨_, h | h⟩ <;>
      simp only [uIdx] at * <;> omega
  · exact hx
  · rcases d3Adj_lin hl hlm hx with ⟨_, h | h⟩ | ⟨_, _⟩ | ⟨_, h | h⟩ <;>
      simp only [uIdx] at * <;> have := j.isLt <;> omega
  · rcases d4Adj_lin hl hlm hmn hx with ⟨_, h | h⟩ | ⟨_, _⟩ | ⟨_, h | h⟩ <;>
      simp only [vIdx] at * <;> have := j.isLt <;> omega
  · exact hx
  · rcases d4Adj_lin hl hlm hmn hx with ⟨_, h | h⟩ | ⟨_, _⟩ | ⟨_, h | h⟩ <;>
      simp only [vIdx] at * <;> have := z.isLt <;> omega

private def tag3 (l m : ℕ) {n : ℕ} : (Fin l ⊕ Fin m) ⊕ Fin n → ℕ
  | .inl (.inl x) => x.val
  | .inl (.inr j) => l + j.val
  | .inr z => l + m + z.val

private lemma tag3_inj (l m n : ℕ) : Function.Injective (tag3 (n := n) l m) := by
  rintro ((x | j) | z) ((x' | j') | z') h <;> simp only [tag3] at h
  · exact congrArg (fun a : Fin l ↦ Sum.inl (Sum.inl a)) (Fin.ext h)
  · have := x.isLt; omega
  · have := x.isLt; omega
  · have := x'.isLt; omega
  · exact congrArg (fun a : Fin m ↦ Sum.inl (Sum.inr a)) (Fin.ext (by omega))
  · have := j.isLt; omega
  · have := x'.isLt; omega
  · have := j'.isLt; omega
  · exact congrArg (Sum.inr : Fin n → _) (Fin.ext (by omega))

private lemma tag3_of_uIdx {l m n : ℕ} (x : Fin l ⊕ Fin m) :
    tag3 (n := n) l m (.inl x) = uIdx l x := by
  cases x <;> rfl

private def tagOfV (l m n b : ℕ) : ℕ :=
  if b < n then l + m + b else l + m - 1 - (b - n)

private lemma tag3_of_vIdx {l m n : ℕ} {y : (Fin l ⊕ Fin m) ⊕ Fin n} {y' : Fin m ⊕ Fin n}
    (hy : proj4 y = some y') : tag3 l m y = tagOfV l m n (vIdx m n y') := by
  rcases y with (x | j) | z <;> simp only [proj4] at hy
  · cases hy
  · obtain rfl := Option.some.inj hy
    have hj := j.isLt
    dsimp only [tag3, tagOfV, vIdx]
    split_ifs <;> omega
  · obtain rfl := Option.some.inj hy
    have hz := z.isLt
    dsimp only [tag3, tagOfV, vIdx]
    split_ifs; omega

private lemma tag3_eq_add_of_vIdx_lt {l m n : ℕ} {y : (Fin l ⊕ Fin m) ⊕ Fin n}
    {y' : Fin m ⊕ Fin n} (hp : proj4 y = some y') (h : vIdx m n y' < n) :
    tag3 l m y = l + m + vIdx m n y' := by
  rw [tag3_of_vIdx hp, tagOfV, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

private lemma tag3_eq_sub_of_n_le_vIdx {l m n : ℕ} {y : (Fin l ⊕ Fin m) ⊕ Fin n}
    {y' : Fin m ⊕ Fin n} (hp : proj4 y = some y') (h : n ≤ vIdx m n y') :
    tag3 l m y = l + m - 1 - (vIdx m n y' - n) := by
  rw [tag3_of_vIdx hp, tagOfV, ite_eq_right_iff.mpr (fun hn ↦ by omega)]

private lemma dGlued_adj_cases {l m n : ℕ} {u v : (Fin l ⊕ Fin m) ⊕ Fin n}
    (h : (dGlued l m n).Adj u v) :
    (∃ u' v', u = .inl u' ∧ v = .inl v' ∧ d3Adj l m u' v') ∨
      (∃ u' v', proj4 u = some u' ∧ proj4 v = some v' ∧ d4Adj l m n u' v') := by
  rcases h with h | h
  · rcases u with u' | _ <;> rcases v with v' | _
    · exact .inl ⟨u', v', rfl, rfl, h⟩
    all_goals exact False.elim h
  · cases hu : proj4 u with
    | none => simp only [hu] at h
    | some u' =>
      cases hv : proj4 v with
      | none => simp only [hu, hv] at h
      | some v' => simp only [hu, hv] at h; exact .inr ⟨u', v', rfl, rfl, h⟩

private lemma dGlued_out_tag {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n)
    (v : (Fin l ⊕ Fin m) ⊕ Fin n) :
    ∃ a b : ℕ, ∀ y, (dGlued l m n).Adj v y → tag3 l m y = a ∨ tag3 l m y = b := by
  rcases v with (x | j) | z
  · have hu_x : uIdx (m := m) l (.inl x) = x.val := rfl
    refine ⟨x.val + l - 1, x.val + l, fun y hy ↦ ?_⟩
    rcases dGlued_adj_cases hy with ⟨_, y', hu, rfl, hd3⟩ | ⟨_, _, hv, _, _⟩
    · cases hu; rw [tag3_of_uIdx]
      rcases d3Adj_lin hl hlm hd3 with ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [hu_x] at * <;> [left; right; omega; omega] <;> omega
    · cases hv
  · have hj := j.isLt
    have hu_j : uIdx l (.inr j) = l + j.val := rfl
    have hv_j : vIdx m n (.inl j) = n + (m - 1 - j.val) := rfl
    by_cases hlt : j.val < m - l
    · refine ⟨l + m + (m - 1 - j.val - l), l + m + (m - j.val - l), fun y hy ↦ ?_⟩
      rcases dGlued_adj_cases hy with ⟨_, y', hu, rfl, hd3⟩ | ⟨_, y', hv, hp, hd4⟩
      · cases hu; rcases d3Adj_lin hl hlm hd3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [hu_j] at h <;> omega
      · cases hv; have := vIdx_lt m n y'
        rcases d4Adj_lin hl hlm hmn hd4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩ <;>
          rw [hv_j] at *
        · omega
        · omega
        · rw [tag3_eq_add_of_vIdx_lt hp (by omega)]; left; omega
        · rw [tag3_eq_add_of_vIdx_lt hp (by omega)]; right; omega
    · by_cases heq : j.val = m - l
      · refine ⟨0, l + m, fun y hy ↦ ?_⟩
        rcases dGlued_adj_cases hy with ⟨_, y', hu, rfl, hd3⟩ | ⟨_, y', hv, hp, hd4⟩
        · cases hu; rw [tag3_of_uIdx]
          rcases d3Adj_lin hl hlm hd3 with ⟨h, _⟩ | ⟨_, hb⟩ | ⟨h, _⟩ <;>
            rw [hu_j] at * <;> [omega; (left; exact hb); omega]
        · cases hv; have := vIdx_lt m n y'
          rcases d4Adj_lin hl hlm hmn hd4 with ⟨h, _⟩ | ⟨_, hb⟩ | ⟨h, _⟩ <;>
            rw [hv_j] at *
          · omega
          · rw [tag3_eq_add_of_vIdx_lt hp (by omega)]; right; omega
          · omega
      · refine ⟨l + j.val - m - 1, l + j.val - m, fun y hy ↦ ?_⟩
        rcases dGlued_adj_cases hy with ⟨_, y', hu, rfl, hd3⟩ | ⟨_, y', hv, _, hd4⟩
        · cases hu; rw [tag3_of_uIdx]
          rcases d3Adj_lin hl hlm hd3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩ <;>
            rw [hu_j] at * <;> [omega; omega; left; right] <;> omega
        · cases hv; rcases d4Adj_lin hl hlm hmn hd4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            rw [hv_j] at h <;> omega
  · have hv_z : vIdx m n (.inr z) = z.val := rfl
    refine ⟨tagOfV l m n (z.val + (m - l)), tagOfV l m n (z.val + (m - l + 1)), fun y hy ↦ ?_⟩
    rcases dGlued_adj_cases hy with ⟨_, _, hu, _, _⟩ | ⟨_, y', hv, hp, hd4⟩
    · cases hu
    · cases hv; rw [tag3_of_vIdx hp]; have hz := z.isLt
      rcases d4Adj_lin hl hlm hmn hd4 with ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [hv_z] at * <;> [left; right; omega; omega] <;> rw [h]

private lemma dGlued_in_tag {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n)
    (v : (Fin l ⊕ Fin m) ⊕ Fin n) :
    ∃ a b : ℕ, ∀ x, (dGlued l m n).Adj x v → tag3 l m x = a ∨ tag3 l m x = b := by
  rcases v with (y | j) | w
  · have hu_y : uIdx (m := m) l (.inl y) = y.val := rfl
    by_cases hyl : y.val < l - 1
    · refine ⟨y.val + m + 1, y.val + m, fun x hx ↦ ?_⟩
      rcases dGlued_adj_cases hx with ⟨x', _, rfl, hv, hd3⟩ | ⟨_, _, _, hv, _⟩
      · cases hv; rw [tag3_of_uIdx]
        rcases d3Adj_lin hl hlm hd3 with ⟨_, h | h⟩ | ⟨ha, hb⟩ | ⟨_, h | h⟩ <;>
          rw [hu_y] at * <;> [omega; omega; (right; omega); left; right] <;> omega
      · cases hv
    · refine ⟨0, l + m - 1, fun x hx ↦ ?_⟩
      rcases dGlued_adj_cases hx with ⟨x', _, rfl, hv, hd3⟩ | ⟨_, _, _, hv, _⟩
      · cases hv; rw [tag3_of_uIdx]; have := uIdx_lt l m x'; have := y.isLt
        rcases d3Adj_lin hl hlm hd3 with ⟨_, h | h⟩ | ⟨ha, hb⟩ | ⟨_, h | h⟩ <;>
          rw [hu_y] at * <;> [left; omega; omega; omega; right] <;> omega
      · cases hv
  · have hj := j.isLt
    have hu_j : uIdx l (.inr j) = l + j.val := rfl
    have hv_j : vIdx m n (.inl j) = n + (m - 1 - j.val) := rfl
    by_cases hlt : j.val < l - 1
    · refine ⟨j.val + 1, j.val, fun x hx ↦ ?_⟩
      rcases dGlued_adj_cases hx with ⟨x', _, rfl, hv, hd3⟩ | ⟨x', _, _, hv, hd4⟩
      · cases hv; rw [tag3_of_uIdx]; have := uIdx_lt l m x'
        rcases d3Adj_lin hl hlm hd3 with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ <;>
          rw [hu_j] at * <;> [left; right; omega; omega; omega] <;> omega
      · cases hv; have := vIdx_lt m n x'
        rcases d4Adj_lin hl hlm hmn hd4 with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ <;>
          rw [hv_j] at * <;> omega
    · by_cases heq : j.val = l - 1
      · refine ⟨l - 1, l + m + (n - 1), fun x hx ↦ ?_⟩
        rcases dGlued_adj_cases hx with ⟨x', _, rfl, hv, hd3⟩ | ⟨x', _, hp, hv, hd4⟩
        · cases hv; rw [tag3_of_uIdx]; have := uIdx_lt l m x'
          rcases d3Adj_lin hl hlm hd3 with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ <;>
            rw [hu_j] at * <;> [omega; (left; omega); omega; omega; omega]
        · cases hv; have := vIdx_lt m n x'
          rcases d4Adj_lin hl hlm hmn hd4 with ⟨hx_n, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ <;>
            rw [hv_j] at * <;> try omega
          rw [tag3_eq_add_of_vIdx_lt hp hx_n]; right; omega
      · refine ⟨l + m + (n + l - 1 - j.val), l + m + (n + l - 2 - j.val), fun x hx ↦ ?_⟩
        rcases dGlued_adj_cases hx with ⟨x', _, rfl, hv, hd3⟩ | ⟨x', _, hp, hv, hd4⟩
        · cases hv; have := uIdx_lt l m x'
          rcases d3Adj_lin hl hlm hd3 with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ <;>
            rw [hu_j] at * <;> omega
        · cases hv; have := vIdx_lt m n x'
          rcases d4Adj_lin hl hlm hmn hd4 with ⟨hx_n, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ <;>
            rw [hv_j] at * <;> try omega
          · rw [tag3_eq_add_of_vIdx_lt hp hx_n]; left; omega
          · rw [tag3_eq_add_of_vIdx_lt hp hx_n]; right; omega
  · have hw := w.isLt
    have hv_w : vIdx m n (.inr w) = w.val := rfl
    by_cases hwm : w.val < m - l
    · refine ⟨m - 1 - w.val, m - w.val, fun x hx ↦ ?_⟩
      rcases dGlued_adj_cases hx with ⟨_, _, _, hv, _⟩ | ⟨x', _, hp, hv, hd4⟩
      · cases hv
      · cases hv; have := vIdx_lt m n x'
        rcases d4Adj_lin hl hlm hmn hd4 with ⟨_, h | h⟩ | ⟨h1, h2⟩ | ⟨hn, h | h⟩ <;>
          rw [hv_w] at * <;> try omega
        · rw [tag3_eq_sub_of_n_le_vIdx hp (by omega)]; right; omega
        · rw [tag3_eq_sub_of_n_le_vIdx hp (by omega)]; left; omega
        · rw [tag3_eq_sub_of_n_le_vIdx hp (by omega)]; right; omega
    · by_cases hweq : w.val = m - l
      · refine ⟨l + m, l, fun x hx ↦ ?_⟩
        rcases dGlued_adj_cases hx with ⟨_, _, _, hv, _⟩ | ⟨x', _, hp, hv, hd4⟩
        · cases hv
        · cases hv; have := vIdx_lt m n x'
          rcases d4Adj_lin hl hlm hmn hd4 with ⟨hx_n, h | h⟩ | ⟨h1, h2⟩ | ⟨hn, h | h⟩ <;>
            rw [hv_w] at * <;> try omega
          · rw [tag3_eq_add_of_vIdx_lt hp hx_n]; left; omega
          · rw [tag3_eq_sub_of_n_le_vIdx hp (by omega)]; right; omega
      · refine ⟨l + m + (w.val - (m - l)), l + m + (w.val - (m - l + 1)), fun x hx ↦ ?_⟩
        rcases dGlued_adj_cases hx with ⟨_, _, _, hv, _⟩ | ⟨x', _, hp, hv, hd4⟩
        · cases hv
        · cases hv; have := vIdx_lt m n x'
          rcases d4Adj_lin hl hlm hmn hd4 with ⟨hx_n, h | h⟩ | ⟨h1, h2⟩ | ⟨hn, h | h⟩ <;>
            rw [hv_w] at * <;> try omega
          · rw [tag3_eq_add_of_vIdx_lt hp hx_n]; left; omega
          · rw [tag3_eq_add_of_vIdx_lt hp hx_n]; right; omega

private lemma dGlued_isDegreeBounded {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n) :
    (dGlued l m n).IsDegreeBounded 2 2 := by
  rw [Digraph.isDegreeBounded_iff]
  refine ⟨dGlued_isLoopless hl hlm hmn, fun v ↦ ⟨Set.toFinite _, ?_, Set.toFinite _, ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := dGlued_in_tag hl hlm hmn v
    rw [← Set.ncard_image_of_injective _ (tag3_inj l m n)]
    exact (Set.ncard_le_ncard (fun k hk ↦ by obtain ⟨x, hx, rfl⟩ := hk; exact hab x hx)
      (Set.toFinite {a, b})).trans ((Set.ncard_insert_le a {b}).trans (by simp))
  · obtain ⟨a, b, hab⟩ := dGlued_out_tag hl hlm hmn v
    rw [← Set.ncard_image_of_injective _ (tag3_inj l m n)]
    exact (Set.ncard_le_ncard (fun k hk ↦ by obtain ⟨y, hy, rfl⟩ := hk; exact hab y hy)
      (Set.toFinite {a, b})).trans ((Set.ncard_insert_le a {b}).trans (by simp))

private lemma dGlued_cce_left {l m n : ℕ} (hlm : l < m) {i : ℕ} (hi : i + 1 < l) :
    (dGlued l m n).cceGraph.Adj (.inl (.inl ⟨i, by omega⟩)) (.inl (.inl ⟨i + 1, hi⟩)) := by
  rw [Digraph.cceGraph_adj]
  constructor
  · simp
  constructor
  · refine ⟨.inl (.inr ⟨i, by omega⟩), ?_, ?_⟩
    · left; right; refine ⟨?_, by simp [uIdx]; omega⟩
      simp [uIdx, Nat.mod_eq_of_lt (by omega : i + l < l + m)]; omega
    · left; left; refine ⟨?_, by simp [uIdx]; omega⟩
      simp only [uIdx]; rw [Nat.mod_eq_of_lt (by omega : i + 1 + l - 1 < l + m)]; omega
  · refine ⟨.inl (.inr ⟨i + m + 1 - l, by omega⟩), ?_, ?_⟩
    · left; left; refine ⟨?_, by simp [uIdx]; omega⟩
      simp only [uIdx]
      rw [show l + (i + m + 1 - l) + l - 1 = i + (l + m) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · left; right; refine ⟨?_, by simp [uIdx]; omega⟩
      simp only [uIdx]
      rw [show l + (i + m + 1 - l) + l = (i + 1) + (l + m) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

private lemma dGlued_cce_mid {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n)
    {j : ℕ} (hj : j + 1 < m) :
    (dGlued l m n).cceGraph.Adj (.inl (.inr ⟨j, by omega⟩)) (.inl (.inr ⟨j + 1, hj⟩)) := by
  rw [Digraph.cceGraph_adj]
  refine ⟨(by simp), ?_, ?_⟩
  · by_cases hj_ml : j < m - l
    · refine ⟨.inr ⟨m - l - 1 - j, by omega⟩, ?_, ?_⟩
      · right; left; refine ⟨?_, by simp [vIdx]; omega⟩
        simp only [vIdx]
        rw [show n + (m - 1 - j) + (m - l) = (m - l - 1 - j) + (n + m) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; right; refine ⟨?_, by simp [vIdx]; omega⟩
        simp only [vIdx]
        rw [show n + (m - 1 - (j + 1)) + (m - l + 1) = (m - l - 1 - j) + (n + m) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨.inl (.inl ⟨j + l - m, by omega⟩), ?_, ?_⟩
      · left; right; refine ⟨?_, by simp [uIdx]; omega⟩
        simp only [uIdx]
        rw [show l + j + l = (j + l - m) + (l + m) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · left; left; refine ⟨?_, by simp [uIdx]; omega⟩
        simp only [uIdx]
        rw [show l + (j + 1) + l - 1 = (j + l - m) + (l + m) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
  · by_cases hj_l : j < l - 1
    · refine ⟨.inl (.inl ⟨j + 1, by omega⟩), ?_, ?_⟩
      · left; left; refine ⟨?_, by simp [uIdx]; omega⟩
        simp only [uIdx]; rw [Nat.mod_eq_of_lt (by omega : j + 1 + l - 1 < l + m)]; omega
      · left; right; refine ⟨?_, by simp [uIdx]; omega⟩
        simp [uIdx, Nat.mod_eq_of_lt (by omega : j + 1 + l < l + m)]; omega
    · refine ⟨.inr ⟨n + l - 2 - j, by omega⟩, ?_, ?_⟩
      · right; right; refine ⟨?_, by simp [vIdx]; omega⟩
        simp only [vIdx]
        rw [Nat.mod_eq_of_lt (by omega : n + l - 2 - j + (m - l + 1) < n + m)]; omega
      · right; left; refine ⟨?_, by simp [vIdx]; omega⟩
        simp only [vIdx]
        rw [Nat.mod_eq_of_lt (by omega : n + l - 2 - j + (m - l) < n + m)]; omega

private lemma dGlued_cce_right {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m)
    {k : ℕ} (hk : k + 1 < n) :
    (dGlued l m n).cceGraph.Adj (.inr ⟨k, by omega⟩) (.inr ⟨k + 1, hk⟩) := by
  rw [Digraph.cceGraph_adj]
  refine ⟨(by simp), ?_, ?_⟩
  · by_cases hlt : k + (m - l + 1) < n
    · refine ⟨.inr ⟨k + (m - l + 1), hlt⟩, ?_, ?_⟩
      · right; right; refine ⟨?_, by simp [vIdx]; omega⟩
        simp [vIdx, Nat.mod_eq_of_lt (by omega : k + (m - l + 1) < n + m)]
      · right; left; refine ⟨?_, by simp [vIdx]; omega⟩
        simp [vIdx, Nat.mod_eq_of_lt (by omega : k + 1 + (m - l) < n + m)]; omega
    · refine ⟨.inl (.inr ⟨n + m - 1 - (k + (m - l + 1)), by omega⟩), ?_, ?_⟩
      · right; right; refine ⟨?_, by simp [vIdx]; omega⟩
        simp only [vIdx]
        rw [Nat.mod_eq_of_lt (by omega : k + (m - l + 1) < n + m)]; omega
      · right; left; refine ⟨?_, by simp [vIdx]; omega⟩
        simp only [vIdx]
        rw [Nat.mod_eq_of_lt (by omega : k + 1 + (m - l) < n + m)]; omega
  · by_cases hle : m - l ≤ k
    · refine ⟨.inr ⟨k - (m - l), by omega⟩, ?_, ?_⟩
      · right; left; refine ⟨?_, by simp [vIdx]; omega⟩
        simp [vIdx, Nat.mod_eq_of_lt (by omega : k - (m - l) + (m - l) < n + m)]; omega
      · right; right; refine ⟨?_, by simp [vIdx]; omega⟩
        simp [vIdx, Nat.mod_eq_of_lt (by omega : k - (m - l) + (m - l + 1) < n + m)]; omega
    · refine ⟨.inl (.inr ⟨m - 1 - (k + l), by omega⟩), ?_, ?_⟩
      · right; left; refine ⟨?_, by simp [vIdx]; omega⟩
        simp only [vIdx]
        rw [show n + (m - 1 - (m - 1 - (k + l))) + (m - l) = k + (n + m) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; right; refine ⟨?_, by simp [vIdx]; omega⟩
        simp only [vIdx]
        rw [show n + (m - 1 - (m - 1 - (k + l))) + (m - l + 1) = k + 1 + (n + m) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma dGlued_adj_le {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n) :
    (pathGraph l ⊕g pathGraph m) ⊕g pathGraph n ≤ (dGlued l m n).cceGraph := by
  intro u v huv
  rcases u with (x | j) | z <;> rcases v with (y | j') | z' <;>
    simp only [SimpleGraph.sum_adj, pathGraph_adj] at huv
  · rcases huv with h | h
    · rw [show y = ⟨x.val + 1, by omega⟩ from Fin.ext h.symm]
      exact dGlued_cce_left hlm (by omega)
    · rw [show x = ⟨y.val + 1, by omega⟩ from Fin.ext h.symm]
      exact (dGlued_cce_left hlm (by omega)).symm
  · rcases huv with h | h
    · rw [show j' = ⟨j.val + 1, by omega⟩ from Fin.ext h.symm]
      exact dGlued_cce_mid hl hlm hmn (by omega)
    · rw [show j = ⟨j'.val + 1, by omega⟩ from Fin.ext h.symm]
      exact (dGlued_cce_mid hl hlm hmn (by omega)).symm
  · rcases huv with h | h
    · rw [show z' = ⟨z.val + 1, by omega⟩ from Fin.ext h.symm]
      exact dGlued_cce_right hl hlm (by omega)
    · rw [show z = ⟨z'.val + 1, by omega⟩ from Fin.ext h.symm]
      exact (dGlued_cce_right hl hlm (by omega)).symm

private def isPathEnd {l m n : ℕ} : (Fin l ⊕ Fin m) ⊕ Fin n → Prop
  | .inl (.inl x) => x.val = 0 ∨ x.val = l - 1
  | .inl (.inr j) => j.val = 0 ∨ j.val = m - 1
  | .inr z => z.val = 0 ∨ z.val = n - 1

private lemma dGlued_endpoint_adj_not_path {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m)
    (hmn : m < n) (hD : (dGlued l m n).IsDegreeBounded 2 2) {u v : (Fin l ⊕ Fin m) ⊕ Fin n}
    (hadj : (dGlued l m n).cceGraph.Adj u v)
    (hnadj : ¬ ((pathGraph l ⊕g pathGraph m) ⊕g pathGraph n).Adj u v) : isPathEnd u := by
  by_contra hnot
  have hle := dGlued_adj_le (n := n) hl hlm hmn
  rcases u with (x | j) | z <;> simp only [isPathEnd, not_or] at hnot
  · have hx := x.isLt
    let p : (Fin l ⊕ Fin m) ⊕ Fin n := .inl (.inl ⟨x.val - 1, by omega⟩)
    let q : (Fin l ⊕ Fin m) ⊕ Fin n := .inl (.inl ⟨x.val + 1, by omega⟩)
    have hp : (dGlued l m n).cceGraph.Adj (.inl (.inl x)) p :=
      hle (sum_adj_inl.mpr (sum_adj_inl.mpr (pathGraph_adj.mpr (.inr (by dsimp [p]; omega)))))
    have hq : (dGlued l m n).cceGraph.Adj (.inl (.inl x)) q :=
      hle (sum_adj_inl.mpr (sum_adj_inl.mpr (pathGraph_adj.mpr (.inl rfl))))
    have hpq : p ≠ q := fun h ↦ by
      have hv := congrArg (fun t ↦ match t with | .inl (.inl a) => a.val | _ => 0) h
      dsimp only [p, q] at hv; omega
    have hv : v ∈ (dGlued l m n).cceGraph.neighborSet (.inl (.inl x)) := hadj
    rw [cceGraph_neighborSet_eq_pair_of_adj hD hp hq hpq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hnadj
        (sum_adj_inl.mpr (sum_adj_inl.mpr (pathGraph_adj.mpr (.inr (by dsimp [p]; omega)))))
    · exact hnadj (sum_adj_inl.mpr (sum_adj_inl.mpr (pathGraph_adj.mpr (.inl rfl))))
  · have hj := j.isLt
    let p : (Fin l ⊕ Fin m) ⊕ Fin n := .inl (.inr ⟨j.val - 1, by omega⟩)
    let q : (Fin l ⊕ Fin m) ⊕ Fin n := .inl (.inr ⟨j.val + 1, by omega⟩)
    have hp : (dGlued l m n).cceGraph.Adj (.inl (.inr j)) p :=
      hle (sum_adj_inl.mpr (sum_adj_inr.mpr (pathGraph_adj.mpr (.inr (by dsimp [p]; omega)))))
    have hq : (dGlued l m n).cceGraph.Adj (.inl (.inr j)) q :=
      hle (sum_adj_inl.mpr (sum_adj_inr.mpr (pathGraph_adj.mpr (.inl rfl))))
    have hpq : p ≠ q := fun h ↦ by
      have hv := congrArg (fun t ↦ match t with | .inl (.inr a) => a.val | _ => 0) h
      dsimp only [p, q] at hv; omega
    have hv : v ∈ (dGlued l m n).cceGraph.neighborSet (.inl (.inr j)) := hadj
    rw [cceGraph_neighborSet_eq_pair_of_adj hD hp hq hpq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hnadj
        (sum_adj_inl.mpr (sum_adj_inr.mpr (pathGraph_adj.mpr (.inr (by dsimp [p]; omega)))))
    · exact hnadj (sum_adj_inl.mpr (sum_adj_inr.mpr (pathGraph_adj.mpr (.inl rfl))))
  · have hz := z.isLt
    let p : (Fin l ⊕ Fin m) ⊕ Fin n := .inr ⟨z.val - 1, by omega⟩
    let q : (Fin l ⊕ Fin m) ⊕ Fin n := .inr ⟨z.val + 1, by omega⟩
    have hp : (dGlued l m n).cceGraph.Adj (.inr z) p :=
      hle (sum_adj_inr.mpr (pathGraph_adj.mpr (.inr (by dsimp [p]; omega))))
    have hq : (dGlued l m n).cceGraph.Adj (.inr z) q :=
      hle (sum_adj_inr.mpr (pathGraph_adj.mpr (.inl rfl)))
    have hpq : p ≠ q := fun h ↦ by
      have hv := congrArg (fun t ↦ match t with | .inr a => a.val | _ => 0) h
      dsimp only [p, q] at hv; omega
    have hv : v ∈ (dGlued l m n).cceGraph.neighborSet (.inr z) := hadj
    rw [cceGraph_neighborSet_eq_pair_of_adj hD hp hq hpq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hnadj (sum_adj_inr.mpr (pathGraph_adj.mpr (.inr (by dsimp [p]; omega))))
    · exact hnadj (sum_adj_inr.mpr (pathGraph_adj.mpr (.inl rfl)))

private lemma dGlued_out_end_tag {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n)
    {u p : (Fin l ⊕ Fin m) ⊕ Fin n} (hu : isPathEnd u) (hup : (dGlued l m n).Adj u p) :
    match u with
    | .inl (.inl x) =>
      (x.val = 0 ∧ (tag3 l m p = l - 1 ∨ tag3 l m p = l)) ∨
      (x.val = l - 1 ∧ (tag3 l m p = 2 * l - 2 ∨ tag3 l m p = 2 * l - 1))
    | .inl (.inr j) =>
      (j.val = 0 ∧ l + m ≤ tag3 l m p) ∨ (j.val = m - 1 ∧ tag3 l m p < l)
    | .inr z =>
      (z.val = 0 ∧ l + m ≤ tag3 l m p) ∨
      (z.val = n - 1 ∧ l ≤ tag3 l m p ∧ tag3 l m p < l + m) := by
  rcases u with (x | j) | z <;> simp only [isPathEnd] at hu
  · have := x.isLt
    have hu_x : uIdx (m := m) l (.inl x) = x.val := rfl
    rcases dGlued_adj_cases hup with ⟨_, y', hu', rfl, hd3⟩ | ⟨_, _, hu', _, _⟩
    · cases hu'; rw [tag3_of_uIdx]
      rcases d3Adj_lin hl hlm hd3 with ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [hu_x] at * <;> omega
    · cases hu'
  · have hj := j.isLt
    have hu_j : uIdx l (.inr j) = l + j.val := rfl
    have hv_j : vIdx m n (.inl j) = n + (m - 1 - j.val) := rfl
    rcases dGlued_adj_cases hup with ⟨_, y', hu', rfl, hd3⟩ | ⟨_, y', hu', hp, hd4⟩
    · cases hu'; rw [tag3_of_uIdx]; have := uIdx_lt l m y'
      rcases d3Adj_lin hl hlm hd3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hb | hb⟩ <;>
        rw [hu_j] at * <;> rcases hu with hj0 | hjm <;> omega
    · cases hu'; have := vIdx_lt m n y'
      rcases d4Adj_lin hl hlm hmn hd4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hb | hb⟩ <;>
        rw [hv_j] at * <;> rcases hu with hj0 | hjm <;> try omega
      · rw [tag3_eq_add_of_vIdx_lt hp (by omega)]; left; exact ⟨hj0, by omega⟩
      · rw [tag3_eq_add_of_vIdx_lt hp (by omega)]; left; exact ⟨hj0, by omega⟩
  · have hz := z.isLt
    have hv_z : vIdx m n (.inr z) = z.val := rfl
    rcases dGlued_adj_cases hup with ⟨_, _, hu', _, _⟩ | ⟨_, y', hu', hp, hd4⟩
    · cases hu'
    · cases hu'; have := vIdx_lt m n y'
      rcases d4Adj_lin hl hlm hmn hd4 with ⟨_, hb | hb⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [hv_z] at * <;> rcases hu with hz0 | hzn <;> try omega
      · rw [tag3_eq_add_of_vIdx_lt hp (by omega)]; left; exact ⟨hz0, by omega⟩
      · rw [tag3_eq_sub_of_n_le_vIdx hp (by omega)]; right; exact ⟨hzn, by omega, by omega⟩
      · rw [tag3_eq_add_of_vIdx_lt hp (by omega)]; left; exact ⟨hz0, by omega⟩
      · rw [tag3_eq_sub_of_n_le_vIdx hp (by omega)]; right; exact ⟨hzn, by omega, by omega⟩

private lemma dGlued_in_end_tag {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n)
    {u q : (Fin l ⊕ Fin m) ⊕ Fin n} (hu : isPathEnd u) (hqu : (dGlued l m n).Adj q u) :
    match u with
    | .inl (.inl x) =>
      (x.val = 0 ∧ l ≤ tag3 l m q ∧ tag3 l m q < l + m) ∨
      (x.val = l - 1 ∧ tag3 l m q < l + m)
    | .inl (.inr j) =>
      (j.val = 0 ∧ tag3 l m q < l) ∨ (j.val = m - 1 ∧ l + m ≤ tag3 l m q)
    | .inr z =>
      (z.val = 0 ∧ l ≤ tag3 l m q ∧ tag3 l m q < l + m) ∨
      (z.val = n - 1 ∧ l + m ≤ tag3 l m q) := by
  rcases u with (y | j) | w <;> simp only [isPathEnd] at hu
  · have := y.isLt
    have hu_y : uIdx (m := m) l (.inl y) = y.val := rfl
    rcases dGlued_adj_cases hqu with ⟨x', _, rfl, hu', hd3⟩ | ⟨_, _, _, hu', _⟩
    · cases hu'; rw [tag3_of_uIdx]; have := uIdx_lt l m x'
      rcases d3Adj_lin hl hlm hd3 with ⟨h, hb | hb⟩ | ⟨h, hb⟩ | ⟨h, hb | hb⟩ <;>
        rw [hu_y] at * <;> rcases hu with hy0 | hyl <;> omega
    · cases hu'
  · have hj := j.isLt
    have hu_j : uIdx l (.inr j) = l + j.val := rfl
    have hv_j : vIdx m n (.inl j) = n + (m - 1 - j.val) := rfl
    rcases dGlued_adj_cases hqu with ⟨x', _, rfl, hu', hd3⟩ | ⟨x', _, hp, hu', hd4⟩
    · cases hu'; rw [tag3_of_uIdx]; have := uIdx_lt l m x'
      rcases d3Adj_lin hl hlm hd3 with ⟨h, hb | hb⟩ | ⟨h, hb⟩ | ⟨h, hb | hb⟩ <;>
        rw [hu_j] at * <;> rcases hu with hj0 | hjm <;> omega
    · cases hu'; have := vIdx_lt m n x'
      rcases d4Adj_lin hl hlm hmn hd4 with ⟨h, hb | hb⟩ | ⟨h, hb⟩ | ⟨h, hb | hb⟩ <;>
        rw [hv_j] at * <;> rcases hu with hj0 | hjm <;> try omega
      · rw [tag3_eq_add_of_vIdx_lt hp h]; right; exact ⟨hjm, by omega⟩
      · rw [tag3_eq_add_of_vIdx_lt hp h]; right; exact ⟨hjm, by omega⟩
  · have hw := w.isLt
    have hv_w : vIdx m n (.inr w) = w.val := rfl
    rcases dGlued_adj_cases hqu with ⟨_, _, _, hu', _⟩ | ⟨x', _, hp, hu', hd4⟩
    · cases hu'
    · cases hu'; have := vIdx_lt m n x'
      rcases d4Adj_lin hl hlm hmn hd4 with ⟨h, hb | hb⟩ | ⟨h, hb⟩ | ⟨h, hb | hb⟩ <;>
        rw [hv_w] at * <;> rcases hu with hw0 | hwn <;> try omega
      · rw [tag3_eq_add_of_vIdx_lt hp h]; right; exact ⟨hwn, by omega⟩
      · rw [tag3_eq_add_of_vIdx_lt hp h]; right; exact ⟨hwn, by omega⟩
      · rw [tag3_eq_sub_of_n_le_vIdx hp (by omega)]; left; exact ⟨hw0, by omega, by omega⟩
      · rw [tag3_eq_sub_of_n_le_vIdx hp (by omega)]; left; exact ⟨hw0, by omega, by omega⟩

private lemma dGlued_cceGraph_eq {l m n : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n) :
    (dGlued l m n).cceGraph = (pathGraph l ⊕g pathGraph m) ⊕g pathGraph n := by
  have hD := dGlued_isDegreeBounded (n := n) hl hlm hmn
  have hle := dGlued_adj_le (n := n) hl hlm hmn
  refine le_antisymm ?_ hle
  intro u v hadj
  by_contra hnadj
  have hu := dGlued_endpoint_adj_not_path hl hlm hmn hD hadj hnadj
  have hv := dGlued_endpoint_adj_not_path hl hlm hmn hD hadj.symm (fun h ↦ hnadj h.symm)
  obtain ⟨hne, ⟨p, hup, hvp⟩, ⟨q, hqu, hqv⟩⟩ := (Digraph.cceGraph_adj (dGlued l m n) u v).mp hadj
  have hpu := dGlued_out_end_tag hl hlm hmn hu hup
  have hpv := dGlued_out_end_tag hl hlm hmn hv hvp
  have hqu' := dGlued_in_end_tag hl hlm hmn hu hqu
  have hqv' := dGlued_in_end_tag hl hlm hmn hv hqv
  rcases u with (x | j) | z <;> rcases v with (y | j') | z'
  all_goals
    try (rcases hqu' with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hqv' with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hpu with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hpv with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  · rcases hpu with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases hpv with ⟨hy, _⟩ | ⟨hy, _⟩
    · exact hne (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (hx.trans hy.symm)))
    · have : l = 2 := by omega
      exact hnadj (sum_adj_inl.mpr (sum_adj_inl.mpr (pathGraph_adj.mpr (.inl (by omega)))))
    · have : l = 2 := by omega
      exact hnadj (sum_adj_inl.mpr (sum_adj_inl.mpr (pathGraph_adj.mpr (.inr (by omega)))))
    · exact hne (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (hx.trans hy.symm)))
  · rcases hpu with ⟨hj, _⟩ | ⟨hj, _⟩ <;> rcases hpv with ⟨hj', _⟩ | ⟨hj', _⟩
    · exact hne (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (hj.trans hj'.symm)))
    · omega
    · omega
    · exact hne (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (hj.trans hj'.symm)))
  · rcases hpu with ⟨hz, _⟩ | ⟨hz, _⟩ <;> rcases hpv with ⟨hz', _⟩ | ⟨hz', _⟩
    · exact hne (congrArg Sum.inr (Fin.ext (hz.trans hz'.symm)))
    · omega
    · omega
    · exact hne (congrArg Sum.inr (Fin.ext (hz.trans hz'.symm)))

private def sum3Swap12Iso {A B C : Type*} (G : SimpleGraph A) (H : SimpleGraph B)
    (K : SimpleGraph C) : (G ⊕g H) ⊕g K ≃g (H ⊕g G) ⊕g K where
  toEquiv := Equiv.sumCongr (Equiv.sumComm A B) (Equiv.refl C)
  map_rel_iff' := by
    rintro ((a | b) | c) ((a' | b') | c') <;> simp [SimpleGraph.sum_adj]

private def sum3Swap23Iso {A B C : Type*} (G : SimpleGraph A) (H : SimpleGraph B)
    (K : SimpleGraph C) : (G ⊕g H) ⊕g K ≃g (G ⊕g K) ⊕g H where
  toEquiv :=
    { toFun
        | .inl (.inl a) => .inl (.inl a)
        | .inl (.inr b) => .inr b
        | .inr c => .inl (.inr c)
      invFun
        | .inl (.inl a) => .inl (.inl a)
        | .inl (.inr c) => .inr c
        | .inr b => .inl (.inr b)
      left_inv := by rintro ((a | b) | c) <;> rfl
      right_inv := by rintro ((a | c) | b) <;> rfl }
  map_rel_iff' := by
    rintro ((a | b) | c) ((a' | b') | c') <;> simp [SimpleGraph.sum_adj]

private lemma three_pathGraph_sum_sorted {l m n : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m)
    (hmn : m ≤ n) : (pathGraph l ⊕g pathGraph m ⊕g pathGraph n).IsBoundedCCEGraph 2 2 := by
  by_cases hlm_eq : l = m
  · subst hlm_eq; exact isBoundedCCEGraph_two_pathGraph_sum hl (by omega)
  · by_cases hmn_eq : m = n
    · subst hmn_eq
      have hiso : (pathGraph l ⊕g pathGraph m) ⊕g pathGraph m ≃g
          (pathGraph m ⊕g pathGraph m) ⊕g pathGraph l :=
        (sum3Swap12Iso (pathGraph l) (pathGraph m) (pathGraph m)).trans
          (sum3Swap23Iso (pathGraph m) (pathGraph l) (pathGraph m))
      exact (SimpleGraph.Iso.isBoundedCCEGraph_iff hiso).mpr
        (isBoundedCCEGraph_two_pathGraph_sum (by omega) hl)
    · by_cases hl1 : l = 1
      · subst hl1
        have hbot : (pathGraph 1 : SimpleGraph (Fin 1)) = ⊥ := by
          ext x y; simp [Subsingleton.elim x y]
        have h1 : (pathGraph 1).IsBoundedCCEGraph 2 2 := by
          rw [hbot]; exact isBoundedCCEGraph_bot 2 2
        have hiso : (pathGraph 1 ⊕g pathGraph m) ⊕g pathGraph n ≃g
            pathGraph 1 ⊕g (pathGraph m ⊕g pathGraph n) :=
          { toEquiv := Equiv.sumAssoc (Fin 1) (Fin m) (Fin n)
            map_rel_iff' := by
              rintro ((a | b) | c) ((a' | b') | c') <;> simp [SimpleGraph.sum_adj] }
        exact (SimpleGraph.Iso.isBoundedCCEGraph_iff hiso).mpr
          (h1.sum (isBoundedCCEGraph_pathGraph_sum (by omega) (by omega)))
      · have hl2 : 2 ≤ l := by omega
        have hlm' : l < m := by omega
        have hmn' : m < n := by omega
        exact isBoundedCCEGraph_iff.mpr
          ⟨dGlued l m n, dGlued_isDegreeBounded hl2 hlm' hmn', dGlued_cceGraph_eq hl2 hlm' hmn'⟩

/-- **Proposition `prop:Pl,Pm,Pn`**: the disjoint union `pathGraph l ⊕g pathGraph m ⊕g
pathGraph n` (`1 ≤ l, m, n`) is a `⟨2, 2⟩`-CCE graph. -/
theorem isBoundedCCEGraph_three_pathGraph_sum {l m n : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    (pathGraph l ⊕g pathGraph m ⊕g pathGraph n).IsBoundedCCEGraph 2 2 := by
  by_cases hlm : l ≤ m
  · by_cases hmn : m ≤ n
    · exact three_pathGraph_sum_sorted hl hlm hmn
    · by_cases hln : l ≤ n
      · exact (SimpleGraph.Iso.isBoundedCCEGraph_iff
          (sum3Swap23Iso (pathGraph l) (pathGraph m) (pathGraph n))).mpr
          (three_pathGraph_sum_sorted hl hln (by omega))
      · have hiso : (pathGraph l ⊕g pathGraph m) ⊕g pathGraph n ≃g
            (pathGraph n ⊕g pathGraph l) ⊕g pathGraph m :=
          (sum3Swap23Iso (pathGraph l) (pathGraph m) (pathGraph n)).trans
            (sum3Swap12Iso (pathGraph l) (pathGraph n) (pathGraph m))
        exact (SimpleGraph.Iso.isBoundedCCEGraph_iff hiso).mpr
          (three_pathGraph_sum_sorted hn (by omega) hlm)
  · by_cases hln : l ≤ n
    · exact (SimpleGraph.Iso.isBoundedCCEGraph_iff
        (sum3Swap12Iso (pathGraph l) (pathGraph m) (pathGraph n))).mpr
        (three_pathGraph_sum_sorted hm (by omega) hln)
    · by_cases hmn : m ≤ n
      · have hiso : (pathGraph l ⊕g pathGraph m) ⊕g pathGraph n ≃g
            (pathGraph m ⊕g pathGraph n) ⊕g pathGraph l :=
          (sum3Swap12Iso (pathGraph l) (pathGraph m) (pathGraph n)).trans
            (sum3Swap23Iso (pathGraph m) (pathGraph l) (pathGraph n))
        exact (SimpleGraph.Iso.isBoundedCCEGraph_iff hiso).mpr
          (three_pathGraph_sum_sorted hm hmn (by omega))
      · have hiso : (pathGraph l ⊕g pathGraph m) ⊕g pathGraph n ≃g
            (pathGraph n ⊕g pathGraph m) ⊕g pathGraph l :=
          (sum3Swap12Iso (pathGraph l) (pathGraph m) (pathGraph n)).trans
            ((sum3Swap23Iso (pathGraph m) (pathGraph l) (pathGraph n)).trans
              (sum3Swap12Iso (pathGraph m) (pathGraph n) (pathGraph l)))
        exact (SimpleGraph.Iso.isBoundedCCEGraph_iff hiso).mpr
          (three_pathGraph_sum_sorted hn (by omega) (by omega))

private def sumCongrIso {A B C D : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    {K : SimpleGraph C} {L : SimpleGraph D} (e₁ : G ≃g H) (e₂ : K ≃g L) :
    G ⊕g K ≃g H ⊕g L where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro (a | b) (a' | b') <;> simp [SimpleGraph.sum_adj, e₁.map_rel_iff, e₂.map_rel_iff]

private noncomputable def splitConnectedComponentIso {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    c.toSimpleGraph ⊕g G.induce {v : V | v ∉ c} ≃g G where
  toEquiv :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun v := by
        classical
        exact if h : v ∈ c then .inl ⟨v, h⟩ else .inr ⟨v, h⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [hv]
        · change v ∉ c at hv; simp [hv]
      right_inv v := by by_cases h : v ∈ c <;> simp [h] }
  map_rel_iff' := by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩) <;>
      simp only [SimpleGraph.sum_adj]
    · rfl
    · refine ⟨fun hadj ↦ hv (c.mem_supp_of_adj_mem_supp hu hadj), False.elim⟩
    · refine ⟨fun hadj ↦ hu (c.mem_supp_of_adj_mem_supp hv hadj.symm), False.elim⟩
    · rfl

private lemma componentCount_toSimpleGraph_eq_one {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : componentCount c.toSimpleGraph = 1 := by
  rw [componentCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ a.ind fun x ↦ b.ind fun y ↦
    ConnectedComponent.sound (c.connected_toSimpleGraph.preconnected x y)⟩,
    ⟨c.toSimpleGraph.connectedComponentMk ⟨Quot.out c, Quot.out_eq c⟩⟩⟩

private lemma iso_component_of_componentCount_eq_one {V : Type*} {G : SimpleGraph V}
    (h1 : componentCount G = 1) (c : G.ConnectedComponent) : Nonempty (G ≃g c.toSimpleGraph) := by
  have hsub : Subsingleton G.ConnectedComponent := by
    rw [componentCount_def, Nat.card_eq_one_iff_unique] at h1
    exact h1.1
  have hmem : ∀ v : V, v ∈ c := fun v ↦ by
    have : G.connectedComponentMk v = c := @Subsingleton.elim _ hsub _ _
    rw [← this]
    exact ConnectedComponent.connectedComponentMk_mem
  exact ⟨{
    toEquiv :=
      { toFun v := ⟨v, hmem v⟩
        invFun x := x.1
        left_inv _ := rfl
        right_inv _ := rfl }
    map_rel_iff' := Iff.rfl }⟩

private lemma pathCompCount_eq_componentCount {V : Type*} {G : SimpleGraph V}
    (h : ∀ c : G.ConnectedComponent, IsPathComp c) : pathCompCount G = componentCount G := by
  rw [pathCompCount_def, componentCount_def]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv h)

private lemma pathGraph_iso_pathComp {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (hc : IsPathComp c) :
    ∃ m : ℕ, 1 ≤ m ∧ Nonempty (c.toSimpleGraph ≃g pathGraph m) :=
  isPathComp_iff.mp hc

private lemma nonempty_component_of_pos {V : Type*} {G : SimpleGraph V}
    (hpos : 0 < componentCount G) : Nonempty G.ConnectedComponent := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  rw [componentCount_def, Nat.card_of_isEmpty] at hpos
  omega

/-- **Lemma `lem:only path components`**: a finite graph whose components are all paths is a
`⟨2, 2⟩`-CCE graph if and only if, whenever it has only one path component, that component is
trivial. -/
theorem isBoundedCCEGraph_iff_of_forall_isPathComp {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∀ c : G.ConnectedComponent, IsPathComp c) :
    G.IsBoundedCCEGraph 2 2 ↔
      (pathCompCount G = 1 → ∀ c : G.ConnectedComponent, IsTrivialComp c) := by
  constructor
  · intro hCCE h1 c
    have hcomp1 : componentCount G = 1 := by
      rw [← pathCompCount_eq_componentCount h, h1]
    obtain ⟨φ⟩ := iso_component_of_componentCount_eq_one hcomp1 c
    obtain ⟨m, hm1, ⟨ψ⟩⟩ := pathGraph_iso_pathComp c (h c)
    have hm_not : ¬ 2 ≤ m := fun hm2 ↦
      not_isBoundedCCEGraph_pathGraph hm2
        ((SimpleGraph.Iso.isBoundedCCEGraph_iff (φ.trans ψ)).mp hCCE)
    obtain rfl : m = 1 := by omega
    exact isTrivialComp_iff_iso_pathGraph_one.mpr ⟨ψ⟩
  · intro htriv
    have hind : ∀ k : ℕ, ∀ {W : Type _} [Finite W] (H : SimpleGraph W),
        componentCount H = k → (∀ c : H.ConnectedComponent, IsPathComp c) →
        (pathCompCount H = 1 → ∀ c : H.ConnectedComponent, IsTrivialComp c) →
        H.IsBoundedCCEGraph 2 2 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro W _ H hk hH hHtriv
        rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
        · obtain rfl : k = 0 := by omega
          have hempty : IsEmpty W := by
            by_contra hne
            rw [not_isEmpty_iff] at hne
            have hpos : 0 < componentCount H := componentCount_pos
            omega
          have hbot : H = ⊥ := by ext x y; exact (IsEmpty.false x).elim
          rw [hbot]; exact isBoundedCCEGraph_bot 2 2
        · have hpath1 : pathCompCount H = 1 := by
            rw [pathCompCount_eq_componentCount hH, hk]
          have hall := hHtriv hpath1
          have hbot : H = ⊥ := by
            ext x y
            refine ⟨fun hadj ↦ ?_, False.elim⟩
            exact (isTrivialComp_mk_iff_isIsolated.mp (hall (H.connectedComponentMk x))) y hadj
          rw [hbot]; exact isBoundedCCEGraph_bot 2 2
        · obtain ⟨c₁⟩ := nonempty_component_of_pos (G := H) (by omega)
          let H₁ := H.induce {v : W | v ∉ c₁}
          let φ₁ := splitConnectedComponentIso H c₁
          have hk₁ : componentCount H₁ = k - 1 := by
            have := Iso.componentCount_eq φ₁
            rw [componentCount_sum, componentCount_toSimpleGraph_eq_one, hk] at this
            dsimp only [H₁]; omega
          have hH₁ : ∀ d : H₁.ConnectedComponent, IsPathComp d := fun d ↦ by
            have hd := hH (φ₁.connectedComponentEquiv
              ((sumConnectedComponentEquiv _ _).symm (.inr d)))
            rw [Iso.isPathComp_iff, sumConnectedComponentEquiv_symm_inr,
              isPathComp_map_sumInr] at hd
            exact hd
          obtain ⟨c₂⟩ := nonempty_component_of_pos (G := H₁) (by omega)
          obtain ⟨l, hl, ⟨e₁⟩⟩ := pathGraph_iso_pathComp c₁ (hH c₁)
          by_cases hk2 : k = 2
          · have hk1' : componentCount H₁ = 1 := by omega
            obtain ⟨ψ₂⟩ := iso_component_of_componentCount_eq_one hk1' c₂
            obtain ⟨m, hm, ⟨e₂⟩⟩ := pathGraph_iso_pathComp c₂ (hH₁ c₂)
            exact (SimpleGraph.Iso.isBoundedCCEGraph_iff
              (φ₁.symm.trans (sumCongrIso e₁ (ψ₂.trans e₂)))).mpr
              (isBoundedCCEGraph_pathGraph_sum hl hm)
          · let H₂ := H₁.induce {v : {v : W | v ∉ c₁} | v ∉ c₂}
            let φ₂ := splitConnectedComponentIso H₁ c₂
            have hk₂ : componentCount H₂ = k - 2 := by
              have := Iso.componentCount_eq φ₂
              rw [componentCount_sum, componentCount_toSimpleGraph_eq_one, hk₁] at this
              dsimp only [H₂]; omega
            have hH₂ : ∀ d : H₂.ConnectedComponent, IsPathComp d := fun d ↦ by
              have hd := hH₁ (φ₂.connectedComponentEquiv
                ((sumConnectedComponentEquiv _ _).symm (.inr d)))
              rw [Iso.isPathComp_iff, sumConnectedComponentEquiv_symm_inr,
                isPathComp_map_sumInr] at hd
              exact hd
            obtain ⟨m, hm, ⟨e₂⟩⟩ := pathGraph_iso_pathComp c₂ (hH₁ c₂)
            have hiso12 : (c₁.toSimpleGraph ⊕g (c₂.toSimpleGraph ⊕g H₂)) ≃g
                ((c₁.toSimpleGraph ⊕g c₂.toSimpleGraph) ⊕g H₂) :=
              { toEquiv := (Equiv.sumAssoc _ _ _).symm
                map_rel_iff' := by
                  rintro (a | (b | c)) (a' | (b' | c')) <;> simp [SimpleGraph.sum_adj] }
            have hcomb : H ≃g ((c₁.toSimpleGraph ⊕g c₂.toSimpleGraph) ⊕g H₂) :=
              (φ₁.symm.trans (sumCongrIso SimpleGraph.Iso.refl φ₂.symm)).trans hiso12
            by_cases hk3 : k = 3
            · have hk2' : componentCount H₂ = 1 := by omega
              obtain ⟨c₃⟩ := nonempty_component_of_pos (G := H₂) (by omega)
              obtain ⟨ψ₃⟩ := iso_component_of_componentCount_eq_one hk2' c₃
              obtain ⟨n, hn, ⟨e₃⟩⟩ := pathGraph_iso_pathComp c₃ (hH₂ c₃)
              have hiso3 : ((c₁.toSimpleGraph ⊕g c₂.toSimpleGraph) ⊕g H₂) ≃g
                  (pathGraph l ⊕g pathGraph m) ⊕g pathGraph n :=
                sumCongrIso (sumCongrIso e₁ e₂) (ψ₃.trans e₃)
              exact (SimpleGraph.Iso.isBoundedCCEGraph_iff (hcomb.trans hiso3)).mpr
                (isBoundedCCEGraph_three_pathGraph_sum hl hm hn)
            · have hk4 : 4 ≤ k := by omega
              have hH₂_cce : H₂.IsBoundedCCEGraph 2 2 := by
                refine ih (k - 2) (by omega) H₂ hk₂ hH₂ fun hp1 ↦ ?_
                rw [pathCompCount_eq_componentCount hH₂, hk₂] at hp1
                omega
              have h12 : (c₁.toSimpleGraph ⊕g c₂.toSimpleGraph).IsBoundedCCEGraph 2 2 :=
                (SimpleGraph.Iso.isBoundedCCEGraph_iff (sumCongrIso e₁ e₂)).mpr
                  (isBoundedCCEGraph_pathGraph_sum hl hm)
              exact (SimpleGraph.Iso.isBoundedCCEGraph_iff hcomb).mpr (h12.sum hH₂_cce)
    exact hind (componentCount G) G rfl h htriv

end ThreePathsAndPathComponents

end Papers.arxiv_2405_13363
