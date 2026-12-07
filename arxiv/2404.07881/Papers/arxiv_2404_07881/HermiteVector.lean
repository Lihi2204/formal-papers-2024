module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.HermiteVectorBase

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Perm

/-!
# Vector Hermite Classification of Rooted Tree Diagrams (`lem:Ztau-hermite`)

Completes the proof of the vector part of Lemma `lem:Ztau-hermite` from Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`):

- `oneBranch_mul_rootedTree_eqInf`: two-factor product rule for one-branch and rooted trees.
- `genHermite_mul_rootedTree_eqInf`: Hermite polynomial multiplication rule on rooted trees.
- `rootedTree_eqInf_prod_genHermite` (`lem:Ztau-hermite`, vector part):
  $Z_\tau \simeq_\infty \prod_{\sigma} h_{d_\sigma}(Z_\sigma; |\mathrm{Aut}(\sigma)|)$.
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators
open Polynomial

private lemma adj_of_mem_edges_sym2 {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk u v) (h : s(a, b) ∈ p.edges) : G.Adj a b := by
  induction p with
  | nil => simp at h
  | @cons x y z hxy rest ih =>
    rcases List.mem_cons.mp h with he | ht
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
    · exact ih ht

private lemma adj_of_walk_length_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at h
  | cons hadj rest =>
    cases rest with
    | nil => exact hadj
    | cons _ _ => simp at h

private lemma walkOfReflTransGen_nonRoot {d : VectorDiagram} {x y : Fin d.numNonRoot}
    (h : Relation.ReflTransGen (fun u v : Fin d.numNonRoot ↦
      d.underlyingGraph.Adj u.succ v.succ) x y) :
    ∃ p : d.underlyingGraph.Walk x.succ y.succ, (0 : Fin (d.numNonRoot + 1)) ∉ p.support := by
  induction h with
  | refl => exact ⟨SimpleGraph.Walk.nil, by simp [(Fin.succ_ne_zero x).symm]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp0⟩ := ih
    refine ⟨p.concat hbc, ?_⟩
    rw [SimpleGraph.Walk.support_concat]
    simp [hp0, (Fin.succ_ne_zero c).symm]

private lemma nonRoot_walk_of_ne_zero {d : VectorDiagram} (hd : d.IsOneBranchTree)
    {u v : Fin (d.numNonRoot + 1)} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ p : d.underlyingGraph.Walk u v, (0 : Fin (d.numNonRoot + 1)) ∉ p.support := by
  cases u using Fin.cases with
  | zero => exact False.elim (hu rfl)
  | succ u' =>
    cases v using Fin.cases with
    | zero => exact False.elim (hv rfl)
    | succ v' => exact walkOfReflTransGen_nonRoot (oneBranchTree_nonRoot_connected hd u' v')

/-- Characterization of non-bottom order-1 intersection patterns of `(a, graftFamily b)`:
every such pattern equals `patOfIsoV j₀ φ` for some branch `j₀` and
isomorphism `φ : Iso a (b j₀)`. -/
private lemma twoFamV_orderOne_pattern_eq_patOfIsoV {k : ℕ} {a : VectorDiagram}
    (ha : a.IsOneBranchTree) {b : Fin k → VectorDiagram} (hb : ∀ j, (b j).IsOneBranchTree)
    (P : IntersectionPattern (twoFamV a (VectorDiagram.graftFamily b)))
    (hP_ne : P.1 ≠ ⊥)
    (hord : ((VectorDiagram.graftFamily (twoFamV a (VectorDiagram.graftFamily b))).quotientBy
      P.1).combExponent = 0) :
    ∃ (j₀ : Fin k) (φ : VectorDiagram.Iso a (b j₀)), P = patOfIsoV j₀ φ := by
  classical
  let t := VectorDiagram.graftFamily b
  let f := twoFamV a t
  let G := VectorDiagram.graftFamily f
  let γ := G.quotientBy P.1
  let q := rootedQuotientMap P.1
  let qA : Fin (a.numNonRoot + 1) → Fin (γ.numNonRoot + 1) :=
    q ∘ graftFamilyIncl f 0
  let qT : Fin (t.numNonRoot + 1) → Fin (γ.numNonRoot + 1) :=
    q ∘ graftFamilyIncl f 1
  let qB (j : Fin k) : Fin ((b j).numNonRoot + 1) → Fin (γ.numNonRoot + 1) :=
    qT ∘ graftFamilyIncl b j
  have hqA_inj : Function.Injective qA :=
    fun u v h ↦ P.2 0 u v ((rootedQuotientMap_eq_iff P.1 _ _).mp h)
  have hqT_inj : Function.Injective qT :=
    fun u v h ↦ P.2 1 u v ((rootedQuotientMap_eq_iff P.1 _ _).mp h)
  have hqB_inj : ∀ j, Function.Injective (qB j) :=
    fun j ↦ hqT_inj.comp (graftFamilyIncl_injective b j)
  have hqA0 : qA 0 = 0 := by
    dsimp only [qA]; rw [Function.comp_apply, graftFamilyIncl_zero]
    exact rootedQuotientMap_zero P.1
  have hqT0 : qT 0 = 0 := by
    dsimp only [qT]; rw [Function.comp_apply, graftFamilyIncl_zero]
    exact rootedQuotientMap_zero P.1
  have hqB0 : ∀ j, qB j 0 = 0 := fun j ↦ by
    dsimp only [qB]; rw [Function.comp_apply, graftFamilyIncl_zero]; exact hqT0
  have ht_conn : t.IsConnected := graftFamily_connected b (fun j ↦ (hb j).1.2.1)
  have hG_conn : G.IsConnected := graftFamily_connected f fun r ↦ by
    rcases r with ⟨_ | _ | n, hn⟩
    · exact ha.1.2.1
    · exact ht_conn
    · omega
  have hγ_conn : γ.IsConnected := quotientBy_connected hG_conn P.1
  have hcond := (VectorDiagram.connected_combExponent_eq_zero_iff hγ_conn).mp hord
  obtain ⟨hmult2, hacyc, hmult1_conn, hγE2, hnodiag⟩ := hcond
  have hγ_tree : γ.underlyingGraph.IsTree := ⟨hγ_conn, hacyc⟩
  have hγE1 : γ.edges1 = a.edges1.map (Sym2.map qA) + t.edges1.map (Sym2.map qT) := by
    change G.edges1.map (Sym2.map q) = _
    have hG1 : G.edges1 = a.edges1.map (Sym2.map (graftFamilyIncl f 0)) +
        t.edges1.map (Sym2.map (graftFamilyIncl f 1)) := Fin.sum_univ_two _
    rw [hG1, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun e _ ↦ ?_ <;>
      induction e using Sym2.ind with | _ x y => rfl
  have hγ_all : γ.allEdges = γ.edges1 := by simp [VectorDiagram.allEdges_eq, hγE2]
  -- Helper: map simple paths from `a` and `t` and `b j` into `γ`
  have hA_adj : ∀ {x y}, a.underlyingGraph.Adj x y → γ.underlyingGraph.Adj (qA x) (qA y) := by
    intro x y hadj
    refine ⟨fun h ↦ hadj.1 (hqA_inj h), ?_⟩
    have he1 : s(x, y) ∈ a.edges1 := by
      rcases Multiset.mem_add.mp hadj.2 with h1 | h2
      · exact h1
      · rw [ha.1.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    rw [hγ_all, hγE1]
    have hmk : s(qA x, qA y) = s(x, y).map qA := rfl
    rw [hmk]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ he1))
  have hT_adj : ∀ {x y}, t.underlyingGraph.Adj x y → γ.underlyingGraph.Adj (qT x) (qT y) := by
    intro x y hadj
    refine ⟨fun h ↦ hadj.1 (hqT_inj h), ?_⟩
    have ht2 : t.edges2 = 0 := by
      change ∑ j : Fin k, (b j).edges2.map (Sym2.map (graftFamilyIncl b j)) = 0
      exact Finset.sum_eq_zero fun j _ ↦ by simp [(hb j).1.1.1]
    have he1 : s(x, y) ∈ t.edges1 := by
      rcases Multiset.mem_add.mp hadj.2 with h1 | h2
      · exact h1
      · rw [ht2] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    rw [hγ_all, hγE1]
    have hmk : s(qT x, qT y) = s(x, y).map qT := rfl
    rw [hmk]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ he1))
  have hB_adj : ∀ {j x y}, (b j).underlyingGraph.Adj x y →
      γ.underlyingGraph.Adj (qB j x) (qB j y) := by
    intro j x y hadj
    apply hT_adj
    refine ⟨fun h ↦ hadj.1 (graftFamilyIncl_injective b j h), ?_⟩
    have he1 : s(x, y) ∈ (b j).edges1 := by
      rcases Multiset.mem_add.mp hadj.2 with h1 | h2
      · exact h1
      · rw [(hb j).1.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    refine Multiset.mem_add.mpr (Or.inl ?_)
    have hmk : s(graftFamilyIncl b j x, graftFamilyIncl b j y) =
        s(x, y).map (graftFamilyIncl b j) := rfl
    rw [hmk]
    change _ ∈ ∑ r : Fin k, (b r).edges1.map (Sym2.map (graftFamilyIncl b r))
    rw [← Multiset.count_pos, multiset_count_finset_sum]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨j, Finset.mem_univ j, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he1)⟩
  let homA : a.underlyingGraph →g γ.underlyingGraph := ⟨qA, fun h ↦ hA_adj h⟩
  let homT : t.underlyingGraph →g γ.underlyingGraph := ⟨qT, fun h ↦ hT_adj h⟩
  let homB (j : Fin k) : (b j).underlyingGraph →g γ.underlyingGraph := ⟨qB j, fun h ↦ hB_adj h⟩
  obtain ⟨u_a', hu_a_adj, _⟩ := oneBranchTree_unique_rootNeighbor ha
  let u_a : Fin (a.numNonRoot + 1) := u_a'.succ
  have hu_a_ne : u_a ≠ 0 := Fin.succ_ne_zero u_a'
  -- Step 1: `∃ y, qA u_a = qT y`
  have hex_ua : ∃ y : Fin (t.numNonRoot + 1), qA u_a = qT y := by
    by_contra hnone
    push Not at hnone
    -- Since `P ≠ ⊥`, there exist `v ≠ 0` in `a` and `y ≠ 0` in `t` with `qA v = qT y`.
    have hex_hit : ∃ (v : Fin (a.numNonRoot + 1)) (y : Fin (t.numNonRoot + 1)),
        v ≠ 0 ∧ qA v = qT y := by
      by_contra hno
      push Not at hno
      apply hP_ne
      ext w₁ w₂
      change P.1.r w₁ w₂ ↔ w₁ = w₂
      refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ P.1.refl w₁⟩
      have hqEq : q w₁ = q w₂ := (rootedQuotientMap_eq_iff P.1 w₁ w₂).mpr hr
      rcases graftFamily_vertex_cases f w₁ with rfl | ⟨⟨_ | _ | m, hm⟩, x₁, rfl⟩
      · rcases graftFamily_vertex_cases f w₂ with rfl | ⟨⟨_ | _ | m₂, hm₂⟩, x₂, rfl⟩
        · rfl
        · exfalso
          have : qA 0 = qA x₂.succ := by
            rw [hqA0]; exact (rootedQuotientMap_zero P.1).symm.trans hqEq
          exact Fin.succ_ne_zero x₂ (hqA_inj this).symm
        · exfalso
          have : qT 0 = qT x₂.succ := by
            rw [hqT0]; exact (rootedQuotientMap_zero P.1).symm.trans hqEq
          exact Fin.succ_ne_zero x₂ (hqT_inj this).symm
        · omega
      · rcases graftFamily_vertex_cases f w₂ with rfl | ⟨⟨_ | _ | m₂, hm₂⟩, x₂, rfl⟩
        · exfalso
          have : qA x₁.succ = qA 0 := hqEq.trans (rootedQuotientMap_zero P.1) |>.trans hqA0.symm
          exact Fin.succ_ne_zero x₁ (hqA_inj this)
        · exact congrArg (graftFamilyIncl f 0) (hqA_inj hqEq)
        · exact False.elim (hno x₁.succ x₂.succ (Fin.succ_ne_zero _) hqEq)
        · omega
      · rcases graftFamily_vertex_cases f w₂ with rfl | ⟨⟨_ | _ | m₂, hm₂⟩, x₂, rfl⟩
        · exfalso
          have : qT x₁.succ = qT 0 := hqEq.trans (rootedQuotientMap_zero P.1) |>.trans hqT0.symm
          exact Fin.succ_ne_zero x₁ (hqT_inj this)
        · exact False.elim (hno x₂.succ x₁.succ (Fin.succ_ne_zero _) hqEq.symm)
        · exact congrArg (graftFamilyIncl f 1) (hqT_inj hqEq)
        · omega
      · omega
    obtain ⟨v, y, hv0, hvy⟩ := hex_hit
    -- Path in `a \ {0}` from `u_a` to `v`
    obtain ⟨p_a, h0_notin⟩ := nonRoot_walk_of_ne_zero ha hu_a_ne hv0
    let p_a_path := (SimpleGraph.Walk.cons hu_a_adj p_a.toPath.1).map homA
    have hp_a_isPath : p_a_path.IsPath := by
      have hp1 : (SimpleGraph.Walk.cons hu_a_adj p_a.toPath.1).IsPath := by
        refine SimpleGraph.Walk.IsPath.cons p_a.toPath.2 ?_
        intro hmem
        exact h0_notin (SimpleGraph.Walk.support_toPath_subset_support p_a hmem)
      exact hp1.map (f := homA) hqA_inj
    obtain ⟨p_t⟩ := ht_conn.preconnected 0 y
    let p_t_path := p_t.toPath.1.map homT
    have hp_t_isPath : p_t_path.IsPath := p_t.toPath.2.map (f := homT) hqT_inj
    have hp_a_copy : (p_a_path.copy hqA0 hvy).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact hp_a_isPath.support_nodup
    have hp_t_copy : (p_t_path.copy hqT0 rfl).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact hp_t_isPath.support_nodup
    have hpath_eq : p_a_path.copy hqA0 hvy = p_t_path.copy hqT0 rfl :=
      (hγ_tree.existsUnique_path 0 (qT y)).unique hp_a_copy hp_t_copy
    have hua_mem : qA u_a ∈ (p_a_path.copy hqA0 hvy).support := by
      rw [SimpleGraph.Walk.support_copy]
      simp only [p_a_path, SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_cons,
        List.map_cons, List.mem_cons, List.mem_map]
      exact Or.inr ⟨u_a, SimpleGraph.Walk.start_mem_support _, rfl⟩
    rw [hpath_eq, SimpleGraph.Walk.support_copy] at hua_mem
    have hsupp := SimpleGraph.Walk.support_map homT p_t.toPath.1
    rw [hsupp] at hua_mem
    obtain ⟨y', _, hy'⟩ := List.mem_map.mp hua_mem
    exact hnone y' hy'.symm
  obtain ⟨y_b, hy_b⟩ := hex_ua
  have hy_b_ne : y_b ≠ 0 := fun h ↦ hu_a_ne (hqA_inj (hy_b.trans (h ▸ hqT0) |>.trans hqA0.symm))
  rcases graftFamily_vertex_cases b y_b with rfl | ⟨j₀, u_b', hy_b_eq⟩
  · exact False.elim (hy_b_ne rfl)
  let u_b : Fin ((b j₀).numNonRoot + 1) := u_b'.succ
  have hu_b_eq : qA u_a = qB j₀ u_b := by
    dsimp only [qB, u_b]; rw [Function.comp_apply, ← hy_b_eq]; exact hy_b
  -- Step 2: `u_b` is adjacent to `0` in `b j₀`
  have hu_b_adj : (b j₀).underlyingGraph.Adj 0 u_b := by
    obtain ⟨p_b⟩ := (hb j₀).1.2.1.preconnected 0 u_b
    let p_b_γ := (p_b.toPath.1.map (homB j₀)).copy (hqB0 j₀) hu_b_eq.symm
    let p_1_γ := ((SimpleGraph.Walk.cons hu_a_adj SimpleGraph.Walk.nil).map homA).copy hqA0 rfl
    have hp_b_isPath : p_b_γ.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact (p_b.toPath.2.map (f := homB j₀) (hqB_inj j₀)).support_nodup
    have hp_1_isPath : p_1_γ.IsPath := by
      have h1 : (SimpleGraph.Walk.cons hu_a_adj SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simp [(Fin.succ_ne_zero u_a').symm])
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact (h1.map (f := homA) hqA_inj).support_nodup
    have heq : p_b_γ = p_1_γ :=
      (hγ_tree.existsUnique_path 0 (qA u_a)).unique hp_b_isPath hp_1_isPath
    have hlen : p_b.toPath.1.length = 1 := by
      have hl := congrArg SimpleGraph.Walk.length heq
      simpa [p_b_γ, p_1_γ] using hl
    exact adj_of_walk_length_one p_b.toPath.1 hlen
  -- Step 3: `γ.edges1.count s(0, qA u_a) = 2`
  have hcnt_e0 : γ.edges1.count s(0, qA u_a) = 2 := by
    have ha_e : s(0, u_a) ∈ a.edges1 := by
      rcases Multiset.mem_add.mp hu_a_adj.2 with h1 | h2
      · exact h1
      · rw [ha.1.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    have hb_e : s(0, u_b) ∈ (b j₀).edges1 := by
      rcases Multiset.mem_add.mp hu_b_adj.2 with h1 | h2
      · exact h1
      · rw [(hb j₀).1.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    have ht_e : s(0, graftFamilyIncl b j₀ u_b) ∈ t.edges1 := by
      have hmk : s(0, graftFamilyIncl b j₀ u_b) =
          s(0, u_b).map (graftFamilyIncl b j₀) := by
        rw [Sym2.map_mk, graftFamilyIncl_zero]
      rw [hmk]
      change _ ∈ ∑ r : Fin k, (b r).edges1.map (Sym2.map (graftFamilyIncl b r))
      rw [← Multiset.count_pos, multiset_count_finset_sum]
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨j₀, Finset.mem_univ j₀, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hb_e)⟩
    have hmA : s(0, qA u_a) ∈ a.edges1.map (Sym2.map qA) := by
      have hmk : s(0, qA u_a) = s(0, u_a).map qA := by rw [Sym2.map_mk, hqA0]
      rw [hmk]; exact Multiset.mem_map_of_mem _ ha_e
    have hmT : s(0, qA u_a) ∈ t.edges1.map (Sym2.map qT) := by
      have hmk : s(0, qA u_a) = s(0, graftFamilyIncl b j₀ u_b).map qT := by
        rw [Sym2.map_mk, hqT0]; change s(0, qA u_a) = s(0, qB j₀ u_b); rw [hu_b_eq]
      rw [hmk]; exact Multiset.mem_map_of_mem _ ht_e
    have hge2 : 2 ≤ γ.edges1.count s(0, qA u_a) := by
      rw [hγE1, Multiset.count_add]
      have h1 := Multiset.count_pos.mpr hmA
      have h2 := Multiset.count_pos.mpr hmT
      omega
    have hle2 : γ.edges1.count s(0, qA u_a) ≤ 2 := by
      have hmem : s(0, qA u_a) ∈ γ.allEdges := by
        rw [hγ_all]; exact Multiset.count_pos.mp (by omega)
      have := hmult2 _ hmem
      rwa [hγ_all] at this
    omega
  -- Step 4: Every vertex reachable from `qA u_a` avoiding `0` in `γ` is in `γ.isolatedSet`!
  have hsub_iso : ∀ z : Fin (γ.numNonRoot + 1),
      (∃ p : γ.underlyingGraph.Walk (qA u_a) z, 0 ∉ p.support) → z ∈ γ.isolatedSet := by
    intro z ⟨p, hp0⟩
    by_contra hnotI
    have hz0 : z ≠ 0 := fun h ↦ hp0 (h ▸ p.end_mem_support)
    -- Since `z ∉ γ.isolatedSet` and `z ≠ 0`, `z` has an incident multiplicity-1 edge.
    have hex_m1 : ∃ w, γ.multOneGraph.Adj z w := by
      have hnot_all : ¬ ∀ e ∈ γ.allEdges, z ∈ e → e.IsDiag ∨ 2 ≤ γ.allEdges.count e := by
        intro hall
        exact hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz0, hall⟩)
      push Not at hnot_all
      obtain ⟨e, he_mem, hz_in, hnd, hlt2⟩ := hnot_all
      induction e using Sym2.ind with | _ x y =>
      have hcnt1 : γ.allEdges.count s(x, y) = 1 := by
        have hpos := Multiset.count_pos.mpr he_mem
        omega
      have hne : x ≠ y := fun h ↦ hnd (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      rcases Sym2.mem_iff.mp hz_in with rfl | rfl
      · exact ⟨y, hne, hcnt1⟩
      · exact ⟨x, hne.symm, by rwa [Sym2.eq_swap]⟩
    obtain ⟨w_z, hw_z⟩ := hex_m1
    have hm1_reach : γ.multOneGraph.Reachable 0 z := hmult1_conn z w_z hw_z
    obtain ⟨pm⟩ := hm1_reach
    let homM : γ.multOneGraph →g γ.underlyingGraph :=
      SimpleGraph.Hom.ofLE (multOneGraphOfEdges_le γ.allEdges)
    let pm_γ : γ.underlyingGraph.Walk 0 z := pm.map homM
    have hno_e0 : s(0, qA u_a) ∉ pm_γ.toPath.1.edges := by
      intro hmem
      have hmem' := SimpleGraph.Walk.edges_toPath_subset_edges pm_γ hmem
      have hmem_pm : s(0, qA u_a) ∈ pm.edges := by
        dsimp only [pm_γ] at hmem'
        rw [SimpleGraph.Walk.edges_map] at hmem'
        obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hmem'
        have hmap_id : Sym2.map homM e = e := by
          induction e using Sym2.ind with | _ x y => rfl
        rw [hmap_id] at he_eq
        exact he_eq ▸ he_mem
      have hadj_m : γ.multOneGraph.Adj 0 (qA u_a) := adj_of_mem_edges_sym2 pm hmem_pm
      have hc1 : γ.allEdges.count s(0, qA u_a) = 1 := hadj_m.2
      rw [hγ_all, hcnt_e0] at hc1
      omega
    have hadj0 : γ.underlyingGraph.Adj 0 (qA u_a) := hqA0 ▸ hA_adj hu_a_adj
    let p2 : γ.underlyingGraph.Walk 0 z := SimpleGraph.Walk.cons hadj0 p.toPath.1
    have hp2_path : p2.IsPath :=
      SimpleGraph.Walk.IsPath.cons p.toPath.2
        (fun hm ↦ hp0 (SimpleGraph.Walk.support_toPath_subset_support p hm))
    have heq : pm_γ.toPath.1 = p2 :=
      (hγ_tree.existsUnique_path 0 z).unique pm_γ.toPath.2 hp2_path
    have hmem2 : s(0, qA u_a) ∈ p2.edges := by simp [p2]
    rw [← heq] at hmem2
    exact hno_e0 hmem2
  -- Step 5: Every non-root vertex of `a` and of `b j₀` is reachable from `qA u_a` avoiding `0`
  have hA_in_sub : ∀ v : Fin (a.numNonRoot + 1), v ≠ 0 →
      ∃ p : γ.underlyingGraph.Walk (qA u_a) (qA v), 0 ∉ p.support := by
    intro v hv
    obtain ⟨p_a, h0_notin⟩ := nonRoot_walk_of_ne_zero ha hu_a_ne hv
    refine ⟨p_a.map homA, fun hm ↦ ?_⟩
    rw [SimpleGraph.Walk.support_map] at hm
    obtain ⟨w, hw_supp, hw0⟩ := List.mem_map.mp hm
    exact h0_notin (hqA_inj (hw0.trans hqA0.symm) ▸ hw_supp)
  have hBj0_in_sub : ∀ v : Fin ((b j₀).numNonRoot + 1), v ≠ 0 →
      ∃ p : γ.underlyingGraph.Walk (qA u_a) (qB j₀ v), 0 ∉ p.support := by
    intro v hv
    obtain ⟨p_b, h0_notin⟩ := nonRoot_walk_of_ne_zero (hb j₀) (Fin.succ_ne_zero _) hv
    refine ⟨(p_b.map (homB j₀)).copy hu_b_eq.symm rfl, fun hm ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hm
    obtain ⟨w, hw_supp, hw0⟩ := List.mem_map.mp hm
    exact h0_notin (hqB_inj j₀ (hw0.trans (hqB0 j₀).symm) ▸ hw_supp)
  -- Step 6: No non-root vertex of `b j` (for `j ≠ j₀`) is in the subtree of `qA u_a`!
  have hBj_not_sub : ∀ (j : Fin k), j ≠ j₀ → ∀ (v : Fin ((b j).numNonRoot + 1)), v ≠ 0 →
      ¬ ∃ p : γ.underlyingGraph.Walk (qA u_a) (qB j v), 0 ∉ p.support := by
    intro j hj v hv ⟨p, hp0⟩
    obtain ⟨u_j', hu_j_adj, _⟩ := oneBranchTree_unique_rootNeighbor (hb j)
    let u_j : Fin ((b j).numNonRoot + 1) := u_j'.succ
    have hu_j_ne : u_j ≠ 0 := Fin.succ_ne_zero u_j'
    obtain ⟨p_j, h0_notin⟩ := nonRoot_walk_of_ne_zero (hb j) hu_j_ne hv
    have hpj_path : (SimpleGraph.Walk.cons hu_j_adj p_j.toPath.1).IsPath :=
      SimpleGraph.Walk.IsPath.cons p_j.toPath.2
        (fun hm ↦ h0_notin (SimpleGraph.Walk.support_toPath_subset_support p_j hm))
    let p1 := ((SimpleGraph.Walk.cons hu_j_adj p_j.toPath.1).map (homB j)).copy (hqB0 j) rfl
    have hadj0 : γ.underlyingGraph.Adj 0 (qA u_a) := hqA0 ▸ hA_adj hu_a_adj
    let p2 : γ.underlyingGraph.Walk 0 (qB j v) := SimpleGraph.Walk.cons hadj0 p.toPath.1
    have hp1_path : p1.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact (hpj_path.map (f := homB j) (hqB_inj j)).support_nodup
    have hp2_path : p2.IsPath :=
      SimpleGraph.Walk.IsPath.cons p.toPath.2
        (fun hm ↦ hp0 (SimpleGraph.Walk.support_toPath_subset_support p hm))
    have heq : p1 = p2 :=
      (hγ_tree.existsUnique_path 0 (qB j v)).unique hp1_path hp2_path
    have h1_mem : s(0, qA u_a) ∈ p2.edges := by simp [p2]
    rw [← heq] at h1_mem
    have h1_mem' : s(0, qA u_a) ∈
        ((SimpleGraph.Walk.cons hu_j_adj p_j.toPath.1).map (homB j)).edges := by
      simpa [p1] using h1_mem
    rw [SimpleGraph.Walk.edges_map] at h1_mem'
    obtain ⟨e₀, he₀_mem, he₀_eq⟩ := List.mem_map.mp h1_mem'
    change e₀.map (qB j) = s(0, qA u_a) at he₀_eq
    have h0_in_e0 : (0 : Fin ((b j).numNonRoot + 1)) ∈ e₀ := by
      have h0_in : (0 : Fin (γ.numNonRoot + 1)) ∈ e₀.map (qB j) := by
        rw [he₀_eq]; exact Sym2.mem_mk_left _ _
      obtain ⟨w, hw, hw0⟩ := Sym2.mem_map.mp h0_in
      rwa [← hqB_inj j (hw0.trans (hqB0 j).symm)]
    have hhead : e₀ = s(0, u_j) := by
      rcases List.mem_cons.mp he₀_mem with rfl | htail
      · rfl
      · exfalso
        have hsub : 0 ∈ p_j.toPath.1.support := by
          induction e₀ using Sym2.ind with | _ x y =>
          rcases Sym2.mem_iff.mp h0_in_e0 with rfl | rfl
          · exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p_j.toPath.1 htail
          · exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p_j.toPath.1
              (by rwa [Sym2.eq_swap] at htail)
        exact h0_notin (SimpleGraph.Walk.support_toPath_subset_support p_j hsub)
    rw [hhead, Sym2.map_mk, hqB0 j] at he₀_eq
    have hu_eq : qB j u_j = qA u_a := by
      rcases Sym2.eq_iff.mp he₀_eq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exfalso
        exact hu_j_ne (hqB_inj j (h2.trans (hqB0 j).symm))
    rw [hu_b_eq] at hu_eq
    exact graftFamilyIncl_disjoint b hj hu_j_ne (Fin.succ_ne_zero _) (hqT_inj hu_eq)
  -- Step 7: Show `a.edges1.map (Sym2.map qA) = (b j₀).edges1.map (Sym2.map (qB j₀))`!
  have hedges_eq : a.edges1.map (Sym2.map qA) = (b j₀).edges1.map (Sym2.map (qB j₀)) := by
    have hA_nd : (a.edges1.map (Sym2.map qA)).Nodup :=
      ha.1.1.2.1.map (Sym2.map.injective hqA_inj)
    have hBj0_nd : ((b j₀).edges1.map (Sym2.map (qB j₀))).Nodup :=
      (hb j₀).1.1.2.1.map (Sym2.map.injective (hqB_inj j₀))
    have hT_nd : (t.edges1.map (Sym2.map qT)).Nodup :=
      (graftFamily_oneBranch_isTree b hb).1.2.1.map (Sym2.map.injective hqT_inj)
    have hmem_iff : ∀ e, e ∈ a.edges1.map (Sym2.map qA) ↔
        e ∈ (b j₀).edges1.map (Sym2.map (qB j₀)) := by
      intro e
      constructor
      · intro heA
        obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp heA
        have hex_nz : ∃ v ∈ e₀, v ≠ 0 := by
          induction e₀ using Sym2.ind with | _ x y =>
          by_cases hx : x = 0
          · refine ⟨y, Sym2.mem_mk_right _ _, fun hy ↦ ha.1.1.2.2 _ he₀ ?_⟩
            rw [hx, hy]; exact Sym2.mk_isDiag_iff.mpr rfl
          · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
        obtain ⟨v, hv_in, hv0⟩ := hex_nz
        have hv_iso : qA v ∈ γ.isolatedSet := hsub_iso (qA v) (hA_in_sub v hv0)
        have he_mem : e₀.map qA ∈ γ.allEdges := by
          rw [hγ_all, hγE1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ he₀))
        have hc2 : 2 ≤ γ.edges1.count (e₀.map qA) := by
          rcases (Finset.mem_filter.mp hv_iso).2.2 _ he_mem (Sym2.mem_map.mpr ⟨v, hv_in, rfl⟩)
            with hd | hc
          · exact False.elim (hnodiag _ he_mem hd)
          · rwa [hγ_all] at hc
        have hA_cnt : (a.edges1.map (Sym2.map qA)).count (e₀.map qA) ≤ 1 :=
          Multiset.nodup_iff_count_le_one.mp hA_nd _
        have hmT : e₀.map qA ∈ t.edges1.map (Sym2.map qT) := by
          rw [hγE1, Multiset.count_add] at hc2
          exact Multiset.count_pos.mp (by omega)
        obtain ⟨eT, heT, hEqT⟩ := Multiset.mem_map.mp hmT
        change eT ∈ ∑ j : Fin k,
          (b j).edges1.map (Sym2.map (graftFamilyIncl b j)) at heT
        have hpos : 0 < (∑ j : Fin k, (b j).edges1.map
            (Sym2.map (graftFamilyIncl b j))).count eT := Multiset.count_pos.mpr heT
        rw [multiset_count_finset_sum] at hpos
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        obtain ⟨eB, heB, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hj))
        have hv_in_B : qA v ∈ eB.map (qB j) := by
          have hcomp : (eB.map (graftFamilyIncl b j)).map qT = eB.map (qB j) := by
            induction eB using Sym2.ind with | _ x y => rfl
          rw [← hcomp, hEqT]; exact Sym2.mem_map.mpr ⟨v, hv_in, rfl⟩
        obtain ⟨w, _, hwEq⟩ := Sym2.mem_map.mp hv_in_B
        have hw0 : w ≠ 0 :=
          fun h0 ↦ hv0 (hqA_inj (hwEq.symm.trans (h0 ▸ hqB0 j) |>.trans hqA0.symm))
        have hjj : j = j₀ := by
          by_contra hne
          exact hBj_not_sub j hne w hw0 (hwEq ▸ hA_in_sub v hv0)
        subst hjj
        refine Multiset.mem_map.mpr ⟨eB, heB, ?_⟩
        have hcomp : (eB.map (graftFamilyIncl b j)).map qT = eB.map (qB j) := by
          induction eB using Sym2.ind with | _ x y => rfl
        rw [← hcomp, hEqT]
      · intro heB
        obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp heB
        have hex_nz : ∃ v ∈ e₀, v ≠ 0 := by
          induction e₀ using Sym2.ind with | _ x y =>
          by_cases hx : x = 0
          · refine ⟨y, Sym2.mem_mk_right _ _, fun hy ↦ (hb j₀).1.1.2.2 _ he₀ ?_⟩
            rw [hx, hy]; exact Sym2.mk_isDiag_iff.mpr rfl
          · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
        obtain ⟨v, hv_in, hv0⟩ := hex_nz
        have hv_iso : qB j₀ v ∈ γ.isolatedSet := hsub_iso (qB j₀ v) (hBj0_in_sub v hv0)
        have he_memT : e₀.map (qB j₀) ∈ t.edges1.map (Sym2.map qT) := by
          have hcomp : (e₀.map (graftFamilyIncl b j₀)).map qT = e₀.map (qB j₀) := by
            induction e₀ using Sym2.ind with | _ x y => rfl
          rw [← hcomp]
          refine Multiset.mem_map_of_mem _ ?_
          change _ ∈ ∑ r : Fin k, (b r).edges1.map (Sym2.map (graftFamilyIncl b r))
          rw [← Multiset.count_pos, multiset_count_finset_sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨j₀, Finset.mem_univ j₀, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he₀)⟩
        have he_mem : e₀.map (qB j₀) ∈ γ.allEdges := by
          rw [hγ_all, hγE1]; exact Multiset.mem_add.mpr (Or.inr he_memT)
        have hc2 : 2 ≤ γ.edges1.count (e₀.map (qB j₀)) := by
          rcases (Finset.mem_filter.mp hv_iso).2.2 _ he_mem (Sym2.mem_map.mpr ⟨v, hv_in, rfl⟩)
            with hd | hc
          · exact False.elim (hnodiag _ he_mem hd)
          · rwa [hγ_all] at hc
        have hT_cnt : (t.edges1.map (Sym2.map qT)).count (e₀.map (qB j₀)) ≤ 1 :=
          Multiset.nodup_iff_count_le_one.mp hT_nd _
        rw [hγE1, Multiset.count_add] at hc2
        exact Multiset.count_pos.mp (by omega)
    refine Multiset.ext.mpr fun e ↦ ?_
    by_cases hA : e ∈ a.edges1.map (Sym2.map qA)
    · have hB := (hmem_iff e).mp hA
      have hcA := Multiset.nodup_iff_count_le_one.mp hA_nd e
      have hcB := Multiset.nodup_iff_count_le_one.mp hBj0_nd e
      have hpA := Multiset.count_pos.mpr hA
      have hpB := Multiset.count_pos.mpr hB
      omega
    · have hB : e ∉ (b j₀).edges1.map (Sym2.map (qB j₀)) := fun h ↦ hA ((hmem_iff e).mpr h)
      rw [Multiset.count_eq_zero.mpr hA, Multiset.count_eq_zero.mpr hB]
  -- Step 8: Construct `φ : VectorDiagram.Iso a (b j₀)` satisfying `qB j₀ (φ v) = qA v`!
  have hrange_A : ∀ u : Fin (a.numNonRoot + 1), ∃ v : Fin ((b j₀).numNonRoot + 1), qB j₀ v =
    qA u := by
    intro u
    by_cases hu0 : u = 0
    · exact ⟨0, (hqB0 j₀).trans (hu0 ▸ hqA0).symm⟩
    · obtain ⟨e, he, hue⟩ := a.no_isolated_nonroot u hu0
      have he1 : e ∈ a.edges1 := by
        rcases Multiset.mem_add.mp he with h1 | h2
        · exact h1
        · rw [ha.1.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
      have hmem : e.map qA ∈ (b j₀).edges1.map (Sym2.map (qB j₀)) := by
        rw [← hedges_eq]; exact Multiset.mem_map_of_mem _ he1
      obtain ⟨e', _, he'⟩ := Multiset.mem_map.mp hmem
      have hq_in : qA u ∈ e'.map (qB j₀) := by rw [he']; exact Sym2.mem_map.mpr ⟨u, hue, rfl⟩
      obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hq_in
      exact ⟨v, hv⟩
  have hrange_B : ∀ v : Fin ((b j₀).numNonRoot + 1), ∃ u : Fin (a.numNonRoot + 1), qA u =
    qB j₀ v := by
    intro v
    by_cases hv0 : v = 0
    · exact ⟨0, hqA0.trans (hv0 ▸ hqB0 j₀).symm⟩
    · obtain ⟨e, he, hve⟩ := (b j₀).no_isolated_nonroot v hv0
      have he1 : e ∈ (b j₀).edges1 := by
        rcases Multiset.mem_add.mp he with h1 | h2
        · exact h1
        · rw [(hb j₀).1.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
      have hmem : e.map (qB j₀) ∈ a.edges1.map (Sym2.map qA) := by
        rw [hedges_eq]; exact Multiset.mem_map_of_mem _ he1
      obtain ⟨e', _, he'⟩ := Multiset.mem_map.mp hmem
      have hq_in : qB j₀ v ∈ e'.map qA := by rw [he']; exact Sym2.mem_map.mpr ⟨v, hve, rfl⟩
      obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hq_in
      exact ⟨u, hu⟩
  let toF (u : Fin (a.numNonRoot + 1)) : Fin ((b j₀).numNonRoot + 1) :=
    Classical.choose (hrange_A u)
  have htoF_spec : ∀ u, qB j₀ (toF u) = qA u := fun u ↦ Classical.choose_spec (hrange_A u)
  have htoF_bij : Function.Bijective toF :=
    ⟨fun u₁ u₂ h ↦ hqA_inj (by rw [← htoF_spec u₁, ← htoF_spec u₂, h]),
     fun v ↦ by
      obtain ⟨u, hu⟩ := hrange_B v
      exact ⟨u, hqB_inj j₀ ((htoF_spec u).trans hu)⟩⟩
  let φ : VectorDiagram.Iso a (b j₀) :=
    { toEquiv := Equiv.ofBijective toF htoF_bij
      map_root := hqB_inj j₀ ((htoF_spec 0).trans (hqA0.trans (hqB0 j₀).symm))
      map_edges1 := by
        apply Multiset.map_injective (Sym2.map.injective (hqB_inj j₀))
        rw [Multiset.map_map]
        have hcomp : a.edges1.map (Sym2.map (qB j₀) ∘ Sym2.map (Equiv.ofBijective toF htoF_bij)) =
            a.edges1.map (Sym2.map qA) := by
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ x y =>
          simp only [Function.comp_apply, Sym2.map_mk]
          change s(qB j₀ (toF x), qB j₀ (toF y)) = s(qA x, qA y)
          rw [htoF_spec x, htoF_spec y]
        rw [hcomp, hedges_eq]
      map_edges2 := by simp [ha.1.1.1, (hb j₀).1.1.1] }
  refine ⟨j₀, φ, ?_⟩
  ext w₁ w₂
  change P.1.r w₁ w₂ ↔ collapseMapV j₀ φ w₁ = collapseMapV j₀ φ w₂
  rw [← rootedQuotientMap_eq_iff P.1 w₁ w₂]
  have hq_eq : ∀ w, q w = qT (collapseMapV j₀ φ w) := fun w ↦ by
    rcases graftFamily_vertex_cases f w with rfl | ⟨⟨_ | _ | m, hm⟩, x, rfl⟩
    · rw [collapseMapV_zero, hqT0]; exact rootedQuotientMap_zero P.1
    · change qA x.succ = qT (collapseMapV j₀ φ (graftFamilyIncl (twoFamV a t) 0 x.succ))
      rw [collapseMapV_incl0]
      exact (htoF_spec x.succ).symm
    · change qT x.succ = qT (collapseMapV j₀ φ (graftFamilyIncl (twoFamV a t) 1 x.succ))
      rw [collapseMapV_incl1]
    · omega
  change q w₁ = q w₂ ↔ _
  rw [hq_eq w₁, hq_eq w₂]
  exact ⟨fun h ↦ hqT_inj h, fun h ↦ congrArg qT h⟩

private lemma finset_toList_map_sum_hv {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma multiset_count_coe_eq_card_hv {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    (L : Multiset α).count x = (Finset.univ.filter (fun j : Fin L.length ↦ L.get j = x)).card := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    change (y ::ₘ (ys : Multiset α)).count x =
      (Finset.univ.filter (fun j : Fin (ys.length + 1) ↦ (y :: ys).get j = x)).card
    rw [Multiset.count_cons, ih]
    have hfin : (Finset.univ.filter (fun j : Fin (ys.length + 1) ↦ (y :: ys).get j = x)).card =
        (if y = x then 1 else 0) +
        (Finset.univ.filter (fun j : Fin ys.length ↦ ys.get j = x)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
        Finset.card_eq_sum_ones, Finset.sum_filter]
      rfl
    rw [hfin]; by_cases hy : y = x <;> simp [hy, Ne.symm, add_comm]

private lemma graftFamily_eq_of_length_eq {n m : ℕ} (h : n = m)
    (f : Fin n → VectorDiagram) (g : Fin m → VectorDiagram)
    (hfg : ∀ i : Fin n, f i = g (Fin.cast h i)) :
    VectorDiagram.graftFamily f = VectorDiagram.graftFamily g := by
  subst h
  congr 1
  funext i
  exact hfg i

/-- **Two-factor product rule for one-branch and rooted trees**:
for any $\sigma \in \mathcal{S}$ and $\tau \in \mathcal{T}$,
$$Z_\sigma \odot Z_\tau \simeq_\infty Z_{\sigma + \tau} +
  (\tau.\mathrm{branches}.\mathrm{count}\;\sigma) \cdot |\mathrm{Aut}(\sigma)| \cdot
  Z_{\tau - \sigma}.$$ -/
theorem oneBranch_mul_rootedTree_eqInf (σ : OneBranchTree) (τ : RootedTree) :
    VectorDiagramEqInf
      (fun _ A i ↦ σ.1.evalVector A i * τ.1.evalVector A i)
      (fun _ A i ↦
        (graftOneBranchMultiset (σ ::ₘ τ.branches)).1.evalVector A i +
        ((τ.branches.count σ : ℝ) * (σ.1.autCard : ℝ)) *
          (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i) := by
  classical
  obtain ⟨L, hL⟩ := Quot.exists_rep τ.branches
  have hL_eq : (L : Multiset OneBranchTree) = τ.branches := hL
  rcases L with _ | ⟨σ₀, L'⟩
  · have hτ0 : τ.branches = 0 := hL_eq.symm
    have hτ_one : τ.1 = FourierDiagram.singleton := by
      rw [← graftOneBranchMultiset_branches τ, hτ0]
      have h0 : (([] : List OneBranchTree) : Multiset OneBranchTree) = 0 := rfl
      rw [← h0, graftOneBranchMultiset_coe, graftOneBranchFamily_val]
      refine Quotient.sound ⟨{
        toEquiv := Equiv.refl _
        map_root := rfl
        map_edges1 := by simp [VectorDiagram.singleton_edges1]
        map_edges2 := by simp [VectorDiagram.singleton_edges2] }⟩
    have hσ_single : (graftOneBranchMultiset (σ ::ₘ 0)).1 = σ.1 := by
      let τσ : RootedTree := ⟨σ.1, σ.2.isTree⟩
      have h1 : τσ.branches = σ ::ₘ 0 := by
        simpa [τσ] using RootedTree.branches_single σ
      rw [← h1, graftOneBranchMultiset_branches]
    have heq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        σ.1.evalVector A i * τ.1.evalVector A i) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          (graftOneBranchMultiset (σ ::ₘ τ.branches)).1.evalVector A i +
          ((τ.branches.count σ : ℝ) * (σ.1.autCard : ℝ)) *
            (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i) := by
      funext n A i
      rw [hτ0, hτ_one, hσ_single, Multiset.count_zero]
      have hsing : FourierDiagram.singleton.evalVector A i = 1 :=
        VectorDiagram.evalVector_singleton A i
      rw [hsing]; simp
    rw [heq]; exact VectorDiagramEqInf.refl _
  let L : List OneBranchTree := σ₀ :: L'
  let m := L'.length
  let b : Fin (m + 1) → VectorDiagram := fun j ↦ Quotient.out (L.get j).1
  have hb : ∀ j, (b j).IsOneBranchTree := fun j ↦ by
    have h := (L.get j).2; rwa [← Quotient.out_eq (L.get j).1] at h
  let a : VectorDiagram := Quotient.out σ.1
  have ha : a.IsOneBranchTree := by
    have h := σ.2; rwa [← Quotient.out_eq σ.1] at h
  let t : VectorDiagram := VectorDiagram.graftFamily b
  have ha_mk : FourierDiagram.mk a = σ.1 := Quotient.out_eq σ.1
  have ht_mk : FourierDiagram.mk t = τ.1 := by
    rw [← graftOneBranchMultiset_branches τ, ← hL_eq, graftOneBranchMultiset_coe,
      graftOneBranchFamily_val]
    rfl
  have hcons_mk : FourierDiagram.mk (VectorDiagram.graftFamily (Fin.cons a b)) =
      (graftOneBranchMultiset (σ ::ₘ τ.branches)).1 := by
    have hcons_L : ((σ :: L : List OneBranchTree) : Multiset OneBranchTree) = σ ::ₘ τ.branches := by
      rw [← hL_eq]; rfl
    rw [← hcons_L, graftOneBranchMultiset_coe, graftOneBranchFamily_val]
    apply congrArg FourierDiagram.mk
    apply congrArg VectorDiagram.graftFamily
    funext r
    cases r using Fin.cases with
    | zero => rfl
    | succ j => rfl
  let f := twoFamV a t
  let G := VectorDiagram.graftFamily f
  let P_bot : IntersectionPattern f :=
    ⟨⊥, fun r u v h ↦ graftFamilyIncl_injective f r h⟩
  -- Split `Finset.univ : Finset (IntersectionPattern f)` into `P_bot`, `S_good`, and `S_neg`.
  let S_good : Finset (IntersectionPattern f) :=
    Finset.univ.filter (fun P ↦ P ≠ P_bot ∧ (G.quotientBy P.1).combExponent = 0)
  let S_neg : Finset (IntersectionPattern f) :=
    Finset.univ.filter (fun P ↦ P ≠ P_bot ∧ (G.quotientBy P.1).combExponent ≠ 0)
  have hdisj_gn : Disjoint S_good S_neg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  have hunion_nonbot : S_good ∪ S_neg = Finset.univ.erase P_bot := by
    ext P
    simp only [S_good, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    tauto
  have hbot_not_in : P_bot ∉ S_good ∪ S_neg := by
    rw [hunion_nonbot]; exact Finset.notMem_erase _ _
  -- Step 1: Identify `S_good` with `Σ j : Fin (m + 1), VectorDiagram.Iso a (b j)`!
  have hgood_img : S_good =
      Finset.univ.image
        (fun p : Σ j : Fin (m + 1), VectorDiagram.Iso a (b j) ↦ patOfIsoV p.1 p.2) := by
    ext P
    simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hP_ne, hord⟩
      have hne1 : P.1 ≠ ⊥ := fun h ↦ hP_ne (Subtype.ext h)
      obtain ⟨j₀, φ, rfl⟩ := twoFamV_orderOne_pattern_eq_patOfIsoV ha hb P hne1 hord
      exact ⟨⟨j₀, φ⟩, rfl⟩
    · rintro ⟨⟨j₀, φ⟩, rfl⟩
      exact ⟨fun h ↦ patOfIsoV_ne_bot ha j₀ φ (congrArg Subtype.val h),
        (patOfIsoV_quotient_eqInf ha hb j₀ φ).1⟩
  -- Step 2: Count `S_good.card = (τ.branches.count σ) * σ.1.autCard`!
  have hgood_card : S_good.card = τ.branches.count σ * σ.1.autCard := by
    rw [hgood_img, Finset.card_image_of_injective _ (patOfIsoV_injective ha),
      Finset.card_univ, Fintype.card_sigma]
    have hcnt_L : τ.branches.count σ =
        (Finset.univ.filter (fun j : Fin (m + 1) ↦ L.get j = σ)).card := by
      rw [← hL_eq]; exact multiset_count_coe_eq_card_hv L σ
    rw [hcnt_L, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : L.get j = σ
    · rw [ite_eq_left hj, one_mul]
      have hiso : Nonempty (VectorDiagram.Iso a (b j)) := by
        have heq : FourierDiagram.mk a = FourierDiagram.mk (b j) := by
          have hb_mk : FourierDiagram.mk (b j) = (L.get j).1 := Quotient.out_eq _
          rw [ha_mk, hb_mk, hj]
        exact Quotient.exact heq
      have hcard_eq := vectorDiagram_iso_autCard hiso
      have haut : a.autCard = σ.1.autCard := congrArg FourierDiagram.autCard ha_mk
      rw [hcard_eq, haut]
    · rw [ite_eq_right hj, zero_mul]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun φ ↦ hj ?_⟩
      apply Subtype.ext
      have heq : FourierDiagram.mk (b j) = FourierDiagram.mk a := Quotient.sound ⟨φ.symm⟩
      have hb_mk : FourierDiagram.mk (b j) = (L.get j).1 := Quotient.out_eq _
      rwa [hb_mk, ha_mk] at heq
  -- Step 3: Every `P ∈ S_good` reduces to `(graftOneBranchMultiset (τ.branches.erase σ)).1`!
  have hgood_eqInf : ∀ P ∈ S_good,
      VectorDiagramEqInf (fun _ A i ↦ (G.quotientBy P.1).evalVector A i)
        (fun _ A i ↦ (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i) := by
    intro P hP
    rw [hgood_img, Finset.mem_image] at hP
    obtain ⟨⟨j₀, φ⟩, _, rfl⟩ := hP
    have hσ_eq : L.get j₀ = σ := by
      apply Subtype.ext
      have heq : FourierDiagram.mk (b j₀) = FourierDiagram.mk a := Quotient.sound ⟨φ.symm⟩
      have hb_mk : FourierDiagram.mk (b j₀) = (L.get j₀).1 := Quotient.out_eq _
      rwa [hb_mk, ha_mk] at heq
    have hred := (patOfIsoV_quotient_eqInf ha hb j₀ φ).2
    let g : Fin m → OneBranchTree := fun i ↦ L.get (j₀.succAbove i)
    let L₀ : List OneBranchTree := List.ofFn g
    have herase : (L₀ : Multiset OneBranchTree) = τ.branches.erase σ := by
      have hcons_eq : σ ::ₘ (L₀ : Multiset OneBranchTree) = τ.branches := by
        rw [← hL_eq, Multiset.ext]; intro x
        rw [Multiset.count_cons, multiset_count_coe_eq_card_hv L₀ x,
          multiset_count_coe_eq_card_hv L x]
        have hL0_card : (Finset.univ.filter (fun i : Fin L₀.length ↦ L₀.get i = x)).card =
            (Finset.univ.filter (fun i : Fin m ↦ g i = x)).card := by
          refine Finset.card_bij (fun i _ ↦ Fin.cast List.length_ofFn i)
            (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.cast_injective _ h) (fun j hj ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simpa [L₀, Fin.cast] using hi
          · refine ⟨Fin.cast List.length_ofFn.symm j, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa [L₀, Fin.cast] using hj
        rw [hL0_card, Finset.card_eq_sum_ones, Finset.sum_filter,
          Finset.card_eq_sum_ones, Finset.sum_filter]
        change (∑ a : Fin m, if g a = x then 1 else 0) + (if x = σ then 1 else 0) =
          ∑ a : Fin (m + 1), if L.get a = x then 1 else 0
        rw [Fin.sum_univ_succAbove (fun j : Fin (m + 1) ↦ if L.get j = x then 1 else 0) j₀,
          hσ_eq]
        by_cases hx : x = σ <;> simp [hx, Ne.symm, g, add_comm]
      rw [← hcons_eq, Multiset.erase_cons_head]
    have htarget : FourierDiagram.mk
        (VectorDiagram.graftFamily (fun i : Fin m ↦ b (j₀.succAbove i))) =
        (graftOneBranchMultiset (τ.branches.erase σ)).1 := by
      rw [← herase, graftOneBranchMultiset_coe, graftOneBranchFamily_val]
      apply congrArg FourierDiagram.mk
      refine graftFamily_eq_of_length_eq List.length_ofFn.symm _ _ fun i ↦ ?_
      have hget : L₀.get (Fin.cast List.length_ofFn.symm i) = g i := by
        simp [L₀]
      rw [hget]
    have heval_eq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        (VectorDiagram.graftFamily (fun i : Fin m ↦ b (j₀.succAbove i))).evalVector A i) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i) := by
      funext n A i
      rw [← htarget]; rfl
    rwa [heval_eq] at hred
  -- Step 4: Every `P ∈ S_neg` is combinatorially negligible!
  have hneg_P : ∀ P ∈ S_neg, IsCombNegTerm (fun _ ↦ (1 : ℝ)) (G.quotientBy P.1) := by
    intro P hP
    have hne0 := (Finset.mem_filter.mp hP).2.2
    have ht_conn : t.IsConnected := graftFamily_connected b (fun j ↦ (hb j).1.2.1)
    have hG_conn : G.IsConnected := graftFamily_connected f fun r ↦ by
      rcases r with ⟨_ | _ | n, hn⟩
      · exact ha.1.2.1
      · exact ht_conn
      · omega
    have hle0 : (G.quotientBy P.1).combExponent ≤ 0 :=
      VectorDiagram.connected_combExponent_le_zero (quotientBy_connected hG_conn P.1)
    exact ⟨0, coeffDecayHalf_const 1, by omega⟩
  -- Step 5: Assemble the sum over `P_bot`, `S_good`, and `S_neg`!
  have hsum_good : VectorDiagramEqInf
      (fun n A i ↦ ∑ P ∈ S_good, (G.quotientBy P.1).evalVector A i)
      (fun n A i ↦ ((τ.branches.count σ : ℝ) * (σ.1.autCard : ℝ)) *
        (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i) := by
    have h1 : ∀ T : Finset (IntersectionPattern f),
        (∀ P ∈ T, VectorDiagramEqInf (fun _ A i ↦ (G.quotientBy P.1).evalVector A i)
          (fun _ A i ↦ (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i)) →
        VectorDiagramEqInf
          (fun n A i ↦ ∑ P ∈ T, (G.quotientBy P.1).evalVector A i)
          (fun n A i ↦ ∑ _P ∈ T,
            (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact VectorDiagramEqInf.refl _
      | @insert P S hP_not ih =>
        intro hsub
        have hP := hsub P (Finset.mem_insert_self P S)
        have hS := ih (fun Q hQ ↦ hsub Q (Finset.mem_insert_of_mem hQ))
        simpa only [Finset.sum_insert hP_not] using VectorDiagramEqInf.add hP hS
    have h1' := h1 S_good hgood_eqInf
    have h2 : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        ∑ _P ∈ S_good, (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          ((τ.branches.count σ : ℝ) * (σ.1.autCard : ℝ)) *
            (graftOneBranchMultiset (τ.branches.erase σ)).1.evalVector A i) := by
      funext n A i
      rw [Finset.sum_const, nsmul_eq_mul, hgood_card, Nat.cast_mul]
    rwa [h2] at h1'
  have hneg_part : VectorDiagramEqInf
      (fun n A i ↦ σ.1.evalVector A i * τ.1.evalVector A i)
      (fun n A i ↦ (graftOneBranchMultiset (σ ::ₘ τ.branches)).1.evalVector A i +
        ∑ P ∈ S_good, (G.quotientBy P.1).evalVector A i) := by
    refine ⟨S_neg.toList.map (fun P ↦ (fun _ ↦ (1 : ℝ), G.quotientBy P.1)), ?_, ?_⟩
    · intro x hx
      obtain ⟨P, hPm, rfl⟩ := List.mem_map.mp hx
      exact hneg_P P (Finset.mem_toList.mp hPm)
    · intro n hn A _ i
      have ha_ev : σ.1.evalVector A i = a.evalVector A i := by rw [← ha_mk]; rfl
      have ht_ev : τ.1.evalVector A i = t.evalVector A i := by rw [← ht_mk]; rfl
      have hprod := prod_evalVector_eq_sum_intersectionPattern f A i
      rw [Fin.prod_univ_two] at hprod
      have hbot_ev : (G.quotientBy P_bot.1).evalVector A i =
          (graftOneBranchMultiset (σ ::ₘ τ.branches)).1.evalVector A i := by
        rw [← hcons_mk]
        exact (graftFamily_twoFamV_bot_iso a b).some.evalVector_eq A i
      have hsplit : ∑ P : IntersectionPattern f, (G.quotientBy P.1).evalVector A i =
          (G.quotientBy P_bot.1).evalVector A i +
          (∑ P ∈ S_good, (G.quotientBy P.1).evalVector A i) +
          ∑ P ∈ S_neg, (G.quotientBy P.1).evalVector A i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P_bot), ← hunion_nonbot,
          Finset.sum_union hdisj_gn, add_assoc]
      dsimp only
      rw [ha_ev, ht_ev]
      change a.evalVector A i * t.evalVector A i - _ = _
      rw [hprod, hsplit, hbot_ev, List.map_map]
      have hsum := finset_toList_map_sum_hv S_neg
        (fun P ↦ (1 : ℝ) * (G.quotientBy P.1).evalVector A i)
      change _ = (S_neg.toList.map (fun P ↦ (1 : ℝ) * (G.quotientBy P.1).evalVector A i)).sum
      rw [hsum]
      simp only [one_mul]; ring
  exact VectorDiagramEqInf.trans hneg_part
    (VectorDiagramEqInf.add (VectorDiagramEqInf.refl _) hsum_good)

/-! ### Section 3: Vector Hermite Classification (`lem:Ztau-hermite`) -/

private lemma isOrderAtMostOne_rootedTree (τ : RootedTree) :
    IsOrderAtMostOneVectorExpr (fun _ A i ↦ τ.1.evalVector A i) := by
  let a := Quotient.out τ.1
  have ha_tree : a.IsTree := by
    have h := τ.2; rwa [← Quotient.out_eq τ.1] at h
  refine ⟨[(fun _ ↦ 1, a)], ?_, fun n _ A _ i ↦ ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact ⟨0, coeffDecayHalf_const 1, VectorDiagram.connected_combExponent_le_zero ha_tree.2.1⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    have heq : FourierDiagram.mk a = τ.1 := Quotient.out_eq τ.1
    rw [← heq]; rfl

private lemma isOrderAtMostOne_oneBranch (σ : OneBranchTree) :
    IsOrderAtMostOneVectorExpr (fun _ A i ↦ σ.1.evalVector A i) :=
  isOrderAtMostOne_rootedTree ⟨σ.1, σ.2.isTree⟩

private lemma isOrderAtMostOne_genHermite_oneBranch (σ : OneBranchTree) (d : ℕ) :
    IsOrderAtMostOneVectorExpr
      (fun _ A i ↦ (genHermitePoly d (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i)) := by
  have hpoly : ∀ (p : ℝ[X]), IsOrderAtMostOneVectorExpr
      (fun _ A i ↦ p.eval (σ.1.evalVector A i)) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simpa only [Polynomial.eval_add] using ihp.add ihq
    | monomial k c =>
      have hpow : ∀ m : ℕ, IsOrderAtMostOneVectorExpr
          (fun _ A i ↦ (σ.1.evalVector A i) ^ m) := fun m ↦ by
        induction m with
        | zero => simpa using IsOrderAtMostOneVectorExpr.const 1
        | succ m ihm =>
          simpa only [pow_succ] using ihm.mul (isOrderAtMostOne_oneBranch σ)
      simpa only [Polynomial.eval_monomial] using
        (IsOrderAtMostOneVectorExpr.const c).mul (hpow k)
  exact hpoly _

/-- Multiplying a rooted tree `τ` (containing no branch isomorphic to `σ`) by
`h_d(Z_σ; |Aut(σ)|)` adds `d` copies of `σ` to `τ` up to combinatorially negligible terms. -/
theorem genHermite_mul_rootedTree_eqInf (σ : OneBranchTree) (d : ℕ) (τ : RootedTree)
    (h0 : τ.branches.count σ = 0) :
    VectorDiagramEqInf
      (fun _ A i ↦ (genHermitePoly d (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i) *
        τ.1.evalVector A i)
      (fun _ A i ↦
        (graftOneBranchMultiset (Multiset.replicate d σ + τ.branches)).1.evalVector A i) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      simp only [genHermitePoly_zero, Polynomial.eval_one, one_mul, Multiset.replicate_zero,
        zero_add, graftOneBranchMultiset_branches]
      exact VectorDiagramEqInf.refl _
    | 1 =>
      simp only [genHermitePoly_one, Polynomial.eval_X, Multiset.replicate_one,
        Multiset.singleton_add]
      have h1 := oneBranch_mul_rootedTree_eqInf σ τ
      simpa only [h0, Nat.cast_zero, zero_mul, add_zero] using h1
    | k + 2 =>
      have hih1 := ih (k + 1) (by omega)
      have hih0 := ih k (by omega)
      let τ1 := graftOneBranchMultiset (Multiset.replicate (k + 1) σ + τ.branches)
      let τ0 := graftOneBranchMultiset (Multiset.replicate k σ + τ.branches)
      let τ2 := graftOneBranchMultiset (Multiset.replicate (k + 2) σ + τ.branches)
      have hcnt1 : τ1.branches.count σ = k + 1 := by
        dsimp only [τ1]
        rw [branches_graftOneBranchMultiset, Multiset.count_add, Multiset.count_replicate_self, h0,
          add_zero]
      have hadd1 : σ ::ₘ τ1.branches = Multiset.replicate (k + 2) σ + τ.branches := by
        dsimp only [τ1]
        rw [branches_graftOneBranchMultiset, ← Multiset.cons_add, ← Multiset.replicate_succ]
      have herase1 : τ1.branches.erase σ = Multiset.replicate k σ + τ.branches := by
        dsimp only [τ1]
        rw [branches_graftOneBranchMultiset, Multiset.replicate_succ, Multiset.cons_add,
          Multiset.erase_cons_head]
      have hmul1 : VectorDiagramEqInf
          (fun _ A i ↦ σ.1.evalVector A i *
            ((genHermitePoly (k + 1) (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i) *
              τ.1.evalVector A i))
          (fun _ A i ↦ σ.1.evalVector A i * τ1.1.evalVector A i) :=
        vectorDiagramEqInf_mul (VectorDiagramEqInf.refl _) hih1
          (isOrderAtMostOne_oneBranch σ)
          ((isOrderAtMostOne_genHermite_oneBranch σ (k + 1)).mul (isOrderAtMostOne_rootedTree τ))
      have hstep := oneBranch_mul_rootedTree_eqInf σ τ1
      rw [hcnt1, hadd1, herase1] at hstep
      have hterm1 := VectorDiagramEqInf.trans hmul1 hstep
      have hterm2 := VectorDiagramEqInf.const_mul (-(((k + 1 : ℕ) : ℝ) * (σ.1.autCard : ℝ))) hih0
      have hcomb := VectorDiagramEqInf.add hterm1 hterm2
      have hlhs : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          (genHermitePoly (k + 2) (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i) *
            τ.1.evalVector A i) =
          (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
            σ.1.evalVector A i *
              ((genHermitePoly (k + 1) (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i) *
                τ.1.evalVector A i) +
            (-(((k + 1 : ℕ) : ℝ) * (σ.1.autCard : ℝ))) *
              ((genHermitePoly k (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i) *
                τ.1.evalVector A i)) := by
        funext n A i
        rw [genHermitePoly_add_two]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_smul, Polynomial.eval_C, smul_eq_mul]
        ring
      have hrhs : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          (τ2.1.evalVector A i +
            (((k + 1 : ℕ) : ℝ) * (σ.1.autCard : ℝ)) * τ0.1.evalVector A i) +
          (-(((k + 1 : ℕ) : ℝ) * (σ.1.autCard : ℝ))) * τ0.1.evalVector A i) =
          (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦ τ2.1.evalVector A i) := by
        funext n A i; ring
      rw [hlhs]; rwa [hrhs] at hcomb

/-- **Vector Hermite classification (`lem:Ztau-hermite`, vector part)**:
for any rooted tree $\tau \in \mathcal{T}$ consisting of $d_\sigma$ copies of each one-branch
subtree $\sigma \in \mathcal{S}$,
$$Z_\tau \simeq_\infty \prod_{\sigma \in \tau.\mathrm{branches}.\mathrm{toFinset}}
  h_{d_\sigma}\bigl(Z_\sigma;\; |\mathrm{Aut}(\sigma)|\bigr).$$ -/
theorem rootedTree_eqInf_prod_genHermite (τ : RootedTree) :
    VectorDiagramEqInf
      (fun _ A i ↦ τ.1.evalVector A i)
      (fun _ A i ↦ ∏ σ ∈ τ.branches.toFinset,
        (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i)) := by
  suffices h : ∀ (S : Finset OneBranchTree) (M : Multiset OneBranchTree),
      M.toFinset ⊆ S →
      VectorDiagramEqInf
        (fun _ A i ↦ ∏ σ ∈ S,
          (genHermitePoly (M.count σ) (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i))
        (fun _ A i ↦ (graftOneBranchMultiset M).1.evalVector A i) by
    have h0 := h τ.branches.toFinset τ.branches Finset.Subset.rfl
    rw [graftOneBranchMultiset_branches] at h0
    exact VectorDiagramEqInf.symm h0
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro M hsub
    have hM0 : M = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      exact Finset.notMem_empty x (hsub (Multiset.mem_toFinset.mpr hx))
    subst hM0
    have h1 : (graftOneBranchMultiset 0).1 = FourierDiagram.singleton := by
      have h0 : (([] : List OneBranchTree) : Multiset OneBranchTree) = 0 := rfl
      rw [← h0, graftOneBranchMultiset_coe, graftOneBranchFamily_val]
      refine Quotient.sound ⟨{
        toEquiv := Equiv.refl _
        map_root := rfl
        map_edges1 := by simp [VectorDiagram.singleton_edges1]
        map_edges2 := by simp [VectorDiagram.singleton_edges2] }⟩
    have heq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        (graftOneBranchMultiset 0).1.evalVector A i) = (fun _ _ _ ↦ (1 : ℝ)) := by
      funext n A i; rw [h1]; exact VectorDiagram.evalVector_singleton A i
    simp only [Finset.prod_empty, heq]
    exact VectorDiagramEqInf.refl _
  | @insert σ S hσ_not ih =>
    intro M hsub
    let M' := M.filter (· ≠ σ)
    have hM'_sub : M'.toFinset ⊆ S := by
      intro x hx
      have hmem := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)
      rcases Finset.mem_insert.mp (hsub (Multiset.mem_toFinset.mpr hmem.1)) with rfl | hS
      · exact False.elim (hmem.2 rfl)
      · exact hS
    have hM_split : Multiset.replicate (M.count σ) σ + M' = M := by
      rw [Multiset.ext]; intro x
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hx : x = σ
      · subst hx; simp
      · simp [Ne.symm hx, hx]
    have hM'_cnt_σ : M'.count σ = 0 := by
      rw [Multiset.count_filter]; simp
    have hM'_cnt_S : ∀ x ∈ S, M'.count x = M.count x := fun x hx ↦ by
      have hne : x ≠ σ := fun h ↦ hσ_not (h ▸ hx)
      rw [Multiset.count_filter, ite_eq_left hne]
    have hih := ih M' hM'_sub
    have hord_prod : IsOrderAtMostOneVectorExpr
        (fun n A i ↦ ∏ x ∈ S,
          (genHermitePoly (M'.count x) (x.1.autCard : ℝ)).eval (x.1.evalVector A i)) := by
      suffices hall : ∀ T : Finset OneBranchTree, IsOrderAtMostOneVectorExpr
          (fun n A i ↦ ∏ x ∈ T,
            (genHermitePoly (M'.count x) (x.1.autCard : ℝ)).eval (x.1.evalVector A i)) from
        hall S
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using IsOrderAtMostOneVectorExpr.const 1
      | @insert x U hx ihU =>
        simpa only [Finset.prod_insert hx] using
          (isOrderAtMostOne_genHermite_oneBranch x _).mul ihU
    have hmul : VectorDiagramEqInf
        (fun n A i ↦ (genHermitePoly (M.count σ) (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i) *
          ∏ x ∈ S, (genHermitePoly (M'.count x) (x.1.autCard : ℝ)).eval (x.1.evalVector A i))
        (fun n A i ↦ (genHermitePoly (M.count σ) (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i) *
          (graftOneBranchMultiset M').1.evalVector A i) :=
      vectorDiagramEqInf_mul (VectorDiagramEqInf.refl _) hih
        (isOrderAtMostOne_genHermite_oneBranch σ _) hord_prod
    have hstep := genHermite_mul_rootedTree_eqInf σ (M.count σ) (graftOneBranchMultiset M')
      (by rwa [branches_graftOneBranchMultiset])
    rw [branches_graftOneBranchMultiset, hM_split] at hstep
    have hprod_eq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        ∏ x ∈ insert σ S,
          (genHermitePoly (M.count x) (x.1.autCard : ℝ)).eval (x.1.evalVector A i)) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
          (genHermitePoly (M.count σ) (σ.1.autCard : ℝ)).eval (σ.1.evalVector A i) *
            ∏ x ∈ S, (genHermitePoly (M'.count x) (x.1.autCard : ℝ)).eval (x.1.evalVector A i))
              := by
      funext n A i
      rw [Finset.prod_insert hσ_not]
      congr 1
      exact Finset.prod_congr rfl fun x hx ↦ by rw [hM'_cnt_S x hx]
    rw [hprod_eq]
    exact VectorDiagramEqInf.trans hmul hstep

end Papers.arxiv_2404_07881
