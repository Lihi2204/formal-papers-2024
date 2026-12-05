module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2408_04599.Defs
public import Papers.arxiv_2408_04599.SlowBallGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2408_04599.NonBacktrackingSparsity

/-!
# Local Edge Sparsity for the `16`-Ary Slow-Growth Graph Family

This module proves local edge sparsity `(P2)` (`c = 2499 / 10000`, `C = 2`) for the `16`-ary
`17`-gadget tree-expander family `slowBallGraph k g` (`slowBallGraph_localSparsity`), together with
reusable graph-theoretic and high-girth expander-attachment sparsity bounds shared with
`Papers/arxiv_2408_04599/BallGrowthCounterexample.lean`.

## Main declarations

- `Papers.arxiv_2408_04599.connected_two_cycles_card_add_one_le_edgeFinset`: edge lower bound
  `|V| + 1 ≤ |E|` for connected finite graphs containing two distinct cycles.
- `Papers.arxiv_2408_04599.log_sq_lt_two_pow_of_card_le`: logarithmic growth bound
  `(log N)^2 < 2 ^ ((g / 2 - 1) / 5)` for `N ≤ 3 ^ (6 * (g + 1))`.
- `Papers.arxiv_2408_04599.expander_rem_bound`: local edge sparsity bound across attached
  high-girth cubic expander copies and portal bridges.
- `Papers.arxiv_2408_04599.expander_copy_card_le_three_pow`: cardinality upper bound
  `M * |V(H_g)| ≤ 3 ^ (5 * (g + 1) + 1)` for `M ≤ 3 ^ (g + 1)`.
- `Papers.arxiv_2408_04599.slowBallGraph_localSparsity`: local edge sparsity `(P2)` with
  `c = 2499 / 10000` and `C = 2` for `slowBallGraph k g`.

## Source correspondence

- Supports the asymptotic counterexample to Lemma `\label{l: assumption to vtx expanson}` in
  `main.tex` (`arXiv:2408.04599`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04599

section SlowBallSparsity

open SimpleGraph

/-! ### 1. Shared Graph, Expander-Copy & Arithmetic Helpers -/

/-- A connected finite graph containing two distinct cycles has at least `|V| + 1` edges. -/
lemma connected_two_cycles_card_add_one_le_edgeFinset {W : Type*} [Fintype W]
    [DecidableEq (Sym2 W)]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    {u₁ u₂ : W} {c₁ : H.Walk u₁ u₁} {c₂ : H.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hne : c₁.edges.toFinset ≠ c₂.edges.toFinset) :
    Fintype.card W + 1 ≤ H.edgeFinset.card := by
  classical
  have hcard_ge := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H.edgeFinset_card] at hcard_ge
  by_contra hlt
  have hne_tree : H.edgeFinset.card + 1 ≠ Fintype.card W := by
    intro hcard_eq
    have htree : H.IsTree := by
      refine H.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H.edgeFinset_card]; exact hcard_eq
    exact htree.isAcyclic c₁ hc₁
  have heq_card : H.edgeFinset.card = Fintype.card W := by omega
  have hdiff :
      ∃ (v₁ v₂ : W) (γ₁ : H.Walk v₁ v₁) (γ₂ : H.Walk v₂ v₂),
        γ₁.IsCycle ∧ γ₂.IsCycle ∧ ∃ e ∈ γ₁.edges, e ∉ γ₂.edges := by
    by_cases hsub : c₁.edges.toFinset ⊆ c₂.edges.toFinset
    · obtain ⟨e, he2, he1⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub hne)
      exact ⟨u₂, u₁, c₂, c₁, hc₂, hc₁, e, List.mem_toFinset.mp he2,
        fun h ↦ he1 (List.mem_toFinset.mpr h)⟩
    · obtain ⟨e, he1, he2⟩ := Finset.not_subset.mp hsub
      exact ⟨u₁, u₂, c₁, c₂, hc₁, hc₂, e, List.mem_toFinset.mp he1,
        fun h ↦ he2 (List.mem_toFinset.mpr h)⟩
  obtain ⟨v₁, v₂, γ₁, γ₂, hγ₁, hγ₂, e, he1, he2⟩ := hdiff
  have heH : e ∈ H.edgeSet := γ₁.edges_subset_edgeSet he1
  have hnot_br : ¬ H.IsBridge e := by
    rw [H.isBridge_iff_forall_cycle_notMem heH, not_forall]
    exact ⟨v₁, by push Not; exact ⟨γ₁, hγ₁, he1⟩⟩
  let H' := H.deleteEdges {e}
  have hconn' : H'.Connected := hconn.preconnected.connected_deleteEdges_of_not_isBridge hnot_br
  have hcard' : H'.edgeFinset.card + 1 = H.edgeFinset.card := by
    have hsub_e : H'.edgeFinset = H.edgeFinset.erase e := by
      ext f
      simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
    rw [hsub_e, Finset.card_erase_add_one (H.mem_edgeFinset.mpr heH)]
  have htree' : H'.IsTree := by
    refine H'.isTree_iff_connected_and_card.mpr ⟨hconn', ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H'.edgeFinset_card]; omega
  have hsub2 : ∀ f ∈ γ₂.edges, f ∈ H'.edgeSet := fun f hf ↦ by
    have hf_mem : f ∈ H.edgeSet \ ({e} : Set (Sym2 W)) :=
      ⟨γ₂.edges_subset_edgeSet hf, fun hfe ↦ he2 ((Set.mem_singleton_iff.mp hfe) ▸ hf)⟩
    simpa only [H', SimpleGraph.edgeSet_deleteEdges] using hf_mem
  exact htree'.isAcyclic (γ₂.transfer H' hsub2) (hγ₂.transfer hsub2)

private lemma quad_lt_two_pow (m : ℕ) (hm : 24 ≤ m) :
    144 * (12 * m + 13) ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : 144 * (12 * (m + 1) + 13) ^ 2 ≤ 2 * (144 * (12 * m + 13) ^ 2) := by
      nlinarith
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    omega

/-- Upper bound `(log N)^2 < 2 ^ ((g / 2 - 1) / 5)` whenever `288 ≤ g` and
`0 < N ≤ 3 ^ (6 * (g + 1))`. -/
lemma log_sq_lt_two_pow_of_card_le {g N : ℕ} (hg_ge : 288 ≤ g)
    (hN_pos : 0 < N) (hN_le : N ≤ 3 ^ (6 * (g + 1))) :
    (Real.log N) ^ 2 < ((2 ^ ((g / 2 - 1) / 5) : ℕ) : ℝ) := by
  let r : ℕ := g / 2
  have hlog_le : Real.log N ≤ 12 * ((g + 1 : ℕ) : ℝ) := by
    have h1 : (N : ℝ) ≤ ((3 ^ (6 * (g + 1)) : ℕ) : ℝ) := by exact_mod_cast hN_le
    calc Real.log N ≤ Real.log ((3 ^ (6 * (g + 1)) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hN_pos) h1
      _ = (6 * (g + 1) : ℕ) * Real.log 3 := by push_cast; rw [Real.log_pow]; norm_num
      _ ≤ (6 * (g + 1) : ℕ) * 2 := by
          gcongr; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ = 12 * ((g + 1 : ℕ) : ℝ) := by push_cast; ring
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN_pos)
  have hsq_nat : 144 * (g + 1) ^ 2 < 2 ^ ((r - 1) / 5) := by
    have hexp_ge : g / 12 ≤ (r - 1) / 5 := by dsimp [r]; omega
    have hpow_ge : 2 ^ (g / 12) ≤ 2 ^ ((r - 1) / 5) := Nat.pow_le_pow_right (by decide) hexp_ge
    have hm_ge : 24 ≤ g / 12 := by omega
    have hg_bound : g + 1 ≤ 12 * (g / 12) + 13 := by omega
    calc 144 * (g + 1) ^ 2 ≤ 144 * (12 * (g / 12) + 13) ^ 2 := by gcongr
      _ < 2 ^ (g / 12) := quad_lt_two_pow (g / 12) hm_ge
      _ ≤ 2 ^ ((r - 1) / 5) := hpow_ge
  calc (Real.log N) ^ 2 ≤ (12 * ((g + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    _ = ((144 * (g + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    _ < ((2 ^ ((r - 1) / 5) : ℕ) : ℝ) := by exact_mod_cast hsq_nat

/-- Cardinality bound `M * |V(H_g)| ≤ 3 ^ (5 * (g + 1) + 1)` whenever `M ≤ 3 ^ (g + 1)`. -/
lemma expander_copy_card_le_three_pow {M g : ℕ} (hM : M ≤ 3 ^ (g + 1)) :
    Fintype.card (Fin M × (SL2Mod (3 ^ (g + 1)) × Bool)) ≤ 3 ^ (5 * (g + 1) + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  calc M * Fintype.card (SL2Mod (3 ^ (g + 1)) × Bool)
      ≤ 3 ^ (g + 1) * (2 * (3 ^ (g + 1)) ^ 4) :=
        Nat.mul_le_mul hM (card_highGirthCubicGraph_le g)
    _ ≤ 3 ^ (g + 1) * (3 * (3 ^ (g + 1)) ^ 4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    _ = 3 ^ (5 * (g + 1) + 1) := by
        calc 3 ^ (g + 1) * (3 * (3 ^ (g + 1)) ^ 4)
            = 3 * (3 ^ (g + 1) * 3 ^ (4 * (g + 1))) := by rw [← Nat.pow_mul]; ring
          _ = 3 ^ (5 * (g + 1) + 1) := by rw [← pow_add, ← pow_succ']; congr 1; omega

private lemma expEdges_add_portalSet_le {g : ℕ} (hg_ge : 41 ≤ g)
    (S : Finset (SL2Mod (3 ^ (g + 1)) × Bool))
    (expEdges : Finset (Sym2 (SL2Mod (3 ^ (g + 1)) × Bool)))
    (portalSet : Finset (SL2Mod (3 ^ (g + 1)) × Bool))
    (hE_spec : ∀ e ∈ expEdges,
      e ∈ (highGirthCubicGraph g).edgeSet ∧ (∀ x ∈ e, x ∈ S) ∧ e ≠ s(expPortalA g, expPortalB g))
    (hP_spec : ∀ x ∈ portalSet, x ∈ S ∧ (x = expPortalA g ∨ x = expPortalB g))
    (hS_pos : 0 < S.card) (hS_le : S.card ≤ 40) :
    expEdges.card + portalSet.card ≤ S.card := by
  classical
  let H := highGirthCubicGraph g
  let H_ind := H.induce (S : Set (SL2Mod (3 ^ (g + 1)) × Bool))
  have hHind_acyc : H_ind.IsAcyclic := by
    intro x c hc
    have hcH := hc.map (f := (Embedding.induce _).toHom) Subtype.val_injective
    have hgt := highGirthCubicGraph_girth_gt g _ hcH
    rw [Walk.length_map] at hgt
    have hlen_le : c.length ≤ S.card := by
      have hnd := hc.support_nodup
      calc c.length = c.support.tail.length := by rw [List.length_tail, c.length_support]; omega
        _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ Fintype.card S := Finset.card_le_univ _
        _ = S.card := Fintype.card_coe S
    omega
  let H_del : SimpleGraph S :=
    { Adj := fun x y ↦ H.Adj x.1 y.1 ∧ s(x.1, y.1) ≠ s(expPortalA g, expPortalB g)
      symm := ⟨fun x y h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun x h ↦ H.loopless.irrefl x.1 h.1⟩ }
  have hHdel_acyc : H_del.IsAcyclic := hHind_acyc.anti fun _ _ h ↦ h.1
  have hexp_le_Hdel : expEdges.card ≤ H_del.edgeFinset.card := by
    have hinj : Function.Injective (fun e : Sym2 S ↦ e.map Subtype.val) :=
      Sym2.map.injective Subtype.val_injective
    have hsub : expEdges ⊆ H_del.edgeFinset.image (fun e : Sym2 S ↦ e.map Subtype.val) := by
      intro e he
      obtain ⟨x, y, rfl⟩ : ∃ x y, s(x, y) = e := by
        rcases Quot.exists_rep e with ⟨⟨x, y⟩, rfl⟩; exact ⟨x, y, rfl⟩
      obtain ⟨heH, hxU, hne_ab⟩ := hE_spec _ he
      refine Finset.mem_image.mpr ⟨s(⟨x, hxU x (Sym2.mem_mk_left x y)⟩,
        ⟨y, hxU y (Sym2.mem_mk_right x y)⟩), ?_, rfl⟩
      exact H_del.mem_edgeFinset.mpr ⟨heH, hne_ab⟩
    calc expEdges.card
        ≤ (H_del.edgeFinset.image (fun e : Sym2 S ↦ e.map Subtype.val)).card :=
          Finset.card_le_card hsub
      _ = H_del.edgeFinset.card := Finset.card_image_of_injective _ hinj
  have hport_sub : portalSet ⊆ {expPortalA g, expPortalB g} := fun x hx ↦ by
    rcases (hP_spec x hx).2 with rfl | rfl <;> simp
  have hport_le_two : portalSet.card ≤ 2 :=
    (Finset.card_le_card hport_sub).trans (Finset.card_insert_le _ _)
  have hport_le_card : portalSet.card ≤ S.card :=
    Finset.card_le_card fun x hx ↦ (hP_spec x hx).1
  by_cases hp2 : portalSet.card = 2
  · have hsub_eq : portalSet = {expPortalA g, expPortalB g} := by
      refine Finset.eq_of_subset_of_card_le hport_sub ?_
      rw [Finset.card_pair (expPortalA_ne_expPortalB g)]; omega
    have hA_mem : expPortalA g ∈ S :=
      (hP_spec _ (hsub_eq ▸ Finset.mem_insert_self _ _)).1
    have hB_mem : expPortalB g ∈ S :=
      (hP_spec _ (hsub_eq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))).1
    let a : S := ⟨expPortalA g, hA_mem⟩
    let b : S := ⟨expPortalB g, hB_mem⟩
    have hnot_reach : ¬ H_del.Reachable a b := by
      rintro ⟨p⟩
      let q := p.toPath
      let f : H_del →g H := { toFun := Subtype.val, map_rel' := fun {_ _} h ↦ h.1 }
      let qH : H.Walk (expPortalA g) (expPortalB g) := q.val.map f
      have hqH_path : qH.IsPath := q.isPath.map Subtype.val_injective
      have hnot_mem : s(expPortalA g, expPortalB g) ∉ qH.edges := by
        intro hmem
        rw [Walk.edges_map, List.mem_map] at hmem
        obtain ⟨e, he_q, he_map⟩ := hmem
        induction e using Sym2.ind with
        | _ u v => exact (q.val.adj_of_mem_edges he_q).2 he_map
      let cyc : H.Walk (expPortalA g) (expPortalA g) :=
        Walk.cons (expPortalA_adj_expPortalB g) qH.reverse
      have hcyc : cyc.IsCycle := by
        refine (Walk.cons_isCycle_iff qH.reverse (expPortalA_adj_expPortalB g)).mpr
          ⟨hqH_path.reverse, fun hmem ↦ hnot_mem ?_⟩
        rw [Walk.edges_reverse, List.mem_reverse] at hmem
        exact hmem
      have hgt := highGirthCubicGraph_girth_gt g cyc hcyc
      have hq_len : qH.length ≤ S.card := by
        have hlen : q.val.length ≤ Fintype.card S := by
          have := q.isPath.support_nodup.length_le_card
          rw [Walk.length_support] at this; omega
        rw [Fintype.card_coe] at hlen
        rw [Walk.length_map]
        exact hlen
      simp only [cyc, Walk.length_cons, Walk.length_reverse] at hgt; omega
    have h2 := isAcyclic_card_edgeFinset_add_two_le H_del hHdel_acyc hnot_reach
    rw [Fintype.card_coe] at h2; omega
  · have hne_m : Nonempty S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hS_pos)
    have h1 := hHdel_acyc.ncard_edgeSet_add_one_le_card
    have he_eq : H_del.edgeSet.ncard = H_del.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    rw [he_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1; omega

private lemma expEdges_large_bound {g : ℕ}
    (S : Finset (SL2Mod (3 ^ (g + 1)) × Bool))
    (expEdges : Finset (Sym2 (SL2Mod (3 ^ (g + 1)) × Bool)))
    (hE_spec : ∀ e ∈ expEdges, e ∈ (highGirthCubicGraph g).edgeSet ∧ (∀ x ∈ e, x ∈ S))
    (hg_ge : 288 ≤ g) {r : ℕ} (hr : r = g / 2) (hS_lt : S.card < 2 ^ ((r - 1) / 5)) :
    5 * expEdges.card ≤ 6 * S.card := by
  classical
  let H := highGirthCubicGraph g
  have hr_ge : 1 ≤ r := by omega
  have hS_rpow : (S.card : ℝ) < (2 : ℝ) ^ (((r : ℝ) - 1) / 5) := by
    have hlt_real : (S.card : ℝ) < ((2 ^ ((r - 1) / 5) : ℕ) : ℝ) := by exact_mod_cast hS_lt
    have hexp_le : (((r - 1) / 5 : ℕ) : ℝ) ≤ ((r : ℝ) - 1) / 5 := by
      have hdiv : ((r - 1) / 5) * 5 ≤ r - 1 := Nat.div_mul_le_self (r - 1) 5
      have hdiv_r : (((r - 1) / 5 : ℕ) : ℝ) * 5 ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr_ge, Nat.cast_one]
      linarith
    have hrpow : ((2 ^ ((r - 1) / 5) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((r : ℝ) - 1) / 5) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    exact lt_of_lt_of_le hlt_real hrpow
  have hsparse := card_induced_edges_le_of_girth_cubic H r hr_ge
    (fun v ↦ le_of_eq (highGirthCubicGraph_isRegularOfDegree g v))
    (fun _ c hc ↦ by have hgt := highGirthCubicGraph_girth_gt g c hc; omega)
    S hS_rpow
  have hind_nat : 5 * inducedEdgeCount H S ≤ 6 * S.card := by
    have hreal : ((5 * inducedEdgeCount H S : ℕ) : ℝ) ≤ ((6 * S.card : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  have hexp_le_ind : expEdges.card ≤ inducedEdgeCount H S := by
    rw [inducedEdgeCount_def]
    refine Finset.card_le_card fun e he ↦ ?_
    obtain ⟨heH, heS⟩ := hE_spec e he
    exact Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr heH, heS⟩
  omega

private lemma copy_edges_bound {g : ℕ} (hg_ge : 288 ≤ g) {r : ℕ} (hr : r = g / 2)
    (S : Finset (SL2Mod (3 ^ (g + 1)) × Bool))
    (expEdges : Finset (Sym2 (SL2Mod (3 ^ (g + 1)) × Bool)))
    (portalSet : Finset (SL2Mod (3 ^ (g + 1)) × Bool))
    (hE_spec : ∀ e ∈ expEdges,
      e ∈ (highGirthCubicGraph g).edgeSet ∧ (∀ x ∈ e, x ∈ S) ∧ e ≠ s(expPortalA g, expPortalB g))
    (hP_spec : ∀ x ∈ portalSet, x ∈ S ∧ (x = expPortalA g ∨ x = expPortalB g))
    (hS_lt : S.card < 2 ^ ((r - 1) / 5)) :
    10000 * (expEdges.card + portalSet.card) ≤ 12499 * S.card := by
  by_cases hcard0 : S.card = 0
  · have hexp0 : expEdges.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
      fun e he ↦ by
        obtain ⟨x, y, rfl⟩ : ∃ x y, s(x, y) = e := by
          rcases Quot.exists_rep e with ⟨⟨x, y⟩, rfl⟩; exact ⟨x, y, rfl⟩
        exact Finset.notMem_empty x
          (Finset.card_eq_zero.mp hcard0 ▸ (hE_spec _ he).2.1 x (Sym2.mem_mk_left x y)))
    have hport0 : portalSet.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
      fun x hx ↦ Finset.notMem_empty x (Finset.card_eq_zero.mp hcard0 ▸ (hP_spec x hx).1))
    omega
  · by_cases hcard40 : S.card ≤ 40
    · have hsum_le : expEdges.card + portalSet.card ≤ S.card :=
        expEdges_add_portalSet_le (by omega) S expEdges portalSet hE_spec hP_spec
          (Nat.pos_of_ne_zero hcard0) hcard40
      omega
    · have hexp_nat : 5 * expEdges.card ≤ 6 * S.card :=
        expEdges_large_bound S expEdges (fun e he ↦ ⟨(hE_spec e he).1, (hE_spec e he).2.1⟩)
          hg_ge hr hS_lt
      have hport_sub : portalSet ⊆ {expPortalA g, expPortalB g} := fun x hx ↦ by
        rcases (hP_spec x hx).2 with rfl | rfl <;> simp
      have hport_le_two : portalSet.card ≤ 2 :=
        (Finset.card_le_card hport_sub).trans (Finset.card_insert_le _ _)
      omega

/-- Local edge sparsity bound across `M` attached high-girth cubic expander copies and their
portal bridges into the core `W`. -/
lemma expander_rem_bound {W : Type*} {g M : ℕ} (hg_ge : 288 ≤ g)
    (G : SimpleGraph (W ⊕ (Fin M × (SL2Mod (3 ^ (g + 1)) × Bool))))
    (attachTree : Fin M → Bool → W)
    (h_inr : ∀ m₁ x₁ m₂ x₂,
      G.Adj (Sum.inr (m₁, x₁)) (Sum.inr (m₂, x₂)) →
      m₁ = m₂ ∧ (highGirthCubicGraph g).Adj x₁ x₂ ∧ s(x₁, x₂) ≠ s(expPortalA g, expPortalB g))
    (h_cross : ∀ (t : W) (m : Fin M) (w : SL2Mod (3 ^ (g + 1)) × Bool),
      G.Adj (Sum.inl t) (Sum.inr (m, w)) →
      ∃ s : Bool, w = (if s then expPortalB g else expPortalA g) ∧ t = attachTree m s)
    (E_rem : Finset (Sym2 (W ⊕ (Fin M × (SL2Mod (3 ^ (g + 1)) × Bool)))))
    (U_exp : Fin M → Finset (SL2Mod (3 ^ (g + 1)) × Bool))
    (hE_rem_spec : ∀ e ∈ E_rem, e ∈ G.edgeSet ∧ (¬ ∀ x ∈ e, x.isLeft = true) ∧
      ∀ (m : Fin M) (x : SL2Mod (3 ^ (g + 1)) × Bool), Sum.inr (m, x) ∈ e → x ∈ U_exp m)
    (hU_exp_lt : ∀ m : Fin M, (U_exp m).card < 2 ^ ((g / 2 - 1) / 5)) :
    10000 * E_rem.card ≤ 12499 * ∑ m : Fin M, (U_exp m).card := by
  classical
  let H := highGirthCubicGraph g
  let copyEdges (m : Fin M) :
      Finset (Sym2 (W ⊕ (Fin M × (SL2Mod (3 ^ (g + 1)) × Bool)))) :=
    E_rem.filter fun e ↦ ∃ x, Sum.inr (m, x) ∈ e
  have hE_rem_sub : E_rem ⊆ Finset.univ.biUnion copyEdges := by
    intro e he
    obtain ⟨_, h_ntree, _⟩ := hE_rem_spec e he
    push Not at h_ntree; obtain ⟨z, hze, hz_left⟩ := h_ntree
    cases z with | inl _ => simp at hz_left | inr p =>
    exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, p.2, hze⟩⟩
  have hE_rem_le : E_rem.card ≤ ∑ m : Fin M, (copyEdges m).card :=
    (Finset.card_le_card hE_rem_sub).trans Finset.card_biUnion_le
  have hcopy_bound : ∀ m : Fin M, 10000 * (copyEdges m).card ≤ 12499 * (U_exp m).card := by
    intro m
    let portalSet : Finset (SL2Mod (3 ^ (g + 1)) × Bool) :=
      (U_exp m).filter fun x ↦ x = expPortalA g ∨ x = expPortalB g
    let expEdges : Finset (Sym2 (SL2Mod (3 ^ (g + 1)) × Bool)) :=
      H.edgeFinset.filter fun e ↦
        (∀ x ∈ e, x ∈ U_exp m) ∧ e ≠ s(expPortalA g, expPortalB g)
    have hcopy_le : (copyEdges m).card ≤ expEdges.card + portalSet.card := by
      let E_in := (copyEdges m).filter fun e ↦ ∀ z ∈ e, z.isRight = true
      let E_port := (copyEdges m) \ E_in
      have hsplit : (copyEdges m).card = E_in.card + E_port.card := by
        rw [← Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset (fun e ↦ ∀ z ∈ e, z.isRight = true) (copyEdges m)), add_comm]
      have hEin_le : E_in.card ≤ expEdges.card := by
        have hinj : Function.Injective
            (fun e : Sym2 (SL2Mod (3 ^ (g + 1)) × Bool) ↦
              e.map (fun x ↦ (Sum.inr (m, x) : W ⊕ _))) :=
          Sym2.map.injective fun _ _ h ↦ congrArg Prod.snd (Sum.inr.inj h)
        have hsub : E_in ⊆ expEdges.image
            (fun e : Sym2 (SL2Mod (3 ^ (g + 1)) × Bool) ↦
              e.map (fun x ↦ (Sum.inr (m, x) : W ⊕ _))) := by
          intro e he
          obtain ⟨u, v, rfl⟩ : ∃ u v, s(u, v) = e := by
            rcases Quot.exists_rep e with ⟨⟨u, v⟩, rfl⟩; exact ⟨u, v, rfl⟩
          obtain ⟨he_copy, he_right⟩ := Finset.mem_filter.mp he
          obtain ⟨he_rem, w, hw⟩ := Finset.mem_filter.mp he_copy
          obtain ⟨heG, _, heU⟩ := hE_rem_spec _ he_rem
          have hu_r : u.isRight = true := he_right u (Sym2.mem_mk_left u v)
          have hv_r : v.isRight = true := he_right v (Sym2.mem_mk_right u v)
          cases u with | inl _ => simp at hu_r | inr pu =>
          cases v with | inl _ => simp at hv_r | inr pv =>
          obtain ⟨hm_eq, hadjH, hne_ab⟩ := h_inr pu.1 pu.2 pv.1 pv.2 heG
          have hm1 : pu.1 = m := by
            simp only [Sym2.mem_iff, Sum.inr.injEq] at hw
            rcases hw with h_eq | h_eq
            · exact (congrArg Prod.fst h_eq).symm
            · have h1 : pv.1 = m := (congrArg Prod.fst h_eq).symm
              exact hm_eq.trans h1
          have hm2 : pv.1 = m := hm_eq.symm.trans hm1
          have hmap_eq : s(pu.2, pv.2).map (fun x ↦ (Sum.inr (m, x) : W ⊕ _)) =
              s(Sum.inr pu, Sum.inr pv) := by
            simp only [Sym2.map_mk]
            congr 1
            · exact congrArg Sum.inr (Prod.ext hm1.symm rfl)
            · exact congrArg Sum.inr (Prod.ext hm2.symm rfl)
          refine Finset.mem_image.mpr ⟨s(pu.2, pv.2), ?_, hmap_eq⟩
          refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hadjH, ⟨?_, hne_ab⟩⟩
          intro z hz; simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact hm1 ▸ heU pu.1 pu.2 (Sym2.mem_mk_left _ _)
          · exact hm2 ▸ heU pv.1 pv.2 (Sym2.mem_mk_right _ _)
        calc E_in.card
            ≤ (expEdges.image (fun e : Sym2 (SL2Mod (3 ^ (g + 1)) × Bool) ↦
                e.map (fun x ↦ (Sum.inr (m, x) : W ⊕ _)))).card :=
              Finset.card_le_card hsub
          _ = expEdges.card := Finset.card_image_of_injective _ hinj
      have hEport_le : E_port.card ≤ portalSet.card := by
        let portEdge (x : SL2Mod (3 ^ (g + 1)) × Bool) :
            Sym2 (W ⊕ (Fin M × (SL2Mod (3 ^ (g + 1)) × Bool))) :=
          s(Sum.inl (attachTree m (decide (x = expPortalB g))), Sum.inr (m, x))
        have hsub : E_port ⊆ portalSet.image portEdge := by
          intro e he
          obtain ⟨he_copy, he_nright⟩ := Finset.mem_sdiff.mp he
          obtain ⟨he_rem, w, hw⟩ := Finset.mem_filter.mp he_copy
          obtain ⟨heG, _, heU⟩ := hE_rem_spec _ he_rem
          have hnot : ¬ ∀ z ∈ e, z.isRight = true := fun h ↦
            he_nright (Finset.mem_filter.mpr ⟨he_copy, h⟩)
          push Not at hnot; obtain ⟨z, hze, hz_nr⟩ := hnot
          obtain ⟨u, v, rfl⟩ : ∃ u v, s(u, v) = e := by
            rcases Quot.exists_rep e with ⟨⟨u, v⟩, rfl⟩; exact ⟨u, v, rfl⟩
          have hzw_ne : z ≠ Sum.inr (m, w) := fun h ↦ by rw [h] at hz_nr; simp at hz_nr
          have he_pair : s(u, v) = s(z, Sum.inr (m, w)) := by
            simp only [Sym2.mem_iff] at hze hw
            rcases hze with rfl | rfl <;> rcases hw with h1 | h1
            · exact absurd h1 hzw_ne.symm
            · rw [h1]
            · rw [h1, Sym2.eq_swap]
            · exact absurd h1 hzw_ne.symm
          have hadjG' : G.Adj z (Sum.inr (m, w)) := by
            simp only [Sym2.mem_iff] at hze hw
            rcases hze with rfl | rfl <;> rcases hw with h1 | h1
            · exact absurd h1 hzw_ne.symm
            · rw [h1]; exact heG
            · rw [h1]; exact heG.symm
            · exact absurd h1 hzw_ne.symm
          cases z with | inr _ => simp at hz_nr | inl tz =>
          obtain ⟨s', hw_eq, htz_eq⟩ := h_cross tz m w hadjG'
          have hw_mem_uv : Sum.inr (m, w) ∈ s(u, v) := by
            rw [he_pair]; exact Sym2.mem_mk_right _ _
          have hw_port : w ∈ portalSet := by
            refine Finset.mem_filter.mpr ⟨heU m w hw_mem_uv, ?_⟩
            cases s' <;> simp [hw_eq]
          have hs'_eq : decide (w = expPortalB g) = s' := by
            cases s' <;> simp [hw_eq, expPortalA_ne_expPortalB g]
          have h_img_eq : portEdge w = s(u, v) := by
            dsimp only [portEdge]
            rw [he_pair, htz_eq, hs'_eq]
          exact Finset.mem_image.mpr ⟨w, hw_port, h_img_eq⟩
        calc E_port.card
            ≤ (portalSet.image portEdge).card := Finset.card_le_card hsub
          _ ≤ portalSet.card := Finset.card_image_le
      omega
    have hexp_spec : ∀ e ∈ expEdges,
        e ∈ H.edgeSet ∧ (∀ x ∈ e, x ∈ U_exp m) ∧ e ≠ s(expPortalA g, expPortalB g) := by
      intro e he
      simp only [expEdges, Finset.mem_filter, H.mem_edgeFinset] at he
      exact ⟨he.1, he.2.1, he.2.2⟩
    have hport_spec : ∀ x ∈ portalSet,
        x ∈ U_exp m ∧ (x = expPortalA g ∨ x = expPortalB g) := by
      intro x hx
      simp only [portalSet, Finset.mem_filter] at hx
      exact hx
    have hcb := copy_edges_bound hg_ge rfl (U_exp m) expEdges portalSet
      hexp_spec hport_spec (hU_exp_lt m)
    omega
  have hsum_copies :
      10000 * ∑ m : Fin M, (copyEdges m).card ≤ 12499 * ∑ m : Fin M, (U_exp m).card := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦ hcopy_bound m
  omega

/-! ### 2. Local Edge Sparsity for `slowBallGraph k g` -/

/-- Local edge sparsity `(P2)` with `c = 2499 / 10000` and `C = 2` for `slowBallGraph k g`
when `28 ≤ k` and `16 ^ (k + 3) ≤ g`. -/
lemma slowBallGraph_localSparsity {k g : ℕ} (hk : 28 ≤ k) (hg : 16 ^ (k + 3) ≤ g) :
    HasLocalEdgeSparsity (slowBallGraph k g) (2499 / 10000) 2 := by
  classical
  let G := slowBallGraph k g
  let N := Fintype.card (SlowBallVert k g)
  let r : ℕ := g / 2
  have hg_ge : 288 ≤ g := by
    calc 288 ≤ 16 ^ 3 := by decide
      _ ≤ 16 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ g := hg
  have h16_le : 16 ^ (k + 1) ≤ 3 ^ (g + 1) := by
    calc 16 ^ (k + 1) ≤ (3 ^ 3) ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
      _ = 3 ^ (3 * (k + 1)) := (Nat.pow_mul 3 3 (k + 1)).symm
      _ ≤ 3 ^ (g + 1) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          have h1 : 16 ^ (k + 3) = 256 * 16 ^ (k + 1) := by
            rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
          have h2 : k + 1 ≤ 16 ^ (k + 1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
          omega
  have hN_le : N ≤ 3 ^ (6 * (g + 1)) := by
    have htree_le : Fintype.card (SlowTreeVert k) ≤ 3 ^ (g + 1) := by
      calc Fintype.card (SlowTreeVert k) ≤ 3 * 16 ^ (k + 1) := card_slowTreeVert_le k
        _ ≤ 3 * 3 ^ (3 * (k + 1)) := Nat.mul_le_mul_left 3 (by
            calc 16 ^ (k + 1) ≤ (3 ^ 3) ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
              _ = 3 ^ (3 * (k + 1)) := (Nat.pow_mul 3 3 (k + 1)).symm)
        _ = 3 ^ (3 * (k + 1) + 1) := by rw [pow_succ']
        _ ≤ 3 ^ (g + 1) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            have h1 : 16 ^ (k + 3) = 256 * 16 ^ (k + 1) := by
              rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
            have h2 : k + 1 ≤ 16 ^ (k + 1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
            omega
    have hexp_le := expander_copy_card_le_three_pow h16_le
    dsimp only [N]; rw [Fintype.card_sum]
    have hpow_le : 3 ^ (g + 1) ≤ 3 ^ (5 * (g + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc Fintype.card (SlowTreeVert k) +
          Fintype.card (Fin (16 ^ (k + 1)) × (SL2Mod (3 ^ (g + 1)) × Bool))
        ≤ 3 ^ (g + 1) + 3 ^ (5 * (g + 1) + 1) := Nat.add_le_add htree_le hexp_le
      _ ≤ 3 ^ (5 * (g + 1) + 1) + 3 ^ (5 * (g + 1) + 1) := Nat.add_le_add_right hpow_le _
      _ = 2 * 3 ^ (5 * (g + 1) + 1) := by ring
      _ ≤ 3 * 3 ^ (5 * (g + 1) + 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 3 ^ (5 * (g + 1) + 2) := (pow_succ' 3 _).symm
      _ ≤ 3 ^ (6 * (g + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hN_pos : 0 < N := by
    dsimp only [N]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hge : (3 ^ (g + 1)) ^ 3 ≤ Fintype.card (SL2Mod (3 ^ (g + 1))) * 2 := by
      simpa [Fintype.card_prod, Fintype.card_bool] using card_highGirthCubicGraph_ge g
    have hp1 : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow_pos : 0 < (3 ^ (g + 1)) ^ 3 := by positivity
    nlinarith
  have hlog_sq_lt := log_sq_lt_two_pow_of_card_le hg_ge hN_pos hN_le
  intro U hU_log
  have hU_lt : U.card < 2 ^ ((r - 1) / 5) := by
    have hU_log' : (U.card : ℝ) ≤ (Real.log N) ^ 2 := by simpa [N] using hU_log
    have : (U.card : ℝ) < ((2 ^ ((r - 1) / 5) : ℕ) : ℝ) := lt_of_le_of_lt hU_log' hlog_sq_lt
    exact_mod_cast this
  let U_tree : Finset (SlowTreeVert k) :=
    Finset.univ.filter fun t ↦ (Sum.inl t : SlowBallVert k g) ∈ U
  let U_exp : Fin (16 ^ (k + 1)) → Finset (SL2Mod (3 ^ (g + 1)) × Bool) := fun m ↦
    Finset.univ.filter fun x ↦ (Sum.inr (m, x) : SlowBallVert k g) ∈ U
  have hU_card : U.card = U_tree.card + ∑ m : Fin (16 ^ (k + 1)), (U_exp m).card := by
    have hpart : U.card = (U.filter (fun u ↦ u.isLeft = true)).card +
        (U \ U.filter (fun u ↦ u.isLeft = true)).card := by
      rw [← Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun u ↦ u.isLeft = true) U), add_comm]
    have hleft_eq : (U.filter (fun u ↦ u.isLeft = true)).card = U_tree.card := by
      refine Finset.card_bij
        (fun u hu ↦ match u with | Sum.inl t => t | Sum.inr _ => by simp at hu)
        (fun u hu ↦ by
          cases u with
          | inl t => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).1⟩
          | inr _ => simp at hu)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          cases u₁ with | inr _ => simp at hu₁ | inl _ =>
          cases u₂ with | inr _ => simp at hu₂ | inl _ => dsimp at h; subst h; rfl)
        (fun t ht ↦ ⟨Sum.inl t, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, rfl⟩, rfl⟩)
    have hright_eq : (U \ U.filter (fun u ↦ u.isLeft = true)).card =
        ∑ m : Fin (16 ^ (k + 1)), (U_exp m).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun u hu ↦ match u with | Sum.inr p => ⟨p.1, p.2⟩ | Sum.inl _ => by simp at hu)
        (fun u hu ↦ by
          cases u with | inl _ => simp at hu | inr p =>
          simp only [Finset.mem_sdiff, Finset.mem_filter, Sum.isLeft_inr, Bool.false_eq_true,
            and_false, not_false_eq_true, and_true] at hu
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          cases u₁ with | inl _ => simp at hu₁ | inr p₁ =>
          cases u₂ with | inl _ => simp at hu₂ | inr p₂ =>
          simp only [Sigma.mk.inj_iff] at h
          rcases p₁ with ⟨m₁, x₁⟩; rcases p₂ with ⟨m₂, x₂⟩
          dsimp at h; obtain ⟨rfl, h2⟩ := h; cases eq_of_heq h2; rfl)
        (fun ⟨m, x⟩ hmx ↦ ⟨Sum.inr (m, x),
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sigma.mp hmx).2).2,
            by simp⟩, rfl⟩)
    omega
  let E_all := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U
  let E_tree := E_all.filter fun e ↦ ∀ x ∈ e, x.isLeft = true
  have hE_all_mem : ∀ e, e ∈ E_all ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ U := fun e ↦ by
    simp [E_all]
  have hE_tree_mem : ∀ e, e ∈ E_tree ↔ e ∈ E_all ∧ ∀ x ∈ e, x.isLeft = true := fun e ↦ by
    simp [E_tree]
  have hE_tree_bound : 5 * E_tree.card ≤ 6 * U_tree.card := by
    let Blk := Bool × Σ l : Fin (k + 1), Fin (16 ^ l.1)
    let FullCycles : Finset Blk :=
      Finset.univ.filter fun b ↦ ∀ i : Fin 5, (b.1, ⟨b.2.1, ⟨b.2.2, ⟨i.1, by omega⟩⟩⟩) ∈ U_tree
    have hFC_card : 5 * FullCycles.card ≤ U_tree.card := by
      have hsub : FullCycles.biUnion (fun b ↦
          (Finset.univ : Finset (Fin 5)).image fun i ↦
            (b.1, ⟨b.2.1, ⟨b.2.2, ⟨i.1, by omega⟩⟩⟩)) ⊆ U_tree := by
        intro t ht
        rcases Finset.mem_biUnion.mp ht with ⟨b, hb, htx⟩
        rcases Finset.mem_image.mp htx with ⟨i, _, rfl⟩
        exact (Finset.mem_filter.mp hb).2 i
      have hdisj : (FullCycles : Set Blk).PairwiseDisjoint
          (fun b : Blk ↦
            (Finset.univ : Finset (Fin 5)).image fun i : Fin 5 ↦
              ((b.1, ⟨b.2.1, ⟨b.2.2, ⟨i.1, by omega⟩⟩⟩) : SlowTreeVert k)) := by
        intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
        rcases Finset.mem_image.mp ht₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨i₂, _, h12⟩
        obtain ⟨hs, hl, _, hidx⟩ :=
          slowTreeVert_inj (congrArg (Sum.inl : SlowTreeVert k → SlowBallVert k g) h12)
        rcases b₁ with ⟨s₁, l₁, idx₁⟩; rcases b₂ with ⟨s₂, l₂, idx₂⟩
        dsimp at hs hl; subst hs; subst hl; cases eq_of_heq hidx; rfl
      have hcard_bi := Finset.card_biUnion hdisj
      have hcard_each : ∀ b ∈ FullCycles,
          ((Finset.univ : Finset (Fin 5)).image fun i : Fin 5 ↦
            ((b.1, ⟨b.2.1, ⟨b.2.2, ⟨i.1, by omega⟩⟩⟩) : SlowTreeVert k)).card = 5 := by
        intro b _
        rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ Fin.ext
          (congrArg (fun z : SlowTreeVert k ↦ z.2.2.2.1) h)), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul] at hcard_bi
      have hle := Finset.card_le_card hsub; omega
    let closeEdge (b : Blk) : Sym2 (SlowBallVert k g) :=
      s(Sum.inl (b.1, ⟨b.2.1, ⟨b.2.2, 0⟩⟩), Sum.inl (b.1, ⟨b.2.1, ⟨b.2.2, 4⟩⟩))
    let E_close := FullCycles.image closeEdge
    let E_tree_rem := E_tree \ E_close
    have hE_tree_le : E_tree.card ≤ E_tree_rem.card + FullCycles.card := by
      have : E_tree ⊆ E_tree_rem ∪ E_close := fun e he ↦ by
        by_cases hc : e ∈ E_close
        · exact Finset.mem_union_right _ hc
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hc⟩)
      calc E_tree.card ≤ (E_tree_rem ∪ E_close).card := Finset.card_le_card this
        _ ≤ E_tree_rem.card + E_close.card := Finset.card_union_le _ _
        _ ≤ E_tree_rem.card + FullCycles.card := Nat.add_le_add_left Finset.card_image_le _
    let F : SimpleGraph U_tree :=
      { Adj := fun a b ↦ s(Sum.inl a.1, Sum.inl b.1) ∈ E_tree_rem
        symm := ⟨fun a b h ↦ by rwa [Sym2.eq_swap]⟩
        loopless := ⟨fun a h ↦ by
          have h1 := (Finset.mem_sdiff.mp h).1
          exact G.loopless.irrefl _ ((hE_all_mem _).mp ((hE_tree_mem _).mp h1).1).1⟩ }
    have hF_edges : E_tree_rem.card ≤ F.edgeFinset.card := by
      have hinj : Function.Injective
          (fun e : Sym2 U_tree ↦ e.map (fun a : U_tree ↦ (Sum.inl a.1 : SlowBallVert k g))) :=
        Sym2.map.injective (Sum.inl_injective.comp Subtype.val_injective)
      have hsub_img :
          E_tree_rem ⊆ F.edgeFinset.image
            (fun e : Sym2 U_tree ↦ e.map (fun a : U_tree ↦ (Sum.inl a.1 : SlowBallVert k g))) := by
        intro e he
        obtain ⟨x, y, rfl⟩ : ∃ x y, s(x, y) = e := by
          rcases Quot.exists_rep e with ⟨⟨x, y⟩, rfl⟩; exact ⟨x, y, rfl⟩
        obtain ⟨he_all, he_left⟩ := (hE_tree_mem _).mp (Finset.mem_sdiff.mp he).1
        obtain ⟨_, heU⟩ := (hE_all_mem _).mp he_all
        have hxl : x.isLeft = true := he_left x (Sym2.mem_mk_left x y)
        have hyl : y.isLeft = true := he_left y (Sym2.mem_mk_right x y)
        cases x with | inr _ => simp at hxl | inl tx =>
        cases y with | inr _ => simp at hyl | inl ty =>
        refine Finset.mem_image.mpr ⟨s(⟨tx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          heU _ (Sym2.mem_mk_left _ _)⟩⟩, ⟨ty, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          heU _ (Sym2.mem_mk_right _ _)⟩⟩), ?_, rfl⟩
        exact F.mem_edgeFinset.mpr he
      calc E_tree_rem.card
          ≤ (F.edgeFinset.image
              (fun e : Sym2 U_tree ↦
                e.map (fun a : U_tree ↦ (Sum.inl a.1 : SlowBallVert k g)))).card :=
            Finset.card_le_card hsub_img
        _ = F.edgeFinset.card := Finset.card_image_of_injective _ hinj
    have hF_acyc : F.IsAcyclic := by
      intro a c hc
      let blk (t : SlowTreeVert k) : Blk := (t.1, ⟨t.2.1, t.2.2.1⟩)
      let blkHeight (b : Blk) : ℕ := if b.1 then b.2.1.1 + 1 else b.2.1.1
      by_cases hsame : ∀ u ∈ c.support, blk u.1 = blk a.1
      · let b₀ : Blk := blk a.1
        have hadj_gadget : ∀ u v : U_tree, F.Adj u v → blk u.1 = b₀ → blk v.1 = b₀ →
            gadget17Adj u.1.2.2.2 v.1.2.2.2 := by
          intro u v huv hbu hbv
          have hadjG : G.Adj (Sum.inl u.1) (Sum.inl v.1) :=
            ((hE_all_mem _).mp ((hE_tree_mem _).mp (Finset.mem_sdiff.mp huv).1).1).1
          rcases hadjG with ⟨_, _, _, _, _, hu1, hv1, hrel⟩ | (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) |
            ⟨_, _, _, _, _, ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩⟩ |
            ⟨_, _, _, ⟨_, hv1⟩ | ⟨hu1, _⟩⟩ | ⟨_, _, _, hu1, _, _, _⟩
          · obtain ⟨rfl, rfl, rfl, _⟩ := slowTreeVert_inj hu1
            obtain ⟨_, _, rfl, _⟩ := slowTreeVert_inj hv1; exact hrel
          · obtain ⟨hs1, _, _, _⟩ := slowTreeVert_inj hu1
            obtain ⟨hs2, _, _, _⟩ := slowTreeVert_inj hv1
            have hsb : u.1.1 = v.1.1 := (congrArg Prod.fst hbu).trans (congrArg Prod.fst hbv).symm
            rw [hs1, hs2] at hsb; cases hsb
          · obtain ⟨hs1, _, _, _⟩ := slowTreeVert_inj hu1
            obtain ⟨hs2, _, _, _⟩ := slowTreeVert_inj hv1
            have hsb : u.1.1 = v.1.1 := (congrArg Prod.fst hbu).trans (congrArg Prod.fst hbv).symm
            rw [hs1, hs2] at hsb; cases hsb
          · obtain ⟨_, hl1, _, _⟩ := slowTreeVert_inj hu1
            obtain ⟨_, hl2, _, _⟩ := slowTreeVert_inj hv1
            have hlu : u.1.2.1.1 = v.1.2.1.1 :=
              (congrArg (fun z : Blk ↦ z.2.1.1) hbu).trans
                (congrArg (fun z : Blk ↦ z.2.1.1) hbv).symm
            have hv_val := congrArg Fin.val hl2; have hu_val := congrArg Fin.val hl1
            rw [hu_val, hv_val] at hlu; exact False.elim (Nat.succ_ne_self _ hlu.symm)
          · obtain ⟨_, hl1, _, _⟩ := slowTreeVert_inj hu1
            obtain ⟨_, hl2, _, _⟩ := slowTreeVert_inj hv1
            have hlu : u.1.2.1.1 = v.1.2.1.1 :=
              (congrArg (fun z : Blk ↦ z.2.1.1) hbu).trans
                (congrArg (fun z : Blk ↦ z.2.1.1) hbv).symm
            have hv_val := congrArg Fin.val hl2; have hu_val := congrArg Fin.val hl1
            rw [hu_val, hv_val] at hlu; exact False.elim (Nat.succ_ne_self _ hlu)
          · cases hv1
          · cases hu1
          · cases hu1
        have hblk_mk : ∀ (w : U_tree) (x : Fin 17), blk w.1 = b₀ → w.1.2.2.2 = x →
            w.1 = (b₀.1, ⟨b₀.2.1, ⟨b₀.2.2, x⟩⟩) := by
          intro w x hbw hwx
          rcases w with ⟨⟨sw, lw, idxw, xw⟩, _⟩; rcases b₀ with ⟨sb, lb, idxb⟩
          have h1 : sw = sb := congrArg Prod.fst hbw
          have h2 : lw = lb := congrArg (fun z : Blk ↦ z.2.1) hbw
          dsimp [blk] at h1 h2 hwx; subst h1; subst h2; subst hwx
          have h3 : idxw = idxb := eq_of_heq (Sigma.mk.inj (Prod.mk.inj hbw).2).2
          subst h3; rfl
        have hex_i : ∃ i : Fin 5, ∀ u v : U_tree, F.Adj u v → blk u.1 = b₀ → blk v.1 = b₀ →
            (tree17Graph i).Adj u.1.2.2.2 v.1.2.2.2 := by
          by_cases hfull : b₀ ∈ FullCycles
          · refine ⟨0, fun u v huv hbu hbv ↦ ⟨hadj_gadget u v huv hbu hbv, fun hpair ↦ ?_⟩⟩
            apply (Finset.mem_sdiff.mp huv).2
            refine Finset.mem_image.mpr ⟨b₀, hfull, ?_⟩
            rw [cycle5Pair_def] at hpair; simp only [Sym2.eq_iff] at hpair
            rcases hpair with ⟨hu0, hv4⟩ | ⟨hu4, hv0⟩
            · rw [hblk_mk u 0 hbu hu0, hblk_mk v 4 hbv hv4]
            · rw [hblk_mk u 4 hbu hu4, hblk_mk v 0 hbv hv0, Sym2.eq_swap]
          · simp only [FullCycles, Finset.mem_filter, Finset.mem_univ, true_and,
              not_forall] at hfull
            obtain ⟨i, hi⟩ := hfull
            refine ⟨i, fun u v huv hbu hbv ↦ ⟨hadj_gadget u v huv hbu hbv, fun hpair ↦ hi ?_⟩⟩
            have hmem_of : ∀ (w : U_tree) (x : Fin 17), blk w.1 = b₀ → w.1.2.2.2 = x →
                (b₀.1, ⟨b₀.2.1, ⟨b₀.2.2, x⟩⟩) ∈ U_tree := by
              intro w x hbw hwx; rw [← hblk_mk w x hbw hwx]; exact w.2
            have hi_eq : (⟨i.1, by omega⟩ : Fin 17) = (cycle5Pair i).1 ∨
                (⟨i.1, by omega⟩ : Fin 17) = (cycle5Pair i).2 := by
              fin_cases i <;> simp [cycle5Pair_def]
            simp only [Sym2.eq_iff] at hpair
            rcases hi_eq with h1 | h2
            · rw [h1]; rcases hpair with ⟨hu, _⟩ | ⟨_, hv⟩
              · exact hmem_of u _ hbu hu
              · exact hmem_of v _ hbv hv
            · rw [h2]; rcases hpair with ⟨_, hv⟩ | ⟨hu, _⟩
              · exact hmem_of v _ hbv hv
              · exact hmem_of u _ hbu hu
        obtain ⟨i, hi_adj⟩ := hex_i
        let φ : U_tree → Fin 17 := fun u ↦ u.1.2.2.2
        have hex_walk : ∀ {u v : U_tree} (p : F.Walk u v),
            (∀ w ∈ p.support, blk w.1 = b₀) →
            ∃ q : (tree17Graph i).Walk (φ u) (φ v),
              q.support = p.support.map φ ∧ q.edges = p.edges.map (Sym2.map φ) := by
          intro u v p hp
          induction p with
          | nil => exact ⟨.nil, rfl, rfl⟩
          | @cons x y z hadj rest ih =>
            have hx : blk x.1 = b₀ := hp x (SimpleGraph.Walk.start_mem_support _)
            have hy : blk y.1 = b₀ := by
              apply hp y; rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
            obtain ⟨q', hsupp, hedges⟩ := ih fun w hw ↦ by
              apply hp w; rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw
            refine ⟨SimpleGraph.Walk.cons (hi_adj x y hadj hx hy) q', ?_, ?_⟩
            · simp only [SimpleGraph.Walk.support_cons, List.map_cons, hsupp]
            · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, hedges]; rfl
        obtain ⟨c17, hc17_supp, hc17_edges⟩ := hex_walk c hsame
        have hinj_on : ∀ u ∈ c.support, ∀ v ∈ c.support, φ u = φ v → u = v := by
          intro u hu v hv huv; apply Subtype.ext
          rw [hblk_mk u (φ u) (hsame u hu) rfl, hblk_mk v (φ v) (hsame v hv) rfl, huv]
        have hc_tree : c17.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def, hc17_edges, hc17_supp]
          refine ⟨?_, ?_, ?_⟩
          · refine hc.edges_nodup.map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
            induction e₁ using Sym2.ind with | _ x₁ y₁ =>
            induction e₂ using Sym2.ind with | _ x₂ y₂ =>
            have hx₁ := c.fst_mem_support_of_mem_edges he₁
            have hy₁ := c.snd_mem_support_of_mem_edges he₁
            have hx₂ := c.fst_mem_support_of_mem_edges he₂
            have hy₂ := c.snd_mem_support_of_mem_edges he₂
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [hinj_on x₁ hx₁ x₂ hx₂ hx, hinj_on y₁ hy₁ y₂ hy₂ hy]
            · rw [hinj_on x₁ hx₁ y₂ hy₂ hx, hinj_on y₁ hy₁ x₂ hx₂ hy, Sym2.eq_swap]
          · cases c17 with
            | nil => cases c with
              | nil => exact absurd rfl hc.ne_nil
              | cons _ _ => simp at hc17_edges
            | cons _ _ => simp
          · rw [← List.map_tail]
            exact hc.support_nodup.map_on fun u hu v hv huv ↦
              hinj_on u (List.mem_of_mem_tail hu) v (List.mem_of_mem_tail hv) huv
        exact tree17Graph_isAcyclic i c17 hc_tree
      · push Not at hsame
        obtain ⟨v_diff, hv_diff_supp, hv_diff_blk⟩ := hsame
        let suppFin : Finset U_tree := c.support.toFinset
        have hsupp_ne : suppFin.Nonempty := ⟨a, List.mem_toFinset.mpr (c.start_mem_support)⟩
        obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ :=
          Finset.exists_max_image suppFin (fun u ↦ blkHeight (blk u.1)) hsupp_ne
        have hu_max_supp : u_max ∈ c.support := List.mem_toFinset.mp hu_max_mem
        let b_max : Blk := blk u_max.1
        have hb_max_pos : 1 ≤ blkHeight b_max := by
          by_contra h0
          have hh0 : blkHeight b_max = 0 := by omega
          have hb_root : ∀ w ∈ c.support,
              blk w.1 = (false, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩) := by
            intro w hw
            have hhw := hu_max_ge w (List.mem_toFinset.mpr hw)
            rcases w with ⟨⟨sw, lw, idxw, xw⟩, _⟩
            dsimp [blkHeight, blk, b_max] at hh0 hhw
            have hu_s : (u_max.1).1 = false := by
              cases h : (u_max.1).1 <;> simp [h] at hh0; rfl
            have hu_l : (u_max.1).2.1.1 = 0 := by
              have : (if (u_max.1).1 then (u_max.1).2.1.1 + 1 else (u_max.1).2.1.1) = 0 := hh0
              rw [hu_s] at this; exact this
            have hhw' : (if sw = true then lw.1 + 1 else lw.1) ≤ 0 := by
              simpa [hu_s, hu_l] using hhw
            have hsw : sw = false := by cases sw <;> simp at hhw' ⊢
            subst hsw
            have hlw : lw = ⟨0, Nat.succ_pos k⟩ :=
              Fin.ext (Nat.eq_zero_of_le_zero (by simpa using hhw'))
            subst hlw
            have hidxw : idxw = ⟨0, pow_pos (by decide) 0⟩ :=
              Fin.ext (Nat.lt_one_iff.mp idxw.2)
            subst hidxw; rfl
          exact hv_diff_blk
            ((hb_root v_diff hv_diff_supp).trans (hb_root a c.start_mem_support).symm)
        let bridgeEdgeTree (b : Blk) : Sym2 (SlowTreeVert k) :=
          if hl0 : b.2.1.1 = 0 then
            s((false, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩),
              (true, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩))
          else
            have hq : b.2.2.1 / 16 < 16 ^ (b.2.1.1 - 1) := by
              have hl_eq : b.2.1.1 = (b.2.1.1 - 1) + 1 := by omega
              have hiv_lt' : b.2.2.1 < 16 ^ (b.2.1.1 - 1) * 16 := by
                calc b.2.2.1 < 16 ^ b.2.1.1 := b.2.2.2
                  _ = 16 ^ ((b.2.1.1 - 1) + 1) := congrArg (16 ^ ·) hl_eq
                  _ = 16 ^ (b.2.1.1 - 1) * 16 := pow_succ _ _
              omega
            s((b.1, ⟨⟨b.2.1.1 - 1, by omega⟩, ⟨⟨b.2.2.1 / 16, hq⟩,
                slotOfChild16 ⟨b.2.2.1 % 16, Nat.mod_lt _ (by decide)⟩⟩⟩),
              (b.1, ⟨b.2.1, ⟨b.2.2, 0⟩⟩))
        have hbridge_uniq : ∀ u v : U_tree, F.Adj u v → blk u.1 = b_max → blk v.1 ≠ b_max →
            blkHeight (blk v.1) ≤ blkHeight b_max →
            s(u.1, v.1) = bridgeEdgeTree b_max := by
          intro u v huv hbu hbv hhv
          have hadjG : G.Adj (Sum.inl u.1) (Sum.inl v.1) :=
            ((hE_all_mem _).mp ((hE_tree_mem _).mp (Finset.mem_sdiff.mp huv).1).1).1
          rcases hadjG with ⟨_, _, _, _, _, hu1, hv1, _⟩ | (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) |
            ⟨s', l', hl', idx', b', ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩⟩ |
            ⟨_, _, _, ⟨_, hv1⟩ | ⟨hu1, _⟩⟩ | ⟨_, _, _, hu1, _, _, _⟩
          · obtain ⟨hsu, hlu, _, hidxu⟩ := slowTreeVert_inj hu1
            obtain ⟨hsv, hlv, _, hidxv⟩ := slowTreeVert_inj hv1
            have hblk_eq : blk v.1 = blk u.1 := by
              have hs : v.1.1 = u.1.1 := hsv.trans hsu.symm
              have hl : v.1.2.1 = u.1.2.1 := hlv.trans hlu.symm
              have hidx : HEq v.1.2.2.1 u.1.2.2.1 := hidxv.trans hidxu.symm
              rcases u with ⟨⟨su, lu, idxu, xu⟩, _⟩; rcases v with ⟨⟨sv, lv, idxv, xv⟩, _⟩
              dsimp [blk] at hs hl hidx ⊢; subst hs; subst hl; cases eq_of_heq hidx; rfl
            exact absurd hblk_eq (by rw [hbu]; exact hbv)
          · obtain ⟨hs_eq, hl_eq, _, _⟩ := slowTreeVert_inj hu1
            have h0 : blkHeight b_max = 0 := by
              rw [← hbu]; simp [blkHeight, blk, hs_eq, congrArg Fin.val hl_eq]
            omega
          · have hu_eq : u.1 = (true, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩) :=
              Sum.inl.inj hu1
            have hv_eq : v.1 = (false, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩) :=
              Sum.inl.inj hv1
            have hbu_eq :
                b_max = blk (true, ⟨⟨0, Nat.succ_pos k⟩, ⟨⟨0, pow_pos (by decide) 0⟩, 0⟩⟩) := by
              rw [← hbu, hu_eq]
            rw [hu_eq, hv_eq, hbu_eq]
            simp only [bridgeEdgeTree, blk, ↓reduceDIte]; exact Sym2.eq_swap
          · obtain ⟨rfl, rfl, _, _⟩ := slowTreeVert_inj hu1
            obtain ⟨hs_eq, hl_eq, _, _⟩ := slowTreeVert_inj hv1
            have hlv : v.1.2.fst.1 = u.1.2.fst.1 + 1 := congrArg Fin.val hl_eq
            have h1 : blkHeight (blk u.1) + 1 = blkHeight (blk v.1) := by
              simp only [blkHeight, blk, hs_eq, hlv]; split_ifs <;> omega
            rw [hbu] at h1; omega
          · rcases u with ⟨⟨su, lu, idxu, xu⟩, huU⟩
            obtain ⟨hs', hl_eq, _, hidxu⟩ := slowTreeVert_inj hu1
            dsimp at hs' hl_eq hidxu; subst hs'; subst hl_eq
            have hm_lt : 16 * idx'.1 + b'.1 < 16 ^ (l'.1 + 1) := by
              rw [pow_succ']; have := idx'.2; have := b'.2; omega
            have hidx_eq : idxu = ⟨16 * idx'.1 + b'.1, hm_lt⟩ := eq_of_heq hidxu
            subst hidx_eq
            have hbu_eq :
                b_max = (su, ⟨⟨l'.1 + 1, Nat.succ_lt_succ hl'⟩, ⟨16 * idx'.1 + b'.1, hm_lt⟩⟩) := by
              rw [← hbu]
            have hu_eq :
                ((su, ⟨⟨l'.1 + 1, Nat.succ_lt_succ hl'⟩, ⟨⟨16 * idx'.1 + b'.1, hm_lt⟩, xu⟩⟩) :
                  SlowTreeVert k) =
                (su, ⟨⟨l'.1 + 1, Nat.succ_lt_succ hl'⟩, ⟨⟨16 * idx'.1 + b'.1, hm_lt⟩, 0⟩⟩) :=
              Sum.inl.inj hu1
            have hv_eq : v.1 = (su, ⟨l', ⟨idx', slotOfChild16 b'⟩⟩) := Sum.inl.inj hv1
            rw [hbu_eq]
            have hne0 : l'.1 + 1 ≠ 0 := by omega
            simp only [bridgeEdgeTree, hne0, ↓reduceDIte]
            rw [Sym2.eq_swap, hu_eq, hv_eq]
            have hdiv : (16 * idx'.1 + b'.1) / 16 = idx'.1 := by have := b'.2; omega
            have hmod : (16 * idx'.1 + b'.1) % 16 = b'.1 := by have := b'.2; omega
            congr 1
            refine Prod.ext rfl (Sigma.ext (Fin.ext (by simp only; omega)) (heq_of_eq ?_))
            exact Prod.ext (Fin.ext hdiv.symm) (congrArg slotOfChild16 (Fin.ext hmod.symm))
          · cases hv1
          · cases hu1
          · cases hu1
        have hex_out : ∃ v_out ∈ c.support, blk v_out.1 ≠ b_max := by
          by_cases ha_eq : blk a.1 = b_max
          · exact ⟨v_diff, hv_diff_supp, by rw [← ha_eq]; exact hv_diff_blk⟩
          · exact ⟨a, c.start_mem_support, ha_eq⟩
        obtain ⟨v_out, hv_out_supp, hv_out_blk⟩ := hex_out
        have h_all_le : ∀ w ∈ c.support, blkHeight (blk w.1) ≤ blkHeight b_max :=
          fun w hw ↦ hu_max_ge w (List.mem_toFinset.mpr hw)
        have hbound_walk : ∀ {x y : U_tree} (p : F.Walk x y),
            blk x.1 = b_max → blk y.1 ≠ b_max →
            (∀ w ∈ p.support, blkHeight (blk w.1) ≤ blkHeight b_max) →
            bridgeEdgeTree b_max ∈ p.edges.map (Sym2.map Subtype.val) := by
          intro x y p; induction p with
          | nil => intro hx hy _; exact absurd hx hy
          | @cons u v z hadj rest ih =>
            intro hu hv hp_le
            by_cases hv_eq : blk v.1 = b_max
            · rw [SimpleGraph.Walk.edges_cons, List.map_cons]
              exact List.mem_cons_of_mem _ (ih hv_eq hv fun w hw ↦
                hp_le w (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw))
            · have he_eq : s(u.1, v.1) = bridgeEdgeTree b_max := by
                refine hbridge_uniq u v hadj hu hv_eq (hp_le v ?_)
                rw [SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
              rw [SimpleGraph.Walk.edges_cons, List.map_cons, ← he_eq]; exact List.mem_cons_self
        let p₁ := c.takeUntil u_max hu_max_supp
        let p₂ := c.dropUntil u_max hu_max_supp
        have hp_app : p₁.append p₂ = c := c.take_spec hu_max_supp
        have hp_edges_nd : ((p₁.edges ++ p₂.edges).map (Sym2.map Subtype.val)).Nodup := by
          refine List.Nodup.map (Sym2.map.injective Subtype.val_injective) ?_
          rw [← SimpleGraph.Walk.edges_append, hp_app]; exact hc.edges_nodup
        have hp_supp : c.support = p₁.support ++ p₂.support.tail := by
          rw [← hp_app, SimpleGraph.Walk.support_append]
        have hv_cases : v_out ∈ p₁.support ∨ v_out ∈ p₂.support := by
          rw [hp_supp, List.mem_append] at hv_out_supp
          rcases hv_out_supp with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_of_mem_tail h2)
        have hmem_walk : ∀ {x y : U_tree} (q : F.Walk x y) {w : U_tree},
            w ∈ q.support → w = x ∨ w ∈ q.support.tail := by
          intro x y q w hw
          cases q with
          | nil => exact Or.inl (List.mem_singleton.mp hw)
          | cons _ _ => exact List.mem_cons.mp hw
        rcases hv_cases with hv1 | hv2
        · let p₁a := p₁.takeUntil v_out hv1
          let p₁b := p₁.dropUntil v_out hv1
          have hp1_app : p₁a.append p₁b = p₁ := p₁.take_spec hv1
          have hp1_supp : p₁.support = p₁a.support ++ p₁b.support.tail := by
            rw [← hp1_app, SimpleGraph.Walk.support_append]
          have hb1 : bridgeEdgeTree b_max ∈ p₁b.edges.map (Sym2.map Subtype.val) := by
            have hrev := hbound_walk (p := p₁b.reverse) rfl hv_out_blk fun w hw ↦ h_all_le w ?_
            · rw [SimpleGraph.Walk.edges_reverse, List.map_reverse, List.mem_reverse] at hrev
              exact hrev
            · rw [← hp_app, ← hp1_app, SimpleGraph.Walk.support_append,
                SimpleGraph.Walk.support_append]
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
              rcases hmem_walk p₁b hw with rfl | hwt
              · exact List.mem_append.mpr
                  (Or.inl (List.mem_append.mpr (Or.inl p₁a.end_mem_support)))
              · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hwt)))
          have hb2 : bridgeEdgeTree b_max ∈ (p₂.append p₁a).edges.map (Sym2.map Subtype.val) := by
            refine hbound_walk (p₂.append p₁a) rfl hv_out_blk fun w hw ↦ h_all_le w ?_
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
            rcases hw with h2 | h1a
            · rcases hmem_walk p₂ h2 with rfl | h2t
              · exact hu_max_supp
              · rw [hp_supp, List.mem_append]; exact Or.inr h2t
            · rw [hp_supp, hp1_supp, List.mem_append]
              exact Or.inl (List.mem_append_left _ (List.mem_of_mem_tail h1a))
          rw [SimpleGraph.Walk.edges_append, List.map_append, List.mem_append] at hb2
          rw [← hp1_app, SimpleGraph.Walk.edges_append, List.append_assoc, List.map_append,
            List.map_append] at hp_edges_nd
          have hdisj := List.disjoint_of_nodup_append hp_edges_nd
          rcases hb2 with h2 | h1a
          · exact List.disjoint_of_nodup_append (List.nodup_append.mp hp_edges_nd).2.1 hb1 h2
          · exact hdisj h1a (List.mem_append_left _ hb1)
        · let p₂a := p₂.takeUntil v_out hv2
          let p₂b := p₂.dropUntil v_out hv2
          have hp2_app : p₂a.append p₂b = p₂ := p₂.take_spec hv2
          have hp2_supp : p₂.support = p₂a.support ++ p₂b.support.tail := by
            rw [← hp2_app, SimpleGraph.Walk.support_append]
          have hp2_tail : p₂.support.tail = p₂a.support.tail ++ p₂b.support.tail := by
            rw [hp2_supp, List.tail_append_of_ne_nil p₂a.support_ne_nil]
          have hb1 : bridgeEdgeTree b_max ∈ p₂a.edges.map (Sym2.map Subtype.val) := by
            refine hbound_walk p₂a rfl hv_out_blk fun w hw ↦ h_all_le w ?_
            rw [hp_supp, hp2_tail, List.mem_append]
            rcases hmem_walk p₂a hw with rfl | hwt
            · exact Or.inl p₁.end_mem_support
            · exact Or.inr (List.mem_append_left _ hwt)
          have hb2 : bridgeEdgeTree b_max ∈ (p₂b.append p₁).edges.map (Sym2.map Subtype.val) := by
            have hrev := hbound_walk (p := (p₂b.append p₁).reverse) rfl hv_out_blk
              fun w hw ↦ h_all_le w ?_
            · rw [SimpleGraph.Walk.edges_reverse, List.map_reverse, List.mem_reverse] at hrev
              exact hrev
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
                SimpleGraph.Walk.support_append, List.mem_append] at hw
              rcases hw with h2b | h1
              · rcases hmem_walk p₂b h2b with rfl | h2bt
                · exact hv_out_supp
                · rw [hp_supp, hp2_tail, List.mem_append]
                  exact Or.inr (List.mem_append_right _ h2bt)
              · rw [hp_supp, List.mem_append]
                exact Or.inl (List.mem_of_mem_tail h1)
          rw [SimpleGraph.Walk.edges_append, List.map_append, List.mem_append] at hb2
          rw [← hp2_app, SimpleGraph.Walk.edges_append, List.map_append,
            List.map_append] at hp_edges_nd
          have hdisj := List.disjoint_of_nodup_append hp_edges_nd
          rcases hb2 with h2b | h1
          · exact List.disjoint_of_nodup_append (List.nodup_append.mp hp_edges_nd).2.1 hb1 h2b
          · exact hdisj h1 (List.mem_append_left _ hb1)
    have hF_card_le : F.edgeFinset.card ≤ U_tree.card := by
      rcases isEmpty_or_nonempty U_tree with hemp | hne
      · have h0 : F.edgeFinset.card = 0 := Finset.card_eq_zero.mpr (by
          ext e
          simp only [F, SimpleGraph.edgeFinset, Set.mem_toFinset, Finset.notMem_empty, iff_false]
          induction e using Sym2.ind with | _ x y => exact False.elim (IsEmpty.false x))
        omega
      · have h1 := hF_acyc.ncard_edgeSet_add_one_le_card
        have he_eq : F.edgeSet.ncard = F.edgeFinset.card := by
          rw [← Set.ncard_coe_finset, F.coe_edgeFinset]
        rw [he_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1; omega
    omega
  let E_rem := E_all \ E_tree
  have hE_tree_sub : E_tree ⊆ E_all := fun e he ↦ (Finset.mem_filter.mp he).1
  have hE_all_split : E_all.card = E_tree.card + E_rem.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hE_tree_sub, add_comm]
  have hrem_bound := expander_rem_bound hg_ge G
    (fun m s ↦ (s, ⟨⟨k, Nat.lt_succ_self k⟩, ⟨⟨m.1 / 16, Nat.div_lt_of_lt_mul
      (by simpa [pow_succ'] using m.2)⟩, slotOfChild16 ⟨m.1 % 16, Nat.mod_lt _ (by decide)⟩⟩⟩))
    (fun m₁ x₁ m₂ x₂ hadj ↦ by
      rcases hadj with h | h | h | h | ⟨m', x', y', h1, h2, hadjH, hne_ab⟩
      · rcases h with ⟨_, _, _, _, _, h1, _⟩; cases h1
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · rcases h with ⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1
      · rcases h with ⟨_, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · cases h1
        · cases h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h1)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2)
      exact ⟨rfl, hadjH, hne_ab⟩)
    (fun t m w hadj ↦ by
      rcases hadj with ⟨_, _, _, _, _, _, h2, _⟩ | (⟨_, h2⟩ | ⟨_, h2⟩) |
        ⟨_, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨s', idx', b', ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, h1, _, _, _⟩ <;>
        (try exact absurd h1 Sum.inl_ne_inr) <;> (try exact absurd h2 Sum.inr_ne_inl)
      have hp := Sum.inr.inj h2
      have hm' : m = ⟨16 * idx'.1 + b'.1, by
          rw [pow_succ']; have := idx'.2; have := b'.2; omega⟩ := congrArg Prod.fst hp
      have hm_val : m.1 = 16 * idx'.1 + b'.1 := congrArg Fin.val hm'
      have hdiv : m.1 / 16 = idx'.1 := by have := b'.2; omega
      have hmod : m.1 % 16 = b'.1 := by have := b'.2; omega
      refine ⟨s', congrArg Prod.snd hp, ?_⟩
      rw [Sum.inl.inj h1]; congr 1
      refine Sigma.ext rfl (heq_of_eq ?_)
      exact Prod.ext (Fin.ext hdiv.symm) (congrArg slotOfChild16 (Fin.ext hmod.symm)))
    E_rem U_exp
    (fun e he ↦ by
      obtain ⟨he_all, he_ntree⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heG, heU⟩ := (hE_all_mem e).mp he_all
      exact ⟨heG, fun h ↦ he_ntree (Finset.mem_filter.mpr ⟨he_all, h⟩),
        fun m x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heU _ hx⟩⟩)
    (fun m ↦ by
      have hm_le : (U_exp m).card ≤ U.card := by
        have : (U_exp m).card ≤ ∑ j : Fin (16 ^ (k + 1)), (U_exp j).card :=
          Finset.single_le_sum (f := fun j ↦ (U_exp j).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
        omega
      dsimp only [r] at hU_lt; omega)
  have hind_nat : 10000 * inducedEdgeCount G U ≤ 12499 * U.card := by
    rw [inducedEdgeCount_def]; change 10000 * E_all.card ≤ 12499 * U.card; omega
  have hind_real : ((10000 * inducedEdgeCount G U : ℕ) : ℝ) ≤ ((12499 * U.card : ℕ) : ℝ) := by
    exact_mod_cast hind_nat
  push_cast at hind_real; linarith

end SlowBallSparsity

end Papers.arxiv_2408_04599
