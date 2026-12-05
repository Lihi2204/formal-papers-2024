module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Mathias
   Schacht, "Ramsey-type problems for generalised Sidon sets", arXiv:2409.04809,
   https://arxiv.org/abs/2409.04809, DOI: https://doi.org/10.1090/proc/17675. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04809.Defs
public import Papers.arxiv_2409_04809.Claim31

import Mathlib.Order.Nat

/-!
# Main Theorem: Generalized Sidon Sets with Ramsey and Alon–Erdős Properties

Formalization of Theorem 1.1 (`\label{thm:B-set}`, lines 447–467) and its proof in Section 3
(lines 858–1009, with the post-Claim 3.1 deduction at lines 972–1009) of Reiher–Rödl–Schacht
(`arXiv:2409.04809`), together with the sharp repaired form of clause `(iv)` and a formal
counterexample to the literal printed wording of clause `(iv)`.

Both `theorem_1_1` and `theorem_1_1_clause_iv_lt_k` take `(hGRT : SimpleGraph.OrderedGirthRamsey)`
explicitly via `proposition_2_1_no_thetaSucc` (representing `\label{thm:grt}`, `main.tex:737-749`,
adapting Theorem 13.12 and Section 3.5 of the unrefereed 2023 preprint `arXiv:2308.15589` to
ordered graphs) and compile strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). By contrast, `not_theorem_1_1_literal_clause_iv` and the non-vacuity witness
`exists_isBklSet_of_le` (in `Papers/arxiv_2409_04809/BklWitness.lean`) hold unconditionally under
standard Lean axioms.

## Main declarations

* `theorem_1_1`: given `(hGRT : SimpleGraph.OrderedGirthRamsey)`, existence of an infinite
  $B_{k,\ell}$-set $X \subseteq \mathbb{N}$ satisfying clauses `(i)`–`(vi)` (with clause `(iv)`
  stated in its sharp mixed-length disjointness form
  $\rho_{X,i}(n) = 0 \lor \rho_{X,j}(n) = 0$ for $1 \le i < j$ with $i + j < 2k$).
* `theorem_1_1_clause_iv_lt_k`: given `(hGRT : SimpleGraph.OrderedGirthRamsey)`, corollary giving
  $\rho_{X,i}(n) + \rho_{X,j}(n) \le 1$ when $1 \le i < j < k$ alongside all remaining clauses of
  `theorem_1_1`.
* `not_theorem_1_1_literal_clause_iv`: unconditional standard-Lean-axioms refutation of the
  literal printed bound $\rho_{X,i}(n) + \rho_{X,j}(n) \le 1$ for $1 \le i < j$ with
  $i + j < 2k$ (taking $i = 1$ and $j = k$ on any $B_{k,\ell}$-set with $k, \ell \ge 2$).

## Source correspondence

Source preprint: `arXiv:2409.04809` (`main.tex`).
* Section 1 (`\label{thm:B-set}`, lines 447–467) and Section 3 (lines 858–1009, post-Claim 3.1
  deduction at lines 972–1009): `theorem_1_1`, `theorem_1_1_clause_iv_lt_k`, and
  `not_theorem_1_1_literal_clause_iv`.

## Formalization Notes

* **Theorem 1.1, clause `(iv)` (`\label{iti:Bij}`, line 460)**: the printed statement asserts
  $\rho_{X,i}(n) + \rho_{X,j}(n) \le 1$ for all $1 \le i < j$ with $i + j < 2k$. For every
  $k, \ell \ge 2$ and every $B_{k,\ell}$-set $X \subseteq \mathbb{N}$, taking $i = 1$, $j = k$,
  and any $n$ with $\rho_{X,k}(n) = \ell$ gives $1 \le 1 < k$ and $1 + k < 2k$, while
  $\rho_{X,1}(n) + \rho_{X,k}(n) \ge \ell \ge 2 > 1$ (`not_theorem_1_1_literal_clause_iv`,
  unconditionally witnessed as non-vacuous by `exists_isBklSet_of_le` in `BklWitness.lean` under
  standard Lean axioms).
  The sharp conclusion established by the proof in Section 3 is that no $n$ admits both an
  $i$-term and a $j$-term representation
  (`orderedAddRepCount X i n = 0 ∨ orderedAddRepCount X j n = 0` in `theorem_1_1`), while
  $\rho_{X,i}(n) + \rho_{X,j}(n) \le 1$ holds for $1 \le i < j < k$
  (`theorem_1_1_clause_iv_lt_k`).
-/

public section

namespace Papers.arxiv_2409_04809

open Finset SimpleGraph

private lemma hasOrderedThetaRamsey_mapOrderIso {V V' : Type*} [Preorder V] [Preorder V']
    {G : SimpleGraph V} {k l : ℕ} (h : HasOrderedThetaRamsey G k l) (e : V ≃o V') :
    HasOrderedThetaRamsey (G.map e.toEquiv) k l := by
  intro r hr c
  let c₀ : G.edgeSet → Fin r := fun ed ↦ c ⟨ed.1.map e, by
    rcases ed with ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ a b => exact (Iso.map e.toEquiv G).map_adj_iff.mpr hed⟩
  obtain ⟨K₀, hK₀, q, hq⟩ := h hr c₀
  rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK₀ with ⟨f₀, rfl⟩
  let f : OrderedEmbedding (thetaGraph k l) (G.map e.toEquiv) :=
    (OrderedEmbedding.mapOrderIso G e).comp f₀
  refine ⟨f.toSubgraph, f.isOrderedInducedCopy_toSubgraph, q, fun ed hed ↦ ?_⟩
  rcases ed with ⟨ed, hedG⟩
  induction ed using Sym2.ind with
  | _ u v =>
    rcases Subgraph.mem_edgeSet.mp hed with ⟨⟨a, ha⟩, ⟨b, hb⟩, huv⟩
    have hab : (thetaGraph k l).Adj a b := f.map_adj_iff.mp (ha ▸ hb ▸ huv)
    let ed₀ : G.edgeSet := ⟨s(f₀ a, f₀ b), f₀.map_adj hab⟩
    have hed₀_mem : ed₀.1 ∈ f₀.toSubgraph.edgeSet := f₀.toSubgraph_adj_apply.mpr hab
    have hce := hq ed₀ hed₀_mem
    have he_eq : (⟨s(u, v), hedG⟩ : (G.map e.toEquiv).edgeSet) =
        ⟨ed₀.1.map e, by
          simp only [ed₀, Sym2.map_mk]
          exact (Iso.map e.toEquiv G).map_adj_iff.mpr (f₀.map_adj hab)⟩ := by
      apply Subtype.ext
      simp only [ed₀, Sym2.map_mk, ← ha, ← hb, f, OrderedEmbedding.comp_apply,
        OrderedEmbedding.mapOrderIso_apply]
    rw [he_eq]
    exact hce

private lemma hasUniqueShortCycleThetaCopy_mapOrderIso {V V' : Type*} [Preorder V] [Preorder V']
    {G : SimpleGraph V} {k l s : ℕ} (h : HasUniqueShortCycleThetaCopy G k l s) (e : V ≃o V') :
    HasUniqueShortCycleThetaCopy (G.map e.toEquiv) k l s := by
  let iso : G ≃g G.map e.toEquiv := Iso.map e.toEquiv G
  intro v' w' hw' hchord' hlen'
  let w : G.Walk (e.symm v') (e.symm v') := w'.map iso.symm.toHom
  have hw : w.IsCycle := hw'.map iso.symm.injective
  have hchord : w.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hadj
    have ha' : e a ∈ w'.support := by
      have ha_map : a ∈ (Walk.map iso.symm.toHom w').support := ha
      rw [Walk.support_map, List.mem_map] at ha_map
      obtain ⟨u, hu, h_eq⟩ := ha_map
      change e.symm u = a at h_eq
      rw [← h_eq, e.apply_symm_apply]
      exact hu
    have hb' : e b ∈ w'.support := by
      have hb_map : b ∈ (Walk.map iso.symm.toHom w').support := hb
      rw [Walk.support_map, List.mem_map] at hb_map
      obtain ⟨u, hu, h_eq⟩ := hb_map
      change e.symm u = b at h_eq
      rw [← h_eq, e.apply_symm_apply]
      exact hu
    have he' := hchord'.mem_edges ha' hb' (iso.map_adj_iff.mpr hadj)
    have hmap := Walk.edges_map iso.symm.toHom w'
    change s(a, b) ∈ (Walk.map iso.symm.toHom w').edges
    rw [hmap, List.mem_map]
    refine ⟨s(e a, e b), he', ?_⟩
    change Sym2.map e.symm s(e a, e b) = s(a, b)
    simp
  have hlen : w.length ≤ s := by
    have hl_map := Walk.length_map iso.symm.toHom w'
    change (Walk.map iso.symm.toHom w').length ≤ s
    omega
  obtain ⟨hlen2k, K₀, ⟨hK₀_ord, hall₀⟩, huniq₀⟩ := h w hw hchord hlen
  have hlen2k' : (Walk.map iso.symm.toHom w').length = 2 * k := hlen2k
  have hl_map := Walk.length_map iso.symm.toHom w'
  refine ⟨by omega, ?_⟩
  rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK₀_ord with ⟨f₀, rfl⟩
  let f : OrderedEmbedding (thetaGraph k l) (G.map e.toEquiv) :=
    (OrderedEmbedding.mapOrderIso G e).comp f₀
  refine ⟨f.toSubgraph, ⟨f.isOrderedInducedCopy_toSubgraph, ?_⟩, ?_⟩
  · intro ed hed
    have hmap := Walk.edges_map iso.symm.toHom w'
    have he_map : ed.map e.symm ∈ w.edges :=
      hmap ▸ List.mem_map_of_mem hed
    have he_mem := hall₀ _ he_map
    induction ed using Sym2.ind with
    | _ u' v' =>
      simp only [Sym2.map_mk, Subgraph.mem_edgeSet, OrderedEmbedding.toSubgraph_adj] at he_mem
      rcases he_mem with ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
      simp only [Subgraph.mem_edgeSet, OrderedEmbedding.toSubgraph_adj]
      have hu' : f a = u' := by
        simp only [f, OrderedEmbedding.comp_apply, OrderedEmbedding.mapOrderIso_apply, ha,
          e.apply_symm_apply]
      have hv' : f b = v' := by
        simp only [f, OrderedEmbedding.comp_apply, OrderedEmbedding.mapOrderIso_apply, hb,
          e.apply_symm_apply]
      refine ⟨⟨a, hu'⟩, ⟨b, hv'⟩, ?_⟩
      rw [← hu', ← hv']
      exact f.map_adj (f₀.map_adj_iff.mp (ha ▸ hb ▸ hab))
  · rintro K ⟨hK_ord, hall⟩
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK_ord with ⟨g, rfl⟩
    let g₀ : OrderedEmbedding (thetaGraph k l) G :=
      (OrderedEmbedding.mapOrderIsoSymm G e).comp g
    have hg₀_eq : g₀.toSubgraph = f₀.toSubgraph := by
      apply huniq₀ g₀.toSubgraph
      refine ⟨g₀.isOrderedInducedCopy_toSubgraph, ?_⟩
      intro ed hed
      have hed' : ed ∈ (Walk.map iso.symm.toHom w').edges := hed
      rw [Walk.edges_map, List.mem_map] at hed'
      obtain ⟨ed', hed', rfl⟩ := hed'
      have he_mem := hall ed' hed'
      induction ed' using Sym2.ind with
      | _ u' v' =>
        simp only [Subgraph.mem_edgeSet, OrderedEmbedding.toSubgraph_adj] at he_mem
        rcases he_mem with ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
        simp only [Sym2.map_mk, Subgraph.mem_edgeSet, OrderedEmbedding.toSubgraph_adj]
        have hu : g₀ a = iso.symm.toHom u' := by
          change e.symm (g a) = e.symm u'; rw [ha]
        have hv : g₀ b = iso.symm.toHom v' := by
          change e.symm (g b) = e.symm v'; rw [hb]
        exact ⟨⟨a, hu⟩, ⟨b, hv⟩, iso.symm.map_adj_iff.mpr hab⟩
    have hverts : g₀.toSubgraph.verts = f₀.toSubgraph.verts := congrArg Subgraph.verts hg₀_eq
    simp only [OrderedEmbedding.toSubgraph_verts] at hverts
    have hrange : Set.range g = Set.range f := by
      have h1 : Set.range g = e '' Set.range g₀ := by
        ext x; simp only [Set.mem_range, Set.mem_image, g₀, OrderedEmbedding.comp_apply,
          OrderedEmbedding.mapOrderIsoSymm_apply]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨e.symm (g a), ⟨a, rfl⟩, by simp [ha]⟩,
          fun ⟨y, ⟨a, hy⟩, hx⟩ ↦ ⟨a, by rw [← hx, ← hy, e.apply_symm_apply]⟩⟩
      have h2 : Set.range f = e '' Set.range f₀ := by
        ext x; simp only [Set.mem_range, Set.mem_image, f, OrderedEmbedding.comp_apply,
          OrderedEmbedding.mapOrderIso_apply]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨f₀ a, ⟨a, rfl⟩, ha⟩, fun ⟨y, ⟨a, hy⟩, hx⟩ ↦ ⟨a, hy ▸ hx⟩⟩
      rw [h1, h2, hverts]
    refine Subgraph.ext hrange (funext₂ fun u v ↦ propext ?_)
    simp [OrderedEmbedding.toSubgraph_adj, hrange]

private lemma edgeSet_infinite_of_hasOrderedThetaRamsey {V : Type*} [Preorder V]
    {G : SimpleGraph V} {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hram : HasOrderedThetaRamsey G k l) : G.edgeSet.Infinite := by
  intro hfin
  classical
  have : Fintype G.edgeSet := hfin.fintype
  let r := Fintype.card G.edgeSet + 1
  let c : G.edgeSet → Fin r := fun ed ↦
    ⟨(Fintype.equivFin G.edgeSet ed).val, Nat.lt_succ_of_lt (Fintype.equivFin G.edgeSet ed).isLt⟩
  obtain ⟨K, hK, q, hq⟩ := hram (by omega : 1 ≤ r) c
  rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK with ⟨f, rfl⟩
  let j₀ : Fin l := ⟨0, by omega⟩
  let j₁ : Fin l := ⟨1, by omega⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let e₀ : G.edgeSet := ⟨s(f (thetaPathVertex k l hk j₀ i₀.castSucc),
    f (thetaPathVertex k l hk j₀ i₀.succ)),
    f.map_adj (thetaGraph_adj_thetaPathVertex_succ hk j₀ i₀)⟩
  let e₁ : G.edgeSet := ⟨s(f (thetaPathVertex k l hk j₁ i₀.castSucc),
    f (thetaPathVertex k l hk j₁ i₀.succ)),
    f.map_adj (thetaGraph_adj_thetaPathVertex_succ hk j₁ i₀)⟩
  have he₀_mem : e₀.1 ∈ f.toSubgraph.edgeSet :=
    f.toSubgraph_adj_apply.mpr (thetaGraph_adj_thetaPathVertex_succ hk j₀ i₀)
  have he₁_mem : e₁.1 ∈ f.toSubgraph.edgeSet :=
    f.toSubgraph_adj_apply.mpr (thetaGraph_adj_thetaPathVertex_succ hk j₁ i₀)
  have hc_eq : c e₀ = c e₁ := (hq e₀ he₀_mem).trans (hq e₁ he₁_mem).symm
  have hval_eq : ((Fintype.equivFin G.edgeSet) e₀).val = ((Fintype.equivFin G.edgeSet) e₁).val :=
    congrArg (Fin.val (n := r)) hc_eq
  have he_eq : e₀ = e₁ := (Fintype.equivFin G.edgeSet).injective (Fin.ext hval_eq)
  have hsym_eq : e₀.1 = e₁.1 := congrArg Subtype.val he_eq
  dsimp [e₀, e₁] at hsym_eq
  have h1 := f.strictMono (strictMono_thetaPathVertex k l hk j₀ i₀.castSucc_lt_succ)
  rcases Sym2.eq_iff.mp hsym_eq with ⟨_, hB⟩ | ⟨_, hB⟩
  · have hv := f.injective hB
    have hsucc : i₀.succ = ⟨1, by omega⟩ := Fin.ext rfl
    rw [hsucc, thetaPathVertex_succ_mid hk j₀ ⟨0, by omega⟩,
      thetaPathVertex_succ_mid hk j₁ ⟨0, by omega⟩] at hv
    have hj_val := congrArg Fin.val (ThetaVert.mid.inj hv).1
    dsimp [j₀, j₁] at hj_val; omega
  · have hcs0 : i₀.castSucc = 0 := rfl
    have h0_eq : thetaPathVertex k l hk j₁ i₀.castSucc = thetaPathVertex k l hk j₀ i₀.castSucc := by
      rw [hcs0, thetaPathVertex_zero, thetaPathVertex_zero]
    rw [h0_eq] at hB
    exact absurd hB (ne_of_gt h1)

private def thetaBranchSeg {V : Type*} [Preorder V] {H : SimpleGraph V} {k l : ℕ} (hk : 2 ≤ k)
    (f : OrderedEmbedding (thetaGraph k l) H) (j : Fin l) :
    ∀ (a d : ℕ) (_ : a + d ≤ k),
      H.Walk (f (thetaPathVertex k l hk j ⟨a, by omega⟩))
        (f (thetaPathVertex k l hk j ⟨a + d, by omega⟩))
  | a, 0, _ => .nil
  | a, d + 1, had =>
    let step : H.Adj (f (thetaPathVertex k l hk j ⟨a, by omega⟩))
        (f (thetaPathVertex k l hk j ⟨a + 1, by omega⟩)) :=
      f.map_adj (thetaGraph_adj_thetaPathVertex_succ hk j ⟨a, by omega⟩)
    .cons step ((thetaBranchSeg hk f j (a + 1) d (by omega)).copy rfl
      (by congr 2; exact Fin.ext (by dsimp; omega)))

private lemma length_thetaBranchSeg {V : Type*} [Preorder V] {H : SimpleGraph V} {k l : ℕ}
    (hk : 2 ≤ k) (f : OrderedEmbedding (thetaGraph k l) H) (j : Fin l) (a d : ℕ)
    (had : a + d ≤ k) : (thetaBranchSeg hk f j a d had).length = d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [thetaBranchSeg, ih (a + 1) (by omega)]

private lemma mem_support_thetaBranchSeg {V : Type*} [Preorder V] {H : SimpleGraph V} {k l : ℕ}
    (hk : 2 ≤ k) (f : OrderedEmbedding (thetaGraph k l) H) (j : Fin l) (a d : ℕ)
    (had : a + d ≤ k) {x : V} :
    x ∈ (thetaBranchSeg hk f j a d had).support ↔
      ∃ (r : ℕ) (_ : r ≤ d), f (thetaPathVertex k l hk j ⟨a + r, by omega⟩) = x := by
  induction d generalizing a with
  | zero =>
    simp only [thetaBranchSeg, Walk.support_nil, List.mem_singleton]
    exact ⟨fun hx ↦ ⟨0, le_rfl, hx.symm⟩, fun ⟨r, hr, h⟩ ↦ by
      have : r = 0 := by omega
      subst this; exact h.symm⟩
  | succ d ih =>
    simp only [thetaBranchSeg, Walk.support_cons, Walk.support_copy, List.mem_cons,
      ih (a + 1) (by omega)]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨r + 1, by omega, by congr 2; apply Fin.ext; dsimp; omega⟩
    · rintro ⟨r, hr, rfl⟩
      cases r with
      | zero => exact Or.inl rfl
      | succ r => exact Or.inr ⟨r, by omega, by congr 2; apply Fin.ext; dsimp; omega⟩

private lemma isPath_thetaBranchSeg {V : Type*} [Preorder V] {H : SimpleGraph V} {k l : ℕ}
    (hk : 2 ≤ k) (f : OrderedEmbedding (thetaGraph k l) H) (j : Fin l) (a d : ℕ)
    (had : a + d ≤ k) : (thetaBranchSeg hk f j a d had).IsPath := by
  induction d generalizing a with
  | zero => simp [thetaBranchSeg]
  | succ d ih =>
    simp only [thetaBranchSeg]
    refine Walk.IsPath.cons ((Walk.isPath_copy _ _ _).mpr (ih (a + 1) (by omega))) ?_
    rw [Walk.support_copy, mem_support_thetaBranchSeg]
    rintro ⟨r, _, hr_eq⟩
    have hidx := thetaPathVertex_injective k l hk j (f.injective hr_eq)
    have := congrArg Fin.val hidx; dsimp at this; omega

private lemma orderedEmbedding_thetaGraph_eq_of_endpoints_eq {V : Type*} [LinearOrder V]
    {H : SimpleGraph V} {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h_no_thetaSucc : ¬ ((thetaGraph k (l + 1)) ⊑ H))
    (hcyc : HasUniqueShortCycleThetaCopy H k l (2 * k))
    (f₁ f₂ : OrderedEmbedding (thetaGraph k l) H)
    (hstart_eq : f₂ .start = f₁ .start) (hfinish_eq : f₂ .finish = f₁ .finish) :
    f₂ = f₁ := by
  have h_no_short : ∀ ⦃v : V⦄ (w : H.Walk v v), w.IsCycle → 2 * k ≤ w.length :=
    fun _ w hw ↦ hcyc.girth_ge le_rfl w hw
  have hrange_sub : Set.range f₂ ⊆ Set.range f₁ := by
    rintro _ ⟨u, rfl⟩
    cases u with
    | start => exact ⟨.start, hstart_eq.symm⟩
    | finish => exact ⟨.finish, hfinish_eq.symm⟩
    | mid j i₀ =>
      suffices hall_branch : ∀ t : Fin (k + 1),
          f₂ (thetaPathVertex k l hk j t) ∈ Set.range f₁ by
        simpa [thetaPathVertex_succ_mid] using hall_branch ⟨i₀.val + 1, by omega⟩
      by_contra hnot_branch
      push Not at hnot_branch
      obtain ⟨t₀, ht₀_out⟩ := hnot_branch
      let P : Fin (k + 1) → V := fun t ↦ f₂ (thetaPathVertex k l hk j t)
      have hP_mono : StrictMono P := f₂.strictMono.comp (strictMono_thetaPathVertex k l hk j)
      have hP0 : P 0 ∈ Set.range f₁ := ⟨.start, by simp [P, hstart_eq]⟩
      have hPk : P (Fin.last k) ∈ Set.range f₁ := ⟨.finish, by simp [P, hfinish_eq]⟩
      have ht₀_ne0 : t₀ ≠ 0 := fun h ↦ ht₀_out (h ▸ hP0)
      have ht₀_nek : t₀ ≠ Fin.last k := fun h ↦ ht₀_out (h ▸ hPk)
      let S_left : Finset (Fin (k + 1)) :=
        Finset.univ.filter fun t ↦ P t ∈ Set.range f₁ ∧ t < t₀
      have hS_left_ne : S_left.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0, Fin.pos_of_ne_zero ht₀_ne0⟩⟩
      let t₁ : Fin (k + 1) := S_left.max' hS_left_ne
      have ht₁_mem := Finset.mem_filter.mp (S_left.max'_mem hS_left_ne)
      have ht₁_in : P t₁ ∈ Set.range f₁ := ht₁_mem.2.1
      have ht₁_lt : t₁ < t₀ := ht₁_mem.2.2
      let S_right : Finset (Fin (k + 1)) :=
        Finset.univ.filter fun t ↦ P t ∈ Set.range f₁ ∧ t₀ < t
      have hS_right_ne : S_right.Nonempty :=
        ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPk,
          lt_of_le_of_ne (Fin.le_last t₀) ht₀_nek⟩⟩
      let t₂ : Fin (k + 1) := S_right.min' hS_right_ne
      have ht₂_mem := Finset.mem_filter.mp (S_right.min'_mem hS_right_ne)
      have ht₂_in : P t₂ ∈ Set.range f₁ := ht₂_mem.2.1
      have ht₂_lt : t₀ < t₂ := ht₂_mem.2.2
      have h_mid_out : ∀ t : Fin (k + 1), t₁ < t → t < t₂ → P t ∉ Set.range f₁ := by
        intro t ht1 ht2 htin
        rcases lt_trichotomy t t₀ with hlt | rfl | hgt
        · have hle := S_left.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htin, hlt⟩)
          exact not_lt_of_ge hle ht1
        · exact ht₀_out htin
        · have hle := S_right.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htin, hgt⟩)
          exact not_lt_of_ge hle ht2
      by_cases hspan : t₂.val - t₁.val < k
      · obtain ⟨u₁, hu₁⟩ := ht₁_in
        obtain ⟨u₂, hu₂⟩ := ht₂_in
        have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ by
          have hltP := hP_mono (lt_trans ht₁_lt ht₂_lt)
          rw [← hu₁, ← hu₂, heq] at hltP
          exact lt_irrefl _ hltP
        have ht1_eq : (⟨t₁.val + (t₂.val - t₁.val), by omega⟩ : Fin (k + 1)) = t₂ :=
          Fin.ext (by dsimp; omega)
        let Q₁₂ : H.Walk (f₁ u₁) (f₁ u₂) :=
          (thetaBranchSeg hk f₂ j t₁.val (t₂.val - t₁.val) (by omega)).copy hu₁.symm
            (by rw [ht1_eq, hu₂])
        have hQ₁₂_path : Q₁₂.IsPath :=
          (Walk.isPath_copy _ _ _).mpr
            (isPath_thetaBranchSeg hk f₂ j t₁.val (t₂.val - t₁.val) (by omega))
        have hQ₁₂_len : Q₁₂.length = t₂.val - t₁.val := by
          dsimp [Q₁₂]; rw [Walk.length_copy, length_thetaBranchSeg]
        have hex_R : ∃ R : (thetaGraph k l).Walk u₁ u₂, R.IsPath ∧ R.length ≤ k := by
          by_cases hadj : SimpleGraph.Adj (thetaGraph k l) u₁ u₂
          · exact ⟨hadj.toWalk, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]),
              by simp; omega⟩
          · obtain ⟨R, hR_path, _, hR_len⟩ :=
              exists_path_length_le_of_not_adj_thetaGraph hk (by omega : 1 ≤ l) hu₁₂ hadj
            exact ⟨R, hR_path, hR_len⟩
        obtain ⟨R, hR_path, hR_len⟩ := hex_R
        let R_H : H.Walk (f₁ u₂) (f₁ u₁) := (R.map f₁.toRelEmbedding.toRelHom).reverse
        have hR_H_path : R_H.IsPath := (hR_path.map f₁.injective).reverse
        have hdisj : Q₁₂.support.tail.Disjoint R_H.support.tail := by
          intro x hxQ hxR
          have hx_ne_u₁ : x ≠ f₁ u₁ := by
            have hnd := hQ₁₂_path.support_nodup
            rw [← List.cons_head_tail Q₁₂.support_ne_nil, Q₁₂.head_support,
              List.nodup_cons] at hnd
            exact fun h ↦ hnd.1 (h ▸ hxQ)
          have hx_ne_u₂ : x ≠ f₁ u₂ := by
            have hnd := hR_H_path.support_nodup
            rw [← List.cons_head_tail R_H.support_ne_nil, R_H.head_support,
              List.nodup_cons] at hnd
            exact fun h ↦ hnd.1 (h ▸ hxR)
          have hxQ' :
              x ∈ (thetaBranchSeg hk f₂ j t₁.val (t₂.val - t₁.val) (by omega)).support := by
            have := List.mem_of_mem_tail hxQ
            dsimp [Q₁₂] at this; rwa [Walk.support_copy] at this
          obtain ⟨r, hr_le, hr_eq⟩ :=
            (mem_support_thetaBranchSeg hk f₂ j t₁.val (t₂.val - t₁.val) (by omega)).mp hxQ'
          have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hx_ne_u₁ (by
            have : (⟨t₁.val + r, by omega⟩ : Fin (k + 1)) = t₁ := Fin.ext (by simp [h0])
            rw [← hr_eq, this, hu₁])
          have hr_lt : r < t₂.val - t₁.val := lt_of_le_of_ne hr_le fun htop ↦ hx_ne_u₂ (by
            have : (⟨t₁.val + r, by omega⟩ : Fin (k + 1)) = t₂ := Fin.ext (by dsimp; omega)
            rw [← hr_eq, this, hu₂])
          have hxR' : P ⟨t₁.val + r, by omega⟩ ∈ Set.range f₁ := by
            have := List.mem_of_mem_tail hxR
            dsimp [R_H] at this
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map] at this
            obtain ⟨w_u, _, hwu⟩ := this
            dsimp [P]; rw [hr_eq]; exact ⟨w_u, hwu⟩
          exact h_mid_out ⟨t₁.val + r, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hxR'
        have hcyc_walk : (Q₁₂.append R_H).IsCycle :=
          hQ₁₂_path.isCycle_append hR_H_path hdisj (Or.inl (by omega))
        have h2k := h_no_short (Q₁₂.append R_H) hcyc_walk
        have hcyc_len : (Q₁₂.append R_H).length = Q₁₂.length + R.length := by
          simp [R_H, Walk.length_append, Walk.length_reverse, Walk.length_map]
        omega
      · have ht1_val : t₁.val = 0 := by omega
        have ht2_val : t₂.val = k := by omega
        have hall_mid_out : ∀ i : Fin (k - 1), f₂ (.mid j i) ∉ Set.range f₁ := by
          intro i
          have h1 : t₁ < ⟨i.val + 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
          have h2 : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) < t₂ := Fin.lt_def.mpr (by dsimp; omega)
          simpa [P, thetaPathVertex_succ_mid] using h_mid_out ⟨i.val + 1, by omega⟩ h1 h2
        let g' : ThetaVert k (l + 1) → V
          | .start => f₁ .start
          | .finish => f₁ .finish
          | .mid j' i =>
            if hj' : j'.val < l then f₁ (.mid ⟨j'.val, hj'⟩ i) else f₂ (.mid j i)
        have hg'_inj : Function.Injective g' := by
          intro a b hab
          cases a with
          | start =>
            cases b with
            | start => rfl
            | finish =>
              have : (ThetaVert.start : ThetaVert k l) = .finish := f₁.injective hab
              cases this
            | mid j₂ i₂ =>
              dsimp [g'] at hab
              by_cases hj₂ : j₂.val < l <;> simp only [hj₂, ↓reduceDIte] at hab
              · have := f₁.injective hab; cases this
              · exact (hall_mid_out i₂ ⟨.start, hab⟩).elim
          | finish =>
            cases b with
            | start =>
              have : (ThetaVert.finish : ThetaVert k l) = .start := f₁.injective hab
              cases this
            | finish => rfl
            | mid j₂ i₂ =>
              dsimp [g'] at hab
              by_cases hj₂ : j₂.val < l <;> simp only [hj₂, ↓reduceDIte] at hab
              · have := f₁.injective hab; cases this
              · exact (hall_mid_out i₂ ⟨.finish, hab⟩).elim
          | mid j₁ i₁ =>
            cases b with
            | start =>
              dsimp [g'] at hab
              by_cases hj₁ : j₁.val < l <;> simp only [hj₁, ↓reduceDIte] at hab
              · have := f₁.injective hab; cases this
              · exact (hall_mid_out i₁ ⟨.start, hab.symm⟩).elim
            | finish =>
              dsimp [g'] at hab
              by_cases hj₁ : j₁.val < l <;> simp only [hj₁, ↓reduceDIte] at hab
              · have := f₁.injective hab; cases this
              · exact (hall_mid_out i₁ ⟨.finish, hab.symm⟩).elim
            | mid j₂ i₂ =>
              dsimp [g'] at hab
              by_cases hj₁ : j₁.val < l <;> by_cases hj₂ : j₂.val < l <;>
                simp only [hj₁, hj₂, ↓reduceDIte] at hab
              · obtain ⟨hj_eq, hi_eq⟩ := ThetaVert.mid.inj (f₁.injective hab)
                have hj_val : j₁ = j₂ := Fin.ext (congrArg (Fin.val : Fin l → ℕ) hj_eq)
                rw [hj_val, hi_eq]
              · exact (hall_mid_out i₂ ⟨.mid ⟨j₁.val, hj₁⟩ i₁, hab⟩).elim
              · exact (hall_mid_out i₁ ⟨.mid ⟨j₂.val, hj₂⟩ i₂, hab.symm⟩).elim
              · obtain ⟨_, hi_eq⟩ := ThetaVert.mid.inj (f₂.injective hab)
                have hj_val : j₁ = j₂ := Fin.ext (by omega)
                rw [hj_val, hi_eq]
        have hg'_adj : ∀ {a b : ThetaVert k (l + 1)},
            (thetaGraph k (l + 1)).Adj a b → H.Adj (g' a) (g' b) := by
          intro a b hab
          cases a with
          | start =>
            cases b with
            | start => cases hab
            | finish => cases hab
            | mid j₂ i₂ =>
              have hi0 : i₂.val = 0 := thetaGraph_adj_start_mid.mp hab
              dsimp [g']; split_ifs with hj₂
              · exact f₁.map_adj (thetaGraph_adj_start_mid.mpr hi0)
              · rw [← hstart_eq]; exact f₂.map_adj (thetaGraph_adj_start_mid.mpr hi0)
          | finish =>
            cases b with
            | start => cases hab
            | finish => cases hab
            | mid j₂ i₂ =>
              have hik : i₂.val + 1 = k - 1 := thetaGraph_adj_finish_mid.mp hab
              dsimp [g']; split_ifs with hj₂
              · exact f₁.map_adj (thetaGraph_adj_finish_mid.mpr hik)
              · rw [← hfinish_eq]; exact f₂.map_adj (thetaGraph_adj_finish_mid.mpr hik)
          | mid j₁ i₁ =>
            cases b with
            | start =>
              have hi0 : i₁.val = 0 := thetaGraph_adj_mid_start.mp hab
              dsimp [g']; split_ifs with hj₁
              · exact f₁.map_adj (thetaGraph_adj_mid_start.mpr hi0)
              · rw [← hstart_eq]; exact f₂.map_adj (thetaGraph_adj_mid_start.mpr hi0)
            | finish =>
              have hik : i₁.val + 1 = k - 1 := thetaGraph_adj_mid_finish.mp hab
              dsimp [g']; split_ifs with hj₁
              · exact f₁.map_adj (thetaGraph_adj_mid_finish.mpr hik)
              · rw [← hfinish_eq]; exact f₂.map_adj (thetaGraph_adj_mid_finish.mpr hik)
            | mid j₂ i₂ =>
              rcases thetaGraph_adj_mid_mid.mp hab with ⟨rfl, hstep⟩
              dsimp [g']; split_ifs with hj₁
              · exact f₁.map_adj (thetaGraph_adj_mid_mid.mpr ⟨rfl, hstep⟩)
              · exact f₂.map_adj (thetaGraph_adj_mid_mid.mpr ⟨rfl, hstep⟩)
        exact h_no_thetaSucc ⟨⟨⟨g', hg'_adj⟩, hg'_inj⟩⟩
  have hrange_eq : Set.range f₂ = Set.range f₁ := by
    refine Set.eq_of_subset_of_ncard_le hrange_sub ?_ (Set.toFinite _)
    rw [Set.ncard_range_of_injective f₁.injective, Set.ncard_range_of_injective f₂.injective]
  have hfun := f₂.strictMono.eq_of_range_eq f₁.strictMono hrange_eq
  ext u
  exact congrFun hfun u

private def branchDiff {V : Set ℕ} {G : SimpleGraph V} {k l : ℕ} (hk : 2 ≤ k)
    (f : OrderedEmbedding (thetaGraph k l) G) (j : Fin l) : Fin k → ℕ :=
  fun i ↦ (f (thetaPathVertex k l hk j i.succ) : ℕ) -
    (f (thetaPathVertex k l hk j i.castSucc) : ℕ)

private lemma branchDiff_mem_diffSetOfGraph {V : Set ℕ} {G : SimpleGraph V} {k l : ℕ}
    (hk : 2 ≤ k) (f : OrderedEmbedding (thetaGraph k l) G) (j : Fin l) (i : Fin k) :
    branchDiff hk f j i ∈ diffSetOfGraph G :=
  ⟨f (thetaPathVertex k l hk j i.castSucc), f (thetaPathVertex k l hk j i.succ),
    f.map_adj (thetaGraph_adj_thetaPathVertex_succ hk j i),
    f.strictMono (strictMono_thetaPathVertex k l hk j i.castSucc_lt_succ), rfl⟩

private lemma monotone_branchDiff {m k l : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    {G : SimpleGraph (powSet m)} (f : OrderedEmbedding (thetaGraph k l) G) (j : Fin l) :
    Monotone (branchDiff hk f j) := by
  have hstep : ∀ (m₀ : ℕ) (hm₀ : m₀ + 1 < k),
      branchDiff hk f j ⟨m₀, by omega⟩ < branchDiff hk f j ⟨m₀ + 1, hm₀⟩ := by
    intro m₀ hm₀
    let e0 := expOfPow hm (f (thetaPathVertex k l hk j ⟨m₀, by omega⟩))
    let e1 := expOfPow hm (f (thetaPathVertex k l hk j ⟨m₀ + 1, by omega⟩))
    let e2 := expOfPow hm (f (thetaPathVertex k l hk j ⟨m₀ + 2, by omega⟩))
    have he01 : e0 < e1 := (expOfPow_lt_iff hm).mpr (f.strictMono
      (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega))))
    have he12 : e1 < e2 := (expOfPow_lt_iff hm).mpr (f.strictMono
      (strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr (by omega))))
    have hd0 : branchDiff hk f j ⟨m₀, by omega⟩ = m ^ e1 - m ^ e0 := by
      dsimp [branchDiff, e0, e1]; rw [pow_expOfPow hm, pow_expOfPow hm]
    have hd1 : branchDiff hk f j ⟨m₀ + 1, hm₀⟩ = m ^ e2 - m ^ e1 := by
      dsimp [branchDiff, e1, e2]; rw [pow_expOfPow hm, pow_expOfPow hm]
    rw [hd0, hd1]
    exact nat_pow_sub_pow_lt_pow_sub_pow hm he01 he12
  have hsmono : StrictMono (branchDiff hk f j) := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + 1 + d := ⟨b.val - (a.val + 1), by omega⟩
    induction d generalizing b with
    | zero =>
      have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hb]; exact hstep a.val (by omega)
    | succ d ih =>
      have hlt_mid : a.val + 1 + d < k := by omega
      have h1 := ih (b := ⟨a.val + 1 + d, hlt_mid⟩) (Fin.mk_lt_mk.mpr (by omega)) (by dsimp)
      have h2 := hstep (a.val + 1 + d) (by omega)
      have hb : b = ⟨a.val + 1 + d + 1, by omega⟩ := Fin.ext (by omega)
      rw [hb]; exact h1.trans h2
  exact hsmono.monotone

private lemma sum_branchDiff {V : Set ℕ} {G : SimpleGraph V} {k l : ℕ} (hk : 2 ≤ k)
    (f : OrderedEmbedding (thetaGraph k l) G) (j : Fin l) :
    ∑ i : Fin k, branchDiff hk f j i = (f .finish : ℕ) - (f .start : ℕ) := by
  have htel : ∀ (r : ℕ) (hr : r ≤ k),
      ∑ i : Fin r, branchDiff hk f j ⟨i.val, by omega⟩ =
        (f (thetaPathVertex k l hk j ⟨r, by omega⟩) : ℕ) - (f .start : ℕ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]
      have h_ih := ih (by omega)
      change (∑ i : Fin r, branchDiff hk f j ⟨i.val, by omega⟩) +
        branchDiff hk f j ⟨r, by omega⟩ = _
      rw [h_ih]
      have hle1 : (f .start : ℕ) ≤ (f (thetaPathVertex k l hk j ⟨r, by omega⟩) : ℕ) := by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · rw [thetaPathVertex_mk_zero]
        · have hlt_v : (ThetaVert.start : ThetaVert k l) <
              thetaPathVertex k l hk j ⟨r, by omega⟩ := by
            rw [← thetaPathVertex_mk_zero hk j (by omega)]
            exact strictMono_thetaPathVertex k l hk j (Fin.mk_lt_mk.mpr hr0)
          exact le_of_lt (f.strictMono hlt_v)
      have hle2 : (f (thetaPathVertex k l hk j ⟨r, by omega⟩) : ℕ) ≤
          (f (thetaPathVertex k l hk j ⟨r + 1, by omega⟩) : ℕ) :=
        le_of_lt (f.strictMono (strictMono_thetaPathVertex k l hk j
          (Fin.mk_lt_mk.mpr (by omega))))
      dsimp [branchDiff]
      omega
  have h := htel k le_rfl
  rwa [thetaPathVertex_mk_last] at h

private lemma branchDiff_injective {V : Set ℕ} {G : SimpleGraph V} {k l : ℕ} (hk : 2 ≤ k)
    (f : OrderedEmbedding (thetaGraph k l) G) :
    Function.Injective (branchDiff hk f) := by
  intro j₁ j₂ heq
  let i₀ : Fin k := ⟨0, by omega⟩
  have h0 : branchDiff hk f j₁ i₀ = branchDiff hk f j₂ i₀ := congrFun heq i₀
  dsimp [branchDiff] at h0
  have hcs0 : i₀.castSucc = ⟨0, by omega⟩ := Fin.ext rfl
  have hsucc : i₀.succ = ⟨1, by omega⟩ := Fin.ext rfl
  rw [hcs0, thetaPathVertex_mk_zero, thetaPathVertex_mk_zero,
    hsucc, thetaPathVertex_succ_mid hk j₁ ⟨0, by omega⟩,
    thetaPathVertex_succ_mid hk j₂ ⟨0, by omega⟩] at h0
  have hlt₁ : (f .start : ℕ) < (f (.mid j₁ ⟨0, by omega⟩) : ℕ) :=
    f.strictMono (by rw [ThetaVert.lt_iff_rank]; simp)
  have hlt₂ : (f .start : ℕ) < (f (.mid j₂ ⟨0, by omega⟩) : ℕ) :=
    f.strictMono (by rw [ThetaVert.lt_iff_rank]; simp)
  have hv_val : (f (.mid j₁ ⟨0, by omega⟩) : ℕ) = (f (.mid j₂ ⟨0, by omega⟩) : ℕ) := by omega
  have hv := f.injective (Subtype.ext hv_val)
  exact (ThetaVert.mid.inj hv).1

/-- **Theorem 1.1** (`\label{thm:B-set}` of `arXiv:2409.04809`): given the ordered girth-Ramsey
hypothesis `(hGRT : SimpleGraph.OrderedGirthRamsey)` (representing `\label{thm:grt}`,
`main.tex:737-749`, adapting Theorem 13.12 and Section 3.5 of the unrefereed 2023 preprint
`arXiv:2308.15589` to ordered graphs), for all integers $k, \ell \ge 2$ there exists an infinite
$B_{k,\ell}$-set $X \subseteq \mathbb{N}$ (constructed via `proposition_2_1_no_thetaSucc`,
compiling strictly under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
satisfying:
1. $X \to [k, \ell]_r$ for every $r \ge 2$;
2. every finite subset $Y \subseteq X$ contains a $B_k$-set of size at least $\frac{k-1}{2k}|Y|$;
3. $X$ is a $B_h$-set for every $2 \le h \le k - 1$;
4. for $1 \le i < j$ with $i + j < 2k$, no $n \in \mathbb{N}$ has both an $i$-term and a
   $j$-term ordered representation in $X$ ($\rho_{X,i}(n) = 0 \lor \rho_{X,j}(n) = 0$);
5. if $\rho_{X,k}(n) \ge 2$ for some $n \in \mathbb{N}$, then $\rho_{X,k}(n) = \ell$;
6. if $x_1 + \dots + x_k = y_1 + \dots + y_k$ for $x_1 \le \dots \le x_k$ and
   $y_1 \le \dots \le y_k$ in $X$, then either $x = y$ or all $2k$ terms are distinct. -/
theorem theorem_1_1 (hGRT : SimpleGraph.OrderedGirthRamsey) {k l : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ X : Set ℕ,
      X.Infinite ∧
      IsBklSet X k l ∧
      (∀ r ≥ 2, HasAddRepRamsey X k l r) ∧
      (∀ Y : Finset ℕ, (Y : Set ℕ) ⊆ X →
        ∃ Z : Finset ℕ, Z ⊆ Y ∧ IsBkSet (Z : Set ℕ) k ∧
          ((k - 1 : ℝ) / (2 * k)) * Y.card ≤ Z.card) ∧
      (∀ h : ℕ, 2 ≤ h → h ≤ k - 1 → IsBkSet X h) ∧
      (∀ i j n : ℕ, 1 ≤ i → i < j → i + j < 2 * k →
        orderedAddRepCount X i n = 0 ∨ orderedAddRepCount X j n = 0) ∧
      (∀ n : ℕ, 2 ≤ orderedAddRepCount X k n → orderedAddRepCount X k n = l) ∧
      (∀ x y : Fin k → ℕ, (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        Monotone x → Monotone y → ∑ i, x i = ∑ i, y i →
        x = y ∨ Function.Injective (Sum.elim x y)) := by
  classical
  obtain ⟨V₀, G₀, hV₀_inf, hram₀, hcyc₀, hno_succ₀⟩ :=
    proposition_2_1_no_thetaSucc hGRT hk hl (le_rfl : 2 * k ≤ 2 * k)
  let m := 2 * k + 1
  have hm : 2 ≤ m := by omega
  have : Infinite V₀ := hV₀_inf.to_subtype
  let e : V₀ ≃o powSet m := (Nat.Subtype.orderIsoOfNat V₀).symm.trans (powOrderIso hm)
  let G : SimpleGraph (powSet m) := G₀.map e.toEquiv
  have hram : HasOrderedThetaRamsey G k l := hasOrderedThetaRamsey_mapOrderIso hram₀ e
  have hcyc : HasUniqueShortCycleThetaCopy G k l (2 * k) :=
    hasUniqueShortCycleThetaCopy_mapOrderIso hcyc₀ e
  have hno_succ : ¬ ((thetaGraph k (l + 1)) ⊑ G) := by
    rintro ⟨f⟩
    exact hno_succ₀ ⟨(Iso.map e.toEquiv G₀).symm.toCopy.comp f⟩
  let X : Set ℕ := diffSetOfGraph G
  have hX_inf : X.Infinite :=
    Set.infinite_coe_iff.mp ((Equiv.infinite_iff (diffToEdgeEquiv hm G)).mpr
      (edgeSet_infinite_of_hasOrderedThetaRamsey hk hl hram).to_subtype)
  have h_dichotomy : ∀ n : ℕ, 2 ≤ orderedAddRepCount X k n → orderedAddRepCount X k n = l := by
    intro n hge2
    have h1lt : 1 < (orderedAddRepSet X k n).ncard := by
      rw [← orderedAddRepCount_def]; omega
    obtain ⟨x, y, hx, hy, hxy_ne⟩ := (Set.one_lt_ncard_iff (finite_orderedAddRepSet X k n)).mp h1lt
    have hclm := claim_3_1 hk hcyc (by omega : 1 ≤ k) (by omega : 1 ≤ k)
      (by omega : k + k ≤ 2 * k) hx.1 hy.1 hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)
    rcases hclm with ⟨_, hxy_eq⟩ | ⟨_, _, ⟨⟨f, j₁, j₂⟩, ⟨_, hx_form, _⟩, _⟩, _⟩
    · exact (hxy_ne (funext hxy_eq)).elim
    · have hx_eq_branch : x = branchDiff hk f j₁ := funext hx_form
      have hn_eq : n = (f .finish : ℕ) - (f .start : ℕ) := by
        rw [← hx.2.2, hx_eq_branch, sum_branchDiff hk f j₁]
      have hset_eq : orderedAddRepSet X k n = Set.range (branchDiff hk f) := by
        ext z
        constructor
        · intro hz
          by_cases hzx : z = x
          · exact ⟨j₁, hzx ▸ hx_eq_branch.symm⟩
          · have hclm2 := claim_3_1 hk hcyc (by omega : 1 ≤ k) (by omega : 1 ≤ k)
              (by omega : k + k ≤ 2 * k) hx.1 hz.1 hx.2.1 hz.2.1 (hx.2.2.trans hz.2.2.symm)
            rcases hclm2 with ⟨_, hxz_eq⟩ | ⟨_, _, ⟨⟨f', ja, jb⟩, ⟨_, hxa, hzb⟩, _⟩, _⟩
            · exact (hzx (funext hxz_eq).symm).elim
            · have hstart : f' .start = f .start := by
                let i₀ : Fin k := ⟨0, by omega⟩
                have hd0 := (hxa i₀).symm.trans (hx_form i₀)
                have hlt1 : (f' (thetaPathVertex k l hk ja i₀.castSucc) : ℕ) <
                    (f' (thetaPathVertex k l hk ja i₀.succ) : ℕ) :=
                  f'.strictMono (strictMono_thetaPathVertex k l hk ja i₀.castSucc_lt_succ)
                have hlt2 : (f (thetaPathVertex k l hk j₁ i₀.castSucc) : ℕ) <
                    (f (thetaPathVertex k l hk j₁ i₀.succ) : ℕ) :=
                  f.strictMono (strictMono_thetaPathVertex k l hk j₁ i₀.castSucc_lt_succ)
                obtain ⟨h1, _⟩ := nat_pow_sub_pow_inj hm
                  ((expOfPow_lt_iff hm).mpr hlt1) ((expOfPow_lt_iff hm).mpr hlt2)
                  (by rw [pow_expOfPow hm, pow_expOfPow hm, pow_expOfPow hm, pow_expOfPow hm]
                      exact hd0)
                have hv := expOfPow_injective hm h1
                have hcs : i₀.castSucc = 0 := rfl
                rw [hcs, thetaPathVertex_zero, thetaPathVertex_zero] at hv
                exact hv
              have hfinish : f' .finish = f .finish := by
                let il : Fin k := ⟨k - 1, by omega⟩
                have hdl := (hxa il).symm.trans (hx_form il)
                have hlt1 : (f' (thetaPathVertex k l hk ja il.castSucc) : ℕ) <
                    (f' (thetaPathVertex k l hk ja il.succ) : ℕ) :=
                  f'.strictMono (strictMono_thetaPathVertex k l hk ja il.castSucc_lt_succ)
                have hlt2 : (f (thetaPathVertex k l hk j₁ il.castSucc) : ℕ) <
                    (f (thetaPathVertex k l hk j₁ il.succ) : ℕ) :=
                  f.strictMono (strictMono_thetaPathVertex k l hk j₁ il.castSucc_lt_succ)
                obtain ⟨_, h2⟩ := nat_pow_sub_pow_inj hm
                  ((expOfPow_lt_iff hm).mpr hlt1) ((expOfPow_lt_iff hm).mpr hlt2)
                  (by rw [pow_expOfPow hm, pow_expOfPow hm, pow_expOfPow hm, pow_expOfPow hm]
                      exact hdl)
                have hv := expOfPow_injective hm h2
                have hsucc : il.succ = Fin.last k := Fin.ext (by dsimp [il]; omega)
                rw [hsucc, thetaPathVertex_last, thetaPathVertex_last] at hv
                exact hv
              have hff : f' = f :=
                orderedEmbedding_thetaGraph_eq_of_endpoints_eq hk hl hno_succ hcyc f f'
                  hstart hfinish
              subst hff
              exact ⟨jb, funext fun i ↦ (hzb i).symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨branchDiff_mem_diffSetOfGraph hk f j, monotone_branchDiff hm hk f j,
            (sum_branchDiff hk f j).trans hn_eq.symm⟩
      rw [orderedAddRepCount_def, hset_eq, Set.ncard_range_of_injective (branchDiff_injective hk f),
        Nat.card_eq_fintype_card, Fintype.card_fin]
  have h_dichotomy_le : ∀ n : ℕ, orderedAddRepCount X k n ≤ l := by
    intro n
    by_cases h2 : 2 ≤ orderedAddRepCount X k n
    · exact (h_dichotomy n h2).le
    · omega
  have hRamsey_X : ∀ r ≥ 2, HasAddRepRamsey X k l r := by
    intro r hr c
    let c_G : G.edgeSet → Fin r := fun ed ↦ c ((diffToEdgeEquiv hm G).symm ed)
    obtain ⟨K, hK, q, hq⟩ := hram (by omega : 1 ≤ r) c_G
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK with ⟨f, rfl⟩
    let Xq : Set ℕ := { x : ℕ | ∃ hx : x ∈ X, c ⟨x, hx⟩ = q }
    have hXq_sub : Xq ⊆ X := fun _ ⟨hx, _⟩ ↦ hx
    let n : ℕ := (f .finish : ℕ) - (f .start : ℕ)
    have hbranch_Xq : ∀ (j : Fin l) (i : Fin k), branchDiff hk f j i ∈ Xq := by
      intro j i
      refine ⟨branchDiff_mem_diffSetOfGraph hk f j i, ?_⟩
      let d : X := ⟨branchDiff hk f j i, branchDiff_mem_diffSetOfGraph hk f j i⟩
      have hlt_f : (f (thetaPathVertex k l hk j i.castSucc) : ℕ) <
          (f (thetaPathVertex k l hk j i.succ) : ℕ) :=
        f.strictMono (strictMono_thetaPathVertex k l hk j i.castSucc_lt_succ)
      obtain ⟨hlo, hhi⟩ := endpoints_unique_of_diff hm d hlt_f rfl
      have hadj_f : f.toSubgraph.Adj (f (thetaPathVertex k l hk j i.castSucc))
          (f (thetaPathVertex k l hk j i.succ)) :=
        f.toSubgraph_adj_apply.mpr (thetaGraph_adj_thetaPathVertex_succ hk j i)
      have hedge_eq : (diffToEdgeEquiv hm G) d =
          ⟨s(f (thetaPathVertex k l hk j i.castSucc), f (thetaPathVertex k l hk j i.succ)),
            f.toSubgraph.edgeSet_subset hadj_f⟩ := by
        apply Subtype.ext
        rw [diffToEdgeEquiv_apply]
        dsimp only
        rw [← hlo, ← hhi]
      have hcd : c d = c_G ((diffToEdgeEquiv hm G) d) := by
        change c d = c ((diffToEdgeEquiv hm G).symm ((diffToEdgeEquiv hm G) d))
        rw [Equiv.symm_apply_apply]
      rw [hcd, hedge_eq]
      exact hq _ hadj_f
    have hmem_rep : ∀ j : Fin l, branchDiff hk f j ∈ orderedAddRepSet Xq k n := fun j ↦
      ⟨hbranch_Xq j, monotone_branchDiff hm hk f j, sum_branchDiff hk f j⟩
    have hcount_ge : l ≤ orderedAddRepCount Xq k n := by
      have hsub : Set.range (branchDiff hk f) ⊆ orderedAddRepSet Xq k n := by
        rintro _ ⟨j, rfl⟩; exact hmem_rep j
      have hnc : (Set.range (branchDiff hk f)).ncard = l := by
        rw [Set.ncard_range_of_injective (branchDiff_injective hk f), Nat.card_eq_fintype_card,
          Fintype.card_fin]
      rw [orderedAddRepCount_def, ← hnc]
      exact Set.ncard_le_ncard hsub (finite_orderedAddRepSet Xq k n)
    refine ⟨q, isBklSet_iff.mpr ⟨fun m' ↦ ?_, ⟨n, le_antisymm ?_ hcount_ge⟩⟩⟩
    · exact (orderedAddRepCount_mono hXq_sub k m').trans (h_dichotomy_le m')
    · exact (orderedAddRepCount_mono hXq_sub k n).trans (h_dichotomy_le n)
  have hBkl : IsBklSet X k l := by
    rw [isBklSet_iff]
    refine ⟨h_dichotomy_le, ?_⟩
    obtain ⟨q, hq⟩ := hRamsey_X 2 le_rfl (fun _ ↦ ⟨0, by omega⟩)
    obtain ⟨n, hn⟩ := (isBklSet_iff.mp hq).2
    refine ⟨n, le_antisymm (h_dichotomy_le n) ?_⟩
    have hsub_X : { x : ℕ | ∃ hx : x ∈ X, (⟨0, by omega⟩ : Fin 2) = q } ⊆ X :=
      fun _ ⟨hx, _⟩ ↦ hx
    exact hn ▸ orderedAddRepCount_mono hsub_X k n
  have hAlonErdos : ∀ Y : Finset ℕ, (Y : Set ℕ) ⊆ X →
      ∃ Z : Finset ℕ, Z ⊆ Y ∧ IsBkSet (Z : Set ℕ) k ∧
        ((k - 1 : ℝ) / (2 * k)) * Y.card ≤ Z.card := by
    intro Y hYX
    let edgeOf : ℕ → Sym2 ℕ := fun d ↦
      if hd : d ∈ X then
        Sym2.map Subtype.val s(loVert ⟨d, hd⟩, hiVert ⟨d, hd⟩)
      else
        s(1, 1)
    have hedgeOf_inj : Set.InjOn edgeOf (Y : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      have hd₁X : d₁ ∈ X := hYX hd₁
      have hd₂X : d₂ ∈ X := hYX hd₂
      simp only [edgeOf, hd₁X, hd₂X, ↓reduceDIte, Sym2.map_mk] at heq
      have hsym : s(loVert ⟨d₁, hd₁X⟩, hiVert ⟨d₁, hd₁X⟩) =
          s(loVert ⟨d₂, hd₂X⟩, hiVert ⟨d₂, hd₂X⟩) :=
        Sym2.map.injective Subtype.val_injective heq
      exact congrArg Subtype.val ((edge_eq_iff_diff_eq _ _).mp hsym)
    let E' : Finset (Sym2 ℕ) := Y.image edgeOf
    have hE'_card : E'.card = Y.card := Finset.card_image_of_injOn hedgeOf_inj
    have hdiag : ∀ e ∈ E', ¬ e.IsDiag := by
      intro e he
      obtain ⟨d, hdY, rfl⟩ := Finset.mem_image.mp he
      have hdX : d ∈ X := hYX hdY
      simp only [edgeOf, hdX, ↓reduceDIte, Sym2.map_mk, Sym2.mk_isDiag_iff]
      have hlt := loVert_lt_hiVert ⟨d, hdX⟩
      omega
    obtain ⟨E'', hE''_sub, hE''_card, hno_path⟩ :=
      finset_exists_subset_no_ascending_path (by omega : 1 ≤ k) E' hdiag
    let Z : Finset ℕ := Y.filter (fun d ↦ edgeOf d ∈ E'')
    have hZY : Z ⊆ Y := Finset.filter_subset _ _
    have hZ_img : Z.image edgeOf = E'' := by
      ext e
      simp only [Z, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨d, ⟨_, hdE⟩, rfl⟩; exact hdE
      · intro he
        obtain ⟨d, hdY, rfl⟩ := Finset.mem_image.mp (hE''_sub he)
        exact ⟨d, ⟨hdY, he⟩, rfl⟩
    have hZ_card : Z.card = E''.card := by
      rw [← hZ_img, Finset.card_image_of_injOn (hedgeOf_inj.mono (Finset.coe_subset.mpr hZY))]
    refine ⟨Z, hZY, ?_, ?_⟩
    · rw [isBkSet_iff_isAddSidonOfOrder, ← orderedAddRepCount_le_iff_isAddSidonOfOrder]
      intro n
      by_contra hgt1
      push Not at hgt1
      have h1lt : 1 < (orderedAddRepSet (Z : Set ℕ) k n).ncard := by
        rw [← orderedAddRepCount_def]; omega
      obtain ⟨x, y, hx, hy, hxy_ne⟩ :=
        (Set.one_lt_ncard_iff (finite_orderedAddRepSet (Z : Set ℕ) k n)).mp h1lt
      have hxX : ∀ i, x i ∈ X := fun i ↦ hYX (Finset.coe_subset.mpr hZY (hx.1 i))
      have hyX : ∀ i, y i ∈ X := fun i ↦ hYX (Finset.coe_subset.mpr hZY (hy.1 i))
      have hclm := claim_3_1 hk hcyc (by omega : 1 ≤ k) (by omega : 1 ≤ k)
        (by omega : k + k ≤ 2 * k) hxX hyX hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)
      rcases hclm with ⟨_, hxy_eq⟩ | ⟨_, _, ⟨⟨f, j₁, _⟩, ⟨_, hx_form, _⟩, _⟩, _⟩
      · exact (hxy_ne (funext hxy_eq)).elim
      · apply hno_path
        refine ⟨fun r ↦ (f (thetaPathVertex k l hk j₁ r) : ℕ), ?_, fun i ↦ ?_⟩
        · exact fun a b hab ↦ f.strictMono (strictMono_thetaPathVertex k l hk j₁ hab)
        · have hxi_Z : x i ∈ Z := Finset.mem_coe.mp (hx.1 i)
          have hxi_X : x i ∈ X := hYX (Finset.coe_subset.mpr hZY (hx.1 i))
          have hxi_E'' : edgeOf (x i) ∈ E'' := (Finset.mem_filter.mp hxi_Z).2
          have hlt_f : (f (thetaPathVertex k l hk j₁ i.castSucc) : ℕ) <
              (f (thetaPathVertex k l hk j₁ i.succ) : ℕ) :=
            f.strictMono (strictMono_thetaPathVertex k l hk j₁ i.castSucc_lt_succ)
          obtain ⟨hlo, hhi⟩ := endpoints_unique_of_diff hm ⟨x i, hxi_X⟩ hlt_f (hx_form i)
          have he_eq : edgeOf (x i) =
              s((f (thetaPathVertex k l hk j₁ i.castSucc) : ℕ),
                (f (thetaPathVertex k l hk j₁ i.succ) : ℕ)) := by
            simp only [edgeOf, hxi_X, ↓reduceDIte, ← hlo, ← hhi, Sym2.map_mk]
          rwa [← he_eq]
    · rw [hZ_card, ← hE'_card]
      exact hE''_card
  have hBh : ∀ h : ℕ, 2 ≤ h → h ≤ k - 1 → IsBkSet X h := by
    intro h hh1 hh2
    rw [isBkSet_iff_isAddSidonOfOrder, ← orderedAddRepCount_le_iff_isAddSidonOfOrder]
    intro n
    by_contra hgt1
    push Not at hgt1
    have h1lt : 1 < (orderedAddRepSet X h n).ncard := by
      rw [← orderedAddRepCount_def]; omega
    obtain ⟨x, y, hx, hy, hxy_ne⟩ := (Set.one_lt_ncard_iff (finite_orderedAddRepSet X h n)).mp h1lt
    have hclm := claim_3_1 hk hcyc (by omega : 1 ≤ h) (by omega : 1 ≤ h)
      (by omega : h + h ≤ 2 * k) hx.1 hy.1 hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)
    rcases hclm with ⟨_, hxy_eq⟩ | ⟨hhk, _, _, _⟩
    · exact (hxy_ne (funext hxy_eq)).elim
    · omega
  have hMixed : ∀ i j n : ℕ, 1 ≤ i → i < j → i + j < 2 * k →
      orderedAddRepCount X i n = 0 ∨ orderedAddRepCount X j n = 0 := by
    intro i j n hi hij hij_lt
    by_cases hi0 : orderedAddRepCount X i n = 0
    · exact Or.inl hi0
    · right
      by_contra hj0
      obtain ⟨x, hx⟩ := (orderedAddRepCount_pos_iff X i n).mp (Nat.pos_of_ne_zero hi0)
      obtain ⟨y, hy⟩ := (orderedAddRepCount_pos_iff X j n).mp (Nat.pos_of_ne_zero hj0)
      have hclm := claim_3_1 hk hcyc hi (by omega : 1 ≤ j) (by omega : i + j ≤ 2 * k)
        hx.1 hy.1 hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)
      rcases hclm with ⟨hij_eq, _⟩ | ⟨hik, hjk, _, _⟩ <;> omega
  have hDisj2k : ∀ x y : Fin k → ℕ, (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
      Monotone x → Monotone y → ∑ i, x i = ∑ i, y i →
      x = y ∨ Function.Injective (Sum.elim x y) := by
    intro x y hxX hyX hx_mono hy_mono hsum
    have hclm := claim_3_1 hk hcyc (by omega : 1 ≤ k) (by omega : 1 ≤ k)
      (by omega : k + k ≤ 2 * k) hxX hyX hx_mono hy_mono hsum
    rcases hclm with ⟨_, hxy⟩ | ⟨_, _, _, hinj⟩
    · exact Or.inl (funext hxy)
    · exact Or.inr hinj
  exact ⟨X, hX_inf, hBkl, hRamsey_X, hAlonErdos, hBh, hMixed, h_dichotomy, hDisj2k⟩

/-- Sharp corollary of `theorem_1_1` for the range $1 \le i < j < k$: assuming the ordered
girth-Ramsey hypothesis `(hGRT : SimpleGraph.OrderedGirthRamsey)` (representing `\label{thm:grt}`,
`main.tex:737-749`, adapting Theorem 13.12 and Section 3.5 of the unrefereed 2023 preprint
`arXiv:2308.15589` to ordered graphs), this corollary compiles strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), retains all remaining conclusions of `theorem_1_1`
(existence of an infinite $B_{k,\ell}$-set $X \subseteq \mathbb{N}$ satisfying clauses
`(i)`–`(iii)` and `(v)`–`(vi)`), and replaces clause `(iv)` by
$\rho_{X,i}(n) + \rho_{X,j}(n) \le 1$ for all $1 \le i < j < k$, since in this range $i + j < 2k$
and both $\rho_{X,i}(n)$ and $\rho_{X,j}(n)$ are at most $1$ with at least one vanishing. -/
theorem theorem_1_1_clause_iv_lt_k (hGRT : SimpleGraph.OrderedGirthRamsey) {k l : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ∃ X : Set ℕ,
      X.Infinite ∧
      IsBklSet X k l ∧
      (∀ r ≥ 2, HasAddRepRamsey X k l r) ∧
      (∀ Y : Finset ℕ, (Y : Set ℕ) ⊆ X →
        ∃ Z : Finset ℕ, Z ⊆ Y ∧ IsBkSet (Z : Set ℕ) k ∧
          ((k - 1 : ℝ) / (2 * k)) * Y.card ≤ Z.card) ∧
      (∀ h : ℕ, 2 ≤ h → h ≤ k - 1 → IsBkSet X h) ∧
      (∀ i j n : ℕ, 1 ≤ i → i < j → j < k →
        orderedAddRepCount X i n + orderedAddRepCount X j n ≤ 1) ∧
      (∀ n : ℕ, 2 ≤ orderedAddRepCount X k n → orderedAddRepCount X k n = l) ∧
      (∀ x y : Fin k → ℕ, (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        Monotone x → Monotone y → ∑ i, x i = ∑ i, y i →
        x = y ∨ Function.Injective (Sum.elim x y)) := by
  obtain ⟨X, hX_inf, hBkl, hRamsey, hAE, hBh, hMixed, h2tol, hDisj⟩ :=
    theorem_1_1 hGRT hk hl
  refine ⟨X, hX_inf, hBkl, hRamsey, hAE, hBh, fun i j n hi hij hjk ↦ ?_, h2tol, hDisj⟩
  have hle1 : ∀ r : ℕ, 1 ≤ r → r ≤ k - 1 → orderedAddRepCount X r n ≤ 1 := by
    intro r hr1 hr2
    rcases eq_or_lt_of_le hr1 with rfl | hr2'
    · by_cases h0 : orderedAddRepCount X 1 n = 0
      · omega
      · obtain ⟨x, hx⟩ := (orderedAddRepCount_pos_iff X 1 n).mp (Nat.pos_of_ne_zero h0)
        have hsub : orderedAddRepSet X 1 n ⊆ {fun _ : Fin 1 ↦ n} := by
          intro y hy
          rw [Set.mem_singleton_iff]
          ext a; fin_cases a
          simpa using hy.2.2
        calc orderedAddRepCount X 1 n
            ≤ ({fun _ : Fin 1 ↦ n} : Set (Fin 1 → ℕ)).ncard :=
              Set.ncard_le_ncard hsub (Set.finite_singleton _)
          _ = 1 := Set.ncard_singleton _
    · have hBr := isBkSet_iff_isAddSidonOfOrder.mp (hBh r (by omega) hr2)
      exact (orderedAddRepCount_le_iff_isAddSidonOfOrder X r 1).mpr hBr n
  have h1 := hle1 i hi (by omega)
  have h2 := hle1 j (by omega) (by omega)
  rcases hMixed i j n hi hij (by omega) with hi0 | hj0 <;> omega

/-- Formal refutation of the literal printed wording of Theorem 1.1 clause `(iv)`
(`\label{iti:Bij}`, line 460 of `arXiv:2409.04809`): for every $k, \ell \ge 2$ and every
$B_{k,\ell}$-set $X \subseteq \mathbb{N}$, taking $i = 1$, $j = k$, and any $n \in \mathbb{N}$
with $\rho_{X,k}(n) = \ell$ gives $1 \le 1 < k$ and $1 + k < 2k$, while
$\rho_{X,1}(n) + \rho_{X,k}(n) \ge \ell \ge 2 > 1$. -/
theorem not_theorem_1_1_literal_clause_iv {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {X : Set ℕ} (hBkl : IsBklSet X k l) :
    ¬ (∀ i j n : ℕ, 1 ≤ i → i < j → i + j < 2 * k →
        orderedAddRepCount X i n + orderedAddRepCount X j n ≤ 1) := by
  intro hall
  obtain ⟨_, ⟨n, hn⟩⟩ := orderedAddRepSup_eq_natCast_iff.mp hBkl
  have hbound := hall 1 k n le_rfl (by omega) (by omega)
  omega

end Papers.arxiv_2409_04809
