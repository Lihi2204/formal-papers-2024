module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Chahua, Juan Gutierrez, "On Tuza's
   Conjecture in Dense Graphs", arXiv:2405.11409v1, https://arxiv.org/abs/2405.11409v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11409.Defs
public import Papers.arxiv_2405_11409.PackingExtension
public import Papers.arxiv_2405_11409.Fournier
public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import PaperLib.Combinatorics.TrianglePacking.Hitting

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tuza's Conjecture for Complete 4-Partite Graphs

Formalization of Section 4 (`4partite.tex`) and Figure 1 (`figura.tex`) from Luis Chahua and Juan
Gutiérrez, *On Tuza's Conjecture in Dense Graphs* (`arXiv:2405.11409`), proved in Lean with
standard axioms on `SimpleGraph`:
- Prop. 14 (`4partite.tex` 12–23): `exists_fFactor_iff_of_isBipartitePartition`.
- Claim 16 (`4partite.tex` 114–122): `mul_card_le_add_one_mul_maxEdgeDisjointTriangles`,
  `div_add_one_mul_le_maxEdgeDisjointTriangles`.
- Claim 17 (`4partite.tex` 124–147): `card_mul_add_halving_le_maxEdgeDisjointTriangles`,
  `four_mul_add_sq_sub_one_le_four_mul_maxEdgeDisjointTriangles`,
  `card_mul_add_sq_sub_one_div_four_le_maxEdgeDisjointTriangles`.
- Fig. 1 `K_{4,4,4,3}` (`\label{fig:claimcase2}`, `figura.tex`): `complete4Partite_4_4_4_3`,
  `figClaimCase2PackingP`, `figClaimCase2PackingP'`, `figClaimCase2Packing_props`.
- Claim 19 (`4partite.tex` 231–244): `mul_card_le_add_mul_maxEdgeDisjointTriangles_of_ne`,
  `div_add_mul_le_maxEdgeDisjointTriangles_of_ne`.
- Thm. 15 & `K_{2,1,1,1}` (`\label{theorem:tuza-4-partite-complete}`, `4partite.tex` 28–262):
  `complete_four_partite_tuza_three_halves`, `_real`, `_of_isCompleteKLGraph`,
  `completeFourPartiteK2111`, `completeFourPartiteK2111_tight`.
-/

public section

open Finset

namespace Papers.arxiv_2405_11409

/-! ### Ore–Ryser theorem for $f$-factors in bipartite graphs (Proposition 14) -/

section OreRyser

private lemma mem_left_of_isBipartitePartition_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C D : Finset V} (hpart : IsBipartitePartition G C D) {u v : V}
    (hv : v ∈ D) (hadj : G.Adj u v) : u ∈ C := by
  obtain ⟨_, hunion, _, hD⟩ := isBipartitePartition_iff.mp hpart
  exact (mem_union.mp (hunion.symm ▸ mem_univ u)).resolve_right fun h ↦ hD h hv hadj.ne hadj

private lemma card_biUnion_sigma_fin {α R : Type*} [DecidableEq R] {g : α → ℕ} {U : Finset α}
    {emb : (Σ a : α, Fin (g a)) → R} (hemb : Function.Injective emb) :
    #(U.biUnion fun a ↦ univ.image fun i : Fin (g a) ↦ emb ⟨a, i⟩) = ∑ a ∈ U, g a := by
  classical
  rw [card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨_, _, h1'⟩ := mem_image.mp h1; let ⟨_, _, h2'⟩ := mem_image.mp h2
    hne (congrArg Sigma.fst (hemb (h1'.trans h2'.symm)))]
  exact sum_congr rfl fun _ _ ↦ by
    rw [card_image_of_injective _ fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (hemb h)).2,
      card_univ, Fintype.card_fin]

/-- **Ore–Ryser Theorem** (Prop. 14): bipartite `G` on `(C, D)` has an `f`-factor iff
`∑ c ∈ C, f c = ∑ d ∈ D, f d` and `∀ D' ⊆ D, ∑ d ∈ D', f d ≤ ∑ y ∈ N(D'), min (f y) |N(y)∩D'|`. -/
theorem exists_fFactor_iff_of_isBipartitePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C D : Finset V}
    (hpart : IsBipartitePartition G C D) (f : V → ℕ) :
    (∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ ∀ v : V, H.degree v = f v) ↔
      (∑ c ∈ C, f c = ∑ d ∈ D, f d) ∧ ∀ D' ⊆ D, ∑ d ∈ D', f d ≤
        ∑ y ∈ C.filter (fun y ↦ ∃ d ∈ D', G.Adj y d), min (f y) #(G.neighborFinset y ∩ D') := by
  classical
  obtain ⟨hCD_disj, hCD_union, _, _⟩ := isBipartitePartition_iff.mp hpart
  constructor
  · rintro ⟨H, _, hHG, hdeg⟩
    have hbw : H.IsBipartiteWith C D :=
      ⟨hpart.isBipartiteWith.disjoint, fun _ _ huv ↦ hpart.isBipartiteWith.mem_of_adj (hHG huv)⟩
    refine ⟨((sum_congr rfl fun c _ ↦ hdeg c).symm.trans
        (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbw)).trans
      ((sum_congr rfl fun d _ ↦ hdeg d).symm.trans
        (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbw.symm)).symm, fun D' hD' ↦ ?_⟩
    let NC : Finset V := C.filter fun y ↦ ∃ d ∈ D', G.Adj y d
    have hdeg_eq : ∀ d ∈ D', H.degree d = ∑ y ∈ NC, if H.Adj y d then 1 else 0 := fun d hd ↦ by
      rw [← H.card_neighborFinset_eq_degree, ← card_filter]; congr 1; ext y
      simp only [H.mem_neighborFinset, mem_filter, NC]
      exact ⟨fun hy ↦ ⟨⟨mem_left_of_isBipartitePartition_adj hpart (hD' hd) (hHG hy.symm),
        d, hd, hHG hy.symm⟩, hy.symm⟩, fun ⟨_, hy⟩ ↦ hy.symm⟩
    calc ∑ d ∈ D', f d = ∑ d ∈ D', ∑ y ∈ NC, if H.Adj y d then 1 else 0 :=
          sum_congr rfl fun d hd ↦ (hdeg d).symm.trans (hdeg_eq d hd)
      _ = ∑ y ∈ NC, #(H.neighborFinset y ∩ D') := sum_comm.trans (sum_congr rfl fun y _ ↦ by
          rw [← card_filter]; congr 1; ext d; simp [H.mem_neighborFinset, and_comm])
      _ ≤ ∑ y ∈ NC, min (f y) #(G.neighborFinset y ∩ D') := sum_le_sum fun y _ ↦ le_min
          (by rw [← hdeg y, ← H.card_neighborFinset_eq_degree]
              exact card_le_card inter_subset_left)
          (card_le_card (inter_subset_inter_right fun d hd ↦
            (G.mem_neighborFinset y d).mpr (hHG ((H.mem_neighborFinset y d).mp hd))))
  · rintro ⟨hsum, hcond⟩
    have hf_le_deg : ∀ d ∈ D, f d ≤ G.degree d := fun d hd ↦ by
      have h1 := hcond {d} (singleton_subset_iff.mpr hd)
      simp only [sum_singleton, mem_singleton, exists_eq_left] at h1
      refine h1.trans ((sum_le_sum fun _ _ ↦ (min_le_right _ _).trans
        ((card_le_card inter_subset_right).trans_eq (card_singleton d))).trans ?_)
      rw [sum_const, smul_eq_mul, mul_one, ← G.card_neighborFinset_eq_degree]
      exact card_le_card fun _ hy ↦ (G.mem_neighborFinset d _).mpr (mem_filter.mp hy).2.symm
    let L := {e : C × D // G.Adj e.1.1 e.2.1}
    let R := (Σ c : C, Fin (f c.1)) ⊕ (Σ d : D, Fin (G.degree d.1 - f d.1))
    let t : L → Finset R := fun e ↦ (univ.image fun i : Fin (f e.1.1.1) ↦ Sum.inl ⟨e.1.1, i⟩) ∪
      (univ.image fun j : Fin (G.degree e.1.2.1 - f e.1.2.1) ↦ Sum.inr ⟨e.1.2, j⟩)
    have hcard_union : ∀ S : Finset L, #(S.biUnion t) =
        (∑ c ∈ S.image (fun e : L ↦ e.1.1), f c.1) +
          (∑ d ∈ S.image (fun e : L ↦ e.1.2), (G.degree d.1 - f d.1)) := fun S ↦ by
      let A₁ : Finset R := (S.image fun e : L ↦ e.1.1).biUnion fun c ↦
        univ.image fun i : Fin (f c.1) ↦ Sum.inl ⟨c, i⟩
      let A₂ : Finset R := (S.image fun e : L ↦ e.1.2).biUnion fun d ↦
        univ.image fun j : Fin (G.degree d.1 - f d.1) ↦ Sum.inr ⟨d, j⟩
      have heq : S.biUnion t = A₁ ∪ A₂ := by
        ext r; simp only [A₁, A₂, t, mem_biUnion, mem_union, mem_image, mem_univ, true_and]
        exact ⟨fun ⟨e, he, h⟩ ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨e.1.1, ⟨e, he, rfl⟩, i, hi⟩)
            (fun ⟨j, hj⟩ ↦ Or.inr ⟨e.1.2, ⟨e, he, rfl⟩, j, hj⟩), fun h ↦ h.elim
          (fun ⟨_, ⟨e, he, rfl⟩, i, hi⟩ ↦ ⟨e, he, Or.inl ⟨i, hi⟩⟩)
          (fun ⟨_, ⟨e, he, rfl⟩, j, hj⟩ ↦ ⟨e, he, Or.inr ⟨j, hj⟩⟩)⟩
      rw [heq, card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [A₁, A₂, mem_biUnion, mem_image, mem_univ, true_and] at h1 h2
          rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, h⟩; cases h),
        card_biUnion_sigma_fin Sum.inl_injective, card_biUnion_sigma_fin Sum.inr_injective]
    have hhall : ∀ S : Finset L, #S ≤ #(S.biUnion t) := fun S ↦ by
      rw [hcard_union S]
      let CS := S.image (fun e : L ↦ e.1.1); let DS := S.image (fun e : L ↦ e.1.2)
      let CS' : Finset V := CS.map ⟨Subtype.val, Subtype.val_injective⟩
      let DS' : Finset V := DS.map ⟨Subtype.val, Subtype.val_injective⟩
      have hsum_DS_sub : (∑ d ∈ DS, (G.degree d.1 - f d.1)) + ∑ d ∈ DS, f d.1 =
          ∑ d ∈ DS, G.degree d.1 := sum_add_distrib.symm.trans
        (sum_congr rfl fun d _ ↦ Nat.sub_add_cancel (hf_le_deg d.1 d.2))
      have hbound_DS : ∑ d ∈ DS, f d.1 ≤
          (∑ c ∈ CS, f c.1) + ∑ y ∈ C \ CS', #(G.neighborFinset y ∩ DS') := by
        rw [show ∑ d ∈ DS, f d.1 = ∑ d ∈ DS', f d by rw [sum_map]; rfl,
          show ∑ c ∈ CS, f c.1 = ∑ c ∈ CS', f c by rw [sum_map]; rfl]
        refine (hcond DS' fun _ hv ↦ (mem_map.mp hv).elim fun d ⟨_, h⟩ ↦ h ▸ d.2).trans ?_
        rw [← sum_filter_add_sum_filter_not (C.filter fun y ↦ ∃ d ∈ DS', G.Adj y d) (· ∈ CS')]
        exact add_le_add ((sum_le_sum fun _ _ ↦ min_le_left _ _).trans (sum_le_sum_of_subset
            fun _ hy ↦ (mem_filter.mp hy).2)) ((sum_le_sum fun _ _ ↦ min_le_right _ _).trans
          (sum_le_sum_of_subset fun _ hy ↦
            mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩))
      let LD : Finset L := univ.filter fun e : L ↦ e.1.2 ∈ DS
      have hS_sub : S ⊆ LD.filter fun e : L ↦ e.1.1 ∈ CS := fun e he ↦ mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨e, he, rfl⟩⟩, mem_image.mpr ⟨e, he, rfl⟩⟩
      have hLD_eq : #LD = ∑ d ∈ DS, G.degree d.1 := by
        rw [show LD = DS.biUnion (fun d ↦ univ.filter fun e : L ↦ e.1.2 = d) by ext e; simp [LD],
          card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
            hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)]
        exact sum_congr rfl fun d _ ↦ card_bij (fun e _ ↦ e.1.1.1)
          (fun e he ↦ (G.mem_neighborFinset d.1 _).mpr ((mem_filter.mp he).2 ▸ e.2.symm))
          (fun _ h1 _ h2 h ↦ Subtype.ext (Prod.ext (Subtype.ext h)
            ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)))
          fun y hy ↦ ⟨⟨(⟨y, mem_left_of_isBipartitePartition_adj hpart d.2
            ((G.mem_neighborFinset d.1 y).mp hy).symm⟩, d),
            ((G.mem_neighborFinset d.1 y).mp hy).symm⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hLout_eq : #(LD.filter fun e : L ↦ e.1.1 ∉ CS) =
          ∑ y ∈ C \ CS', #(G.neighborFinset y ∩ DS') := by
        rw [show (LD.filter fun e : L ↦ e.1.1 ∉ CS) = (C \ CS').biUnion
            (fun y ↦ univ.filter fun e : L ↦ e.1.1.1 = y ∧ e.1.2 ∈ DS) by
          ext e; simp [LD, CS', and_comm], card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr
            fun _ h1 h2 ↦ hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)]
        exact sum_congr rfl fun y hy ↦ card_bij (fun e _ ↦ e.1.2.1)
          (fun e he ↦ mem_inter.mpr ⟨(G.mem_neighborFinset y _).mpr
            ((mem_filter.mp he).2.1 ▸ e.2), mem_map.mpr ⟨e.1.2, (mem_filter.mp he).2.2, rfl⟩⟩)
          (fun _ h1 _ h2 h ↦ Subtype.ext (Prod.ext (Subtype.ext
            ((mem_filter.mp h1).2.1.trans (mem_filter.mp h2).2.1.symm)) (Subtype.ext h)))
          fun d hd ↦ by
            obtain ⟨hadj, hdDS'⟩ := mem_inter.mp hd; obtain ⟨d₀, hd₀, heq⟩ := mem_map.mp hdDS'
            dsimp at heq; subst heq
            exact ⟨⟨(⟨y, (mem_sdiff.mp hy).1⟩, d₀), (G.mem_neighborFinset y d₀.1).mp hadj⟩,
              mem_filter.mpr ⟨mem_univ _, rfl, hd₀⟩, rfl⟩
      have := (Nat.add_le_add (card_le_card hS_sub) hLout_eq.ge).trans_eq
        ((card_filter_add_card_filter_not (s := LD) (p := fun e : L ↦ e.1.1 ∈ CS)).trans hLD_eq)
      change #S ≤ (∑ c ∈ CS, f c.1) + ∑ d ∈ DS, (G.degree d.1 - f d.1); omega
    obtain ⟨φ, hφ_inj, hφ_mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    let eL : L ≃ Σ d : D, G.neighborFinset d.1 :=
      { toFun := fun e ↦ ⟨e.1.2, ⟨e.1.1.1, (G.mem_neighborFinset _ _).mpr e.2.symm⟩⟩
        invFun := fun p ↦ ⟨(⟨p.2.1, mem_left_of_isBipartitePartition_adj hpart p.1.2
          ((G.mem_neighborFinset p.1.1 p.2.1).mp p.2.2).symm⟩, p.1),
          ((G.mem_neighborFinset p.1.1 p.2.1).mp p.2.2).symm⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard_L : Fintype.card L = ∑ d ∈ D, G.degree d := by
      rw [Fintype.card_congr eL, Fintype.card_sigma]; simp_rw [Fintype.card_coe,
        G.card_neighborFinset_eq_degree]; exact sum_coe_sort D fun v ↦ G.degree v
    have hcard_R : Fintype.card R = ∑ d ∈ D, G.degree d := by
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]; simp only [Fintype.card_fin]
      rw [sum_coe_sort C f, sum_coe_sort D (fun d ↦ G.degree d - f d), hsum, ← sum_add_distrib]
      exact sum_congr rfl fun d hd ↦ Nat.add_sub_cancel' (hf_le_deg d hd)
    let eφ := Equiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_L.trans hcard_R.symm⟩)
    let ψ := eφ.symm
    have hrl : ∀ r, φ (ψ r) = r := eφ.right_inv
    have hlr : ∀ l, ψ (φ l) = l := eφ.left_inv
    let H : SimpleGraph V := {
      Adj := fun u v ↦ ∃ e : L, (φ e).isLeft ∧
        ((e.1.1.1 = u ∧ e.1.2.1 = v) ∨ (e.1.1.1 = v ∧ e.1.2.1 = u))
      symm := ⟨fun _ _ ⟨e, hl, h⟩ ↦ ⟨e, hl, h.symm⟩⟩
      loopless := ⟨fun _ ⟨e, _, h⟩ ↦ disjoint_left.mp hCD_disj e.1.1.2
        ((h.elim (fun p ↦ p.1.trans p.2.symm) (fun p ↦ p.1.trans p.2.symm)) ▸ e.1.2.2)⟩ }
    have hmem_inl : ∀ {e : L} {c : C} {i : Fin (f c.1)}, φ e = Sum.inl ⟨c, i⟩ → e.1.1 = c :=
      fun {e _ _} h ↦ (mem_union.mp (h ▸ hφ_mem e)).elim
        (fun h1 ↦ let ⟨_, _, h1'⟩ := mem_image.mp h1; congrArg Sigma.fst (Sum.inl.inj h1'))
        fun h2 ↦ let ⟨_, _, h2'⟩ := mem_image.mp h2; (Sum.inr_ne_inl h2').elim
    have hmem_inr : ∀ {e : L} {d : D} {j : Fin (G.degree d.1 - f d.1)},
        φ e = Sum.inr ⟨d, j⟩ → e.1.2 = d := fun {e _ _} h ↦ (mem_union.mp (h ▸ hφ_mem e)).elim
      (fun h1 ↦ let ⟨_, _, h1'⟩ := mem_image.mp h1; (Sum.inl_ne_inr h1').elim)
      fun h2 ↦ let ⟨_, _, h2'⟩ := mem_image.mp h2; congrArg Sigma.fst (Sum.inr.inj h2')
    have hHG : H ≤ G := fun _ _ ⟨e, _, h⟩ ↦
      h.elim (fun p ↦ p.1 ▸ p.2 ▸ e.2) (fun p ↦ p.1 ▸ p.2 ▸ e.2.symm)
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    refine ⟨H, inferInstance, hHG, fun v ↦ ?_⟩
    rcases mem_union.mp (hCD_union.symm ▸ mem_univ v) with hvC | hvD
    · have hψ_inl : ∀ {i : Fin (f v)}, (ψ (Sum.inl ⟨⟨v, hvC⟩, i⟩)).1.1 = ⟨v, hvC⟩ :=
        fun {_} ↦ hmem_inl (hrl _)
      rw [← H.card_neighborFinset_eq_degree]; symm
      refine (card_fin (f v)).symm.trans (card_bij (fun i _ ↦ (ψ (Sum.inl ⟨⟨v, hvC⟩, i⟩)).1.2.1)
        (fun i _ ↦ (H.mem_neighborFinset v _).mpr ⟨ψ (Sum.inl ⟨⟨v, hvC⟩, i⟩),
          by rw [hrl]; rfl, Or.inl ⟨congrArg Subtype.val hψ_inl, rfl⟩⟩)
        (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj (eφ.symm.injective
          (Subtype.ext (Prod.ext (hψ_inl.trans hψ_inl.symm) (Subtype.ext h)))))).2)
        fun w hw ↦ by
          rcases (H.mem_neighborFinset v w).mp hw with ⟨e, hl, hvw⟩
          have hc : e.1.1.1 = v ∧ e.1.2.1 = w := hvw.elim id fun ⟨_, h2⟩ ↦
            False.elim (disjoint_left.mp hCD_disj hvC (h2 ▸ e.1.2.2))
          rcases hφe : φ e with ⟨c', i⟩ | _
          · have : c' = ⟨v, hvC⟩ := (hmem_inl hφe).symm.trans (Subtype.ext hc.1)
            subst this; exact ⟨i, mem_univ _, (congrArg (fun x : L ↦ x.1.2.1)
              (by rw [← hφe, hlr] : ψ (Sum.inl ⟨⟨v, hvC⟩, i⟩) = e)).trans hc.2⟩
          · simp [hφe] at hl)
    · have hψ_inr : ∀ {j : Fin (G.degree v - f v)},
          (ψ (Sum.inr ⟨⟨v, hvD⟩, j⟩)).1.2 = ⟨v, hvD⟩ := fun {_} ↦ hmem_inr (hrl _)
      have hsdiff : #(G.neighborFinset v \ H.neighborFinset v) = G.degree v - f v := by
        symm; refine (card_fin (G.degree v - f v)).symm.trans (card_bij
          (fun j _ ↦ (ψ (Sum.inr ⟨⟨v, hvD⟩, j⟩)).1.1.1)
          (fun j _ ↦ by
            set e := ψ (Sum.inr ⟨⟨v, hvD⟩, j⟩)
            have hd : e.1.2.1 = v := congrArg Subtype.val hψ_inr
            refine mem_sdiff.mpr ⟨(G.mem_neighborFinset v _).mpr (hd ▸ e.2.symm), fun hH ↦ ?_⟩
            rcases (H.mem_neighborFinset v e.1.1.1).mp hH with ⟨e', hl', hvw'⟩
            have hc : e'.1.1.1 = e.1.1.1 ∧ e'.1.2.1 = v := hvw'.elim
              (fun ⟨h1, _⟩ ↦ False.elim (disjoint_left.mp hCD_disj (h1 ▸ e'.1.1.2) hvD)) id
            have he_eq : e' = e := Subtype.ext (Prod.ext (Subtype.ext hc.1)
              (Subtype.ext (hc.2.trans hd.symm)))
            rw [he_eq, hrl] at hl'; simp at hl')
          (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj (eφ.symm.injective
            (Subtype.ext (Prod.ext (Subtype.ext h) (hψ_inr.trans hψ_inr.symm)))))).2)
          fun w hw ↦ by
            rcases mem_sdiff.mp hw with ⟨hwG, hwH⟩
            have hadj := (G.mem_neighborFinset v w).mp hwG
            let e : L := ⟨(⟨w, mem_left_of_isBipartitePartition_adj hpart hvD hadj.symm⟩,
              ⟨v, hvD⟩), hadj.symm⟩
            rcases hφe : φ e with _ | ⟨d', j⟩
            · exact absurd ((H.mem_neighborFinset v w).mpr
                ⟨e, by simp [hφe], Or.inr ⟨rfl, rfl⟩⟩) hwH
            · have : d' = ⟨v, hvD⟩ := (hmem_inr hφe).symm; subst this
              exact ⟨j, mem_univ _, congrArg (fun x : L ↦ x.1.1.1)
                (by rw [← hφe, hlr] : ψ (Sum.inr ⟨⟨v, hvD⟩, j⟩) = e)⟩)
      have hsum_deg := card_sdiff_add_card_inter (G.neighborFinset v) (H.neighborFinset v)
      rw [inter_eq_right.mpr fun w hw ↦ (G.mem_neighborFinset v w).mpr
          (hHG ((H.mem_neighborFinset v w).mp hw)), H.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree, hsdiff] at hsum_deg
      have hfd := hf_le_deg v hvD; omega

end OreRyser

/-! ### Bipartite/tripartite edge-counting, packing, and hitting helpers -/

section Helpers

private lemma isIndepSet_of_disjoint_part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D) :
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
      A ∪ B ∪ C ∪ D = univ ∧ G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
      G.IsIndepSet (C : Set V) ∧ G.IsIndepSet (D : Set V) ∧
      (∀ u ∈ A, ∀ v ∈ B, G.Adj u v) ∧ (∀ u ∈ A, ∀ v ∈ C, G.Adj u v) ∧
      (∀ u ∈ A, ∀ v ∈ D, G.Adj u v) ∧ (∀ u ∈ B, ∀ v ∈ C, G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ D, G.Adj u v) ∧ (∀ u ∈ C, ∀ v ∈ D, G.Adj u v) := by
  have h := isCompleteFourPartitePartition_iff.mp hpart
  have hf := isFourPartitePartition_iff.mp h.1
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private lemma card_filter_coe_eq {V : Type*} [DecidableEq V] {X S : Finset V} (hSX : S ⊆ X) :
    #(univ.filter fun x : (X : Set V) ↦ x.1 ∈ S) = #S :=
  card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun s hs ↦ ⟨⟨s, hSX hs⟩, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩

private lemma filter_coe_disjoint {V : Type*} [DecidableEq V] {X S₁ S₂ : Finset V}
    (hS : Disjoint S₁ S₂) :
    Disjoint (univ.filter fun x : (X : Set V) ↦ x.1 ∈ S₁)
      (univ.filter fun x : (X : Set V) ↦ x.1 ∈ S₂) :=
  disjoint_left.mpr fun _ h1 h2 ↦ disjoint_left.mp hS (mem_filter.mp h1).2 (mem_filter.mp h2).2

private lemma map_packing_induce {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {S : Finset V} (hHG : H ≤ G) {F : Finset (Finset (S : Set V))}
    (hF : (H.induce (S : Set V)).IsEdgeDisjointTriangleFamily F) :
    ∃ P : Finset (Finset V), G.IsEdgeDisjointTriangleFamily P ∧ #P = #F ∧ ∀ t ∈ P, t ⊆ S := by
  let emb : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨F.map ⟨map emb, map_injective emb⟩,
    ((SimpleGraph.isEdgeDisjointTriangleFamily_map_iff emb).mpr hF).mono (H := G) fun _ _ h ↦ by
      rcases (SimpleGraph.map_adj emb _ _ _).mp h with ⟨_, _, hadj, rfl, rfl⟩; exact hHG hadj,
    card_map _, fun t ht v hv ↦ by
      rcases mem_map.mp ht with ⟨_, _, rfl⟩; rcases mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2⟩

private lemma isEdgeDisjointTriangleFamily_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P₁ P₂ : Finset (Finset V)} (h1 : G.IsEdgeDisjointTriangleFamily P₁)
    (h2 : G.IsEdgeDisjointTriangleFamily P₂) (h12 : ∀ t₁ ∈ P₁, ∀ t₂ ∈ P₂, #(t₁ ∩ t₂) ≤ 1) :
    G.IsEdgeDisjointTriangleFamily (P₁ ∪ P₂) := by
  refine SimpleGraph.isEdgeDisjointTriangleFamily_def.mpr
    ⟨fun _ ht ↦ (mem_union.mp ht).elim h1.isNClique h2.isNClique, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
  rcases mem_union.mp ht₁ with a | a <;> rcases mem_union.mp ht₂ with b | b
  exacts [h1.card_inter_le_one a b hne, h12 t₁ a t₂ b,
    (inter_comm t₁ t₂).symm ▸ h12 t₂ b t₁ a, h2.card_inter_le_one a b hne]

private lemma exists_packing_of_sub_join_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {X Y : Finset V} (hdisj : Disjoint X Y) (hunion : X ∪ Y = univ)
    (hadj : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v) (H : SimpleGraph (X : Set V)) [DecidableRel H.Adj]
    (hHG : H ≤ G.induce (X : Set V)) {M : ℕ} (hchi : chromaticIndex H ≤ M) (hY : #Y ≤ M) :
    ∃ P : Finset (Finset V), G.IsEdgeDisjointTriangleFamily P ∧ #Y * #H.edgeFinset ≤ M * #P := by
  classical
  let Gtilde : SimpleGraph V := {
    Adj := fun u v ↦ (∃ (hu : u ∈ X) (hv : v ∈ X), H.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
      (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)
    symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv, huv⟩ ↦ Or.inl ⟨hv, hu, huv.symm⟩) (fun h ↦
      h.elim (fun p ↦ Or.inr (Or.inr p.symm)) (fun p ↦ Or.inr (Or.inl p.symm)))⟩
    loopless := ⟨fun u h ↦ h.elim (fun ⟨hu, _, huu⟩ ↦ H.loopless.irrefl ⟨u, hu⟩ huu) (fun h ↦
      h.elim (fun p ↦ disjoint_left.mp hdisj p.1 p.2) (fun p ↦ disjoint_left.mp hdisj p.2 p.1))⟩ }
  have hle : Gtilde ≤ G := fun _ _ h ↦ h.elim (fun ⟨_, _, huv⟩ ↦ hHG huv)
    (fun h ↦ h.elim (fun p ↦ hadj _ p.1 _ p.2) (fun p ↦ (hadj _ p.2 _ p.1).symm))
  let iso : H ≃g Gtilde.induce (X : Set V) := {
    toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ h.elim (fun ⟨_, _, hab⟩ ↦ hab) (fun h ↦ h.elim
      (fun p ↦ absurd p.2 (disjoint_left.mp hdisj b.2))
      (fun p ↦ absurd p.1 (disjoint_left.mp hdisj a.2))), fun hab ↦ Or.inl ⟨a.2, b.2, hab⟩⟩ }
  obtain ⟨P, hP, _, hmul⟩ := exists_packing_of_complete_bipartite_join_mul Gtilde hdisj hunion
    fun _ hu _ hv ↦ Or.inr (Or.inl ⟨hu, hv⟩)
  rw [← chromaticIndex_congr iso, iso.symm.card_edgeFinset_eq] at hmul
  refine ⟨P, hP.mono hle, ?_⟩
  rcases Nat.eq_zero_or_pos (chromaticIndex H) with hk0 | hk_pos
  · rw [show #H.edgeFinset = 0 by simp [(chromaticIndex_eq_zero_iff H).mp hk0], mul_zero]; omega
  rcases le_total (chromaticIndex H) #Y with hle' | hge
  · rw [Nat.min_eq_left hle', mul_comm #P _] at hmul
    exact Nat.mul_le_mul hY (Nat.le_of_mul_le_mul_left hmul hk_pos)
  · rw [Nat.min_eq_right hge] at hmul
    exact hmul.trans ((Nat.mul_le_mul_left #P hchi).trans_eq (mul_comm _ _))

private lemma mul_card_edgeFinset_le_mul_maxEdgeDisjointTriangles
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hdisj : Disjoint X Y) (hunion : X ∪ Y = univ)
    (hadj : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v) (H : SimpleGraph (X : Set V)) [DecidableRel H.Adj]
    (hHG : H ≤ G.induce (X : Set V)) {M : ℕ} (hchi : chromaticIndex H ≤ M) (hY : #Y ≤ M) :
    #Y * #H.edgeFinset ≤ M * G.maxEdgeDisjointTriangles :=
  let ⟨_, hP, hmul⟩ := exists_packing_of_sub_join_mul G hdisj hunion hadj H hHG hchi hY
  hmul.trans (Nat.mul_le_mul_left M hP.card_le_maxEdgeDisjointTriangles)

private lemma exists_mapped_packing_bipartite_sub_join {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {Y P Q : Finset V}
    (hYP : Disjoint Y P) (hYQ : Disjoint Y Q) (hPQ : Disjoint P Q)
    (hadjYP : ∀ y ∈ Y, ∀ p ∈ P, G.Adj y p) (hadjYQ : ∀ y ∈ Y, ∀ q ∈ Q, G.Adj y q)
    (hadjPQ : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q) {M : ℕ} (hPM : #P ≤ M) (hQM : #Q ≤ M) (hYM : #Y ≤ M) :
    ∃ R : Finset (Finset V), G.IsEdgeDisjointTriangleFamily R ∧
      #Y * (#P * #Q) ≤ M * #R ∧ ∀ t ∈ R, t ⊆ Y ∪ P ∪ Q := by classical
  let S : Finset V := Y ∪ P ∪ Q; let GS := G.induce (S : Set V)
  let P₀ : Finset (S : Set V) := univ.filter fun v ↦ v.1 ∈ P
  let Q₀ : Finset (S : Set V) := univ.filter fun v ↦ v.1 ∈ Q
  have hYc := card_filter_coe_eq (subset_union_left.trans subset_union_left : Y ⊆ S)
  have hPc := card_filter_coe_eq (subset_union_right.trans subset_union_left : P ⊆ S)
  have hQc := card_filter_coe_eq (subset_union_right : Q ⊆ S)
  have hP₀Q₀ : Disjoint P₀ Q₀ := filter_coe_disjoint hPQ
  let X : Finset (S : Set V) := P₀ ∪ Q₀
  let K : SimpleGraph (X : Set (S : Set V)) := {
    Adj := fun u v ↦ (u.1 ∈ P₀ ∧ v.1 ∈ Q₀) ∨ (u.1 ∈ Q₀ ∧ v.1 ∈ P₀)
    symm := ⟨fun _ _ h ↦ h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩
    loopless := ⟨fun _ h ↦ h.elim (fun p ↦ disjoint_left.mp hP₀Q₀ p.1 p.2)
      (fun p ↦ disjoint_left.mp hP₀Q₀ p.2 p.1)⟩ }
  let XP : Finset (X : Set (S : Set V)) := univ.filter fun u ↦ u.1 ∈ P₀
  let XQ : Finset (X : Set (S : Set V)) := univ.filter fun u ↦ u.1 ∈ Q₀
  have hKbip : K.IsBipartiteWith (XP : Set _) (XQ : Set _) :=
    ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ disjoint_left.mp hP₀Q₀ (mem_filter.mp h1).2
      (mem_filter.mp h2).2, fun _ _ h ↦ by simpa [XP, XQ] using h⟩
  have hdeg_P : ∀ u ∈ XP, K.degree u = #Q₀ := fun u hu ↦ by
    have huP := (mem_filter.mp hu).2; rw [← K.card_neighborFinset_eq_degree]
    exact card_bij (fun w _ ↦ w.1) (fun w hw ↦ ((K.mem_neighborFinset u w).mp hw).elim
        (fun p ↦ p.2) (fun p ↦ absurd huP (disjoint_right.mp hP₀Q₀ p.1)))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun q hq ↦
        ⟨⟨q, mem_union_right _ hq⟩, (K.mem_neighborFinset u _).mpr (Or.inl ⟨huP, hq⟩), rfl⟩
  have hKmax : K.maxDegree ≤ M := SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦ by
    by_cases huP : u.1 ∈ P₀
    · exact (hdeg_P u (mem_filter.mpr ⟨mem_univ _, huP⟩)).symm ▸ hQc ▸ hQM
    · rw [← K.card_neighborFinset_eq_degree]
      exact (card_le_card_of_injOn (fun w ↦ w.1) (fun w hw ↦ ((K.mem_neighborFinset u w).mp
        hw).elim (fun p ↦ absurd p.1 huP) (fun p ↦ p.2))
        (fun _ _ _ _ h ↦ Subtype.ext h)).trans (hPc ▸ hPM)
  have hK_edges : #K.edgeFinset = #P₀ * #Q₀ := by
    rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hKbip, sum_congr rfl hdeg_P,
      sum_const, smul_eq_mul, card_filter_coe_eq subset_union_left]
  obtain ⟨F, hF_fam, hF_mul⟩ := exists_packing_of_sub_join_mul GS
    (disjoint_union_left.mpr ⟨(filter_coe_disjoint hYP).symm, (filter_coe_disjoint hYQ).symm⟩)
    (by ext v; have hv := mem_coe.mp v.2; simp only [S, mem_union, mem_filter, mem_univ,
      true_and, iff_true] at hv ⊢; tauto)
    (fun u hu v hv ↦ (mem_union.mp hu).elim
      (fun hp ↦ (hadjYP v.1 (mem_filter.mp hv).2 u.1 (mem_filter.mp hp).2).symm)
      (fun hq ↦ (hadjYQ v.1 (mem_filter.mp hv).2 u.1 (mem_filter.mp hq).2).symm))
    K (fun u v h ↦ h.elim (fun p ↦ hadjPQ u.1.1 (mem_filter.mp p.1).2 v.1.1 (mem_filter.mp p.2).2)
      (fun p ↦ (hadjPQ v.1.1 (mem_filter.mp p.2).2 u.1.1 (mem_filter.mp p.1).2).symm))
    (((chromaticIndex_le_iff_colorable_lineGraph K K.maxDegree).mpr
      hKbip.isBipartite.colorable_lineGraph_maxDegree).trans hKmax) (hYc ▸ hYM)
  obtain ⟨R, hR_fam, hR_card, hR_sub⟩ := map_packing_induce (H := G) le_rfl hF_fam
  rw [hK_edges, hYc, hPc, hQc, ← hR_card] at hF_mul; exact ⟨R, hR_fam, hF_mul, hR_sub⟩

private lemma clique_sum_four_parts {V : Type*} [Fintype V] [DecidableEq V] {A B C D : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hBC : Disjoint B C)
    (hBD : Disjoint B D) (hCD : Disjoint C D) (hunion : A ∪ B ∪ C ∪ D = univ) (t : Finset V) :
    #(t ∩ A) + #(t ∩ B) + #(t ∩ C) + #(t ∩ D) = #t := by
  have m : ∀ {X Y : Finset V}, Disjoint X Y → Disjoint (t ∩ X) (t ∩ Y) :=
    Disjoint.mono inter_subset_right inter_subset_right
  rw [← card_union_of_disjoint (m hAB),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨m hAC, m hBC⟩), ← card_union_of_disjoint
      (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨m hAD, m hBD⟩, m hCD⟩)]
  congr 1; ext v; have hv := Finset.ext_iff.mp hunion v
  simp only [mem_union, mem_univ, mem_inter] at hv ⊢; tauto

private lemma card_inter_indep_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {t I : Finset V} (hcli : G.IsClique (t : Set V)) (hI : G.IsIndepSet (I : Set V)) :
    #(t ∩ I) ≤ 1 :=
  card_le_one.mpr fun _ hx _ hy ↦ by_contra fun hne ↦ hI (mem_inter.mp hx).2 (mem_inter.mp hy).2
    hne (hcli (mem_inter.mp hx).1 (mem_inter.mp hy).1 hne)

private def pairEdges {V : Type*} [DecidableEq V] (I J : Finset V) : Finset (Sym2 V) :=
  (I ×ˢ J).image fun p ↦ s(p.1, p.2)

private lemma card_pairEdges_le {V : Type*} [DecidableEq V] (I J : Finset V) :
    #(pairEdges I J) ≤ #I * #J := card_image_le.trans_eq (card_product I J)

private lemma sum_inter_le_one_of_deleteEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} {t I J : Finset V}
    (ht : (G.deleteEdges (E : Set (Sym2 V))).IsClique (t : Set V)) (hIJ : Disjoint I J)
    (hI : G.IsIndepSet (I : Set V)) (hJ : G.IsIndepSet (J : Set V)) (hsub : pairEdges I J ⊆ E) :
    #(t ∩ I) + #(t ∩ J) ≤ 1 := by
  have hcli : G.IsClique (t : Set V) := ht.mono (SimpleGraph.deleteEdges_le _)
  by_cases hIn : (t ∩ I).Nonempty <;> by_cases hJn : (t ∩ J).Nonempty
  · obtain ⟨x, hx⟩ := hIn; obtain ⟨y, hy⟩ := hJn; rw [mem_inter] at hx hy
    exact absurd (mem_coe.mpr (hsub (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx.2, hy.2⟩, rfl⟩)))
      (SimpleGraph.deleteEdges_adj.mp (ht hx.1 hy.1
        fun h ↦ disjoint_left.mp hIJ hx.2 (h ▸ hy.2))).2
  · simp [not_nonempty_iff_eq_empty.mp hJn, card_inter_indep_le_one hcli hI]
  · simp [not_nonempty_iff_eq_empty.mp hIn, card_inter_indep_le_one hcli hJ]
  · simp [not_nonempty_iff_eq_empty.mp hIn, not_nonempty_iff_eq_empty.mp hJn]

private lemma minTriangleHitting_le_mul_add_mul_of_isCompleteFourPartitePartition
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D) :
    G.minTriangleHitting ≤ #A * #D + #B * #C := by classical
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD, hu, hA, hB, hC, hD, _⟩ :=
    isIndepSet_of_disjoint_part hpart
  exact (SimpleGraph.minTriangleHitting_le_card_of_cliqueFree_deleteEdges
    (E := pairEdges A D ∪ pairEdges B C) fun t ht ↦ by
      have := ht.card_eq; have := clique_sum_four_parts hAB hAC hAD hBC hBD hCD hu t
      have := sum_inter_le_one_of_deleteEdges ht.isClique hAD hA hD subset_union_left
      have := sum_inter_le_one_of_deleteEdges ht.isClique hBC hB hC subset_union_right
      omega).trans ((card_union_le _ _).trans <|
        add_le_add (card_pairEdges_le A D) (card_pairEdges_le B C))

private lemma minTriangleHitting_le_three_pairs_of_isCompleteFourPartitePartition
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D) :
    G.minTriangleHitting ≤ #B * #C + #B * #D + #C * #D := by classical
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD, hu, hA, hB, hC, hD, _⟩ :=
    isIndepSet_of_disjoint_part hpart
  exact (SimpleGraph.minTriangleHitting_le_card_of_cliqueFree_deleteEdges
    (E := pairEdges B C ∪ pairEdges B D ∪ pairEdges C D) fun t ht ↦ by
      have := ht.card_eq; have := clique_sum_four_parts hAB hAC hAD hBC hBD hCD hu t
      have := card_inter_indep_le_one (ht.isClique.mono (SimpleGraph.deleteEdges_le _)) hA
      have := sum_inter_le_one_of_deleteEdges ht.isClique hBC hB hC
        (subset_union_left.trans subset_union_left)
      have := sum_inter_le_one_of_deleteEdges ht.isClique hBD hB hD
        (subset_union_right.trans subset_union_left)
      have := sum_inter_le_one_of_deleteEdges ht.isClique hCD hC hD subset_union_right
      omega).trans (((card_union_le _ _).trans <| add_le_add (card_union_le _ _) le_rfl).trans <|
        add_le_add (add_le_add (card_pairEdges_le B C) (card_pairEdges_le B D)) <|
          card_pairEdges_le C D)

private lemma degree_induce_le_of_indep {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X I R : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hX_sub : X ⊆ I ∪ R) (x : (X : Set V)) (hxI : x.1 ∈ I) :
    (G.induce (X : Set V)).degree x ≤ #R := by
  let H := G.induce (X : Set V); rw [← H.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun y ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
  have hxy := (H.mem_neighborFinset x y).mp hy
  exact (mem_union.mp (hX_sub y.2)).elim
    (fun hyI ↦ False.elim (hI hxI hyI (Subtype.coe_ne_coe.mpr (H.ne_of_adj hxy)) hxy)) id

private lemma degree_induce_eq_of_indep_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X I R : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hX_sub : X ⊆ I ∪ R) (hR_sub : R ⊆ X) (hadj : ∀ u ∈ I, ∀ v ∈ R, G.Adj u v)
    (x : (X : Set V)) (hxI : x.1 ∈ I) : (G.induce (X : Set V)).degree x = #R := by
  let H := G.induce (X : Set V); rw [← H.card_neighborFinset_eq_degree]
  refine card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun r hr ↦ ⟨⟨r, hR_sub hr⟩, (H.mem_neighborFinset x _).mpr (hadj x.1 hxI r hr), rfl⟩
  have hxy := (H.mem_neighborFinset x y).mp hy
  exact (mem_union.mp (hX_sub y.2)).elim
    (fun hyI ↦ False.elim (hI hxI hyI (Subtype.coe_ne_coe.mpr (H.ne_of_adj hxy)) hxy)) id

private lemma card_edgeFinset_induce_three_parts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B C D : Finset V}
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hB : G.IsIndepSet (B : Set V)) (hC : G.IsIndepSet (C : Set V))
    (hD : G.IsIndepSet (D : Set V)) (hadjBC : ∀ u ∈ B, ∀ v ∈ C, G.Adj u v)
    (hadjBD : ∀ u ∈ B, ∀ v ∈ D, G.Adj u v) (hadjCD : ∀ u ∈ C, ∀ v ∈ D, G.Adj u v) :
    #(G.induce ((B ∪ C ∪ D : Finset V) : Set V)).edgeFinset =
      #B * #C + #B * #D + #C * #D := by classical
  let X := B ∪ C ∪ D; let H := G.induce (X : Set V)
  let f (S : Finset V) : Finset (X : Set V) := univ.filter fun x ↦ x.1 ∈ S
  have hunion : f B ∪ f C ∪ f D = univ := by ext x; simpa [f, X, mem_union, or_assoc] using x.2
  have hBX : B ⊆ X := subset_union_left.trans subset_union_left
  have hCX : C ⊆ X := subset_union_right.trans subset_union_left
  have hdegB : ∀ x ∈ f B, H.degree x = #C + #D := fun x hx ↦ by
    rw [degree_induce_eq_of_indep_adj G hB (fun _ hv ↦ by simp only [X, mem_union] at hv ⊢; tauto)
      (union_subset hCX subset_union_right) (fun u hu v hv ↦ (mem_union.mp hv).elim
        (hadjBC u hu v) (hadjBD u hu v)) x (mem_filter.mp hx).2, card_union_of_disjoint hCD]
  have hdegC : ∀ x ∈ f C, H.degree x = #B + #D := fun x hx ↦ by
    rw [degree_induce_eq_of_indep_adj G hC (fun _ hv ↦ by simp only [X, mem_union] at hv ⊢; tauto)
      (union_subset hBX subset_union_right) (fun u hu v hv ↦ (mem_union.mp hv).elim
        (fun hb ↦ (hadjBC v hb u hu).symm) (hadjCD u hu v)) x (mem_filter.mp hx).2,
      card_union_of_disjoint hBD]
  have hdegD : ∀ x ∈ f D, H.degree x = #B + #C := fun x hx ↦ by
    rw [degree_induce_eq_of_indep_adj G hD (fun _ hv ↦ mem_union.mpr (mem_union.mp hv).symm)
      subset_union_left (fun u hu v hv ↦ (mem_union.mp hv).elim (fun hb ↦ (hadjBD v hb u hu).symm)
        (fun hc ↦ (hadjCD v hc u hu).symm)) x (mem_filter.mp hx).2, card_union_of_disjoint hBC]
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [← hunion, sum_union (disjoint_union_left.mpr ⟨filter_coe_disjoint hBD,
      filter_coe_disjoint hCD⟩), sum_union (filter_coe_disjoint hBC), sum_congr rfl hdegB,
    sum_congr rfl hdegC, sum_congr rfl hdegD, sum_const, sum_const, sum_const] at hsum
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, card_filter_coe_eq hBX, card_filter_coe_eq hCX,
    card_filter_coe_eq subset_union_right] at hsum; linarith

private lemma maxDegree_induce_three_parts_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B C D : Finset V}
    (hB : G.IsIndepSet (B : Set V)) (hC : G.IsIndepSet (C : Set V))
    (hD : G.IsIndepSet (D : Set V)) (hd : #D ≤ #C) (hc : #C ≤ #B) :
    (G.induce ((B ∪ C ∪ D : Finset V) : Set V)).maxDegree ≤ #B + #C := by classical
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  rcases mem_union.mp x.2 with hxBC | hxD; swap
  · exact (degree_induce_le_of_indep G hD (fun _ hv ↦ mem_union.mpr (mem_union.mp hv).symm)
      x hxD).trans (card_union_le B C)
  rcases mem_union.mp hxBC with hxB | hxC
  · exact (degree_induce_le_of_indep G hB (R := C ∪ D) (fun _ hv ↦ by simp at hv ⊢; tauto)
      x hxB).trans ((card_union_le C D).trans (by omega))
  · exact (degree_induce_le_of_indep G hC (R := B ∪ D) (fun _ hv ↦ by simp at hv ⊢; tauto)
      x hxC).trans ((card_union_le B D).trans (by omega))

private lemma packing_three_parts_of_chi {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C D : Finset V}
    (hpart : IsCompleteFourPartitePartition G A B C D) {M : ℕ}
    (hchi : chromaticIndex (G.induce ((B ∪ C ∪ D : Finset V) : Set V)) ≤ M) (hAM : #A ≤ M) :
    #A * (#B * #C + #B * #D + #C * #D) ≤ M * G.maxEdgeDisjointTriangles := by
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD, hunion, _, hB, hC, hD,
    hadjAB, hadjAC, hadjAD, hadjBC, hadjBD, hadjCD⟩ := isIndepSet_of_disjoint_part hpart
  have hres := mul_card_edgeFinset_le_mul_maxEdgeDisjointTriangles G
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hAB.symm, hAC.symm⟩, hAD.symm⟩)
    (by rw [← hunion]; ext v; simp only [mem_union]; tauto)
    (fun u hu v hv ↦ (mem_union.mp hu).elim (fun hBC' ↦ (mem_union.mp hBC').elim
      (fun huB ↦ (hadjAB v hv u huB).symm) (fun huC ↦ (hadjAC v hv u huC).symm))
      (fun huD ↦ (hadjAD v hv u huD).symm))
    (G.induce ((B ∪ C ∪ D : Finset V) : Set V)) le_rfl hchi hAM
  rwa [card_edgeFinset_induce_three_parts G hBC hBD hCD hB hC hD hadjBC hadjBD hadjCD] at hres

end Helpers

/-! ### Case-2 packing bounds (Claims 16, 17, 19) and Figure 1 witness -/

section CaseTwoClaims

/-- **Claim 16** (`4partite.tex`, 114–122): Vizing packing bound
`#A * (#B * #C + #B * #D + #C * #D) ≤ (#B + #C + 1) * G.maxEdgeDisjointTriangles`. -/
theorem mul_card_le_add_one_mul_maxEdgeDisjointTriangles
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hd : #D ≤ #C) (hc : #C ≤ #B) (hAle : #A ≤ #B + #C + 1) :
    #A * (#B * #C + #B * #D + #C * #D) ≤ (#B + #C + 1) * G.maxEdgeDisjointTriangles := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, hB, hC, hD, _⟩ := isIndepSet_of_disjoint_part hpart
  exact packing_three_parts_of_chi G hpart ((chromaticIndex_le_maxDegree_add_one _).trans
    (Nat.add_le_add_right (maxDegree_induce_three_parts_le G hB hC hD hd hc) 1)) hAle

/-- Real-valued form of Claim 16 (`4partite.tex`, line 115). -/
theorem div_add_one_mul_le_maxEdgeDisjointTriangles
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hd : #D ≤ #C) (hc : #C ≤ #B) (hAle : #A ≤ #B + #C + 1) :
    (#A : ℝ) / ((#B : ℝ) + #C + 1) * ((#B : ℝ) * #C + #B * #D + #C * #D) ≤
      (G.maxEdgeDisjointTriangles : ℝ) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (#B : ℝ) + #C + 1),
    mul_comm (G.maxEdgeDisjointTriangles : ℝ) _]
  exact_mod_cast mul_card_le_add_one_mul_maxEdgeDisjointTriangles G hpart hd hc hAle

/-- **Claim 17** (`4partite.tex`, 124–147, integer halving form): when `#D ≤ #C ≤ #B ≤ #A` and
`#A ≤ #C + #D`, `x = (#C + #D - #A) / 2` gives `#A * #B + x * (#C + #D - #A - x) ≤ ν`. -/
theorem card_mul_add_halving_le_maxEdgeDisjointTriangles
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hd : #D ≤ #C) (hc : #C ≤ #B) (hb : #B ≤ #A) (hAle : #A ≤ #C + #D) :
    #A * #B + ((#C + #D - #A) / 2) * (#C + #D - #A - (#C + #D - #A) / 2) ≤
      G.maxEdgeDisjointTriangles := by classical
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD, _, hA, hB, _, _,
    hadjAB, hadjAC, hadjAD, hadjBC, hadjBD, hadjCD⟩ := isIndepSet_of_disjoint_part hpart
  let x : ℕ := (#C + #D - #A) / 2
  obtain ⟨C', hC'_sub, hC'_card⟩ := exists_subset_card_eq (show x ≤ #C by omega)
  obtain ⟨D', hD'_sub, hD'_card⟩ := exists_subset_card_eq (show #A - #C + x ≤ #D by omega)
  let C'' := C \ C'; let D'' := D \ D'
  have hY₁_card : #(C'' ∪ D') = #A := by
    rw [card_union_of_disjoint (hCD.mono sdiff_subset hD'_sub), card_sdiff_of_subset hC'_sub,
      hC'_card, hD'_card]; omega
  obtain ⟨P, hP_fam, hP_mul, hP_sub⟩ := exists_mapped_packing_bipartite_sub_join G
    (disjoint_union_left.mpr ⟨hAC.symm.mono_left sdiff_subset, hAD.symm.mono_left hD'_sub⟩)
    (disjoint_union_left.mpr ⟨hBC.symm.mono_left sdiff_subset, hBD.symm.mono_left hD'_sub⟩) hAB
    (fun _ hy _ ha ↦ ((mem_union.mp hy).elim (fun h ↦ hadjAC _ ha _ (sdiff_subset h))
      (fun h ↦ hadjAD _ ha _ (hD'_sub h))).symm)
    (fun _ hy _ hq ↦ ((mem_union.mp hy).elim (fun h ↦ hadjBC _ hq _ (sdiff_subset h))
      (fun h ↦ hadjBD _ hq _ (hD'_sub h))).symm) hadjAB (M := #A) le_rfl hb hY₁_card.le
  have hP_card : #A * #B ≤ #P := by
    rw [hY₁_card] at hP_mul
    exact if h0 : #A = 0 then by simp [h0]
      else Nat.le_of_mul_le_mul_left hP_mul (Nat.pos_of_ne_zero h0)
  let G' : SimpleGraph V := {
    Adj := fun u v ↦ G.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
      (fun p ↦ Or.inl ⟨p.2, p.1⟩))⟩⟩
    loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  have hD''_card : #D'' = #C + #D - #A - x := by rw [card_sdiff_of_subset hD'_sub]; omega
  have hnAB_D : ∀ {y z : V}, y ∈ D'' → ¬ ((y ∈ A ∧ z ∈ B) ∨ (y ∈ B ∧ z ∈ A)) := fun hy h ↦ h.elim
    (fun p ↦ disjoint_left.mp hAD p.1 (sdiff_subset hy))
    (fun p ↦ disjoint_left.mp hBD p.1 (sdiff_subset hy))
  obtain ⟨P', hP'_fam_G', hP'_mul, hP'_sub⟩ := exists_mapped_packing_bipartite_sub_join G'
    (hCD.symm.mono sdiff_subset hC'_sub)
    (disjoint_union_right.mpr ⟨hAD.symm.mono_left sdiff_subset, hBD.symm.mono_left sdiff_subset⟩)
    (disjoint_union_right.mpr ⟨hAC.symm.mono_left hC'_sub, hBC.symm.mono_left hC'_sub⟩)
    (fun _ hy _ hp ↦ ⟨(hadjCD _ (hC'_sub hp) _ (sdiff_subset hy)).symm, hnAB_D hy⟩)
    (fun _ hy _ hq ↦ ⟨(mem_union.mp hq).elim (fun ha ↦ (hadjAD _ ha _ (sdiff_subset hy)).symm)
      (fun hb' ↦ (hadjBD _ hb' _ (sdiff_subset hy)).symm), hnAB_D hy⟩)
    (fun _ hp _ hq ↦ ⟨(mem_union.mp hq).elim (fun ha ↦ (hadjAC _ ha _ (hC'_sub hp)).symm)
      (fun hb' ↦ (hadjBC _ hb' _ (hC'_sub hp)).symm), fun h ↦ h.elim
        (fun p' ↦ disjoint_left.mp hAC p'.1 (hC'_sub hp))
        (fun p' ↦ disjoint_left.mp hBC p'.1 (hC'_sub hp))⟩)
    (M := #A + #B) (hC'_card.le.trans (by omega)) (card_union_of_disjoint hAB).le
    (hD''_card.le.trans (by omega))
  rw [hD''_card, hC'_card, card_union_of_disjoint hAB] at hP'_mul
  have hP'_card : x * (#C + #D - #A - x) ≤ #P' := by
    rcases Nat.eq_zero_or_pos (#A + #B) with h0 | hp; · simp [show x = 0 by omega]
    rw [← mul_assoc, mul_comm (#C + #D - #A - x) x, mul_comm (#A + #B) #P'] at hP'_mul
    exact Nat.le_of_mul_le_mul_right hP'_mul hp
  have hdisj_V₁ : Disjoint (D'' ∪ C') (C'' ∪ D') := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hCD.symm.mono sdiff_subset sdiff_subset, disjoint_sdiff_self_left⟩,
     disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, hCD.mono hC'_sub hD'_sub⟩⟩
  have hinter_le : ∀ t ∈ P, ∀ t' ∈ P', #(t ∩ t') ≤ 1 := fun t ht t' ht' ↦
    (card_le_card fun v hv ↦ mem_inter.mpr ⟨(mem_inter.mp hv).2,
      (mem_union.mp (hP_sub t ht (mem_inter.mp hv).1)).elim (fun hv1 ↦
        (mem_union.mp hv1).elim (fun hvCD1 ↦ (mem_union.mp (hP'_sub t' ht'
          (mem_inter.mp hv).2)).elim (fun hv2 ↦ absurd hvCD1 (disjoint_left.mp hdisj_V₁ hv2))
          id) (fun hvA ↦ mem_union_left _ hvA)) (fun hvB ↦ mem_union_right _ hvB)⟩).trans
      (card_inter_indep_le_one (hP'_fam_G'.isNClique ht').isClique fun _ hu _ hv hne huv ↦
        (mem_union.mp hu).elim (fun huA ↦ (mem_union.mp hv).elim (fun hvA ↦ hA huA hvA hne huv.1)
          (fun hvB ↦ huv.2 (Or.inl ⟨huA, hvB⟩))) (fun huB ↦ (mem_union.mp hv).elim
            (fun hvA ↦ huv.2 (Or.inr ⟨huB, hvA⟩)) (fun hvB ↦ hB huB hvB hne huv.1)))
  have hdisjPP' : Disjoint P P' := disjoint_left.mpr fun t htP htP' ↦ by
    have h1 := hinter_le t htP t htP'
    rw [inter_self, (hP_fam.isNClique htP).card_eq] at h1; omega
  exact (add_le_add hP_card hP'_card).trans ((card_union_of_disjoint hdisjPP').symm ▸
    (isEdgeDisjointTriangleFamily_union hP_fam (hP'_fam_G'.mono fun _ _ h ↦ And.left h :
      G.IsEdgeDisjointTriangleFamily P') hinter_le).card_le_maxEdgeDisjointTriangles)

/-- **Claim 17** (`4partite.tex`, 125): `4 * #A * #B + (#C + #D - #A)^2 - 1 ≤ 4 * ν`. -/
theorem four_mul_add_sq_sub_one_le_four_mul_maxEdgeDisjointTriangles
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hd : #D ≤ #C) (hc : #C ≤ #B) (hb : #B ≤ #A) (hAle : #A ≤ #C + #D) :
    4 * #A * #B + (#C + #D - #A) ^ 2 - 1 ≤ 4 * G.maxEdgeDisjointTriangles := by
  have h1 := card_mul_add_halving_le_maxEdgeDisjointTriangles G hpart hd hc hb hAle
  set m := #C + #D - #A; set x := m / 2
  have hquad : m ^ 2 - 1 ≤ 4 * (x * (m - x)) := by
    have hm_eq : m = 2 * x + m % 2 := (Nat.div_add_mod m 2).symm
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1'
    · rw [h0, add_zero] at hm_eq; rw [hm_eq, show 2 * x - x = x by omega]
      exact (Nat.sub_le _ _).trans_eq (by ring)
    · rw [h1'] at hm_eq; rw [hm_eq, show 2 * x + 1 - x = x + 1 by omega]
      rw [show (2 * x + 1) ^ 2 = 4 * (x * (x + 1)) + 1 by ring]; omega
  have : 4 * #A * #B = 4 * (#A * #B) := mul_assoc 4 #A #B; omega

/-- Real-valued form of Claim 17 (`4partite.tex`, line 125). -/
theorem card_mul_add_sq_sub_one_div_four_le_maxEdgeDisjointTriangles
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hd : #D ≤ #C) (hc : #C ≤ #B) (hb : #B ≤ #A) (hAle : #A ≤ #C + #D) :
    (#A : ℝ) * #B + (((#C : ℝ) + #D - #A) ^ 2 - 1) / 4 ≤ (G.maxEdgeDisjointTriangles : ℝ) := by
  have h := four_mul_add_sq_sub_one_le_four_mul_maxEdgeDisjointTriangles G hpart hd hc hb hAle
  have hm_cast : ((#C + #D - #A : ℕ) : ℝ) = (#C : ℝ) + #D - #A := by
    rw [Nat.cast_sub hAle, Nat.cast_add]
  rcases Nat.eq_zero_or_pos (4 * #A * #B + (#C + #D - #A) ^ 2) with h0 | hpos
  · have h0' : #A * #B = 0 ∧ #C + #D - #A = 0 := by simpa [Nat.mul_assoc] using h0
    rw [show (#A : ℝ) * #B = 0 by exact_mod_cast h0'.1,
      show (#C : ℝ) + #D - #A = 0 by rw [← hm_cast, h0'.2, Nat.cast_zero]]
    linarith [show (0 : ℝ) ≤ G.maxEdgeDisjointTriangles by positivity]
  · have hcast : ((4 * #A * #B + (#C + #D - #A) ^ 2 - 1 : ℕ) : ℝ) ≤
        ((4 * G.maxEdgeDisjointTriangles : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hm_cast,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith

/-- Part-assignment map (`0..3`) for the `K_{4,4,4,3}` witness in Figure 1. -/
def part4443 : Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 3 → Fin 4
  | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2 | Sum.inr (Sum.inr (Sum.inr _)) => 3

/-- Concrete complete `4`-partite graph `K_{4,4,4,3}` (`\label{fig:claimcase2}`, `figura.tex`). -/
def complete4Partite_4_4_4_3 : SimpleGraph (Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 3) :=
  SimpleGraph.comap part4443 (⊤ : SimpleGraph (Fin 4))

/-- Definitional expansion of `complete4Partite_4_4_4_3`. -/
theorem complete4Partite_4_4_4_3_def :
    complete4Partite_4_4_4_3 = SimpleGraph.comap part4443 (⊤ : SimpleGraph (Fin 4)) := by
  unfold complete4Partite_4_4_4_3; rfl

/-- Adjacency characterization for `complete4Partite_4_4_4_3`. -/
@[simp, grind =]
theorem complete4Partite_4_4_4_3_adj_iff (u v : Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 3) :
    complete4Partite_4_4_4_3.Adj u v ↔ part4443 u ≠ part4443 v := Iff.rfl

instance instDecidableRelAdjComplete4Partite4443 : DecidableRel complete4Partite_4_4_4_3.Adj :=
  fun u v ↦ decidable_of_iff (part4443 u ≠ part4443 v) (complete4Partite_4_4_4_3_adj_iff u v).symm

/-- `complete4Partite_4_4_4_3` has complete `4`-partite partition with part sizes `4, 4, 4, 3`. -/
theorem complete4Partite_4_4_4_3_isCompleteFourPartitePartition :
    IsCompleteFourPartitePartition complete4Partite_4_4_4_3
      (univ.filter fun v ↦ part4443 v = 0) (univ.filter fun v ↦ part4443 v = 1)
      (univ.filter fun v ↦ part4443 v = 2) (univ.filter fun v ↦ part4443 v = 3) := by
  rw [isCompleteFourPartitePartition_iff, isFourPartitePartition_iff]
  have hd : ∀ {a b : Fin 4}, a ≠ b → Disjoint (univ.filter fun v ↦ part4443 v = a)
      (univ.filter fun v ↦ part4443 v = b) := fun hab ↦
    disjoint_left.mpr fun _ ha hb ↦ hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  refine ⟨⟨hd (by decide), hd (by decide), hd (by decide), hd (by decide), hd (by decide),
    hd (by decide), by
      ext v; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      rcases v with _ | _ | _ | _ <;> simp [part4443], ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | exact fun _ hu _ hv _ h ↦ (complete4Partite_4_4_4_3_adj_iff _ _).mp h
        ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    | exact fun _ hu _ hv ↦ (complete4Partite_4_4_4_3_adj_iff _ _).mpr
        (by rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]; decide)

/-- Indexing of the four vertices `C'' ∪ D' = {u₃, u₄, v₂, v₃}` in `figura.tex`. -/
def figC2D1 : Fin 4 → (Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 3)
  | 0 => Sum.inr (Sum.inr (Sum.inl 2)) | 1 => Sum.inr (Sum.inr (Sum.inl 3))
  | 2 => Sum.inr (Sum.inr (Sum.inr 1)) | 3 => Sum.inr (Sum.inr (Sum.inr 2))

/-- Triangle `figTriP (i, k)` of the `16`-triangle packing `P` in `figura.tex`. -/
def figTriP (p : Fin 4 × Fin 4) : Finset (Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 3) :=
  {Sum.inl p.1, Sum.inr (Sum.inl (p.1 + p.2)), figC2D1 p.2}

/-- The `16` solid edge-disjoint triangles `P` in `figura.tex` (`K_{4,4,4,3}`). -/
def figClaimCase2PackingP : Finset (Finset (Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 3)) := univ.image figTriP

/-- Definitional expansion of `figClaimCase2PackingP`. -/
theorem figClaimCase2PackingP_def : figClaimCase2PackingP = univ.image figTriP := by
  unfold figClaimCase2PackingP; rfl

/-- The `2` dashed edge-disjoint triangles `P'` (`6` dashed edges) in `figura.tex`. -/
def figClaimCase2PackingP' : Finset (Finset (Fin 4 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 3)) :=
  {{Sum.inr (Sum.inl 3), Sum.inr (Sum.inr (Sum.inl 1)), Sum.inr (Sum.inr (Sum.inr 0))},
   {Sum.inl 3, Sum.inr (Sum.inr (Sum.inl 0)), Sum.inr (Sum.inr (Sum.inr 0))}}

/-- Definitional expansion of `figClaimCase2PackingP'`. -/
theorem figClaimCase2PackingP'_def : figClaimCase2PackingP' =
    {{Sum.inr (Sum.inl 3), Sum.inr (Sum.inr (Sum.inl 1)), Sum.inr (Sum.inr (Sum.inr 0))},
     {Sum.inl 3, Sum.inr (Sum.inr (Sum.inl 0)), Sum.inr (Sum.inr (Sum.inr 0))}} := by
  unfold figClaimCase2PackingP'; rfl

/-- Figure 1 (`\label{fig:claimcase2}`, `figura.tex`): `P` has `16` triangles, `P'` has `2`
triangles (`6` dashed edges), `P` and `P'` are disjoint, and `P ∪ P'` packs `18` triangles. -/
theorem figClaimCase2Packing_props :
    #figClaimCase2PackingP = 16 ∧ #figClaimCase2PackingP' = 2 ∧
      Disjoint figClaimCase2PackingP figClaimCase2PackingP' ∧
      complete4Partite_4_4_4_3.IsEdgeDisjointTriangleFamily
        (figClaimCase2PackingP ∪ figClaimCase2PackingP') ∧
      #(figClaimCase2PackingP ∪ figClaimCase2PackingP') = 18 ∧
      18 ≤ complete4Partite_4_4_4_3.maxEdgeDisjointTriangles := by
  have hc2d1_ne : ∀ k a : Fin 4, figC2D1 k ≠ Sum.inl a ∧ figC2D1 k ≠ Sum.inr (Sum.inl a) := by
    decide
  have hc2d1_inj : Function.Injective figC2D1 := fun a b ↦ by revert a b; decide
  have htri_part : ∀ p : Fin 4 × Fin 4, complete4Partite_4_4_4_3.IsNClique 3 (figTriP p) := by
    rintro ⟨i, k⟩; rw [figTriP, SimpleGraph.is3Clique_triple_iff]
    simp only [complete4Partite_4_4_4_3_adj_iff]; revert i k; decide
  have hboth : ∀ {p₁ p₂ : Fin 4 × Fin 4} {z}, z ∈ figTriP p₁ → z ∈ figTriP p₂ →
      (z = Sum.inl p₁.1 ∧ p₁.1 = p₂.1) ∨
      (z = Sum.inr (Sum.inl (p₁.1 + p₁.2)) ∧ p₁.1 + p₁.2 = p₂.1 + p₂.2) ∨
      (z = figC2D1 p₁.2 ∧ p₁.2 = p₂.2) := fun {p₁ p₂ z} h1 h2 ↦ by
    rcases z with a | b | c | d <;> simp only [figTriP, mem_insert, mem_singleton,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or] at h1 h2
    · have ha1 := h1.resolve_right (hc2d1_ne _ _).1.symm
      exact Or.inl ⟨congrArg Sum.inl ha1, ha1.symm.trans (h2.resolve_right (hc2d1_ne _ _).1.symm)⟩
    · have hb1 := h1.resolve_right (hc2d1_ne _ _).2.symm
      exact Or.inr (Or.inl ⟨congrArg (fun x ↦ Sum.inr (Sum.inl x)) hb1,
        hb1.symm.trans (h2.resolve_right (hc2d1_ne _ _).2.symm)⟩)
    all_goals exact Or.inr (Or.inr ⟨h1, hc2d1_inj (h1.symm.trans h2)⟩)
  have hPP_inter : ∀ p₁ p₂ : Fin 4 × Fin 4, p₁ ≠ p₂ → #(figTriP p₁ ∩ figTriP p₂) ≤ 1 :=
    fun p₁ p₂ hne ↦ card_le_one.mpr fun x hx y hy ↦ by
      rcases hboth (mem_inter.mp hx).1 (mem_inter.mp hx).2 with
        ⟨rfl, h0x⟩ | ⟨rfl, h1x⟩ | ⟨rfl, h2x⟩ <;>
      rcases hboth (mem_inter.mp hy).1 (mem_inter.mp hy).2 with
        ⟨rfl, h0y⟩ | ⟨rfl, h1y⟩ | ⟨rfl, h2y⟩
      all_goals first
        | rfl
        | exact absurd (Prod.ext h0x h2y) hne | exact absurd (Prod.ext h0y h2x) hne
        | exact absurd (Prod.ext h0x (add_left_cancel (h0x ▸ h1y))) hne
        | exact absurd (Prod.ext h0y (add_left_cancel (h0y ▸ h1x))) hne
        | exact absurd (Prod.ext (add_right_cancel (h2y ▸ h1x)) h2y) hne
        | exact absurd (Prod.ext (add_right_cancel (h2x ▸ h1y)) h2x) hne
  have htri_inj : Function.Injective figTriP := fun p₁ p₂ h ↦ by_contra fun hne ↦ by
    have h1 := hPP_inter p₁ p₂ hne; rw [← h, inter_self, (htri_part p₁).card_eq] at h1; omega
  have hP_card : #figClaimCase2PackingP = 16 := by
    rw [figClaimCase2PackingP_def, card_image_of_injective _ htri_inj]; simp
  have hP'_card : #figClaimCase2PackingP' = 2 := by rw [figClaimCase2PackingP'_def]; decide
  have hbad : ∀ p : Fin 4 × Fin 4, Sum.inr (Sum.inr (Sum.inl 0)) ∉ figTriP p ∧
      Sum.inr (Sum.inr (Sum.inl 1)) ∉ figTriP p ∧ Sum.inr (Sum.inr (Sum.inr 0)) ∉ figTriP p := by
    rintro ⟨i, k⟩
    simp only [figTriP, mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]
    revert k; decide
  have hPP'_inter : ∀ p : Fin 4 × Fin 4, ∀ t' ∈ figClaimCase2PackingP',
      #(figTriP p ∩ t') ≤ 1 := fun p t' ht' ↦ by
    rw [figClaimCase2PackingP'_def] at ht'; rcases mem_insert.mp ht' with rfl | ht''
    · exact (card_le_card (t := {Sum.inr (Sum.inl 3)}) fun z hz ↦ by
        rcases mem_inter.mp hz with ⟨hzP, hzt⟩; simp only [mem_insert, mem_singleton] at hzt
        rcases hzt with rfl | rfl | rfl
        exacts [mem_singleton.mpr rfl, absurd hzP (hbad p).2.1, absurd hzP (hbad p).2.2]).trans_eq
        (card_singleton _)
    · rw [mem_singleton.mp ht'']; exact (card_le_card (t := {Sum.inl 3}) fun z hz ↦ by
        rcases mem_inter.mp hz with ⟨hzP, hzt⟩; simp only [mem_insert, mem_singleton] at hzt
        rcases hzt with rfl | rfl | rfl
        exacts [mem_singleton.mpr rfl, absurd hzP (hbad p).1, absurd hzP (hbad p).2.2]).trans_eq
        (card_singleton _)
  have hdisj : Disjoint figClaimCase2PackingP figClaimCase2PackingP' :=
    disjoint_left.mpr fun _ htP htP' ↦ by
      rw [figClaimCase2PackingP_def] at htP; rcases mem_image.mp htP with ⟨p, _, rfl⟩
      have h1 := hPP'_inter p (figTriP p) htP'
      rw [inter_self, (htri_part p).card_eq] at h1; omega
  have hP_fam : complete4Partite_4_4_4_3.IsEdgeDisjointTriangleFamily figClaimCase2PackingP :=
    figClaimCase2PackingP_def ▸ SimpleGraph.isEdgeDisjointTriangleFamily_def.mpr
      ⟨fun _ ht ↦ by rcases mem_image.mp ht with ⟨p, _, rfl⟩; exact htri_part p,
       fun _ ht₁ _ ht₂ hne ↦ by
         rcases mem_image.mp ht₁ with ⟨p₁, _, rfl⟩; rcases mem_image.mp ht₂ with ⟨p₂, _, rfl⟩
         exact hPP_inter p₁ p₂ fun h ↦ hne (congrArg figTriP h)⟩
  have hP'_fam : complete4Partite_4_4_4_3.IsEdgeDisjointTriangleFamily figClaimCase2PackingP' :=
    figClaimCase2PackingP'_def ▸ SimpleGraph.isEdgeDisjointTriangleFamily_def.mpr
      ⟨fun _ ht ↦ (mem_insert.mp ht).elim
        (fun h ↦ by subst h; simp [SimpleGraph.is3Clique_triple_iff, part4443])
        (fun h ↦ by rw [mem_singleton.mp h]; simp [SimpleGraph.is3Clique_triple_iff, part4443]),
       by decide⟩
  have hfam := isEdgeDisjointTriangleFamily_union hP_fam hP'_fam fun _ hP _ hP' ↦
    let ⟨p, _, hp⟩ := mem_image.mp (figClaimCase2PackingP_def ▸ hP); hp ▸ hPP'_inter p _ hP'
  have hcard18 : #(figClaimCase2PackingP ∪ figClaimCase2PackingP') = 18 := by
    rw [card_union_of_disjoint hdisj, hP_card, hP'_card]
  exact ⟨hP_card, hP'_card, hdisj, hfam, hcard18,
    hcard18 ▸ hfam.card_le_maxEdgeDisjointTriangles⟩

/-- **Claim 19** (`4partite.tex`, 231–244): when `#D ≤ #C ≤ #B`, `#A ≤ #B + #C`, and `#C ≠ #D`,
Fournier's theorem yields `#A * (#B * #C + #B * #D + #C * #D) ≤ (#B + #C) * ν`. -/
theorem mul_card_le_add_mul_maxEdgeDisjointTriangles_of_ne
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hd : #D ≤ #C) (hc : #C ≤ #B) (hAle : #A ≤ #B + #C) (hne : #C ≠ #D) :
    #A * (#B * #C + #B * #D + #C * #D) ≤ (#B + #C) * G.maxEdgeDisjointTriangles := by
  classical
  obtain ⟨_, _, _, hBC, _, _, _, _, hB, hC, hD, _, _, _, _, hadjBD, hadjCD⟩ :=
    isIndepSet_of_disjoint_part hpart
  have hd_lt : #D < #C := lt_of_le_of_ne hd hne.symm
  let X := B ∪ C ∪ D; let H := G.induce (X : Set V)
  have hchi : chromaticIndex H ≤ #B + #C := by
    rcases Nat.eq_zero_or_pos #D with hD0 | hD_pos
    · have hHbip : H.IsBipartiteWith {x : (X : Set V) | x.1 ∈ B} {x : (X : Set V) | x.1 ∈ C} :=
        ⟨Set.disjoint_left.mpr fun _ hxB hxC ↦ disjoint_left.mp hBC hxB hxC, fun u v huv ↦ by
          have hm : ∀ z : (X : Set V), z.1 ∈ B ∨ z.1 ∈ C := fun z ↦ by
            simpa [X, card_eq_zero.mp hD0] using z.2
          rcases hm u with hu | hu <;> rcases hm v with hv | hv
          · exact False.elim (hB hu hv (Subtype.coe_ne_coe.mpr (H.ne_of_adj huv)) huv)
          exacts [Or.inl ⟨hu, hv⟩, Or.inr ⟨hu, hv⟩,
            False.elim (hC hu hv (Subtype.coe_ne_coe.mpr (H.ne_of_adj huv)) huv)]⟩
      exact ((chromaticIndex_le_iff_colorable_lineGraph H H.maxDegree).mpr
        hHbip.isBipartite.colorable_lineGraph_maxDegree).trans
        (maxDegree_induce_three_parts_le G hB hC hD hd hc)
    · have hdeg_D : ∀ x : (X : Set V), x.1 ∈ D → H.degree x = #B + #C := fun x hxD ↦ by
        rw [degree_induce_eq_of_indep_adj G hD (fun _ hv ↦ mem_union.mpr (mem_union.mp hv).symm)
          subset_union_left (fun u hu v hv ↦ (mem_union.mp hv).elim
            (fun hb ↦ (hadjBD v hb u hu).symm) (fun hc' ↦ (hadjCD v hc' u hu).symm)) x hxD,
          card_union_of_disjoint hBC]
      have hdeg_lt : ∀ x : (X : Set V), x.1 ∉ D → H.degree x < #B + #C := fun x hxD ↦ by
        rcases mem_union.mp x.2 with hxBC | hxD'; swap; · exact absurd hxD' hxD
        rcases mem_union.mp hxBC with hxB | hxC
        · have hdx : H.degree x ≤ #C + #D := (degree_induce_le_of_indep G hB (R := C ∪ D)
            (fun _ hv ↦ by simp only [X, mem_union] at hv ⊢; tauto) x hxB).trans
            (card_union_le C D); omega
        · have hdx : H.degree x ≤ #B + #D := (degree_induce_le_of_indep G hC (R := B ∪ D)
            (fun _ hv ↦ by simp only [X, mem_union] at hv ⊢; tauto) x hxC).trans
            (card_union_le B D); omega
      obtain ⟨d₀, hd₀⟩ := card_pos.mp hD_pos
      have hmax_eq : H.maxDegree = #B + #C := le_antisymm
        (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦
          if hx : x.1 ∈ D then (hdeg_D x hx).le else (hdeg_lt x hx).le)
        ((hdeg_D _ hd₀).symm.trans_le (H.degree_le_maxDegree ⟨d₀, mem_union_right _ hd₀⟩))
      have hacyc : (H.induce {x : (X : Set V) | H.degree x = H.maxDegree}).IsAcyclic := by
        have hmem : ∀ {z : {x : (X : Set V) | H.degree x = H.maxDegree}}, z.1.1 ∈ D :=
          fun {z} ↦ by_contra fun hz ↦ (hdeg_lt _ hz).ne (z.2.trans hmax_eq)
        intro _ c hc; cases c with
        | nil => exact hc.ne_nil rfl
        | cons h _ => exact hD hmem hmem (fun heq ↦ H.ne_of_adj h (Subtype.ext heq)) h
      have hcol := colorable_lineGraph_maxDegree_of_isAcyclic_maxDegree H hacyc
      rw [hmax_eq] at hcol; exact (chromaticIndex_le_iff_colorable_lineGraph H (#B + #C)).mpr hcol
  exact packing_three_parts_of_chi G hpart hchi hAle

/-- Real-valued form of Claim 19 (`4partite.tex`, line 232). -/
theorem div_add_mul_le_maxEdgeDisjointTriangles_of_ne
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hd : #D ≤ #C) (hc : #C ≤ #B) (hAle : #A ≤ #B + #C) (hne : #C ≠ #D) :
    (#A : ℝ) / ((#B : ℝ) + #C) * ((#B : ℝ) * #C + #B * #D + #C * #D) ≤
      (G.maxEdgeDisjointTriangles : ℝ) := by
  have hc_pos : 0 < #C := by omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (#B : ℝ) + #C),
    mul_comm (G.maxEdgeDisjointTriangles : ℝ) _]
  exact_mod_cast mul_card_le_add_mul_maxEdgeDisjointTriangles_of_ne G hpart hd hc hAle hne

end CaseTwoClaims

/-! ### Theorem 15 and the `n = 5` tightness witness `K_{2,1,1,1}` -/

section MainTheorem

private lemma maxEdgeDisjointTriangles_ge_eight_of_two_two_two_two
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hA2 : #A = 2) (hB2 : #B = 2) (hC2 : #C = 2) (hD2 : #D = 2) :
    8 ≤ G.maxEdgeDisjointTriangles := by classical
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD, _, _, _, _, _,
    hadjAB, hadjAC, hadjAD, hadjBC, hadjBD, hadjCD⟩ := isIndepSet_of_disjoint_part hpart
  let eA := (Fintype.equivFinOfCardEq (by simp [hA2] : Fintype.card A = 2)).symm
  let eB := (Fintype.equivFinOfCardEq (by simp [hB2] : Fintype.card B = 2)).symm
  let eC := (Fintype.equivFinOfCardEq (by simp [hC2] : Fintype.card C = 2)).symm
  let eD := (Fintype.equivFinOfCardEq (by simp [hD2] : Fintype.card D = 2)).symm
  let Q := Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2
  let g : Q → Fin 4 := fun
    | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 2 | Sum.inr (Sum.inr (Sum.inr _)) => 3
  let f : Q ↪ V := {
    toFun := fun
      | Sum.inl i => (eA i).1 | Sum.inr (Sum.inl i) => (eB i).1
      | Sum.inr (Sum.inr (Sum.inl i)) => (eC i).1 | Sum.inr (Sum.inr (Sum.inr i)) => (eD i).1
    inj' := fun x y h ↦ by
      rcases x with i | i | i | i <;> rcases y with j | j | j | j <;> dsimp only at h <;> first
        | exact congrArg Sum.inl (eA.injective (Subtype.ext h))
        | exact congrArg (fun k ↦ Sum.inr (Sum.inl k)) (eB.injective (Subtype.ext h))
        | exact congrArg (fun k ↦ Sum.inr (Sum.inr (Sum.inl k))) (eC.injective (Subtype.ext h))
        | exact congrArg (fun k ↦ Sum.inr (Sum.inr (Sum.inr k))) (eD.injective (Subtype.ext h))
        | exact absurd (h ▸ (eA _).2) (disjoint_right.mp hAB (eB _).2)
        | exact absurd (h ▸ (eA _).2) (disjoint_right.mp hAC (eC _).2)
        | exact absurd (h ▸ (eA _).2) (disjoint_right.mp hAD (eD _).2)
        | exact absurd (h ▸ (eB _).2) (disjoint_right.mp hBC (eC _).2)
        | exact absurd (h ▸ (eB _).2) (disjoint_right.mp hBD (eD _).2)
        | exact absurd (h ▸ (eC _).2) (disjoint_right.mp hCD (eD _).2) }
  have hadj_f : ∀ x y : Q, g x ≠ g y → G.Adj (f x) (f y) := fun x y hxy ↦ by
    rcases x with i | i | i | i <;> rcases y with j | j | j | j <;> simp [g] at hxy <;> first
      | exact hadjAB _ (eA _).2 _ (eB _).2 | exact (hadjAB _ (eA _).2 _ (eB _).2).symm
      | exact hadjAC _ (eA _).2 _ (eC _).2 | exact (hadjAC _ (eA _).2 _ (eC _).2).symm
      | exact hadjAD _ (eA _).2 _ (eD _).2 | exact (hadjAD _ (eA _).2 _ (eD _).2).symm
      | exact hadjBC _ (eB _).2 _ (eC _).2 | exact (hadjBC _ (eB _).2 _ (eC _).2).symm
      | exact hadjBD _ (eB _).2 _ (eD _).2 | exact (hadjBD _ (eB _).2 _ (eD _).2).symm
      | exact hadjCD _ (eC _).2 _ (eD _).2 | exact (hadjCD _ (eC _).2 _ (eD _).2).symm
  let pA (i : Fin 2) : Q := Sum.inl i; let pB (i : Fin 2) : Q := Sum.inr (Sum.inl i)
  let pC (i : Fin 2) : Q := Sum.inr (Sum.inr (Sum.inl i))
  let pD (i : Fin 2) : Q := Sum.inr (Sum.inr (Sum.inr i))
  let s : Fin 8 → Finset Q := ![{pA 0, pB 0, pC 0}, {pA 1, pB 1, pC 1}, {pA 0, pB 1, pD 0},
    {pA 1, pB 0, pD 1}, {pA 0, pC 1, pD 1}, {pA 1, pC 0, pD 0}, {pB 0, pC 1, pD 0},
    {pB 1, pC 0, pD 1}]
  have hs_inter : ∀ i j : Fin 8, i ≠ j → #(s i ∩ s j) ≤ 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hcl_s : ∀ k : Fin 8, G.IsNClique 3 ((s k).map f) := fun k ↦ by
    have htri : ∀ {x y z : Q}, g x ≠ g y → g x ≠ g z → g y ≠ g z →
        G.IsNClique 3 (({x, y, z} : Finset Q).map f) := fun hxy hxz hyz ↦ by
      rw [map_insert, map_insert, map_singleton, SimpleGraph.is3Clique_triple_iff]
      exact ⟨hadj_f _ _ hxy, hadj_f _ _ hxz, hadj_f _ _ hyz⟩
    fin_cases k <;> exact htri (by decide) (by decide) (by decide)
  have hs_inj : Function.Injective s := fun i j h ↦ by_contra fun hij ↦ by
    have h1 := hs_inter i j hij; have := (hcl_s i).card_eq; rw [card_map] at this
    rw [← h, inter_self] at h1; omega
  let P : Finset (Finset V) := univ.image fun k : Fin 8 ↦ (s k).map f
  have hP_fam : G.IsEdgeDisjointTriangleFamily P :=
    SimpleGraph.isEdgeDisjointTriangleFamily_def.mpr
      ⟨fun _ ht ↦ let ⟨k, _, hk⟩ := mem_image.mp ht; hk ▸ hcl_s k, fun _ ht₁ _ ht₂ hne ↦ by
        rcases mem_image.mp ht₁ with ⟨k₁, _, rfl⟩; rcases mem_image.mp ht₂ with ⟨k₂, _, rfl⟩
        rw [← map_inter, card_map]; exact hs_inter k₁ k₂ fun h ↦ hne (by rw [h])⟩
  exact (by rw [card_image_of_injective _ fun _ _ h ↦ hs_inj (map_injective f h),
    card_univ, Fintype.card_fin] : #P = 8) ▸ hP_fam.card_le_maxEdgeDisjointTriangles

private lemma case1_oreRyser_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C D : Finset V}
    (hpart : IsCompleteFourPartitePartition G A B C D) (hd_pos : 0 < #D) (hdc : #D ≤ #C)
    (hcb : #C ≤ #B) (hba1 : #B + 1 ≤ #A) (ha_le_bc : #A ≤ #B + #C) (hcd_lt_a : #C + #D < #A) :
    #A * #D + #B * #C - #D ≤ G.maxEdgeDisjointTriangles := by classical
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD, hunion, _, _, hC, hD,
    hadjAB, hadjAC, hadjAD, hadjBC, hadjBD, hadjCD⟩ := isIndepSet_of_disjoint_part hpart
  have hc_pos : 0 < #C := by omega
  let CD := C ∪ D; let G_CD := G.induce (CD : Set V)
  let C_CD : Finset ↥(CD : Set V) := univ.filter fun u ↦ u.1 ∈ C
  let D_CD : Finset ↥(CD : Set V) := univ.filter fun u ↦ u.1 ∈ D
  have hCD_bip : IsBipartitePartition G_CD C_CD D_CD := isBipartitePartition_iff.mpr
    ⟨filter_coe_disjoint hCD, by ext u; simpa [C_CD, D_CD] using mem_union.mp (mem_coe.mp u.2),
     fun _ h1 _ h2 h ↦ hC (mem_filter.mp h1).2 (mem_filter.mp h2).2 (Subtype.coe_ne_coe.mpr h),
     fun _ h1 _ h2 h ↦ hD (mem_filter.mp h1).2 (mem_filter.mp h2).2 (Subtype.coe_ne_coe.mpr h)⟩
  obtain ⟨hCD_disj', hCD_un', _⟩ := isBipartitePartition_iff.mp hCD_bip
  have hcardC := card_filter_coe_eq (subset_union_left : C ⊆ CD)
  have hcardD := card_filter_coe_eq (subset_union_right : D ⊆ CD)
  let eC : Fin #C ≃ C_CD := (Fintype.equivFinOfCardEq ((Fintype.card_coe C_CD).trans hcardC)).symm
  let N := #D * (#A - #B - 1); let q := N / #C; let r := N % #C
  let f : ↥(CD : Set V) → ℕ := fun u ↦
    if hu : u ∈ C_CD then (if (eC.symm ⟨u, hu⟩).1 < r then q + 1 else q) else #A - #B - 1
  have hN_le : N ≤ #C * (#A - #B - 1) := Nat.mul_le_mul_right _ hdc
  have hqr : #C * q + r = N := Nat.div_add_mod N #C
  have hf_C_le : ∀ u ∈ C_CD, f u ≤ #A - #B - 1 := fun u hu ↦ by
    dsimp only [f]; rw [dite_eq_left hu]; split_ifs with hlt
    · exact (by nlinarith only [hN_le, hqr, hc_pos, hlt] : q + 1 ≤ #A - #B - 1)
    · exact Nat.le_of_mul_le_mul_left (by omega : #C * q ≤ #C * (#A - #B - 1)) hc_pos
  have hf_C_bds : ∀ u ∈ C_CD, q ≤ f u ∧ f u ≤ q + 1 := fun u hu ↦ by
    dsimp only [f]; rw [dite_eq_left hu]; split_ifs <;> omega
  have hf_D_eq : ∀ u ∈ D_CD, f u = #A - #B - 1 := fun u hu ↦
    dite_eq_right (disjoint_right.mp hCD_disj' hu)
  have hf_sumC : ∑ u ∈ C_CD, f u = N := by
    have hfilt : #(univ.filter fun i : Fin #C ↦ i.1 < r) = r :=
      (card_bij (t := range r) (fun i _ ↦ i.1) (fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ⟨⟨j, (mem_range.mp hj).trans
          (Nat.mod_lt N hc_pos)⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩).trans
        (card_range r)
    rw [← sum_coe_sort C_CD f, Fintype.sum_equiv eC.symm _ (fun i ↦ q + if i.1 < r then 1 else 0)
        fun u ↦ by dsimp only [f]; rw [dite_eq_left u.2]; split_ifs <;> omega,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_ite,
      sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one, hfilt, hqr]
  have hf_sumD : ∑ u ∈ D_CD, f u = N := by
    rw [sum_congr rfl hf_D_eq, sum_const, smul_eq_mul, hcardD]
  have hhall_CD : ∀ D' ⊆ D_CD, ∑ d' ∈ D', f d' ≤
      ∑ y ∈ C_CD.filter (fun y ↦ ∃ d' ∈ D', G_CD.Adj y d'),
        min (f y) #(G_CD.neighborFinset y ∩ D') := fun D' hD' ↦ by
    by_cases hD'0 : D' = ∅; · simp [hD'0]
    obtain ⟨d₁, hd₁⟩ := nonempty_iff_ne_empty.mpr hD'0
    have hNC : C_CD.filter (fun y ↦ ∃ d' ∈ D', G_CD.Adj y d') = C_CD := by
      ext y; simp only [mem_filter, and_iff_left_iff_imp]
      exact fun hy ↦ ⟨d₁, hd₁, hadjCD y.1 (mem_filter.mp hy).2 d₁.1 (mem_filter.mp (hD' hd₁)).2⟩
    have hnei : ∀ y ∈ C_CD, #(G_CD.neighborFinset y ∩ D') = #D' := fun y hy ↦
      congrArg card (inter_eq_right.mpr fun d' hd' ↦ (G_CD.mem_neighborFinset y d').mpr
        (hadjCD y.1 (mem_filter.mp hy).2 d'.1 (mem_filter.mp (hD' hd')).2))
    rw [hNC, sum_congr rfl fun d' hd' ↦ hf_D_eq d' (hD' hd'), sum_const, smul_eq_mul]
    rcases le_or_gt #D' q with hk_le | hk_gt
    · rw [sum_congr rfl fun y hy ↦ by
          rw [hnei y hy, min_eq_right (hk_le.trans (hf_C_bds y hy).1)],
        sum_const, smul_eq_mul, hcardC, mul_comm #D']; exact Nat.mul_le_mul_right _ (by omega)
    · rw [sum_congr rfl fun y hy ↦ by rw [hnei y hy, min_eq_left ((hf_C_bds y hy).2.trans hk_gt)],
        hf_sumC, ← hf_sumD, sum_congr rfl hf_D_eq, sum_const, smul_eq_mul, hcardD]
      exact Nat.mul_le_mul_right _ (hcardD ▸ card_le_card hD')
  obtain ⟨H_CD, _, hH_CD_le, hH_CD_deg⟩ :=
    (exists_fFactor_iff_of_isBipartitePartition G_CD hCD_bip f).mpr
      ⟨hf_sumC.trans hf_sumD.symm, hhall_CD⟩
  let X := B ∪ C ∪ D; have hdisjBCD : Disjoint B CD := disjoint_union_right.mpr ⟨hBC, hBD⟩
  have memCDX : ∀ {v}, v ∈ CD → v ∈ X := fun hv ↦ (mem_union.mp hv).elim
    (fun h ↦ mem_union_left _ (mem_union_right _ h)) (mem_union_right _)
  let fCD : ↥(CD : Set V) ↪ ↥(X : Set V) :=
    ⟨fun u ↦ ⟨u.1, memCDX u.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let H' : SimpleGraph (X : Set V) := {
    Adj := fun u v ↦ (u.1 ∈ B ∧ v.1 ∈ CD) ∨ (u.1 ∈ CD ∧ v.1 ∈ B) ∨
      (∃ (hu : u.1 ∈ CD) (hv : v.1 ∈ CD), H_CD.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩)
    symm := ⟨fun _ _ h ↦ h.elim (fun p ↦ Or.inr (Or.inl ⟨p.2, p.1⟩)) (fun h ↦ h.elim
      (fun p ↦ Or.inl ⟨p.2, p.1⟩) fun ⟨hu, hv, huv⟩ ↦ Or.inr (Or.inr ⟨hv, hu, huv.symm⟩))⟩
    loopless := ⟨fun u h ↦ h.elim (fun p ↦ disjoint_left.mp hdisjBCD p.1 p.2) (fun h ↦ h.elim
      (fun p ↦ disjoint_left.mp hdisjBCD p.2 p.1)
      fun ⟨hu, _, huu⟩ ↦ H_CD.loopless.irrefl ⟨u.1, hu⟩ huu)⟩ }
  have hH'_le : H' ≤ G.induce (X : Set V) := fun u v h ↦
    h.elim (fun ⟨hu, hv⟩ ↦ (mem_union.mp hv).elim (hadjBC u.1 hu v.1) (hadjBD u.1 hu v.1))
      (fun h ↦ h.elim (fun ⟨hu, hv⟩ ↦ (mem_union.mp hu).elim
        (fun hc ↦ (hadjBC v.1 hv u.1 hc).symm) (fun hd ↦ (hadjBD v.1 hv u.1 hd).symm))
        fun ⟨_, _, huv⟩ ↦ hH_CD_le huv)
  have hH'_degB : ∀ x : (X : Set V), x.1 ∈ B → H'.degree x = #C + #D := fun x hxB ↦ by
    rw [← H'.card_neighborFinset_eq_degree, ← card_union_of_disjoint hCD]
    exact card_bij (fun y _ ↦ y.1) (fun y hy ↦ ((H'.mem_neighborFinset x y).mp hy).elim
      (fun p ↦ p.2) (fun h ↦ absurd (h.elim (fun p ↦ p.1) (fun p ↦ p.1))
        (disjoint_left.mp hdisjBCD hxB))) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun y hyCD ↦ ⟨⟨y, memCDX hyCD⟩, (H'.mem_neighborFinset x _).mpr (Or.inl ⟨hxB, hyCD⟩), rfl⟩
  let XB : Finset (X : Set V) := univ.filter fun y ↦ y.1 ∈ B
  have hH'_degCD : ∀ x : (X : Set V), (hx : x.1 ∈ CD) →
      H'.degree x = #B + f ⟨x.1, hx⟩ := fun x hxCD ↦ by
    let NCD : Finset (X : Set V) := (H_CD.neighborFinset ⟨x.1, hxCD⟩).map fCD
    have hdisjN : Disjoint XB NCD := disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨w, _, hw⟩ := mem_map.mp h2; disjoint_left.mp hdisjBCD (mem_filter.mp h1).2 (hw ▸ w.2)
    have hnei_eq : H'.neighborFinset x = XB ∪ NCD := by
      ext y; simp only [H'.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and, mem_map,
        H_CD.mem_neighborFinset, XB, NCD]
      exact ⟨fun h ↦ h.elim (fun p ↦ absurd hxCD (disjoint_left.mp hdisjBCD p.1))
        (fun h ↦ h.elim (fun p ↦ Or.inl p.2) fun ⟨_, hy, hxy⟩ ↦ Or.inr ⟨⟨y.1, hy⟩, hxy, rfl⟩),
        fun h ↦ h.elim (fun hyB ↦ Or.inr (Or.inl ⟨hxCD, hyB⟩)) fun ⟨w, hw, heq⟩ ↦
          have hwy : w.1 = y.1 := congrArg Subtype.val heq
          Or.inr (Or.inr ⟨hxCD, hwy ▸ w.2, (Subtype.ext hwy : w = ⟨y.1, hwy ▸ w.2⟩) ▸ hw⟩)⟩
    rw [← H'.card_neighborFinset_eq_degree, hnei_eq, card_union_of_disjoint hdisjN,
      card_filter_coe_eq (subset_union_left.trans subset_union_left), card_map,
      H_CD.card_neighborFinset_eq_degree, hH_CD_deg]
  have hH'_max : H'.maxDegree ≤ #A - 1 :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ by
      rcases mem_union.mp (mem_coe.mp x.2) with hxBC | hxD
      · rcases mem_union.mp hxBC with hxB | hxC
        · rw [hH'_degB x hxB]; omega
        · rw [hH'_degCD x (mem_union_left _ hxC)]
          have := hf_C_le ⟨x.1, mem_union_left _ hxC⟩ (mem_filter.mpr ⟨mem_univ _, hxC⟩); omega
      · rw [hH'_degCD x (mem_union_right _ hxD)]
        have := hf_D_eq ⟨x.1, mem_union_right _ hxD⟩ (mem_filter.mpr ⟨mem_univ _, hxD⟩); omega
  have hH'_edges : #H'.edgeFinset = #A * #D + #B * #C - #D := by
    let XCD : Finset (X : Set V) := (univ : Finset (CD : Set V)).map fCD
    have hdisj_X : Disjoint XB XCD := disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨u, _, hu⟩ := mem_map.mp h2; disjoint_left.mp hdisjBCD (mem_filter.mp h1).2 (hu ▸ u.2)
    have hunion_X : XB ∪ XCD = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, mem_map, XB, XCD]
      exact (mem_union.mp (mem_coe.mp x.2)).elim (fun hxBC ↦ (mem_union.mp hxBC).elim Or.inl
        fun hc ↦ Or.inr ⟨⟨x.1, mem_union_left _ hc⟩, rfl⟩)
        fun hxD ↦ Or.inr ⟨⟨x.1, mem_union_right _ hxD⟩, rfl⟩
    have hsum_CD : ∑ x ∈ XCD, H'.degree x = (#C + #D) * #B + (N + N) := by
      rw [sum_map, sum_congr rfl fun u _ ↦ hH'_degCD (fCD u) u.2, sum_add_distrib, sum_const,
        smul_eq_mul, card_univ, (by simp : Fintype.card ↥(CD : Set V) = #CD),
        card_union_of_disjoint hCD,
        show (∑ u ∈ (univ : Finset ↥(CD : Set V)), f ⟨(fCD u).1, u.2⟩) = ∑ u ∈ univ, f u from rfl,
        ← hCD_un', sum_union hCD_disj', hf_sumC, hf_sumD]
    have hsum := H'.sum_degrees_eq_twice_card_edges
    rw [← hunion_X, sum_union hdisj_X, sum_congr rfl fun x hx ↦ hH'_degB x (mem_filter.mp hx).2,
      sum_const, smul_eq_mul, card_filter_coe_eq (subset_union_left.trans subset_union_left),
      hsum_CD] at hsum
    have h2e : #B * (#C + #D) + ((#C + #D) * #B + (N + N)) = 2 * (#A * #D + #B * #C - #D) := by
      dsimp only [N]; rw [Nat.sub_sub]
      zify [hba1, (Nat.le_mul_of_pos_left _ (by omega) : #D ≤ #A * #D).trans le_self_add]; ring
    omega
  have hmul := mul_card_edgeFinset_le_mul_maxEdgeDisjointTriangles G
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hAB.symm, hAC.symm⟩, hAD.symm⟩)
    (by rw [← hunion]; ext v; simp only [mem_union]; tauto)
    (fun u hu v hv ↦ (mem_union.mp hu).elim (fun hBC' ↦ (mem_union.mp hBC').elim
      (fun huB ↦ (hadjAB v hv u huB).symm) (fun huC ↦ (hadjAC v hv u huC).symm))
      (fun huD ↦ (hadjAD v hv u huD).symm))
    H' hH'_le ((chromaticIndex_le_maxDegree_add_one H').trans (by omega)) le_rfl
  rw [hH'_edges] at hmul; exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma case2_tuza_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C D : Finset V}
    (hpart : IsCompleteFourPartitePartition G A B C D) (hdc : #D ≤ #C) (hcb : #C ≤ #B)
    (hba : #B ≤ #A) (ha_le_bc : #A ≤ #B + #C) (hcase1 : #A ≤ #C + #D) (h2db : #B < 2 * #D)
    (htau : G.minTriangleHitting ≤ #A * #D + #B * #C) (hcard5 : 5 ≤ #A + #B + #C + #D) :
    2 * G.minTriangleHitting ≤ 3 * G.maxEdgeDisjointTriangles := by
  have ⟨hd_pos, hc_pos, hb_pos, ha_pos⟩ : 1 ≤ #D ∧ 1 ≤ #C ∧ 1 ≤ #B ∧ 1 ≤ #A := by omega
  have htauz : (G.minTriangleHitting : ℤ) ≤ #A * #D + #B * #C := by exact_mod_cast htau
  have h16z : (#A : ℤ) * (#B * #C + #B * #D + #C * #D) ≤
      ((#B : ℤ) + #C + 1) * G.maxEdgeDisjointTriangles := by
    exact_mod_cast mul_card_le_add_one_mul_maxEdgeDisjointTriangles G hpart hdc hcb (by omega)
  by_cases hba1 : #B + 1 ≤ #A
  · have h2tau := mul_le_mul_of_nonneg_left htauz (by positivity : (0 : ℤ) ≤ 2 * (#B + #C + 1))
    have hnn : 0 ≤ 2 * (#A : ℤ) * (3 * #B * #C + 3 * #B * #D + 3 * #C * #D) -
        4 * ((#B : ℤ) + #C + 1) * (#A * #D + #B * #C) := by
      rw [show 2 * (#A : ℤ) * (3 * #B * #C + 3 * #B * #D + 3 * #C * #D) -
          4 * ((#B : ℤ) + #C + 1) * (#A * #D + #B * #C) =
          2 * (#A - #B - 1) * (3 * #B * #C + #D * (#B + #C - 2)) +
          (#B + 1) * (2 * #D - #B - 1) * (#B + #C - 2) + #B ^ 2 * (#B - #C) +
          4 * #B * #C * (#B - #C) + 3 * #B * (#C - 1) + (#B - 1) * #C + 2 * (#C - 1) by ring]
      have ⟨h1, h2, h3, h4, h5, h6⟩ : (0 : ℤ) ≤ #A - #B - 1 ∧ (0 : ℤ) ≤ 2 * #D - #B - 1 ∧
          (0 : ℤ) ≤ #B - #C ∧ (0 : ℤ) ≤ #B + #C - 2 ∧ (0 : ℤ) ≤ #C - 1 ∧ (0 : ℤ) ≤ #B - 1 :=
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩; positivity
    have := nonneg_of_mul_nonneg_right (by linarith only [h16z, h2tau, hnn] : (0 : ℤ) ≤
      2 * ((#B : ℤ) + #C + 1) * (3 * (G.maxEdgeDisjointTriangles : ℤ) -
        2 * G.minTriangleHitting)) (by positivity); omega
  · have hab_eq : #A = #B := by omega
    by_cases h53 : 3 * (#C + #D) ≤ 5 * #B
    · have h17 :=
        four_mul_add_sq_sub_one_le_four_mul_maxEdgeDisjointTriangles G hpart hdc hcb hba hcase1
      zify [show 1 ≤ 4 * #A * #B + (#C + #D - #A) ^ 2 by nlinarith only [hb_pos, ha_pos], hcase1]
        at h17
      rw [hab_eq] at h17 htauz
      have hnn : 0 ≤ 3 * (4 * (#B : ℤ) * #B + ((#C : ℤ) + #D - #B) ^ 2 - 1) -
          8 * (#B * (#C + #D)) + 3 := by
        rw [show 3 * (4 * (#B : ℤ) * #B + ((#C : ℤ) + #D - #B) ^ 2 - 1) -
            8 * (#B * (#C + #D)) + 3 = (5 * #B - 3 * (#C + #D)) * (3 * #B - (#C + #D)) by ring]
        exact mul_nonneg (by omega) (by omega)
      have : (-3 : ℤ) ≤ 4 * (3 * (G.maxEdgeDisjointTriangles : ℤ) -
          2 * G.minTriangleHitting) := (by linarith only [h17, htauz, hnn]); omega
    · have h53' : 5 * #B + 1 ≤ 3 * (#C + #D) := by omega
      by_cases hcb1 : #C + 1 ≤ #B
      · have hb7 : 7 ≤ #B := by omega
        rw [hab_eq] at h16z htauz
        have hmul_tau := mul_le_mul_of_nonneg_left (by linarith only [htauz] :
          (G.minTriangleHitting : ℤ) ≤ #B * (#C + #D))
          (by positivity : (0 : ℤ) ≤ 2 * (#B + #C + 1))
        have hpos : 0 < 3 * (3 * (#B : ℤ) * (#B * #C + #B * #D + #C * #D) -
            2 * ((#B : ℤ) + #C + 1) * (#B * (#C + #D))) := by
          rw [show 3 * (3 * (#B : ℤ) * (#B * #C + #B * #D + #C * #D) -
              2 * ((#B : ℤ) + #C + 1) * (#B * (#C + #D))) = (#B ^ 2 * (5 * #B - 4 * #C - 10)) +
              #B * ((3 * #C + 3 * #D - 5 * #B) * (#B + #C - 2) + 9 * #C * (#B - #C)) by ring]
          have ⟨g1, g2, g3, g4, g5⟩ : (0 : ℤ) < 5 * #B - 4 * #C - 10 ∧
              (0 : ℤ) ≤ 3 * #C + 3 * #D - 5 * #B ∧ (0 : ℤ) ≤ #B + #C - 2 ∧
              (0 : ℤ) ≤ #B - #C ∧ (0 : ℤ) < #B :=
            ⟨by omega, by omega, by omega, by omega, by omega⟩; positivity
        have := pos_of_mul_pos_right (by linarith only [h16z, hmul_tau, hpos] : (0 : ℤ) <
          3 * ((#B : ℤ) + #C + 1) * (3 * (G.maxEdgeDisjointTriangles : ℤ) -
            2 * G.minTriangleHitting)) (by positivity); omega
      · have hbc_eq : #B = #C := by omega
        by_cases hcd_eq : #C = #D
        · have ⟨ha_eq, hb_eq⟩ : #A = #D ∧ #B = #D := by omega
          rcases Nat.lt_trichotomy #D 3 with hd_lt3 | hd3 | hd_gt3
          · have := maxEdgeDisjointTriangles_ge_eight_of_two_two_two_two G hpart
              (by omega) (by omega) (by omega) (by omega)
            have := htau.trans_eq (by rw [ha_eq, hb_eq, hcd_eq, (by omega : #D = 2)]); omega
          · rw [ha_eq, hb_eq, hcd_eq, hd3] at h16z htauz; omega
          · rw [ha_eq, hb_eq, hcd_eq] at h16z htauz
            have h16d : 3 * (#D : ℤ) ^ 3 ≤ (2 * #D + 1) * G.maxEdgeDisjointTriangles := by
              rw [show 3 * (#D : ℤ) ^ 3 = #D * (#D * #D + #D * #D + #D * #D) by ring,
                show (2 * (#D : ℤ) + 1) = #D + #D + 1 by ring]; exact h16z
            have htau2d : (G.minTriangleHitting : ℤ) ≤ 2 * #D ^ 2 := by
              linarith only [htauz, show (#D : ℤ) * #D + #D * #D = 2 * #D ^ 2 by ring]
            have htau_mul := mul_le_mul_of_nonneg_left htau2d
              (by positivity : (0 : ℤ) ≤ 2 * (2 * #D + 1))
            have hnn : (0 : ℤ) ≤ 9 * (#D : ℤ) ^ 3 - 4 * #D ^ 2 * (2 * #D + 1) := by
              rw [show 9 * (#D : ℤ) ^ 3 - 4 * #D ^ 2 * (2 * #D + 1) = #D ^ 2 * (#D - 4) by ring]
              exact mul_nonneg (by positivity) (by omega)
            have := nonneg_of_mul_nonneg_right (by linarith only [h16d, htau_mul, hnn] :
              (0 : ℤ) ≤ (2 * (#D : ℤ) + 1) * (3 * (G.maxEdgeDisjointTriangles : ℤ) -
                2 * G.minTriangleHitting)) (by positivity); omega
        · have h19 :=
            mul_card_le_add_mul_maxEdgeDisjointTriangles_of_ne G hpart hdc hcb (by omega) hcd_eq
          rw [← hbc_eq, ← hab_eq] at h19
          have hnu2 : #A ^ 2 + 2 * (#A * #D) ≤ 2 * G.maxEdgeDisjointTriangles :=
            Nat.le_of_mul_le_mul_left (by linarith only [h19] :
              #A * (#A ^ 2 + 2 * (#A * #D)) ≤ #A * (2 * G.maxEdgeDisjointTriangles)) ha_pos
          have htau2 : G.minTriangleHitting ≤ #A * #D + #A ^ 2 :=
            htau.trans_eq (by rw [← hbc_eq, ← hab_eq]; ring)
          nlinarith only [(by omega : #A + 1 ≤ 2 * #D), hnu2, htau2]

/-- **Theorem 15** (`\label{theorem:tuza-4-partite-complete}`, `4partite.tex`, 28–262):
every complete `4`-partite graph `G` on `≥ 5` vertices satisfies `2 * τ ≤ 3 * ν`. -/
theorem complete_four_partite_tuza_three_halves
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart0 : IsCompleteFourPartitePartition G A B C D)
    (hcard : 5 ≤ Fintype.card V) :
    2 * G.minTriangleHitting ≤ 3 * G.maxEdgeDisjointTriangles := by classical
  obtain ⟨A', B', C', D', hpart, hdc, hcb, hba⟩ := hpart0.exists_sorted
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD, _, _, hB, hC, hD,
    hadjAB, hadjAC, hadjAD, hadjBC, hadjBD, hadjCD⟩ := isIndepSet_of_disjoint_part hpart
  have hsum_card : #A' + #B' + #C' + #D' = Fintype.card V :=
    (isCompleteFourPartitePartition_iff.mp hpart).1.card_sum_eq
  by_cases hbig : #B' + #C' + 1 ≤ #A'
  · have hnu := Nat.le_of_mul_le_mul_left (packing_three_parts_of_chi G hpart
      ((chromaticIndex_le_maxDegree_add_one _).trans ((Nat.add_le_add_right
        (maxDegree_induce_three_parts_le G hB hC hD hdc hcb) 1).trans hbig)) le_rfl) (by omega)
    have := minTriangleHitting_le_three_pairs_of_isCompleteFourPartitePartition G hpart; omega
  have ha_le_bc : #A' ≤ #B' + #C' := by omega
  have htau := minTriangleHitting_le_mul_add_mul_of_isCompleteFourPartitePartition G hpart
  by_cases hcase1 : #C' + #D' < #A'
  · by_cases hba1 : #B' + 1 ≤ #A'
    · rcases Nat.eq_zero_or_pos #D' with hd0 | hd_pos
      · obtain ⟨F, hF_fam, hF_mul, _⟩ := exists_mapped_packing_bipartite_sub_join G hAB hAC hBC
          hadjAB hadjAC hadjBC (M := #A') hba (hcb.trans hba) le_rfl
        have := (Nat.le_of_mul_le_mul_left hF_mul (by omega)).trans
          hF_fam.card_le_maxEdgeDisjointTriangles
        rw [hd0, mul_zero, zero_add] at htau; omega
      · have hnu := case1_oreRyser_packing G hpart (by omega) hdc hcb hba1 ha_le_bc hcase1
        have hbc_ge : #D' ≤ #B' * #C' := by nlinarith only [hdc, hcb, (by omega : 0 < #C')]
        have had3 : 3 * #D' ≤ #A' * #D' := Nat.mul_le_mul_right #D' (by omega); omega
    · have hab_eq : #A' = #B' := by omega
      obtain ⟨F, hF_fam, hF_mul, _⟩ := exists_mapped_packing_bipartite_sub_join G hAB
        (disjoint_union_right.mpr ⟨hAC, hAD⟩) (disjoint_union_right.mpr ⟨hBC, hBD⟩) hadjAB
        (fun a ha x hx ↦ (mem_union.mp hx).elim (hadjAC a ha x) (hadjAD a ha x))
        (fun b hb x hx ↦ (mem_union.mp hx).elim (hadjBC b hb x) (hadjBD b hb x))
        (M := #A') hba (by rw [card_union_of_disjoint hCD]; omega) le_rfl
      have hnu := (Nat.le_of_mul_le_mul_left (card_union_of_disjoint hCD ▸ hF_mul)
        (by omega)).trans hF_fam.card_le_maxEdgeDisjointTriangles
      rw [hab_eq, ← Nat.mul_add, add_comm #D' #C'] at htau; omega
  · rw [not_lt] at hcase1
    by_cases h2db : 2 * #D' ≤ #B'
    · have hnu' : #A' * #B' ≤ G.maxEdgeDisjointTriangles := le_trans (Nat.le_add_right _ _)
        (card_mul_add_halving_le_maxEdgeDisjointTriangles G hpart hdc hcb hba hcase1)
      nlinarith only [hnu', htau, h2db, hcb, hba]
    · exact case2_tuza_bound G hpart hdc hcb hba ha_le_bc hcase1 (not_le.mp h2db) htau (by omega)

/-- Real-valued form of Theorem 15 (`4partite.tex`, line 29). -/
theorem complete_four_partite_tuza_three_halves_real
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C D : Finset V} (hpart : IsCompleteFourPartitePartition G A B C D)
    (hcard : 5 ≤ Fintype.card V) :
    (G.minTriangleHitting : ℝ) ≤ (3 / 2 : ℝ) * (G.maxEdgeDisjointTriangles : ℝ) := by
  linarith [show (2 : ℝ) * G.minTriangleHitting ≤ 3 * G.maxEdgeDisjointTriangles by
    exact_mod_cast complete_four_partite_tuza_three_halves G hpart hcard]

/-- Partition-free form of Theorem 15 for `IsCompleteKLGraph G 0 4`. -/
theorem complete_four_partite_tuza_three_halves_of_isCompleteKLGraph
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsCompleteKLGraph G 0 4) (hcard : 5 ≤ Fintype.card V) :
    2 * G.minTriangleHitting ≤ 3 * G.maxEdgeDisjointTriangles := by
  obtain ⟨X, hX⟩ := isCompleteKLGraph_iff.mp hG
  have hpart : IsCompleteFourPartitePartition G (X 0) (X 1) (X 2) (X 3) := by
    rw [isCompleteFourPartitePartition_def]; convert hX using 1; ext i; fin_cases i <;> rfl
  exact complete_four_partite_tuza_three_halves G hpart hcard

/-- Part-assignment map (`0..3`) for `K_{2,1,1,1}` on `Fin 5`. -/
def part2111 : Fin 5 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3

/-- The complete `4`-partite graph `K_{2,1,1,1}` on `5` vertices (`4partite.tex`, line 260). -/
def completeFourPartiteK2111 : SimpleGraph (Fin 5) :=
  SimpleGraph.comap part2111 (⊤ : SimpleGraph (Fin 4))

/-- Definitional expansion of `completeFourPartiteK2111`. -/
theorem completeFourPartiteK2111_def :
    completeFourPartiteK2111 = SimpleGraph.comap part2111 (⊤ : SimpleGraph (Fin 4)) := by
  unfold completeFourPartiteK2111; rfl

/-- Adjacency characterization for `completeFourPartiteK2111`. -/
@[simp, grind =]
theorem completeFourPartiteK2111_adj_iff (u v : Fin 5) :
    completeFourPartiteK2111.Adj u v ↔ part2111 u ≠ part2111 v := Iff.rfl

instance instDecidableRelAdjCompleteFourPartiteK2111 :
    DecidableRel completeFourPartiteK2111.Adj :=
  fun u v ↦ decidable_of_iff (part2111 u ≠ part2111 v) (completeFourPartiteK2111_adj_iff u v).symm

/-- `completeFourPartiteK2111` has complete `4`-partite partition `({0, 1}, {2}, {3}, {4})`. -/
theorem completeFourPartiteK2111_isCompleteFourPartitePartition :
    IsCompleteFourPartitePartition completeFourPartiteK2111 {0, 1} {2} {3} {4} := by
  rw [isCompleteFourPartitePartition_iff, isFourPartitePartition_iff]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun x _ y _ _ _ ↦ ?_, fun x _ y _ _ _ ↦ ?_, fun x _ y _ _ _ ↦ ?_, fun x _ y _ _ _ ↦ ?_⟩,
    fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_,
    fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩ <;>
  · simp only [completeFourPartiteK2111_adj_iff] at *; revert x y; decide

/-- `completeFourPartiteK2111` has `maxEdgeDisjointTriangles = 2`. -/
theorem completeFourPartiteK2111_maxEdgeDisjointTriangles_eq :
    completeFourPartiteK2111.maxEdgeDisjointTriangles = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP, hcard⟩ :=
      SimpleGraph.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
        completeFourPartiteK2111
    rw [← hcard]; let B : Finset (Fin 5) := {2, 3, 4}; have hB_card : #B = 3 := by decide
    have hB_ge2 : ∀ t ∈ P, 2 ≤ #(t ∩ B) := fun t ht ↦ by
      have hcl := hP.isNClique ht
      have h01 : #(t ∩ {0, 1}) ≤ 1 := card_le_one.mpr fun a ha b hb ↦ by_contra fun hne ↦ by
        simp only [mem_inter, mem_insert, mem_singleton] at ha hb
        exact (completeFourPartiteK2111_adj_iff a b).mp (hcl.isClique ha.1 hb.1 hne)
          (by rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl <;> simp_all [part2111])
      have hdisj : Disjoint (t ∩ {0, 1}) (t ∩ B) := (by decide :
        Disjoint ({0, 1} : Finset (Fin 5)) B).mono inter_subset_right inter_subset_right
      have ht3 := hcl.card_eq; rw [show t = (t ∩ {0, 1}) ∪ (t ∩ B) by
        ext x; fin_cases x <;> simp [B], card_union_of_disjoint hdisj] at ht3; omega
    by_cases h234 : ∃ t ∈ P, 0 ∉ t ∧ 1 ∉ t
    · rcases h234 with ⟨t, htP, h0t, h1t⟩
      have htB : t = B := eq_of_subset_of_card_le (fun y hy ↦ by fin_cases y <;> simp_all [B])
        (by rw [(hP.isNClique htP).card_eq, hB_card])
      have hsubP : P ⊆ {t} := fun s hs ↦ by_contra fun hne ↦ by
        have := hP.card_inter_le_one hs htP (mem_singleton.not.mp hne)
        have := (hB_ge2 s hs).trans (card_le_card (inter_subset_inter Subset.rfl htB.symm.subset))
        omega
      exact ((card_le_card hsubP).trans_eq (card_singleton t)).trans (by norm_num)
    · push Not at h234
      have hpk : ∀ v : Fin 5, v ∉ B → #(P.filter (v ∈ ·)) ≤ 1 := fun v hvB ↦
        card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ by_contra fun hne ↦ by
          rw [mem_filter] at ht₁ ht₂
          have hU : #((t₁ ∩ B) ∪ (t₂ ∩ B)) ≤ 3 :=
            (card_le_card (union_subset inter_subset_right inter_subset_right)).trans_eq hB_card
          have hI := card_union_add_card_inter (t₁ ∩ B) (t₂ ∩ B)
          have := hB_ge2 t₁ ht₁.1; have := hB_ge2 t₂ ht₂.1
          obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #((t₁ ∩ B) ∩ (t₂ ∩ B)))
          simp only [mem_inter] at hx
          have h2le : 2 ≤ #(t₁ ∩ t₂) := (card_pair (show v ≠ x from fun h ↦
            hvB (h ▸ hx.1.2))).symm.trans_le
            (card_le_card (by simp [insert_subset_iff, ht₁.2, ht₂.2, hx.1.1, hx.2.1]))
          have := hP.card_inter_le_one ht₁.1 ht₂.1 hne; omega
      have hsub : P ⊆ P.filter (0 ∈ ·) ∪ P.filter (1 ∈ ·) := fun t ht ↦
        if h0 : 0 ∈ t then mem_union_left _ (mem_filter.mpr ⟨ht, h0⟩)
        else mem_union_right _ (mem_filter.mpr ⟨ht, h234 t ht h0⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (add_le_add (hpk 0 (by decide)) (hpk 1 (by decide))))
  · let P : Finset (Finset (Fin 5)) := {{0, 2, 3}, {1, 2, 4}}
    have hP_fam : completeFourPartiteK2111.IsEdgeDisjointTriangleFamily P :=
      SimpleGraph.isEdgeDisjointTriangleFamily_def.mpr ⟨fun _ ht ↦ (mem_insert.mp ht).elim
        (fun h ↦ by subst h; simp [SimpleGraph.is3Clique_triple_iff, part2111])
        (fun h ↦ by rw [mem_singleton.mp h]; simp [SimpleGraph.is3Clique_triple_iff, part2111]),
        by decide⟩
    exact (by decide : 2 = #P) ▸ hP_fam.card_le_maxEdgeDisjointTriangles

/-- `completeFourPartiteK2111` has `minTriangleHitting = 3`. -/
theorem completeFourPartiteK2111_minTriangleHitting_eq :
    completeFourPartiteK2111.minTriangleHitting = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using minTriangleHitting_le_three_pairs_of_isCompleteFourPartitePartition
      completeFourPartiteK2111 completeFourPartiteK2111_isCompleteFourPartitePartition
  · obtain ⟨E, hE_hit, hE_card⟩ :=
      completeFourPartiteK2111.exists_isTriangleHitting_card_eq_minTriangleHitting
    rw [← hE_card]
    have hhit : ∀ a b c : Fin 5, part2111 a ≠ part2111 b ∧ part2111 a ≠ part2111 c ∧
        part2111 b ≠ part2111 c → (E ∩ {s(a, b), s(a, c), s(b, c)}).Nonempty := by
      rintro a b c ⟨hab, hac, hbc⟩; by_contra hnone; rw [not_nonempty_iff_eq_empty] at hnone
      refine hE_hit.cliqueFree_deleteEdges {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ?_)
      refine ⟨?_, ?_, ?_⟩ <;> exact SimpleGraph.deleteEdges_adj.mpr
        ⟨(completeFourPartiteK2111_adj_iff _ _).mpr (by assumption), fun hE ↦
          eq_empty_iff_forall_notMem.mp hnone _ (mem_inter.mpr ⟨hE, by simp⟩)⟩
    have h3 : ∀ e ∈ E, ∀ S₂ S₃ : Finset (Sym2 (Fin 5)), e ∉ S₂ → e ∉ S₃ → Disjoint S₂ S₃ →
        (E ∩ S₂).Nonempty → (E ∩ S₃).Nonempty → 3 ≤ #E := by
      rintro e he S₂ S₃ he2 he3 h23 ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨hxE, hx2⟩ := mem_inter.mp hx; obtain ⟨hyE, hy3⟩ := mem_inter.mp hy
      have hn : e ≠ x ∧ e ≠ y ∧ x ≠ y := ⟨fun h ↦ he2 (h ▸ hx2), fun h ↦ he3 (h ▸ hy3),
        fun h ↦ disjoint_left.mp h23 hx2 (h ▸ hy3)⟩
      exact (by rw [card_insert_of_notMem (by simp [hn.1, hn.2.1]), card_pair hn.2.2] :
        3 = #{e, x, y}) ▸ card_le_card (by simp [insert_subset_iff, he, hxE, hyE])
    obtain ⟨e, he⟩ := hhit 2 3 4 (by decide)
    rcases mem_inter.mp he with ⟨heE, heS⟩; simp only [mem_insert, mem_singleton] at heS
    rcases heS with rfl | rfl | rfl
    · exact h3 s(2, 3) heE {s(0, 2), s(0, 4), s(2, 4)} {s(1, 3), s(1, 4), s(3, 4)}
        (by decide) (by decide) (by decide) (hhit 0 2 4 (by decide)) (hhit 1 3 4 (by decide))
    · exact h3 s(2, 4) heE {s(0, 2), s(0, 3), s(2, 3)} {s(1, 3), s(1, 4), s(3, 4)}
        (by decide) (by decide) (by decide) (hhit 0 2 3 (by decide)) (hhit 1 3 4 (by decide))
    · exact h3 s(3, 4) heE {s(0, 2), s(0, 3), s(2, 3)} {s(1, 2), s(1, 4), s(2, 4)}
        (by decide) (by decide) (by decide) (hhit 0 2 3 (by decide)) (hhit 1 2 4 (by decide))

/-- **Tightness on `n = 5`** (`4partite.tex`, 260): `K_{2,1,1,1}` achieves `2 * τ = 3 * ν`. -/
theorem completeFourPartiteK2111_tight :
    2 * completeFourPartiteK2111.minTriangleHitting =
      3 * completeFourPartiteK2111.maxEdgeDisjointTriangles ∧
      (completeFourPartiteK2111.minTriangleHitting : ℝ) =
        (3 / 2 : ℝ) * (completeFourPartiteK2111.maxEdgeDisjointTriangles : ℝ) := by
  rw [completeFourPartiteK2111_minTriangleHitting_eq,
    completeFourPartiteK2111_maxEdgeDisjointTriangles_eq]; norm_num

end MainTheorem

end Papers.arxiv_2405_11409
