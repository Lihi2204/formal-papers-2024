module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2407_03121.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Perm
import Papers.arxiv_2407_03121.CycleCliques
import Papers.arxiv_2407_03121.GeneralGraphsLowerCases
import Papers.arxiv_2407_03121.HypergraphGirth
import Papers.arxiv_2407_03121.RandomOrientations

/-!
# General-Graph Erdős–Rogers Lower Bound (Theorem 3, Part 2)

This module completes the proof of the second part of Theorem 3 in Section 4
of Dhruv Mubayi and Jacques Verstraëte, *Erdős-Rogers functions for arbitrary pairs of graphs*
(`arXiv:2407.03121v1`, lines 394–446):

1. **`2`-connected non-complete case (`main.tex` lines 397–446)**:
   - Given a `2`-vertex-connected non-complete graph `G` on `r + 1` vertices (`r ≥ 2`), choose
     nonadjacent `v ≠ w` in `G`, form the twin-clone extension `G⁺ = cloneGraph G v w`,
     `G* = G⁺ - {w}`, and `G** = G* - {v}`, and take `F := orientGraph Fstar Gstar π₀` from
     `exists_orientGraph_sEdge_property`.
   - For every `G`-free graph `H` on `Fin n`, bound the number of `t`-vertex copies of `F` in `H`
     by `T * n.choose b` (Eq. (5), `card_copyHypergraph_le`) using pigeonhole on `b`-subsets,
     the Erdős–Rado sunflower lemma (`exists_isSunflowerWithCore_of_card_lt`), property
     Eq. (4), and the twin-clone gluing lemma (`copy_cloneGraph_of_two_extensions`).
   - Apply Spencer's hypergraph independent-set theorem
     (`exists_isStrongIndep_card_ge_max_avgDegree`) to extract an `F`-free induced subgraph of size
     `Ω(n ^ (1 - ε))` (`exists_rpow_le_erdosRogers_of_isVertexConnected_two_of_ne_top`).
2. **Full Theorem 3, Part 2**:
   - Combine the acyclic case, the non-`2`-connected case, and the `2`-connected non-complete case
     into `exists_rpow_le_erdosRogers_of_ne_top`: for every finite non-complete graph `G ≠ ⊤` and
     every `ε > 0`, there exist `t > 0` and a `G`-free graph `F` on `Fin t` with
     `f_{F, G}(n) = Ω(n ^ (1 - ε))`.

## Main declarations

- `exists_rpow_le_erdosRogers_of_isVertexConnected_two_of_ne_top`
- `exists_rpow_le_erdosRogers_of_ne_top`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 4):
  - Theorem 3 (lines 153–156) and proof of Part 2 (lines 394–446, including Eq. (5) at line 436):
    `exists_rpow_le_erdosRogers_of_isVertexConnected_two_of_ne_top`,
    `exists_rpow_le_erdosRogers_of_ne_top`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_03121

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

section TwoConnectedLower

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  have h1 : Fintype.card {x : α // x ∉ ({a} : Finset α)} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  simp

private lemma exists_sEdge_extension_of_orient {r t : ℕ} {W : Type*}
    {G : SimpleGraph W} {v w : W} (hne : v ≠ w)
    (Fstar : UniformHypergraph r (Fin t)) (π₀ : Orient Fstar {x : W // x ≠ w})
    {S : Finset (Fin t)} {e : Fstar.edges}
    (hdiff : #(e.1 \ S) = 1) (hnotS : (π₀ e ⟨v, hne⟩).1 ∉ S) :
    let Wstar := {x : W // x ≠ w}
    let vstar : Wstar := ⟨v, hne⟩
    let Wstarstar := {y : Wstar // y ≠ vstar}
    let Gstar := (cloneGraph G v w).induce {x : W | x ≠ w}
    let Gstarstar := Gstar.induce {y : Wstar | y ≠ vstar}
    let u₀ : Fin t := (π₀ e vstar).1
    let e' : Finset (Fin t) := e.1 ∩ S;
    #e' = r - 1 ∧ e' ⊆ S ∧ u₀ ∉ S ∧
      ∃ φ : Wstarstar ≃ e',
        (∀ y₁ y₂ : Wstarstar,
          Gstarstar.Adj y₁ y₂ →
            (orientGraph Fstar Gstar π₀).Adj (φ y₁).1 (φ y₂).1) ∧
        (∀ y : Wstarstar,
          Gstar.Adj (⟨v, hne⟩ : {x : W | x ≠ w}) y.1 →
            (orientGraph Fstar Gstar π₀).Adj u₀ (φ y).1) := by
  classical
  intro Wstar vstar Wstarstar Gstar Gstarstar u₀ e'
  have hsum_card := card_sdiff_add_card_inter e.1 S
  have he_card : #e.1 = r := Fstar.edge_card e.1 e.2
  have he'_card : #e' = r - 1 := by dsimp [e']; omega
  have hu₀_mem_diff : u₀ ∈ e.1 \ S := mem_sdiff.mpr ⟨(π₀ e vstar).2, hnotS⟩
  have hdiff_eq : e.1 \ S = {u₀} := by
    obtain ⟨x₀, hx₀⟩ := card_eq_one.mp hdiff
    have hx₀_eq : u₀ = x₀ := mem_singleton.mp (hx₀ ▸ hu₀_mem_diff)
    rw [hx₀, hx₀_eq]
  have hmap_mem : ∀ y : Wstarstar, (π₀ e y.1).1 ∈ e' := by
    intro y
    refine mem_inter.mpr ⟨(π₀ e y.1).2, ?_⟩
    by_contra hnot
    have hmem_diff : (π₀ e y.1).1 ∈ e.1 \ S := mem_sdiff.mpr ⟨(π₀ e y.1).2, hnot⟩
    rw [hdiff_eq, mem_singleton] at hmem_diff
    have hsub : π₀ e y.1 = π₀ e vstar := Subtype.ext hmem_diff
    exact y.2 ((π₀ e).injective hsub)
  have hinv_ne : ∀ x : e', (π₀ e).symm ⟨x.1, (mem_inter.mp x.2).1⟩ ≠ vstar := by
    intro x hEq
    have hEq' : (⟨x.1, (mem_inter.mp x.2).1⟩ : e.1) = π₀ e vstar :=
      (Equiv.symm_apply_eq (π₀ e)).mp hEq
    have hx_eq : x.1 = u₀ := congrArg Subtype.val hEq'
    have hx_in_S : x.1 ∈ S := (mem_inter.mp x.2).2
    rw [hx_eq] at hx_in_S
    exact hnotS hx_in_S
  let φ : Wstarstar ≃ e' :=
    { toFun := fun y ↦ ⟨(π₀ e y.1).1, hmap_mem y⟩
      invFun := fun x ↦ ⟨(π₀ e).symm ⟨x.1, (mem_inter.mp x.2).1⟩, hinv_ne x⟩
      left_inv := fun y ↦ by
        ext
        simp
      right_inv := fun x ↦ by
        ext
        simp }
  refine ⟨he'_card, inter_subset_right, hnotS, φ, ?_, ?_⟩
  · intro y₁ y₂ hadj
    rw [orientGraph_adj]
    refine ⟨e, (mem_inter.mp (φ y₁).2).1, (mem_inter.mp (φ y₂).2).1, ?_⟩
    have h1 : (π₀ e).symm ⟨(φ y₁).1, (mem_inter.mp (φ y₁).2).1⟩ = y₁.1 := by
      apply (π₀ e).injective
      ext
      simp [φ]
    have h2 : (π₀ e).symm ⟨(φ y₂).1, (mem_inter.mp (φ y₂).2).1⟩ = y₂.1 := by
      apply (π₀ e).injective
      ext
      simp [φ]
    rw [h1, h2]
    exact hadj
  · intro y hadj
    rw [orientGraph_adj]
    refine ⟨e, (π₀ e vstar).2, (mem_inter.mp (φ y).2).1, ?_⟩
    have h1 : (π₀ e).symm ⟨u₀, (π₀ e vstar).2⟩ = vstar := by
      apply (π₀ e).injective
      ext
      simp [u₀]
    have h2 : (π₀ e).symm ⟨(φ y).1, (mem_inter.mp (φ y).2).1⟩ = y.1 := by
      apply (π₀ e).injective
      ext
      simp [φ]
    rw [h1, h2]
    exact hadj

/-- **Copy bound (Eq. (5), `main.tex` lines 433–446)**: for a `G`-free graph `H` on `Fin n`,
the `t`-uniform copy hypergraph `ℋ` of `F := orientGraph Fstar Gstar π₀` in `H` has at most
`T * n.choose b` edges, where `R = r! + 1` and `T = t! * (R * (t - 1).choose (r - 1) - 1) ^ t`. -/
private theorem card_copyHypergraph_le {r t b n : ℕ} (hr : 2 ≤ r) (hrt : r ≤ t)
    (hbt : b ≤ t - 1)
    {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hW : Fintype.card W = r + 1)
    {v w : W} (hne : v ≠ w) (hnadj : ¬ G.Adj v w)
    (Fstar : UniformHypergraph r (Fin t)) (π₀ : Orient Fstar {x : W // x ≠ w})
    (hspec : ∀ S : Finset (Fin t), b ≤ #S → #S ≤ t - 1 →
      ∃ e : Fstar.edges, #(e.1 \ S) = 1 ∧ (π₀ e ⟨v, hne⟩).1 ∉ S)
    {H : SimpleGraph (Fin n)} (hH : G.Free H)
    [DecidablePred (fun U : Finset (Fin n) ↦
      orientGraph Fstar ((cloneGraph G v w).induce {x : W | x ≠ w}) π₀ ⊑
        H.induce (U : Set (Fin n)))] :
    let Gstar := (cloneGraph G v w).induce {x : W | x ≠ w}
    let F := orientGraph Fstar Gstar π₀
    let R := r.factorial + 1
    let T := t.factorial * (R * (t - 1).choose (r - 1) - 1) ^ t
    Finset.card (((univ : Finset (Fin n)).powersetCard t).filter
      (fun U : Finset (Fin n) ↦ F ⊑ H.induce (U : Set (Fin n)))) ≤
      T * n.choose b := by
  classical
  intro Gstar F R T
  let edgesH : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard t).filter
      (fun U : Finset (Fin n) ↦ F ⊑ H.induce (U : Set (Fin n)))
  by_contra! hgt
  have hbn : b ≤ n := by
    have hpos_edges : 0 < #edgesH := Nat.zero_lt_of_lt hgt
    have hle_pow : #edgesH ≤ #((univ : Finset (Fin n)).powersetCard t) :=
      card_le_card (filter_subset _ _)
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hle_pow
    have htn : t ≤ n := by
      by_contra! hlt_t
      rw [Nat.choose_eq_zero_of_lt hlt_t] at hle_pow
      omega
    omega
  have hbt_le : ∀ U ∈ edgesH, b ≤ #U := fun U hU ↦ by
    have hcardU := (mem_powersetCard.mp (mem_filter.mp hU).1).2
    omega
  let B : Finset (Fin n) → Finset (Fin n) := fun U ↦
    if hU : U ∈ edgesH then (exists_subset_card_eq (hbt_le U hU)).choose else ∅
  have hB_sub : ∀ U ∈ edgesH, B U ⊆ U := fun U hU ↦ by
    simp only [B, hU, ↓reduceDIte]; exact (exists_subset_card_eq (hbt_le U hU)).choose_spec.1
  have hB_card : ∀ U ∈ edgesH, #(B U) = b := fun U hU ↦ by
    simp only [B, hU, ↓reduceDIte]; exact (exists_subset_card_eq (hbt_le U hU)).choose_spec.2
  have hmaps_B : ∀ U ∈ edgesH, B U ∈ (univ : Finset (Fin n)).powersetCard b := fun U hU ↦
    mem_powersetCard.mpr ⟨subset_univ _, hB_card U hU⟩
  have hpig1 : #((univ : Finset (Fin n)).powersetCard b) * T < #edgesH := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm]
    exact hgt
  obtain ⟨C, _, hC_fib⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps_B hpig1
  let fiberC := edgesH.filter (fun U ↦ B U = C)
  let H_C : UniformHypergraph t (Fin n) :=
    { edges := fiberC
      edge_card := fun U hU ↦
        (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hU).1).1).2 }
  have hr1_le : r - 1 ≤ t - 1 := by omega
  have hm_pos : 0 < R * (t - 1).choose (r - 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos hr1_le)
  obtain ⟨𝒮, S, h𝒮_sub, h𝒮_card, hsun, hS_sub_all, hS_lt⟩ :=
    exists_isSunflowerWithCore_of_card_lt (by omega : 0 < t) hm_pos H_C hC_fib
  have h𝒮_ge2 : 2 ≤ #𝒮 := by
    have hR2 : 2 ≤ R := by
      have : 1 ≤ r.factorial := Nat.factorial_pos r
      dsimp [R]; omega
    have hch1 : 1 ≤ (t - 1).choose (r - 1) := Nat.choose_pos hr1_le
    have hmul2 : 2 * 1 ≤ R * (t - 1).choose (r - 1) := Nat.mul_le_mul hR2 hch1
    omega
  have hC_sub_S : C ⊆ S := by
    obtain ⟨U₁, U₂, hU₁, hU₂, hU₁₂⟩ := one_lt_card_iff.mp (by omega : 1 < #𝒮)
    have hU₁C : U₁ ∈ fiberC := h𝒮_sub hU₁
    have hU₂C : U₂ ∈ fiberC := h𝒮_sub hU₂
    have hCU₁ : C ⊆ U₁ := (mem_filter.mp hU₁C).2 ▸ hB_sub U₁ (mem_filter.mp hU₁C).1
    have hCU₂ : C ⊆ U₂ := (mem_filter.mp hU₂C).2 ▸ hB_sub U₂ (mem_filter.mp hU₂C).1
    have hinter_eq : U₁ ∩ U₂ = S :=
      PaperLib.Sunflower.isSunflowerWithCore_iff.mp hsun (mem_coe.mpr hU₁) (mem_coe.mpr hU₂) hU₁₂
    intro x hxC
    rw [← hinter_eq, mem_inter]
    exact ⟨hCU₁ hxC, hCU₂ hxC⟩
  have hb_le_S : b ≤ #S := by
    obtain ⟨U₀, hU₀⟩ := card_pos.mp (by omega : 0 < #𝒮)
    have hU₀C : U₀ ∈ fiberC := h𝒮_sub hU₀
    have hC_card : #C = b := (mem_filter.mp hU₀C).2 ▸ hB_card U₀ (mem_filter.mp hU₀C).1
    exact hC_card ▸ card_le_card hC_sub_S
  let Wstar := {x : W // x ≠ w}
  let vstar : Wstar := ⟨v, hne⟩
  let Wstarstar := {y : Wstar // y ≠ vstar}
  let Gstarstar := Gstar.induce {y : Wstar | y ≠ vstar}
  have hU_data : ∀ U ∈ 𝒮,
      ∃ (e'_H : Finset (Fin n)) (w_H : Fin n) (ψ_H : Wstarstar ≃ e'_H),
        e'_H ∈ S.powersetCard (r - 1) ∧ w_H ∈ U \ S ∧
        (∀ y₁ y₂ : Wstarstar, Gstarstar.Adj y₁ y₂ → H.Adj (ψ_H y₁).1 (ψ_H y₂).1) ∧
        (∀ y : Wstarstar, Gstar.Adj vstar y.1 → H.Adj w_H (ψ_H y).1) := by
    intro U hU
    have hU_edges : U ∈ edgesH := (mem_filter.mp (h𝒮_sub hU)).1
    have hU_card : #U = t := (mem_powersetCard.mp (mem_filter.mp hU_edges).1).2
    obtain ⟨g⟩ : F ⊑ H.induce (U : Set (Fin n)) := (mem_filter.mp hU_edges).2
    let S_F : Finset (Fin t) := univ.filter (fun x : Fin t ↦ (g x).1 ∈ S)
    have hSF_card : #S_F = #S := by
      refine Finset.card_bij (fun x _ ↦ (g x).1) (fun _ hx ↦ (mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ g.injective (Subtype.ext h)) (fun z hzS ↦ ?_)
      have hzU : z ∈ U := hS_sub_all U hU hzS
      have hbij : Function.Bijective (g : Fin t → (U : Set (Fin n))) :=
        (Fintype.bijective_iff_injective_and_card g).mpr
          ⟨g.injective, by simp [hU_card]⟩
      obtain ⟨x, hx⟩ := hbij.2 ⟨z, hzU⟩
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val hx ▸ hzS⟩,
        congrArg Subtype.val hx⟩
    obtain ⟨e, hdiff, hnotS⟩ := hspec S_F (hSF_card ▸ hb_le_S) (by omega)
    obtain ⟨he'_card, he'_sub_SF, _, φ_F, hGss_F, hv_F⟩ :=
      exists_sEdge_extension_of_orient (G := G) hne Fstar π₀ hdiff hnotS
    let e'_F := e.1 ∩ S_F
    let u₀ : Fin t := (π₀ e vstar).1
    let emb : Fin t ↪ Fin n :=
      ⟨fun x ↦ (g x).1, fun _ _ h ↦ g.injective (Subtype.ext h)⟩
    let e'_H : Finset (Fin n) := e'_F.map emb
    let w_H : Fin n := emb u₀
    have he'_H_sub_S : e'_H ⊆ S := by
      intro z hz
      rcases mem_map.mp hz with ⟨x, hx, rfl⟩
      exact (mem_filter.mp (he'_sub_SF hx)).2
    have he'_H_card : #e'_H = r - 1 := (card_map emb).trans he'_card
    have hw_H_mem : w_H ∈ U \ S :=
      mem_sdiff.mpr ⟨(g u₀).2, fun hwS ↦ hnotS (mem_filter.mpr ⟨mem_univ u₀, hwS⟩)⟩
    let eqv_img : e'_F ≃ e'_H :=
      { toFun := fun x ↦ ⟨emb x.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun z ↦
          ⟨(mem_map.mp z.2).choose, (mem_map.mp z.2).choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext
          (emb.injective (mem_map.mp (mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2)
        right_inv := fun z ↦ Subtype.ext (mem_map.mp z.2).choose_spec.2 }
    let ψ_H : Wstarstar ≃ e'_H := φ_F.trans eqv_img
    refine ⟨e'_H, w_H, ψ_H, mem_powersetCard.mpr ⟨he'_H_sub_S, he'_H_card⟩, hw_H_mem, ?_, ?_⟩
    · intro y₁ y₂ hadj
      exact g.toHom.map_adj (hGss_F y₁ y₂ hadj)
    · intro y hadj
      exact g.toHom.map_adj (hv_F y hadj)
  let eOf : Finset (Fin n) → Finset (Fin n) := fun U ↦
    if hU : U ∈ 𝒮 then (hU_data U hU).choose else ∅
  have heOf_mem : ∀ U ∈ 𝒮, eOf U ∈ S.powersetCard (r - 1) := fun U hU ↦ by
    simp only [eOf, hU, ↓reduceDIte]
    exact (hU_data U hU).choose_spec.choose_spec.choose_spec.1
  have hpig2 : #(S.powersetCard (r - 1)) * r.factorial < #𝒮 := by
    rw [card_powersetCard, h𝒮_card]
    have hch_le : (#S).choose (r - 1) ≤ (t - 1).choose (r - 1) := Nat.choose_le_choose _ (by omega)
    have hch_pos : 0 < (t - 1).choose (r - 1) := Nat.choose_pos hr1_le
    calc (#S).choose (r - 1) * r.factorial
        ≤ (t - 1).choose (r - 1) * r.factorial := Nat.mul_le_mul_right _ hch_le
      _ < (t - 1).choose (r - 1) * R := Nat.mul_lt_mul_of_pos_left (by dsimp [R]; omega) hch_pos
      _ = R * (t - 1).choose (r - 1) := Nat.mul_comm _ _
  obtain ⟨e', he'_pow, h𝒮₁_gt⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to heOf_mem hpig2
  let 𝒮₁ := 𝒮.filter (fun U ↦ eOf U = e')
  have hWstar_card : Fintype.card Wstar = r := by
    rw [card_subtype_ne, hW, Nat.add_sub_cancel]
  have hWstarstar_card : Fintype.card Wstarstar = r - 1 := by
    rw [card_subtype_ne, hWstar_card]
  have he'_card : #e' = r - 1 := (mem_powersetCard.mp he'_pow).2
  have he'_sub_S : e' ⊆ S := (mem_powersetCard.mp he'_pow).1
  have hcard_eqv : Fintype.card (Wstarstar ≃ e') ≤ r.factorial := by
    let e₀ : Wstarstar ≃ e' := Fintype.equivOfCardEq (by simp [hWstarstar_card, he'_card])
    have hcongr : (Equiv.Perm Wstarstar) ≃ (Wstarstar ≃ e') :=
      Equiv.equivCongr (Equiv.refl Wstarstar) e₀
    rw [← Fintype.card_congr hcongr, Fintype.card_perm, hWstarstar_card]
    exact Nat.factorial_le (by omega)
  let ψOf : Finset (Fin n) → (Wstarstar ≃ e') := fun U ↦
    if hU : U ∈ 𝒮₁ then
      let hU𝒮 : U ∈ 𝒮 := (mem_filter.mp hU).1
      let heEq : eOf U = e' := (mem_filter.mp hU).2
      have heEq' : (hU_data U hU𝒮).choose = e' := by
        simpa only [eOf, hU𝒮, ↓reduceDIte] using heEq
      (hU_data U hU𝒮).choose_spec.choose_spec.choose.trans
        { toFun := fun z ↦ ⟨z.1, heEq' ▸ z.2⟩
          invFun := fun z ↦ ⟨z.1, heEq'.symm ▸ z.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
    else
      Fintype.equivOfCardEq (by simp [hWstarstar_card, he'_card])
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂, hψ_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := 𝒮₁)
      (t := (univ : Finset (Wstarstar ≃ e'))) (f := ψOf)
      (by rw [card_univ]; exact hcard_eqv.trans_lt h𝒮₁_gt) (fun _ _ ↦ mem_univ _)
  have hU₁𝒮 : U₁ ∈ 𝒮 := (mem_filter.mp hU₁).1
  have hU₂𝒮 : U₂ ∈ 𝒮 := (mem_filter.mp hU₂).1
  let w₁ : Fin n := (hU_data U₁ hU₁𝒮).choose_spec.choose
  let w₂ : Fin n := (hU_data U₂ hU₂𝒮).choose_spec.choose
  have hw₁_diff : w₁ ∈ U₁ \ S := (hU_data U₁ hU₁𝒮).choose_spec.choose_spec.choose_spec.2.1
  have hw₂_diff : w₂ ∈ U₂ \ S := (hU_data U₂ hU₂𝒮).choose_spec.choose_spec.choose_spec.2.1
  have hw₁_not_e' : w₁ ∉ e' := fun h ↦ (mem_sdiff.mp hw₁_diff).2 (he'_sub_S h)
  have hw₂_not_e' : w₂ ∉ e' := fun h ↦ (mem_sdiff.mp hw₂_diff).2 (he'_sub_S h)
  have hw₁₂ : w₁ ≠ w₂ := fun hEq ↦ by
    have hinter_eq : U₁ ∩ U₂ = S :=
      PaperLib.Sunflower.isSunflowerWithCore_iff.mp hsun
        (mem_coe.mpr hU₁𝒮) (mem_coe.mpr hU₂𝒮) hU₁₂
    have hw₁_inter : w₁ ∈ U₁ ∩ U₂ :=
      mem_inter.mpr ⟨(mem_sdiff.mp hw₁_diff).1, hEq ▸ (mem_sdiff.mp hw₂_diff).1⟩
    rw [hinter_eq] at hw₁_inter
    exact (mem_sdiff.mp hw₁_diff).2 hw₁_inter
  have hψ_val : ∀ (U : Finset (Fin n)) (hU : U ∈ 𝒮₁) (y : Wstarstar),
      (ψOf U y).1 = ((hU_data U (mem_filter.mp hU).1).choose_spec.choose_spec.choose y).1 := by
    intro U hU y
    simp only [ψOf, hU, ↓reduceDIte, Equiv.trans_apply]
    rfl
  have hGss_U₁ : ∀ y₁ y₂ : Wstarstar,
      Gstarstar.Adj y₁ y₂ → H.Adj (ψOf U₁ y₁).1 (ψOf U₁ y₂).1 := by
    intro y₁ y₂ hadj
    rw [hψ_val U₁ hU₁ y₁, hψ_val U₁ hU₁ y₂]
    exact (hU_data U₁ hU₁𝒮).choose_spec.choose_spec.choose_spec.2.2.1 y₁ y₂ hadj
  have hw₁_adj : ∀ y : Wstarstar, Gstar.Adj vstar y.1 → H.Adj w₁ (ψOf U₁ y).1 := by
    intro y hadj
    rw [hψ_val U₁ hU₁ y]
    exact (hU_data U₁ hU₁𝒮).choose_spec.choose_spec.choose_spec.2.2.2 y hadj
  have hw₂_adj : ∀ y : Wstarstar, Gstar.Adj vstar y.1 → H.Adj w₂ (ψOf U₁ y).1 := by
    intro y hadj
    rw [hψ_eq, hψ_val U₂ hU₂ y]
    exact (hU_data U₂ hU₂𝒮).choose_spec.choose_spec.choose_spec.2.2.2 y hadj
  exact hH (copy_cloneGraph_of_two_extensions hne hnadj hw₁_not_e' hw₂_not_e' hw₁₂
    (ψOf U₁) hGss_U₁ hw₁_adj hw₂_adj)

/-- **Case 3 of Theorem 3 (Part 2, `main.tex` lines 397–446)**: for every
finite `2`-vertex-connected non-complete graph `G ≠ ⊤` and every `ε > 0`, there exist `t > 0`
and a `G`-free graph `F` on `Fin t` such that `f_{F, G}(n) = Ω(n ^ (1 - ε))`. -/
theorem exists_rpow_le_erdosRogers_of_isVertexConnected_two_of_ne_top {W : Type*} [Finite W]
    {G : SimpleGraph W} (h2conn : G.IsVertexConnected 2) (hne_top : G ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ) (_ : 0 < t) (F : SimpleGraph (Fin t)) (c : ℝ),
      G.Free F ∧ 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (erdosRogers F G n : ℝ) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hW3 : 3 ≤ Fintype.card W := by
    have hcard := (SimpleGraph.isVertexConnected_two_iff.mp h2conn).1
    rw [ENat.card_eq_coe_fintype_card] at hcard
    exact_mod_cast hcard
  have hex_nonadj : ∃ v w : W, v ≠ w ∧ ¬ G.Adj v w := by
    by_contra! hall
    apply hne_top
    ext x y
    simp only [top_adj]
    exact ⟨fun h ↦ G.ne_of_adj h, fun hne ↦ hall x y hne⟩
  obtain ⟨v, w, hne, hnadj⟩ := hex_nonadj
  set r : ℕ := Fintype.card W - 1
  have hr : 2 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let Wstar := {x : W // x ≠ w}
  have hWstar : Fintype.card Wstar = r := by
    rw [card_subtype_ne]
  let vstar : Wstar := ⟨v, hne⟩
  set δ : ℝ := 1 / (5 * (r : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 / 10 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hr_sq : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨t₀, ht₀⟩ := exists_orientGraph_sEdge_property hr hWstar vstar
  set M : ℝ := max 2 (max ((2 : ℝ) ^ (1 / δ)) ((2 / ε) ^ (1 / δ)))
  set t : ℕ := max t₀ (Nat.ceil M + 2)
  have ht_t₀ : t₀ ≤ t := le_max_left _ _
  have ht_M : M ≤ (t : ℝ) := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hle : Nat.ceil M + 2 ≤ t := le_max_right _ _
    have hleR : (Nat.ceil M : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast hle
    linarith
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := (le_max_left _ _).trans ht_M
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht_2 : 2 ≤ t := by exact_mod_cast ht_ge2
  have ht_ne : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  obtain ⟨Fstar, π₀, hgirth, hspec⟩ := ht₀ t ht_t₀
  let Gstar := (cloneGraph G v w).induce {x : W | x ≠ w}
  let F : SimpleGraph (Fin t) := orientGraph Fstar Gstar π₀
  have hGF : G.Free F :=
    free_orientGraph_of_isVertexConnected_two Fstar Gstar π₀ hgirth h2conn (by omega)
  set b : ℕ := Nat.ceil ((t : ℝ) ^ (1 - δ))
  have hb1 : 1 ≤ b := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ht_pos _)
  have ht1d_le_half : (t : ℝ) ^ (1 - δ) ≤ (t : ℝ) / 2 := by
    have hM1 : (2 : ℝ) ^ (1 / δ) ≤ (t : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ht_M
    have h2_le_tδ : (2 : ℝ) ≤ (t : ℝ) ^ δ := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
        _ ≤ (t : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hM1 hδ_pos.le
    calc (t : ℝ) ^ (1 - δ) = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (-δ) := Real.rpow_add ht_pos 1 (-δ)
      _ = (t : ℝ) / (t : ℝ) ^ δ := by rw [Real.rpow_one, Real.rpow_neg ht_pos.le, div_eq_mul_inv]
      _ ≤ (t : ℝ) / 2 := div_le_div_of_nonneg_left ht_pos.le (by norm_num) h2_le_tδ
  have hbt : b ≤ t - 1 := by
    rw [Nat.ceil_le, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    linarith
  have hspec_b : ∀ S : Finset (Fin t), b ≤ #S → #S ≤ t - 1 →
      ∃ e : Fstar.edges, #(e.1 \ S) = 1 ∧ (π₀ e vstar).1 ∉ S := by
    intro S hbS hSle
    have hlo : (t : ℝ) ^ (1 - δ) ≤ (#S : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hbS)
    exact hspec S hlo hSle
  have hrt : r ≤ t := by
    obtain ⟨S₀, _, hS₀⟩ := exists_subset_card_eq (by rw [card_univ, Fintype.card_fin]; omega :
      b ≤ #(univ : Finset (Fin t)))
    obtain ⟨e₀, _, _⟩ := hspec_b S₀ (by omega) (by omega)
    have hle := card_le_univ e₀.1
    rw [Fstar.edge_card e₀.1 e₀.2, Fintype.card_fin] at hle
    exact hle
  have hexp_le_ε : ((b - 1 : ℕ) : ℝ) / ((t : ℝ) - 1) ≤ ε := by
    have hb_lt : (b : ℝ) < (t : ℝ) ^ (1 - δ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hb1_le : ((b - 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ (1 - δ) := by
      rw [Nat.cast_sub hb1, Nat.cast_one]; linarith
    have hM2 : (2 / ε) ^ (1 / δ) ≤ (t : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ht_M
    have h2ε_le_tδ : 2 / ε ≤ (t : ℝ) ^ δ := by
      calc 2 / ε = ((2 / ε) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
        _ ≤ (t : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hM2 hδ_pos.le
    have ht1d_le_ε : (t : ℝ) ^ (1 - δ) ≤ (ε / 2) * (t : ℝ) := by
      calc (t : ℝ) ^ (1 - δ) = (t : ℝ) / (t : ℝ) ^ δ := by
            rw [Real.rpow_sub ht_pos, Real.rpow_one]
        _ ≤ (t : ℝ) / (2 / ε) := div_le_div_of_nonneg_left ht_pos.le (by positivity) h2ε_le_tδ
        _ = (ε / 2) * (t : ℝ) := by field_simp
    have ht_half : (t : ℝ) / 2 ≤ (t : ℝ) - 1 := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  set R : ℕ := r.factorial + 1
  set T : ℕ := t.factorial * (R * (t - 1).choose (r - 1) - 1) ^ t
  set K : ℝ := ((t * T + 1 : ℕ) : ℝ)
  have hK_ge1 : 1 ≤ K := by dsimp [K]; exact_mod_cast (by omega : 1 ≤ t * T + 1)
  have hK_pos : 0 < K := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  set c : ℝ := (1 - 1 / (t : ℝ)) / K ^ ((1 : ℝ) / ((t : ℝ) - 1))
  have hc_pos : 0 < c := by
    dsimp [c]
    have h1t : 0 < 1 - 1 / (t : ℝ) := by
      have : 1 / (t : ℝ) < 1 := by rw [div_lt_one ht_pos]; linarith
      linarith
    positivity
  refine ⟨t, by omega, F, c, hGF, hc_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h_inner : ∀ H : SimpleGraph (Fin n), G.Free H →
      ∃ I : Finset (Fin n),
        c * (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (#I : ℝ) ∧ F.Free (H.induce (I : Set (Fin n))) := by
    intro H hH
    let edgesH : Finset (Finset (Fin n)) :=
      ((univ : Finset (Fin n)).powersetCard t).filter
        (fun U : Finset (Fin n) ↦ F ⊑ H.induce (U : Set (Fin n)))
    let ℋ : UniformHypergraph t (Fin n) :=
      { edges := edgesH
        edge_card := fun U hU ↦ (mem_powersetCard.mp (mem_filter.mp hU).1).2 }
    have hedges_le : #ℋ.edges ≤ T * n ^ b := by
      have h1 := card_copyHypergraph_le hr hrt hbt (by omega : Fintype.card W = r + 1)
        hne hnadj Fstar π₀ hspec_b hH
      have h2 : n.choose b ≤ n ^ b := calc
        n.choose b ≤ b.factorial * n.choose b := Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
        _ = n.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose n b).symm
        _ ≤ n ^ b := Nat.descFactorial_le_pow n b
      exact h1.trans (Nat.mul_le_mul_left T h2)
    have havg_le : ℋ.avgDegree ≤ K * (n : ℝ) ^ (b - 1 : ℕ) := by
      rw [avgDegree_def, Fintype.card_fin]
      have hnb : n ^ b = n * n ^ (b - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ']
      have hmul_nat : t * #ℋ.edges ≤ (t * T) * n ^ (b - 1) * n := by
        calc t * #ℋ.edges ≤ t * (T * n ^ b) := Nat.mul_le_mul_left t hedges_le
          _ = (t * T) * n ^ (b - 1) * n := by rw [hnb]; ring
      have hmulR : (t : ℝ) * (#ℋ.edges : ℝ) ≤
          ((t * T : ℕ) : ℝ) * (n : ℝ) ^ (b - 1 : ℕ) * (n : ℝ) := by exact_mod_cast hmul_nat
      rw [div_le_iff₀ hn_pos]
      have hK_eq : K = ((t * T : ℕ) : ℝ) + 1 := by dsimp [K]; push_cast; ring
      have hnpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (b - 1 : ℕ) := one_le_pow₀ hn_ge1
      have hprod_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (b - 1 : ℕ) * (n : ℝ) :=
        one_le_mul_of_one_le_of_one_le hnpow_ge1 hn_ge1
      nlinarith
    have hD_le : max ℋ.avgDegree 1 ≤ K * (n : ℝ) ^ (b - 1 : ℕ) := by
      refine max_le havg_le ?_
      have hnpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (b - 1 : ℕ) := one_le_pow₀ hn_ge1
      nlinarith
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨I, hInd, hI_ge⟩ := exists_isStrongIndep_card_ge_max_avgDegree ℋ (by omega : 2 ≤ t)
    rw [Fintype.card_fin] at hI_ge
    refine ⟨I, ?_, ?_⟩
    · have hD_pos : 0 < max ℋ.avgDegree 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hD_pow : (max ℋ.avgDegree 1) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤
          K ^ ((1 : ℝ) / ((t : ℝ) - 1)) * (n : ℝ) ^ (((b - 1 : ℕ) : ℝ) / ((t : ℝ) - 1)) := by
        calc (max ℋ.avgDegree 1) ^ ((1 : ℝ) / ((t : ℝ) - 1))
            ≤ (K * (n : ℝ) ^ (b - 1 : ℕ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) :=
              Real.rpow_le_rpow hD_pos.le hD_le (by positivity)
          _ = K ^ ((1 : ℝ) / ((t : ℝ) - 1)) *
                ((n : ℝ) ^ (b - 1 : ℕ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) :=
              Real.mul_rpow hK_pos.le (by positivity)
          _ = K ^ ((1 : ℝ) / ((t : ℝ) - 1)) * (n : ℝ) ^ (((b - 1 : ℕ) : ℝ) / ((t : ℝ) - 1)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div, ← div_eq_mul_inv]
      have h1t_nonneg : 0 ≤ 1 - 1 / (t : ℝ) := by
        have : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one ht_pos]; linarith
        linarith
      calc c * (n : ℝ) ^ ((1 : ℝ) - ε)
          ≤ c * (n : ℝ) ^ ((1 : ℝ) - ((b - 1 : ℕ) : ℝ) / ((t : ℝ) - 1)) := by
            gcongr
        _ = (1 - 1 / (t : ℝ)) * (n : ℝ) /
              (K ^ ((1 : ℝ) / ((t : ℝ) - 1)) * (n : ℝ) ^ (((b - 1 : ℕ) : ℝ) / ((t : ℝ) - 1))) := by
            dsimp [c]
            rw [Real.rpow_sub hn_pos, Real.rpow_one]
            ring
        _ ≤ (1 - 1 / (t : ℝ)) * (n : ℝ) /
              (max ℋ.avgDegree 1) ^ ((1 : ℝ) / ((t : ℝ) - 1)) := by
            gcongr
        _ ≤ (#I : ℝ) := hI_ge
    · rintro ⟨g⟩
      let U : Finset (Fin n) := univ.image (fun x : Fin t ↦ (g x).1)
      have hU_sub_I : U ⊆ I := by
        intro z hz; rcases mem_image.mp hz with ⟨x, -, rfl⟩; exact (g x).2
      have hU_card : #U = t :=
        (card_image_of_injective _ (fun _ _ h ↦ g.injective (Subtype.ext h))).trans
          (by rw [card_univ, Fintype.card_fin])
      have hU_mem : U ∈ ℋ.edges := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ U, hU_card⟩, ⟨⟨⟨fun x ↦
          ⟨(g x).1, mem_image_of_mem _ (mem_univ x)⟩, fun {_ _} hadj ↦ g.toHom.map_adj hadj⟩,
          fun _ _ h ↦ g.injective (Subtype.ext (congrArg (Subtype.val : U → Fin n) h))⟩⟩⟩
      exact (ℋ.isStrongIndep_iff.mp hInd) U hU_mem hU_sub_I
  have hex_H : (n < erdosRogers F G n + 1) ∨
      ∃ H : SimpleGraph (Fin n), G.Free H ∧
        ∀ I : Finset (Fin n), erdosRogers F G n + 1 ≤ #I → F ⊑ H.induce (I : Set (Fin n)) :=
    (@erdosRogers_lt_iff _ ht_ne _ F G n (erdosRogers F G n + 1)).mp (Nat.lt_succ_self _)
  rcases hex_H with hlt_n | ⟨H, hH, hall⟩
  · have hle_n : (n : ℝ) ≤ (erdosRogers F G n : ℝ) := by
      exact_mod_cast (by omega : n ≤ erdosRogers F G n)
    have hrpow_le : (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hc_le1 : c ≤ 1 := by
      dsimp [c]
      have h1t : 1 - 1 / (t : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity]
      have hK_pow : 1 ≤ K ^ ((1 : ℝ) / ((t : ℝ) - 1)) := Real.one_le_rpow hK_ge1 (by positivity)
      rw [div_le_one (by positivity)]
      linarith
    calc c * (n : ℝ) ^ ((1 : ℝ) - ε)
        ≤ 1 * (n : ℝ) := mul_le_mul hc_le1 hrpow_le (by positivity) zero_le_one
      _ = (n : ℝ) := one_mul _
      _ ≤ (erdosRogers F G n : ℝ) := hle_n
  · obtain ⟨I, hI_ge, hFfree⟩ := h_inner H hH
    have hI_le : #I ≤ erdosRogers F G n := by
      by_contra! hgt
      exact hFfree (hall I hgt)
    have hI_leR : (#I : ℝ) ≤ (erdosRogers F G n : ℝ) := by exact_mod_cast hI_le
    exact hI_ge.trans hI_leR

end TwoConnectedLower

/-! ### Full Theorem 3, Part 2 -/

section TheoremThreeLower

/-- **Theorem 3, Part 2 (`main.tex` lines 153–156 and 394–446)**: for every
finite non-complete graph `G ≠ ⊤` and every `ε > 0`, there exist an integer `t > 0` and a `G`-free
graph `F` on `Fin t` such that `f_{F, G}(n) = Ω(n ^ (1 - ε))`. -/
theorem exists_rpow_le_erdosRogers_of_ne_top {W : Type*} [Finite W]
    {G : SimpleGraph W} (hne_top : G ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ) (_ : 0 < t) (F : SimpleGraph (Fin t)) (c : ℝ),
      G.Free F ∧ 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ ((1 : ℝ) - ε) ≤ (erdosRogers F G n : ℝ) := by
  by_cases hacyc : G.IsAcyclic
  · exact exists_rpow_le_erdosRogers_of_isAcyclic_of_ne_top hacyc hne_top hε
  · by_cases h2conn : G.IsVertexConnected 2
    · exact exists_rpow_le_erdosRogers_of_isVertexConnected_two_of_ne_top h2conn hne_top hε
    · exact exists_rpow_le_erdosRogers_of_not_isAcyclic_of_not_isVertexConnected_two hacyc h2conn hε

end TheoremThreeLower

end Papers.arxiv_2407_03121

end
