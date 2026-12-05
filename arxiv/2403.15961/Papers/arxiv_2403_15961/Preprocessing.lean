module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Faber, Adalat Jabrayilov, Petra
   Mutzel, "SAT Encoding of Partial Ordering Models for Graph Coloring Problems",
   arXiv:2403.15961, https://arxiv.org/abs/2403.15961. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15961.SizeAnalysis
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preprocessing Reductions, Search Correctness, and Non-Degenerate Witnesses

This module formalizes the mathematical preprocessing reductions and linear search schemes from
Section 4.1 (`main.tex`, lines 848–865) of Faber, Jabrayilov, and
Mutzel (`arXiv:2403.15961`), together with concrete counterexamples showing why these reductions
fail for the BCP (`main.tex:864`) and a non-degenerate joint inhabitation witness on the 4-vertex
diamond graph with non-uniform edge distances.

## Main results

* `colorable_iff_deleteVertex_of_dominated` and `chromaticNumber_eq_deleteVertex_of_dominated`:
  preprocessing rule (i) — deleting a dominated vertex preserves `k`-colorability and `χ(G)`
  (`main.tex:851`).
* `colorable_iff_deleteVertex_of_degree_lt`, `chromaticNumber_eq_max_deleteVertex_of_degree_lt`,
  and `lowDegree_deletion_drops_chromaticNumber_witness`: preprocessing rule (ii) — deleting a
  vertex of degree `< L` preserves `k`-colorability for all `k ≥ L` (`main.tex:852`).
* `clique_card_le_chromaticNumber` and `exists_coloring_eq_on_clique`: preprocessing rule (iii)
  — any clique `Q` provides a lower bound `|Q| ≤ χ(G)` and may be precolored arbitrarily
  (`main.tex:853`).
* `chromaticNumber_eq_sInf_ge` and `bandwidthChromaticNumber_eq_sInf_le`: correctness of ascending
  and descending linear search (`main.tex:861`).
* `bcp_color_swap_not_valid` and `bcp_clique_precolor_not_valid`: failure of color permutation
  and clique precoloring for the BCP (`main.tex:864`).
* `diamond_joint_witness`: concrete non-degenerate joint inhabitation witness across all six ILP
  models, all six SAT encodings, Lemma 1, Lemma 2, and Observation 1.
-/

public section

namespace Papers.arxiv_2403_15961

/-! ### 1. Preprocessing Rule (i): Dominated Vertex Deletion (`main.tex:851`) -/

/-- **Preprocessing Rule (i) (`main.tex:851`)**: if vertex `u` is dominated by `v ≠ u`
(`N(u) ⊆ N(v)`), then `G` is `k`-colorable if and only if `G - u` is `k`-colorable. -/
theorem colorable_iff_deleteVertex_of_dominated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hdom : G.neighborSet u ⊆ G.neighborSet v) (k : ℕ) :
    G.Colorable k ↔ (G.induce {w : V | w ≠ u}).Colorable k := by
  classical
  constructor
  · rintro ⟨C⟩
    exact ⟨C.comap (SimpleGraph.Embedding.induce {w : V | w ≠ u}).toHom⟩
  · rintro ⟨C⟩
    let c : V → Fin k := fun w ↦
      if hw : w = u then C ⟨v, hne.symm⟩ else C ⟨w, hw⟩
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y hadj
    by_cases hx : x = u
    · subst x
      have hy : y ≠ u := (G.ne_of_adj hadj).symm
      have hvy : G.Adj v y := hdom hadj
      simp only [c, ↓reduceDIte, hy]
      exact C.valid hvy
    · by_cases hy : y = u
      · subst y
        have hxv : G.Adj x v := (hdom hadj.symm).symm
        simp only [c, hx, ↓reduceDIte]
        exact C.valid hxv
      · simp only [c, hx, hy, ↓reduceDIte]
        exact C.valid hadj

/-- Deleting a dominated vertex preserves the chromatic number `χ(G)` (`main.tex:851`). -/
theorem chromaticNumber_eq_deleteVertex_of_dominated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hdom : G.neighborSet u ⊆ G.neighborSet v) :
    G.chromaticNumber = (G.induce {w : V | w ≠ u}).chromaticNumber := by
  rw [SimpleGraph.chromaticNumber_eq_biInf, SimpleGraph.chromaticNumber_eq_biInf]
  refine iInf_congr fun k ↦ ?_
  simp only [Set.mem_ofPred_eq, colorable_iff_deleteVertex_of_dominated hne hdom]

/-! ### 2. Preprocessing Rule (ii): Low-Degree Vertex Deletion (`main.tex:852`) -/

/-- **Preprocessing Rule (ii) (`main.tex:852`)**: if `deg_G(v) < L ≤ k`, then `G` is `k`-colorable
if and only if `G - v` is `k`-colorable. -/
theorem colorable_iff_deleteVertex_of_degree_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {L k : ℕ} (hdeg : G.degree v < L) (hLk : L ≤ k) :
    G.Colorable k ↔ (G.induce {w : V | w ≠ v}).Colorable k := by
  classical
  constructor
  · rintro ⟨C⟩
    exact ⟨C.comap (SimpleGraph.Embedding.induce {w : V | w ≠ v}).toHom⟩
  · rintro ⟨C⟩
    let used : Finset (Fin k) :=
      (G.neighborFinset v).attach.image fun w ↦
        C ⟨w.1, (G.ne_of_adj ((G.mem_neighborFinset v w.1).mp w.2)).symm⟩
    have hcard_lt : used.card < Fintype.card (Fin k) := by
      calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
        _ = G.degree v := by rw [Finset.card_attach, G.card_neighborFinset_eq_degree]
        _ < k := lt_of_lt_of_le hdeg hLk
        _ = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    have hne : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ used :=
        Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      exact not_lt_of_ge hle hcard_lt
    let colV : Fin k := hne.choose
    have hcolV_not : colV ∉ used := (Finset.mem_sdiff.mp hne.choose_spec).2
    let c : V → Fin k := fun w ↦ if hw : w = v then colV else C ⟨w, hw⟩
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y hadj
    by_cases hx : x = v
    · subst x
      have hy : y ≠ v := (G.ne_of_adj hadj).symm
      simp only [c, ↓reduceDIte, hy]
      intro heq
      apply hcolV_not
      rw [heq]
      exact Finset.mem_image.mpr ⟨⟨y, (G.mem_neighborFinset v y).mpr hadj⟩,
        Finset.mem_attach _ _, rfl⟩
    · by_cases hy : y = v
      · subst y
        simp only [c, hx, ↓reduceDIte]
        intro heq
        apply hcolV_not
        rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨x, (G.mem_neighborFinset v x).mpr hadj.symm⟩,
          Finset.mem_attach _ _, rfl⟩
      · simp only [c, hx, hy, ↓reduceDIte]
        exact C.valid hadj

/-- Exact chromatic number identity under low-degree vertex deletion: if `deg_G(v) < L ≤ χ(G)`,
then `χ(G) = max L (χ(G - v))` (`main.tex:852`). -/
theorem chromaticNumber_eq_max_deleteVertex_of_degree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {L : ℕ}
    (hdeg : G.degree v < L) (hL : (L : ℕ∞) ≤ G.chromaticNumber) :
    G.chromaticNumber = max (L : ℕ∞) (G.induce {w : V | w ≠ v}).chromaticNumber := by
  classical
  have hsub_le : (G.induce {w : V | w ≠ v}).chromaticNumber ≤ G.chromaticNumber := by
    rw [SimpleGraph.chromaticNumber_eq_biInf, SimpleGraph.chromaticNumber_eq_biInf]
    refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
    simp only [Set.mem_ofPred_eq] at hk
    exact iInf₂_le k (Set.mem_ofPred_eq.mpr
      (let ⟨C⟩ := hk; ⟨C.comap (SimpleGraph.Embedding.induce {w : V | w ≠ v}).toHom⟩))
  apply le_antisymm
  · have hdel_col : (G.induce {w : V | w ≠ v}).Colorable (Fintype.card {w : V | w ≠ v}) :=
      colorable_card _
    let m := sInf {k : ℕ | (G.induce {w : V | w ≠ v}).Colorable k}
    have hm_eq : (G.induce {w : V | w ≠ v}).chromaticNumber = (m : ℕ∞) :=
      hdel_col.chromaticNumber_eq_sInf
    have hm_col : (G.induce {w : V | w ≠ v}).Colorable m :=
      Nat.sInf_mem (s := {k : ℕ | (G.induce {w : V | w ≠ v}).Colorable k})
        ⟨Fintype.card {w : V | w ≠ v}, hdel_col⟩
    have hmax_col : (G.induce {w : V | w ≠ v}).Colorable (max L m) :=
      hm_col.mono (le_max_right L m)
    have hG_col : G.Colorable (max L m) :=
      (colorable_iff_deleteVertex_of_degree_lt hdeg (le_max_left L m)).mpr hmax_col
    have hmax_cast : ((max L m : ℕ) : ℕ∞) = max (L : ℕ∞) (m : ℕ∞) := by
      rcases le_total L m with h | h
      · rw [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
      · rw [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]
    rw [hm_eq, ← hmax_cast]
    exact hG_col.chromaticNumber_le
  · exact max_le hL hsub_le

/-- Clarifying witness for `main.tex:852`: on the complete graph `K_3` with lower bound
`L = 3 = χ(K_3)`, vertex `0` has degree `2 < 3`, yet `K_3 - 0 ≅ K_2` is 2-colorable (so `v`
receives color `3 ∈ {1, ..., L}`, not one of the two colors used by an optimal coloring of
`K_3 - 0`). -/
theorem lowDegree_deletion_drops_chromaticNumber_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    G.degree ⟨0, by omega⟩ < 3 ∧ (3 : ℕ∞) ≤ G.chromaticNumber ∧
      (G.induce {w : Fin 3 | w ≠ ⟨0, by omega⟩}).Colorable 2 := by
  intro G
  refine ⟨by decide, ?_, ?_⟩
  · rw [SimpleGraph.chromaticNumber_top]
    simp
  · refine ⟨SimpleGraph.Coloring.mk
      (fun w ↦ if w.1.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩) ?_⟩
    intro x y hadj
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    have hy0 : y.1.val ≠ 0 := fun h ↦ y.2 (Fin.ext h)
    have hne : x.1 ≠ y.1 := G.ne_of_adj hadj
    have hxv := x.1.isLt
    have hyv := y.1.isLt
    split_ifs <;> intro heq
    · exact hne (Fin.ext (by omega))
    · exact absurd (congrArg Fin.val heq) (by decide)
    · exact absurd (congrArg Fin.val heq) (by decide)
    · exact hne (Fin.ext (by omega))

/-! ### 3. Preprocessing Rule (iii): Clique Precoloring (`main.tex:853`) -/

/-- **Preprocessing Rule (iii) (lower bound, `main.tex:853`)**: any clique `Q` provides a lower
bound `|Q| ≤ χ(G)`. -/
theorem clique_card_le_chromaticNumber {V : Type*} {G : SimpleGraph V} {Q : Finset V}
    (hQ : G.IsClique (Q : Set V)) : (Q.card : ℕ∞) ≤ G.chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  have h := hm.card_le_of_pairwise_adj (f := fun x : Q ↦ x.1) fun a b hab ↦
    hQ a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
  simpa using h

/-- **Preprocessing Rule (iii) (precoloring, `main.tex:853`)**: if `Q` is a clique and `G` is
`k`-colorable, then for any prescribed injection `f : Q ↪ Fin k` (in particular, assigning colors
`1, ..., |Q|` to `Q`), there exists a proper `k`-coloring of `G` agreeing with `f` on `Q`. -/
theorem exists_coloring_eq_on_clique {V : Type*} {G : SimpleGraph V} {Q : Finset V}
    (hQ : G.IsClique (Q : Set V)) {k : ℕ} (hcol : G.Colorable k) (f : Q ↪ Fin k) :
    ∃ C : G.Coloring (Fin k), ∀ v : Q, C v.1 = f v := by
  classical
  obtain ⟨C₀⟩ := hcol
  have hinj : Function.Injective (fun x : Q ↦ C₀ x.1) := fun a b heq ↦ by
    by_contra hne
    exact C₀.valid (hQ a.2 b.2 (Subtype.coe_ne_coe.mpr hne)) heq
  let e₁ : Q ↪ Fin k := ⟨fun x ↦ C₀ x.1, hinj⟩
  -- Build a bijection between the ranges of `e₁` and `f`, and extend to a permutation of `Fin k`.
  let S₁ : Finset (Fin k) := Finset.univ.image e₁
  let S₂ : Finset (Fin k) := Finset.univ.image f
  have hcard : S₁.card = S₂.card := by
    rw [Finset.card_image_of_injective _ e₁.injective,
      Finset.card_image_of_injective _ f.injective]
  let e₁_equiv : Q ≃ {a : Fin k // a ∈ S₁} :=
    Equiv.ofBijective (fun q ↦ ⟨e₁ q, Finset.mem_image_of_mem e₁ (Finset.mem_univ q)⟩)
      ⟨fun a b h ↦ e₁.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨q, rfl⟩⟩
  let f_equiv : Q ≃ {a : Fin k // a ∈ S₂} :=
    Equiv.ofBijective (fun q ↦ ⟨f q, Finset.mem_image_of_mem f (Finset.mem_univ q)⟩)
      ⟨fun a b h ↦ f.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨q, rfl⟩⟩
  let heq_sub : {a : Fin k // a ∈ S₁} ≃ {a : Fin k // a ∈ S₂} := e₁_equiv.symm.trans f_equiv
  let heq_compl : {a : Fin k // a ∉ S₁} ≃ {a : Fin k // a ∉ S₂} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard])
  let π : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans <|
      (Equiv.sumCongr heq_sub heq_compl).trans (Equiv.sumCompl (· ∈ S₂))
  refine ⟨G.recolorOfEquiv π C₀, fun v ↦ ?_⟩
  change π (e₁ v) = f v
  have hmem : e₁ v ∈ S₁ := Finset.mem_image_of_mem e₁ (Finset.mem_univ v)
  have h1 : e₁_equiv.symm ⟨e₁ v, hmem⟩ = v := e₁_equiv.symm_apply_apply v
  simp only [π, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, heq_sub, h1]
  rfl

/-! ### 4. Ascending and Descending Linear Search Correctness (`main.tex:861`) -/

/-- **Ascending linear search correctness for GCP (`main.tex:861`)**: given any lower bound
`L ≤ χ(G)` on a finite graph `G`, the smallest `k ≥ L` for which `G` is `k`-colorable equals
`χ(G)`. -/
theorem chromaticNumber_eq_sInf_ge {V : Type*} [Finite V] (G : SimpleGraph V) {L : ℕ}
    (hL : (L : ℕ∞) ≤ G.chromaticNumber) :
    G.chromaticNumber = (sInf {k : ℕ | L ≤ k ∧ G.Colorable k} : ℕ) := by
  have : Fintype V := Fintype.ofFinite V
  have hcol : G.Colorable (Fintype.card V) := colorable_card G
  have hset : {k : ℕ | L ≤ k ∧ G.Colorable k} = {k : ℕ | G.Colorable k} := by
    ext k
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact (SimpleGraph.le_chromaticNumber_iff_colorable.mp hL) k
  rw [hset, hcol.chromaticNumber_eq_sInf]

/-- **Descending linear search correctness for BCP (`main.tex:861`)**: given any valid upper bound
`H` (`BandwidthColorable G d H`), the smallest `k ≤ H` admitting a valid `k`-bandwidth coloring
equals `bandwidthChromaticNumber G d`. -/
theorem bandwidthChromaticNumber_eq_sInf_le {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H : ℕ} (hH : BandwidthColorable G d H) :
    bandwidthChromaticNumber G d = (sInf {k : ℕ | k ≤ H ∧ BandwidthColorable G d k} : ℕ) := by
  classical
  have hne : {k : ℕ | k ≤ H ∧ BandwidthColorable G d k}.Nonempty := ⟨H, le_rfl, hH⟩
  have hmem := Nat.sInf_mem hne
  apply le_antisymm
  · exact bandwidthChromaticNumber_le_of_colorable hmem.2
  · rw [le_bandwidthChromaticNumber_iff]
    intro m hm
    by_cases hmH : m ≤ H
    · exact Nat.sInf_le ⟨hmH, hm⟩
    · exact le_trans hmem.1 (by omega)

/-! ### 5. Failure of GCP Preprocessing Rules for BCP (`main.tex:864`) -/

/-- Color relabeling fails for BCP (`main.tex:864`): on `K_2` with edge distance `2` and `H = 3`,
the coloring `(1, 3)` is valid while swapping colors `1` and `2` produces the invalid coloring
`(2, 3)`. -/
theorem bcp_color_swap_not_valid :
    let G : SimpleGraph (Fin 2) := ⊤
    let d : Sym2 (Fin 2) → ℕ := fun _ ↦ 2
    let c : Fin 2 → Fin 3 := fun v ↦ if v.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
    let swap : Equiv.Perm (Fin 3) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    (∀ {u v : Fin 2}, G.Adj u v → d s(u, v) ≤ Nat.dist (c u).val (c v).val) ∧
      ¬ (∀ {u v : Fin 2}, G.Adj u v → d s(u, v) ≤ Nat.dist (swap (c u)).val (swap (c v)).val) := by
  intro G d c swap
  constructor
  · intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [G, d, c, Nat.dist]
  · intro h
    have h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by decide
    have hbad := h h01
    have h1 : swap (c ⟨0, by omega⟩) = ⟨1, by omega⟩ := by
      simp [swap, c]
    have h2 : swap (c ⟨1, by omega⟩) = ⟨2, by omega⟩ := by
      simp [swap, c, Equiv.swap_apply_of_ne_of_ne]
    rw [h1, h2] at hbad
    simp [d, Nat.dist] at hbad

/-- Clique precoloring with colors `1, ..., |Q|` fails for BCP (`main.tex:864`): on `K_2` with
edge distance `2`, a valid `3`-bandwidth coloring exists, yet no valid bandwidth coloring assigns
colors `1` and `2` to the 2-clique `{0, 1}`. -/
theorem bcp_clique_precolor_not_valid :
    let G : SimpleGraph (Fin 2) := ⊤
    let d : Sym2 (Fin 2) → ℕ := fun _ ↦ 2
    BandwidthColorable G d 3 ∧
      ∀ (c : BandwidthColoring G d 3),
        ¬ (c.color ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ c.color ⟨1, by omega⟩ = ⟨1, by omega⟩) := by
  intro G d
  refine ⟨⟨⟨fun v ↦ if v.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩, ?_⟩⟩, ?_⟩
  · intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [G, d, Nat.dist]
  · intro c ⟨h0, h1⟩
    have h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      fun h ↦ absurd (congrArg Fin.val h) (by change 0 ≠ 1; omega)
    have hvalid := c.valid h01
    rw [h0, h1] at hvalid
    simp [d, Nat.dist] at hvalid

/-! ### 6. Non-Degenerate Joint Inhabitation Witness -/

/-- The 4-vertex diamond graph `D_4` (`K_4` minus edge `{0, 3}`): 4 vertices, 5 edges, no isolated
vertices, chromatic number `3`. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ (u.val = 0 ∧ v.val = 3) ∧ ¬ (u.val = 3 ∧ v.val = 0)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩, fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

instance instDecidableRelDiamondAdj : DecidableRel diamondGraph.Adj := fun u v ↦
  inferInstanceAs
    (Decidable (u ≠ v ∧ ¬ (u.val = 0 ∧ v.val = 3) ∧ ¬ (u.val = 3 ∧ v.val = 0)))

/-- Non-uniform edge distances on `diamondGraph`: `d(0,1)=2`, `d(0,2)=3`, `d(1,2)=1`, `d(1,3)=2`,
`d(2,3)=1` (average distance `9 / 5`). -/
def diamondDist : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) then 2
    else if (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) then 3
    else if (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1) then 2
    else 1, by
    intro u v
    dsimp only
    split_ifs <;> omega⟩

/-- Concrete joint non-vacuity witness on the non-degenerate weighted diamond graph `(D_4, d)`:
* `D_4` has 4 vertices, 5 edges, no isolated vertices, and `χ(D_4) = 3`.
* `(D_4, diamondDist)` has average edge distance `9/5` and is `5`-bandwidth-colorable.
* All six ILP models (`ASS-I`, `POP-I`, `POPH-I` with `k = 3`, and `ASS-I-B`, `POP-I-B`,
  `POPH-I-B` with `H = 5`) and all six SAT encodings (`ASS-S`, `POP-S`, `POPH-S`, `ASS-S-B`,
  `POP-S-B`, `POPH-S-B`) are simultaneously inhabited / satisfiable.
* Lemma 1 gives exact `ASS-I-B` constraint count `79` vs `POP-I-B` constraint count `61`, and
  `ASS-S-B` clause count `103` vs `POP-S-B` clause count `45`. -/
theorem diamond_joint_witness :
    diamondGraph.edgeFinset.card = 5 ∧
    avgEdgeDist diamondGraph diamondDist = 9 / 5 ∧
    diamondGraph.Colorable 3 ∧
    ¬ diamondGraph.Colorable 2 ∧
    BandwidthColorable diamondGraph diamondDist 5 ∧
    (∃ x w, AssILPFullFeasible diamondGraph 4 x w ∧ assILPObj w ≤ 3) ∧
    (∃ y yq, PopILPFullFeasible diamondGraph 4 y yq ∧ popILPObj yq ≤ 3) ∧
    (∃ x y yq, PopHILPFeasible diamondGraph 4 x y yq ∧ popILPObj yq ≤ 3) ∧
    (∃ x zMax, AssBCPILPFeasible diamondGraph diamondDist 5 x zMax ∧ zMax ≤ 5) ∧
    (∃ y yq, PopBCPILPFeasible diamondGraph diamondDist 5 y yq ∧ popILPObj yq ≤ 5) ∧
    (∃ x y yq, PopHBCPILPFeasible diamondGraph diamondDist 5 x y yq ∧ popILPObj yq ≤ 5) ∧
    (assSAT diamondGraph 3).Satisfiable ∧
    (popSAT diamondGraph 3).Satisfiable ∧
    (popHSAT diamondGraph 3).Satisfiable ∧
    (assBCPSAT diamondGraph diamondDist 5).Satisfiable ∧
    (popBCPSAT diamondGraph diamondDist 5).Satisfiable ∧
    (popHBCPSAT diamondGraph diamondDist 5).Satisfiable ∧
    assBCPILPConstraintCount diamondGraph diamondDist 5 = 79 ∧
    popBCPILPConstraintCount diamondGraph 5 = 61 ∧
    (assBCPSAT diamondGraph diamondDist 5).length = 103 ∧
    (popBCPSAT diamondGraph diamondDist 5).length = 45 := by
  have hdist_eval : ∀ u v : Fin 4, diamondDist s(u, v) =
      if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) then 2
      else if (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) then 3
      else if (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1) then 2
      else 1 := fun _ _ ↦ rfl
  have hE : diamondGraph.edgeFinset =
      {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨0, by omega⟩, ⟨2, by omega⟩),
       s(⟨1, by omega⟩, ⟨2, by omega⟩), s(⟨1, by omega⟩, ⟨3, by omega⟩),
       s(⟨2, by omega⟩, ⟨3, by omega⟩)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with ⟨u, hu⟩
      rcases v with ⟨v, hv⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, diamondGraph, ne_eq,
        Fin.ext_iff]
      constructor <;> intro h <;> omega
  have hcardE : diamondGraph.edgeFinset.card = 5 := by
    rw [hE]
    decide
  have hsum_d : ∑ e ∈ diamondGraph.edgeFinset, (diamondDist e : ℚ) = 9 := by
    rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hdist_eval]
    norm_num
  have hsum_d2 : ∑ e ∈ diamondGraph.edgeFinset,
      ((diamondDist e : ℚ) ^ 2 - (diamondDist e : ℚ)) = 10 := by
    rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hdist_eval]
    norm_num
  have havg : avgEdgeDist diamondGraph diamondDist = 9 / 5 := by
    have hmul := card_mul_avgEdgeDist diamondGraph diamondDist
    rw [hcardE, hsum_d] at hmul
    norm_num at hmul
    linarith
  have hcol3 : diamondGraph.Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ if v.val = 0 then (0 : Fin 3)
               else if v.val = 1 then 1
               else if v.val = 2 then 2
               else 0) ?_⟩
    intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    simp only [diamondGraph, ne_eq, Fin.ext_iff] at hadj
    dsimp only
    split_ifs <;> first | decide | omega
  have hnot2 : ¬ diamondGraph.Colorable 2 := by
    rintro ⟨C⟩
    have h01 : C ⟨0, by omega⟩ ≠ C ⟨1, by omega⟩ := C.valid (by simp [diamondGraph])
    have h02 : C ⟨0, by omega⟩ ≠ C ⟨2, by omega⟩ := C.valid (by simp [diamondGraph])
    have h12 : C ⟨1, by omega⟩ ≠ C ⟨2, by omega⟩ := C.valid (by simp [diamondGraph])
    have h0 := (C ⟨0, by omega⟩).isLt
    have h1 := (C ⟨1, by omega⟩).isLt
    have h2 := (C ⟨2, by omega⟩).isLt
    have : (C ⟨0, by omega⟩).val ≠ (C ⟨1, by omega⟩).val := Fin.val_ne_of_ne h01
    have : (C ⟨0, by omega⟩).val ≠ (C ⟨2, by omega⟩).val := Fin.val_ne_of_ne h02
    have : (C ⟨1, by omega⟩).val ≠ (C ⟨2, by omega⟩).val := Fin.val_ne_of_ne h12
    omega
  have hbcp5 : BandwidthColorable diamondGraph diamondDist 5 := by
    refine ⟨⟨fun v ↦
      if v.val = 0 then ⟨0, by omega⟩
      else if v.val = 1 then ⟨2, by omega⟩
      else if v.val = 2 then ⟨3, by omega⟩
      else ⟨4, by omega⟩, ?_⟩⟩
    intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    rw [hdist_eval]
    simp only [diamondGraph, ne_eq, Fin.ext_iff, Nat.dist] at hadj ⊢
    split_ifs <;> dsimp only <;> omega
  have hpos : ∀ {u v : Fin 4}, diamondGraph.Adj u v → 1 ≤ diamondDist s(u, v) := by
    intro u v _
    rw [hdist_eval]
    split_ifs <;> omega
  have hd_bounds : ∀ e ∈ diamondGraph.edgeFinset, 1 ≤ diamondDist e ∧ diamondDist e ≤ 6 := by
    intro e he
    rw [hE] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [hdist_eval]
  have hILP_cnt : assBCPILPConstraintCount diamondGraph diamondDist 5 = 79 := by
    have hq := assBCPILP_constraintCount_eq diamondGraph diamondDist 5 hd_bounds
    rw [hcardE, havg, hsum_d2] at hq
    simp only [Fintype.card_fin] at hq
    have : (assBCPILPConstraintCount diamondGraph diamondDist 5 : ℚ) = (79 : ℚ) := by
      linarith
    exact_mod_cast this
  have hPOP_cnt : popBCPILPConstraintCount diamondGraph 5 = 61 := by
    rw [popBCPILP_constraintCount_eq diamondGraph (by omega), hcardE]
    simp
  have hSAT_ass : (assBCPSAT diamondGraph diamondDist 5).length = 103 := by
    have hq := assBCPSAT_length diamondGraph diamondDist (by omega) hd_bounds
    rw [hcardE, havg, hsum_d2] at hq
    have : ((assBCPSAT diamondGraph diamondDist 5).length : ℚ) = (103 : ℚ) := by
      linarith
    exact_mod_cast this
  have hSAT_pop : (popBCPSAT diamondGraph diamondDist 5).length = 45 := by
    rw [popBCPSAT_length diamondGraph diamondDist (by omega), hcardE]
  refine ⟨hcardE, havg, hcol3, hnot2, hbcp5,
    assILP_complete (k := 3) (by omega) hcol3,
    (popILP_iff_colorable (k := 3) (by omega) (by omega)).mpr hcol3,
    (popHILP_iff_colorable (k := 3) (by omega) (by omega)).mpr hcol3,
    (assBCPILP_iff_bandwidthColorable le_rfl).mpr hbcp5,
    (popBCPILP_iff_bandwidthColorable (by omega) le_rfl hpos).mpr hbcp5,
    (popHBCPILP_iff_bandwidthColorable (by omega) le_rfl hpos).mpr hbcp5,
    (assSAT_satisfiable_iff diamondGraph 3).mpr hcol3,
    (popSAT_satisfiable_iff diamondGraph (by omega)).mpr hcol3,
    (popHSAT_satisfiable_iff diamondGraph (by omega)).mpr hcol3,
    (assBCPSAT_satisfiable_iff diamondGraph diamondDist 5).mpr hbcp5,
    (popBCPSAT_satisfiable_iff diamondGraph diamondDist (by omega) hpos).mpr hbcp5,
    (popHBCPSAT_satisfiable_iff diamondGraph diamondDist (by omega) hpos).mpr hbcp5,
    hILP_cnt, hPOP_cnt, hSAT_ass, hSAT_pop⟩

end Papers.arxiv_2403_15961
