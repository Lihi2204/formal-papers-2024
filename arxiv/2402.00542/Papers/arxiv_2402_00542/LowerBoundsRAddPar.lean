module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Alexis de Colnet, Friedrich
   Slivovsky, Stefan Szeider, "Hardness of Random Reordered Encodings of Parity for Resolution
   and CDCL", arXiv:2402.00542, https://arxiv.org/abs/2402.00542. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00542.LowerBoundsRPar
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Three-Layer Graph Model and Resolution Lower Bounds for Random Parity Addition (`rAddPar`)

This module formalizes Section *The Graph Model and Lower Bounds — Lower Bounds for Random Parity
Addition* (lines 709–895 of `arXiv:2402.00542`), completely unconditionally under standard Lean
axioms:

* **Three-layer graph `H`**: `graphH` on `HVertex A B := Fin #A ⊕ Fin #B ⊕ Fin #(symmDiff A B)`.
* **Lemma `\label{lemma:tw_after_contraction_2}` (lines 720–722)**:
  `graphH_treewidth_le_rAddParEnds_add_six` (`tw(H) ≤ tw(rAddParEnds) + 6`).
* **Minor construction `m(H)` (lines 766–854, Figure `\label{fig:minor}`)**:
  `inducedPerm` and `minorH_treewidth_le_graphH` showing `G_{inducedPerm}` is a minor of `H`
  for *every* ordering `σ_c` of `A ∆ B` (including `idOrder` and `favorableOrder`).
* **Lemma `\label{lemma:obvious_lemma}` (lines 856–861)**:
  `lemma_obvious_lemma` showing that for fixed `A, B`, pushing uniform `(σ_a, σ_b)` through
  `inducedPerm` yields the exact uniform distribution on `Equiv.Perm (Fin #(A ∩ B))`.
* **Lemma `\label{lemma:3layers_high_tw}` (lines 863–868)**:
  `lemma_3layers_high_tw` showing `tw(H) ≥ α n` w.h.p. over uniform `(A, B, σ_a, σ_b)`.
* **Theorem 2 / `\label{theorem:hard_formulas_3layers}` (lines 279–281, 301–306, 877–895)**:
  `theorem_hard_formulas_3layers_general` (for any choice of `σ_c`), specialized to
  `theorem_hard_formulas_3layers` (`rAddParId`) and `theorem_hard_formulas_3layers_favorable`
  (`favorableOrder`).
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL Finset Filter Topology

/-! ### Three-Layer Graph `H` and Six-Edge Contraction -/

section ThreeLayerGraph

/-- Vertex type of the 3-layer graph `H` for `(A, B)`: positions along `σ_a` (`V`), along `σ_b`
(`V'`), and along `σ_c` (`V''`). -/
abbrev HVertex {n : ℕ} (A B : Finset (Fin n)) : Type :=
  Fin #A ⊕ Fin #B ⊕ Fin #(symmDiff A B)

/-- **Three-layer graph `H`** (Section *Lower Bounds for Random Parity Addition*, lines 717–718,
Example `\label{example:3_layer_graph}`): three paths along `σ_a`, `σ_b`, and `σ_c`, with cross
edges linking every pair of vertices representing the same input variable `x_i`. -/
def graphH {n : ℕ} (A B : Finset (Fin n))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    SimpleGraph (HVertex A B) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => pathAdj i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => pathAdj i j
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => pathAdj i j
    | Sum.inl i, Sum.inr (Sum.inl j) => (σ_a i).1 = (σ_b j).1
    | Sum.inr (Sum.inl j), Sum.inl i => (σ_a i).1 = (σ_b j).1
    | Sum.inl i, Sum.inr (Sum.inr k) => (σ_a i).1 = (σ_c k).1
    | Sum.inr (Sum.inr k), Sum.inl i => (σ_a i).1 = (σ_c k).1
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => (σ_b j).1 = (σ_c k).1
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => (σ_b j).1 = (σ_c k).1
  symm := ⟨fun u v h => by
    rcases u with i | (i | i) <;> rcases v with j | (j | j)
    · exact pathAdj_symm h
    · exact h
    · exact h
    · exact h
    · exact pathAdj_symm h
    · exact h
    · exact h
    · exact h
    · exact pathAdj_symm h⟩
  loopless := ⟨fun u h => by
    rcases u with i | (i | i) <;> exact pathAdj_irrefl _ h⟩

/-- **Lemma (`\label{lemma:tw_after_contraction_2}`, lines 720–722)**:
when `|A|, |B|, |A ∆ B| ≥ 3`, contracting the six terminal edges (two on each of the three paths)
of `H` yields the Tseitin graph of `\rAddPar(a, b, \sigma_c)`, so
`tw(H) ≤ tw(rAddParEnds) + 6`. -/
theorem graphH_treewidth_le_rAddParEnds_add_six {n : ℕ} (A B : Finset (Fin n))
    (hA : 3 ≤ #A) (hB : 3 ≤ #B) (hC : 3 ≤ #(symmDiff A B))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    (graphH A B σ_a σ_b σ_c).treewidth ≤
      (Multigraph.toSimpleGraph (rAddParEnds A B hA hB hC σ_a σ_b σ_c)).treewidth + 6 := by
  let f : HVertex A B → RAddParVertex A B :=
    Sum.map (gateOfPos #A hA) (Sum.map (gateOfPos #B hB) (gateOfPos #(symmDiff A B) hC))
  have hgate_step : ∀ {m : ℕ} (hm : 3 ≤ m) {i j : Fin m}, pathAdj i j →
      gateOfPos m hm i = gateOfPos m hm j ∨
        (gateOfPos m hm i).val + 1 = (gateOfPos m hm j).val ∨
        (gateOfPos m hm j).val + 1 = (gateOfPos m hm i).val := by
    intro m hm i j hij
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.ext_iff, gateOfPos_val]
    rcases pathAdj_iff.1 hij with h | h <;> omega
  have hgate_surj : ∀ {m : ℕ} (hm : 3 ≤ m), Function.Surjective (gateOfPos m hm) := by
    intro m hm g
    exact ⟨⟨g.val + 1, by have := g.isLt; omega⟩, Fin.ext (by
      have := g.isLt; rw [gateOfPos_val]; dsimp; omega)⟩
  have hmap : ∀ ⦃u v : HVertex A B⦄, (graphH A B σ_a σ_b σ_c).Adj u v →
      f u = f v ∨ (Multigraph.toSimpleGraph (rAddParEnds A B hA hB hC σ_a σ_b σ_c)).Adj
        (f u) (f v) := by
    intro u v huv
    rcases u with i | (i | i) <;> rcases v with j | (j | j)
    · -- A-path
      rcases hgate_step hA huv with heq | h1 | h2
      · exact Or.inl (by simp [f, heq])
      · right
        refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
          have := congrArg Fin.val (Sum.inl.inj h); omega,
          .tseitinA ⟨(gateOfPos #A hA i).val, by have := (gateOfPos #A hA j).isLt; omega⟩, ?_⟩
        rw [rAddParEnds_tseitin.1]
        simp only [f, Sum.map_inl]
        have hfst : (⟨(gateOfPos #A hA i).val, by have := (gateOfPos #A hA i).isLt; omega⟩ :
            Fin (#A - 2)) = gateOfPos #A hA i := Fin.ext rfl
        have hsnd : (⟨(gateOfPos #A hA i).val + 1, by have := (gateOfPos #A hA j).isLt; omega⟩ :
            Fin (#A - 2)) = gateOfPos #A hA j := Fin.ext h1
        rw [hfst, hsnd]
      · right
        refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
          have := congrArg Fin.val (Sum.inl.inj h); omega,
          .tseitinA ⟨(gateOfPos #A hA j).val, by have := (gateOfPos #A hA i).isLt; omega⟩, ?_⟩
        rw [Sym2.eq_swap, rAddParEnds_tseitin.1]; simp only [f, Sum.map_inl]
        have hfst : (⟨(gateOfPos #A hA j).val, by have := (gateOfPos #A hA j).isLt; omega⟩ :
            Fin (#A - 2)) = gateOfPos #A hA j := Fin.ext rfl
        have hsnd : (⟨(gateOfPos #A hA j).val + 1, by have := (gateOfPos #A hA i).isLt; omega⟩ :
            Fin (#A - 2)) = gateOfPos #A hA i := Fin.ext h2
        rw [hfst, hsnd]
    · -- A-B cross edge
      right
      have hmem : (σ_a i).1 ∈ A ∪ B := Finset.mem_union_left _ (σ_a i).2
      have ha : (σ_a i).1 ∈ A := (σ_a i).2
      have hb : (σ_a i).1 ∈ B := huv ▸ (σ_b j).2
      refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [f], .input ⟨(σ_a i).1, hmem⟩, ?_⟩
      rw [rAddParEnds_input_inter ha hb]
      simp only [f, Sum.map_inl, Sum.map_inr]
      have hia : σ_a.symm ⟨(σ_a i).1, ha⟩ = i := by simp
      have hjb : σ_b.symm ⟨(σ_a i).1, hb⟩ = j := by
        apply σ_b.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]; exact huv
      rw [hia, hjb]
    · -- A-C cross edge
      right
      have hmem : (σ_a i).1 ∈ A ∪ B := Finset.mem_union_left _ (σ_a i).2
      have ha : (σ_a i).1 ∈ A := (σ_a i).2
      have hc : (σ_a i).1 ∈ symmDiff A B := huv ▸ (σ_c j).2
      have hb : (σ_a i).1 ∉ B := by
        rcases Finset.mem_symmDiff.1 hc with ⟨_, hnb⟩ | ⟨_, hna⟩
        · exact hnb
        · exact (hna ha).elim
      refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [f], .input ⟨(σ_a i).1, hmem⟩, ?_⟩
      rw [rAddParEnds_input_left ha hb]
      simp only [f, Sum.map_inl, Sum.map_inr]
      have hia : σ_a.symm ⟨(σ_a i).1, ha⟩ = i := by simp
      have hjc : σ_c.symm ⟨(σ_a i).1, Finset.mem_symmDiff.2 (Or.inl ⟨ha, hb⟩)⟩ = j := by
        apply σ_c.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]; exact huv
      rw [hia, hjc]
    · -- B-A cross edge
      right
      have hmem : (σ_a j).1 ∈ A ∪ B := Finset.mem_union_left _ (σ_a j).2
      have ha : (σ_a j).1 ∈ A := (σ_a j).2
      have hb : (σ_a j).1 ∈ B := huv ▸ (σ_b i).2
      refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [f], .input ⟨(σ_a j).1, hmem⟩, ?_⟩
      rw [Sym2.eq_swap, rAddParEnds_input_inter ha hb]
      simp only [f, Sum.map_inl, Sum.map_inr]
      have hja : σ_a.symm ⟨(σ_a j).1, ha⟩ = j := by simp
      have hib : σ_b.symm ⟨(σ_a j).1, hb⟩ = i := by
        apply σ_b.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]; exact huv
      rw [hja, hib]
    · -- B-path
      rcases hgate_step hB huv with heq | h1 | h2
      · exact Or.inl (by simp [f, heq])
      · right
        refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
          have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); omega,
          .tseitinB ⟨(gateOfPos #B hB i).val, by have := (gateOfPos #B hB j).isLt; omega⟩, ?_⟩
        rw [rAddParEnds_tseitin.2.1]
        simp only [f, Sum.map_inr, Sum.map_inl]
        have hfst : (⟨(gateOfPos #B hB i).val, by have := (gateOfPos #B hB i).isLt; omega⟩ :
            Fin (#B - 2)) = gateOfPos #B hB i := Fin.ext rfl
        have hsnd : (⟨(gateOfPos #B hB i).val + 1, by have := (gateOfPos #B hB j).isLt; omega⟩ :
            Fin (#B - 2)) = gateOfPos #B hB j := Fin.ext h1
        rw [hfst, hsnd]
      · right
        refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
          have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); omega,
          .tseitinB ⟨(gateOfPos #B hB j).val, by have := (gateOfPos #B hB i).isLt; omega⟩, ?_⟩
        rw [Sym2.eq_swap, rAddParEnds_tseitin.2.1]; simp only [f, Sum.map_inr, Sum.map_inl]
        have hfst : (⟨(gateOfPos #B hB j).val, by have := (gateOfPos #B hB j).isLt; omega⟩ :
            Fin (#B - 2)) = gateOfPos #B hB j := Fin.ext rfl
        have hsnd : (⟨(gateOfPos #B hB j).val + 1, by have := (gateOfPos #B hB i).isLt; omega⟩ :
            Fin (#B - 2)) = gateOfPos #B hB i := Fin.ext h2
        rw [hfst, hsnd]
    · -- B-C cross edge
      right
      have hmem : (σ_b i).1 ∈ A ∪ B := Finset.mem_union_right _ (σ_b i).2
      have hb : (σ_b i).1 ∈ B := (σ_b i).2
      have hc : (σ_b i).1 ∈ symmDiff A B := huv ▸ (σ_c j).2
      have ha : (σ_b i).1 ∉ A := by
        rcases Finset.mem_symmDiff.1 hc with ⟨_, hnb⟩ | ⟨_, hna⟩
        · exact (hnb hb).elim
        · exact hna
      refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [f], .input ⟨(σ_b i).1, hmem⟩, ?_⟩
      rw [rAddParEnds_input_right ha hb]
      simp only [f, Sum.map_inr, Sum.map_inl]
      have hib : σ_b.symm ⟨(σ_b i).1, hb⟩ = i := by
        apply σ_b.injective; apply Subtype.ext; simp
      have hjc : σ_c.symm ⟨(σ_b i).1, Finset.mem_symmDiff.2 (Or.inr ⟨hb, ha⟩)⟩ = j := by
        apply σ_c.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]; exact huv
      rw [hib, hjc]
    · -- C-A cross edge
      right
      have hmem : (σ_a j).1 ∈ A ∪ B := Finset.mem_union_left _ (σ_a j).2
      have ha : (σ_a j).1 ∈ A := (σ_a j).2
      have hc : (σ_a j).1 ∈ symmDiff A B := huv ▸ (σ_c i).2
      have hb : (σ_a j).1 ∉ B := by
        rcases Finset.mem_symmDiff.1 hc with ⟨_, hnb⟩ | ⟨_, hna⟩
        · exact hnb
        · exact (hna ha).elim
      refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [f], .input ⟨(σ_a j).1, hmem⟩, ?_⟩
      rw [Sym2.eq_swap, rAddParEnds_input_left ha hb]
      simp only [f, Sum.map_inl, Sum.map_inr]
      have hja : σ_a.symm ⟨(σ_a j).1, ha⟩ = j := by simp
      have hic : σ_c.symm ⟨(σ_a j).1, Finset.mem_symmDiff.2 (Or.inl ⟨ha, hb⟩)⟩ = i := by
        apply σ_c.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]; exact huv
      rw [hja, hic]
    · -- C-B cross edge
      right
      have hmem : (σ_b j).1 ∈ A ∪ B := Finset.mem_union_right _ (σ_b j).2
      have hb : (σ_b j).1 ∈ B := (σ_b j).2
      have hc : (σ_b j).1 ∈ symmDiff A B := huv ▸ (σ_c i).2
      have ha : (σ_b j).1 ∉ A := by
        rcases Finset.mem_symmDiff.1 hc with ⟨_, hnb⟩ | ⟨_, hna⟩
        · exact (hnb hb).elim
        · exact hna
      refine Multigraph.toSimpleGraph_adj.2 ⟨by simp [f], .input ⟨(σ_b j).1, hmem⟩, ?_⟩
      rw [Sym2.eq_swap, rAddParEnds_input_right ha hb]
      simp only [f, Sum.map_inr, Sum.map_inl]
      have hjb : σ_b.symm ⟨(σ_b j).1, hb⟩ = j := by
        apply σ_b.injective; apply Subtype.ext; simp
      have hic : σ_c.symm ⟨(σ_b j).1, Finset.mem_symmDiff.2 (Or.inr ⟨hb, ha⟩)⟩ = i := by
        apply σ_c.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]; exact huv
      rw [hjb, hic]
    · -- C-path
      rcases hgate_step hC huv with heq | h1 | h2
      · exact Or.inl (by simp [f, heq])
      · right
        refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
          have := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h)); omega,
          .tseitinC ⟨(gateOfPos #(symmDiff A B) hC i).val,
            by have := (gateOfPos #(symmDiff A B) hC j).isLt; omega⟩, ?_⟩
        rw [rAddParEnds_tseitin.2.2]
        simp only [f, Sum.map_inr]
        have hfst : (⟨(gateOfPos #(symmDiff A B) hC i).val,
            by have := (gateOfPos #(symmDiff A B) hC i).isLt; omega⟩ :
            Fin (#(symmDiff A B) - 2)) = gateOfPos #(symmDiff A B) hC i := Fin.ext rfl
        have hsnd : (⟨(gateOfPos #(symmDiff A B) hC i).val + 1,
            by have := (gateOfPos #(symmDiff A B) hC j).isLt; omega⟩ :
            Fin (#(symmDiff A B) - 2)) = gateOfPos #(symmDiff A B) hC j := Fin.ext h1
        rw [hfst, hsnd]
      · right
        refine Multigraph.toSimpleGraph_adj.2 ⟨fun h => by
          have := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h)); omega,
          .tseitinC ⟨(gateOfPos #(symmDiff A B) hC j).val,
            by have := (gateOfPos #(symmDiff A B) hC i).isLt; omega⟩, ?_⟩
        rw [Sym2.eq_swap, rAddParEnds_tseitin.2.2]; simp only [f, Sum.map_inr]
        have hfst : (⟨(gateOfPos #(symmDiff A B) hC j).val,
            by have := (gateOfPos #(symmDiff A B) hC j).isLt; omega⟩ :
            Fin (#(symmDiff A B) - 2)) = gateOfPos #(symmDiff A B) hC j := Fin.ext rfl
        have hsnd : (⟨(gateOfPos #(symmDiff A B) hC j).val + 1,
            by have := (gateOfPos #(symmDiff A B) hC i).isLt; omega⟩ :
            Fin (#(symmDiff A B) - 2)) = gateOfPos #(symmDiff A B) hC i := Fin.ext h2
        rw [hfst, hsnd]
  have hsurj : Function.Surjective f :=
    Sum.map_surjective.2 ⟨hgate_surj hA, Sum.map_surjective.2 ⟨hgate_surj hB, hgate_surj hC⟩⟩
  refine treewidth_le_of_quotient_excess f hmap ?_
  rw [sum_fiber_sub_one_of_surjective f hsurj]
  simp only [HVertex, Fintype.card_sum, Fintype.card_fin]
  omega

end ThreeLayerGraph

/-! ### Minor `m(H)` and Exact Uniformity on `A ∩ B` -/

section MinorAndUniformity

/-- The positions along `σ : Fin #S ≃ S` whose variable also lies in `T`. -/
def interPositions {n : ℕ} (S T : Finset (Fin n)) (σ : Fin #S ≃ S) : Finset (Fin #S) :=
  Finset.univ.filter fun p : Fin #S => (σ p).1 ∈ T

/-- Cardinality of `interPositions S T σ` equals `#(S ∩ T)`. -/
theorem card_interPositions {n : ℕ} (S T : Finset (Fin n)) (σ : Fin #S ≃ S) :
    #(interPositions S T σ) = #(S ∩ T) := by
  have himg : (interPositions S T σ).image (fun p => (σ p).1) = S ∩ T := by
    ext x
    simp only [interPositions, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter]
    constructor
    · rintro ⟨p, hpT, rfl⟩
      exact ⟨(σ p).2, hpT⟩
    · rintro ⟨hxS, hxT⟩
      exact ⟨σ.symm ⟨x, hxS⟩, by simpa using hxT, by simp⟩
  rw [← himg, Finset.card_image_of_injective _ fun p₁ p₂ h => σ.injective (Subtype.ext h)]

/-- Increasing enumeration `Fin #(S ∩ T) ↪o Fin #S` of positions along `σ` hitting `S ∩ T`. -/
def interOrderEmb {n : ℕ} (S T : Finset (Fin n)) (σ : Fin #S ≃ S) :
    Fin #(S ∩ T) ↪o Fin #S :=
  (interPositions S T σ).orderEmbOfFin (card_interPositions S T σ)

/-- Equivalence `Fin #(S ∩ T) ≃ ↥(S ∩ T)` giving the `σ`-induced order on `S ∩ T`. -/
noncomputable def interOrderEquiv {n : ℕ} (S T : Finset (Fin n)) (σ : Fin #S ≃ S) :
    Fin #(S ∩ T) ≃ ↥(S ∩ T) :=
  Equiv.ofBijective
    (fun i => ⟨(σ (interOrderEmb S T σ i)).1,
      Finset.mem_inter.2 ⟨(σ _).2,
        (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ (card_interPositions S T σ) i)).2⟩⟩)
    (by
      have hinj : Function.Injective fun i : Fin #(S ∩ T) =>
          (⟨(σ (interOrderEmb S T σ i)).1,
            Finset.mem_inter.2 ⟨(σ _).2,
              (Finset.mem_filter.1
                (Finset.orderEmbOfFin_mem _ (card_interPositions S T σ) i)).2⟩⟩ : ↥(S ∩ T)) := by
        intro i₁ i₂ h
        have hv : (σ (interOrderEmb S T σ i₁)).1 = (σ (interOrderEmb S T σ i₂)).1 :=
          congrArg (fun x : ↥(S ∩ T) => x.1) h
        exact (interOrderEmb S T σ).injective (σ.injective (Subtype.ext hv))
      exact (Fintype.bijective_iff_injective_and_card _).2
        ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe]⟩)

/-- The induced relative permutation `σ ∈ Equiv.Perm (Fin #(A ∩ B))` between the order of `A ∩ B`
inside `σ_a` and its order inside `σ_b` (Figure `\label{fig:minor}`, Lemma
`\label{lemma:obvious_lemma}`). -/
noncomputable def inducedPerm {n : ℕ} (A B : Finset (Fin n)) (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) :
    Equiv.Perm (Fin #(A ∩ B)) :=
  let eA : Fin #(A ∩ B) ≃ ↥(A ∩ B) := interOrderEquiv A B σ_a
  let eB : Fin #(A ∩ B) ≃ ↥(A ∩ B) :=
    (Equiv.cast (congrArg Fin (congrArg Finset.card (Finset.inter_comm A B)))).trans
      ((interOrderEquiv B A σ_b).trans
        (Equiv.subtypeEquivRight fun _ => by simp [Finset.inter_comm]))
  eB.trans eA.symm

/-- Path graph on `Fin m`. -/
private def pathGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj := pathAdj
  symm := ⟨fun _ _ h => pathAdj_symm h⟩
  loopless := ⟨fun _ h => pathAdj_irrefl _ h⟩

/-- Helper: contiguous interval `[a, b]` on `Fin m` is connected under `pathAdj`. -/
private theorem pathAdj_interval_preconnected {m : ℕ} (a b : ℕ) :
    ((pathGraph m).induce ({p : Fin m | a ≤ p.val ∧ p.val ≤ b} : Set (Fin m))).Preconnected := by
  have hup : ∀ (d : ℕ) (x y : ↥({p : Fin m | a ≤ p.val ∧ p.val ≤ b} : Set (Fin m))),
      x.1.val + d = y.1.val → ((pathGraph m).induce _).Reachable x y := by
    intro d
    induction d with
    | zero =>
      intro x y h
      have hxy : x = y := Subtype.ext (Fin.ext (by omega))
      rw [hxy]
    | succ d ih =>
      intro x y h
      let z : ↥({p : Fin m | a ≤ p.val ∧ p.val ≤ b} : Set (Fin m)) :=
        ⟨⟨x.1.val + 1, by have := y.1.isLt; omega⟩, by
          have hx1 := x.2.1; have hy2 := y.2.2; exact ⟨by dsimp; omega, by dsimp; omega⟩⟩
      have hadj : ((pathGraph m).induce _).Adj x z := pathAdj_iff.2 (Or.inl rfl)
      exact (SimpleGraph.Adj.reachable hadj).trans (ih z y (by dsimp [z]; omega))
  intro x y
  rcases le_total x.1.val y.1.val with h | h
  · exact hup (y.1.val - x.1.val) x y (by omega)
  · exact (hup (x.1.val - y.1.val) y x (by omega)).symm

/-- **Minor embedding `m(H) ≃ G_{inducedPerm}` into `H`** (lines 766–854, Figure
`\label{fig:minor}`): for *every* ordering `σ_c` of `A ∆ B`, `G_{inducedPerm A B σ_a σ_b}` is a
minor of `graphH A B σ_a σ_b σ_c`, so `tw(G_{inducedPerm}) ≤ tw(H)`. -/
theorem minorH_treewidth_le_graphH {n : ℕ} (A B : Finset (Fin n))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (σ_c : Fin #(symmDiff A B) ≃ ↥(symmDiff A B)) :
    (graphG #(A ∩ B) (inducedPerm A B σ_a σ_b)).treewidth ≤
      (graphH A B σ_a σ_b σ_c).treewidth := by
  classical
  let k := #(A ∩ B)
  let posA : Fin k ↪o Fin #A := interOrderEmb A B σ_a
  let hcomm : #(A ∩ B) = #(B ∩ A) := congrArg Finset.card (Finset.inter_comm A B)
  let posB : Fin k ↪o Fin #B :=
    ⟨⟨fun j => interOrderEmb B A σ_b ⟨j.val, hcomm ▸ j.isLt⟩,
      fun j₁ j₂ h => Fin.ext (by
        have heq := (interOrderEmb B A σ_b).injective h
        exact congrArg (Fin.val (n := #(B ∩ A))) heq)⟩,
     fun {j₁ j₂} => (interOrderEmb B A σ_b).le_iff_le⟩
  let upperA (i : Fin k) : ℕ :=
    if h : i.val + 1 < k then (posA ⟨i.val + 1, h⟩).val - 1 else (posA i).val
  let upperB (j : Fin k) : ℕ :=
    if h : j.val + 1 < k then (posB ⟨j.val + 1, h⟩).val - 1 else (posB j).val
  have hA_le : ∀ i : Fin k, (posA i).val ≤ upperA i := fun i => by
    dsimp only [upperA]
    split_ifs with h
    · have hlt : posA i < posA ⟨i.val + 1, h⟩ :=
        posA.strictMono (Fin.mk_lt_mk.2 (by omega))
      exact Nat.le_sub_one_of_lt hlt
    · exact le_rfl
  have hB_le : ∀ j : Fin k, (posB j).val ≤ upperB j := fun j => by
    dsimp only [upperB]
    split_ifs with h
    · have hlt : posB j < posB ⟨j.val + 1, h⟩ :=
        posB.strictMono (Fin.mk_lt_mk.2 (by omega))
      exact Nat.le_sub_one_of_lt hlt
    · exact le_rfl
  let branchA (i : Fin k) : Finset (HVertex A B) :=
    (Finset.univ.filter fun p : Fin #A => (posA i).val ≤ p.val ∧ p.val ≤ upperA i).image Sum.inl
  let branchB (j : Fin k) : Finset (HVertex A B) :=
    (Finset.univ.filter fun q : Fin #B => (posB j).val ≤ q.val ∧ q.val ≤ upperB j).image
      (fun q => Sum.inr (Sum.inl q))
  have hmatch_aux : ∀ (i₁ j : Fin k), inducedPerm A B σ_a σ_b j = i₁ →
      (σ_a (posA i₁)).1 = (σ_b (posB j)).1 := fun i₁ j heq => by
    have h1 : interOrderEquiv A B σ_a (inducedPerm A B σ_a σ_b j) = interOrderEquiv A B σ_a i₁ :=
      congrArg _ heq
    have h2 : (interOrderEquiv A B σ_a (inducedPerm A B σ_a σ_b j)).1 = (σ_b (posB j)).1 := by
      simp only [inducedPerm, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.subtypeEquivRight_apply, interOrderEquiv, Equiv.ofBijective_apply]
      change (σ_b (interOrderEmb B A σ_b (Equiv.cast _ j))).1 =
        (σ_b (interOrderEmb B A σ_b ⟨j.val, hcomm ▸ j.isLt⟩)).1
      congr 3
      have hval : ∀ {a b : ℕ} (h : a = b) (x : Fin a), (cast (congrArg Fin h) x).val = x.val := by
        rintro a _ rfl x; rfl
      exact Fin.ext (by rw [Equiv.cast_apply]; exact hval hcomm j)
    exact (congrArg Subtype.val h1).symm.trans h2
  refine treewidth_le_of_minorModel
    { branch := Sum.elim branchA branchB
      nonempty := fun w => by
        cases w with
        | inl i =>
          exact ⟨Sum.inl (posA i), Finset.mem_image.2
            ⟨posA i, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hA_le i⟩, rfl⟩⟩
        | inr j =>
          exact ⟨Sum.inr (Sum.inl (posB j)), Finset.mem_image.2
            ⟨posB j, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hB_le j⟩, rfl⟩⟩
      disjoint := fun w₁ w₂ hne => by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        cases w₁ with
        | inl i₁ =>
          cases w₂ with
          | inl i₂ =>
            obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.1 hx1
            obtain ⟨p₂, hp₂, hpEq⟩ := Finset.mem_image.1 hx2
            have hpeq : p₂ = p₁ := Sum.inl.inj hpEq
            subst hpeq
            have h1 := (Finset.mem_filter.1 hp₁).2
            have h2 := (Finset.mem_filter.1 hp₂).2
            have hne' : i₁.val ≠ i₂.val := fun h => hne (congrArg Sum.inl (Fin.ext h))
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · have hlt' : i₁.val + 1 < k := by have := i₂.isLt; omega
              have hle : (⟨i₁.val + 1, hlt'⟩ : Fin k) ≤ i₂ := Fin.mk_le_mk.2 (by omega)
              have hpos : (posA ⟨i₁.val + 1, hlt'⟩).val ≤ (posA i₂).val := posA.monotone hle
              have hpos_gt : (posA i₁).val < (posA ⟨i₁.val + 1, hlt'⟩).val :=
                posA.strictMono (Fin.mk_lt_mk.2 (by omega))
              dsimp only [upperA] at h1
              simp only [hlt', ↓reduceDIte] at h1
              omega
            · have hlt' : i₂.val + 1 < k := by have := i₁.isLt; omega
              have hle : (⟨i₂.val + 1, hlt'⟩ : Fin k) ≤ i₁ := Fin.mk_le_mk.2 (by omega)
              have hpos : (posA ⟨i₂.val + 1, hlt'⟩).val ≤ (posA i₁).val := posA.monotone hle
              have hpos_gt : (posA i₂).val < (posA ⟨i₂.val + 1, hlt'⟩).val :=
                posA.strictMono (Fin.mk_lt_mk.2 (by omega))
              dsimp only [upperA] at h2
              simp only [hlt', ↓reduceDIte] at h2
              omega
          | inr j₂ =>
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx1
            obtain ⟨_, _, h⟩ := Finset.mem_image.1 hx2
            exact absurd h (by simp)
        | inr j₁ =>
          cases w₂ with
          | inl i₂ =>
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx1
            obtain ⟨_, _, h⟩ := Finset.mem_image.1 hx2
            exact absurd h (by simp)
          | inr j₂ =>
            obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hx1
            obtain ⟨q₂, hq₂, hqEq⟩ := Finset.mem_image.1 hx2
            have hqeq : q₂ = q₁ := Sum.inl.inj (Sum.inr.inj hqEq)
            subst hqeq
            have h1 := (Finset.mem_filter.1 hq₁).2
            have h2 := (Finset.mem_filter.1 hq₂).2
            have hne' : j₁.val ≠ j₂.val := fun h => hne (congrArg Sum.inr (Fin.ext h))
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · have hlt' : j₁.val + 1 < k := by have := j₂.isLt; omega
              have hle : (⟨j₁.val + 1, hlt'⟩ : Fin k) ≤ j₂ := Fin.mk_le_mk.2 (by omega)
              have hpos : (posB ⟨j₁.val + 1, hlt'⟩).val ≤ (posB j₂).val := posB.monotone hle
              have hpos_gt : (posB j₁).val < (posB ⟨j₁.val + 1, hlt'⟩).val :=
                posB.strictMono (Fin.mk_lt_mk.2 (by omega))
              dsimp only [upperB] at h1
              simp only [hlt', ↓reduceDIte] at h1
              omega
            · have hlt' : j₂.val + 1 < k := by have := j₁.isLt; omega
              have hle : (⟨j₂.val + 1, hlt'⟩ : Fin k) ≤ j₁ := Fin.mk_le_mk.2 (by omega)
              have hpos : (posB ⟨j₂.val + 1, hlt'⟩).val ≤ (posB j₁).val := posB.monotone hle
              have hpos_gt : (posB j₂).val < (posB ⟨j₂.val + 1, hlt'⟩).val :=
                posB.strictMono (Fin.mk_lt_mk.2 (by omega))
              dsimp only [upperB] at h2
              simp only [hlt', ↓reduceDIte] at h2
              omega
      preconnected := fun w => by
        cases w with
        | inl i =>
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
          obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
          have hpre := pathAdj_interval_preconnected (m := #A) (posA i).val (upperA i)
            ⟨p₁, (Finset.mem_filter.1 hp₁).2⟩ ⟨p₂, (Finset.mem_filter.1 hp₂).2⟩
          let emb : ((pathGraph #A).induce
                {p : Fin #A | (posA i).val ≤ p.val ∧ p.val ≤ upperA i}) →g
              (graphH A B σ_a σ_b σ_c).induce (branchA i : Set (HVertex A B)) :=
            { toFun := fun p => ⟨Sum.inl p.1, Finset.mem_coe.2 (Finset.mem_image.2
                ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩, rfl⟩)⟩
              map_rel' := fun h => h }
          exact hpre.map emb
        | inr j =>
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
          obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
          have hpre := pathAdj_interval_preconnected (m := #B) (posB j).val (upperB j)
            ⟨q₁, (Finset.mem_filter.1 hq₁).2⟩ ⟨q₂, (Finset.mem_filter.1 hq₂).2⟩
          let emb : ((pathGraph #B).induce
                {q : Fin #B | (posB j).val ≤ q.val ∧ q.val ≤ upperB j}) →g
              (graphH A B σ_a σ_b σ_c).induce (branchB j : Set (HVertex A B)) :=
            { toFun := fun q => ⟨Sum.inr (Sum.inl q.1), Finset.mem_coe.2 (Finset.mem_image.2
                ⟨q.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2⟩, rfl⟩)⟩
              map_rel' := fun h => h }
          exact hpre.map emb
      adj_witness := fun u v huv => by
        cases u with
        | inl i₁ =>
          cases v with
          | inl i₂ =>
            rcases pathAdj_iff.1 (graphG_adj_inl_inl.1 huv) with h1 | h2
            · have hlt : i₁.val + 1 < k := by rw [h1]; exact i₂.isLt
              have hi2 : (⟨i₁.val + 1, hlt⟩ : Fin k) = i₂ := Fin.ext h1
              have hpos_lt : (posA i₁).val < (posA i₂).val :=
                posA.strictMono (Fin.mk_lt_mk.2 (by omega))
              let p : Fin #A := ⟨(posA i₂).val - 1, by have := (posA i₂).isLt; omega⟩
              refine ⟨Sum.inl p, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                by dsimp [p]; omega, ?_⟩, rfl⟩, Sum.inl (posA i₂), Finset.mem_image.2 ⟨posA i₂,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hA_le i₂⟩, rfl⟩,
                pathAdj_iff.2 (Or.inl (by dsimp [p]; omega))⟩
              dsimp only [upperA, p]; simp only [hlt, ↓reduceDIte, hi2, le_rfl]
            · have hlt : i₂.val + 1 < k := by rw [h2]; exact i₁.isLt
              have hi1 : (⟨i₂.val + 1, hlt⟩ : Fin k) = i₁ := Fin.ext h2
              have hpos_lt : (posA i₂).val < (posA i₁).val :=
                posA.strictMono (Fin.mk_lt_mk.2 (by omega))
              let p : Fin #A := ⟨(posA i₁).val - 1, by have := (posA i₁).isLt; omega⟩
              refine ⟨Sum.inl (posA i₁), Finset.mem_image.2 ⟨posA i₁, Finset.mem_filter.2
                ⟨Finset.mem_univ _, le_rfl, hA_le i₁⟩, rfl⟩, Sum.inl p, Finset.mem_image.2
                ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [p]; omega, ?_⟩, rfl⟩,
                pathAdj_iff.2 (Or.inr (by dsimp [p]; omega))⟩
              dsimp only [upperA, p]; simp only [hlt, ↓reduceDIte, hi1, le_rfl]
          | inr j =>
            exact ⟨Sum.inl (posA i₁), Finset.mem_image.2 ⟨posA i₁, Finset.mem_filter.2
              ⟨Finset.mem_univ _, le_rfl, hA_le i₁⟩, rfl⟩,
              Sum.inr (Sum.inl (posB j)), Finset.mem_image.2 ⟨posB j, Finset.mem_filter.2
              ⟨Finset.mem_univ _, le_rfl, hB_le j⟩, rfl⟩,
              hmatch_aux i₁ j (graphG_adj_inl_inr.1 huv)⟩
        | inr j =>
          cases v with
          | inl i₁ =>
            exact ⟨Sum.inr (Sum.inl (posB j)), Finset.mem_image.2 ⟨posB j, Finset.mem_filter.2
              ⟨Finset.mem_univ _, le_rfl, hB_le j⟩, rfl⟩,
              Sum.inl (posA i₁), Finset.mem_image.2 ⟨posA i₁, Finset.mem_filter.2
              ⟨Finset.mem_univ _, le_rfl, hA_le i₁⟩, rfl⟩,
              hmatch_aux i₁ j (graphG_adj_inr_inl.1 huv)⟩
          | inr j₂ =>
            rcases pathAdj_iff.1 (graphG_adj_inr_inr.1 huv) with h1 | h2
            · have hlt : j.val + 1 < k := by rw [h1]; exact j₂.isLt
              have hj2 : (⟨j.val + 1, hlt⟩ : Fin k) = j₂ := Fin.ext h1
              have hpos_lt : (posB j).val < (posB j₂).val :=
                posB.strictMono (Fin.mk_lt_mk.2 (by omega))
              let q : Fin #B := ⟨(posB j₂).val - 1, by have := (posB j₂).isLt; omega⟩
              refine ⟨Sum.inr (Sum.inl q), Finset.mem_image.2 ⟨q, Finset.mem_filter.2
                ⟨Finset.mem_univ _, by dsimp [q]; omega, ?_⟩, rfl⟩, Sum.inr (Sum.inl (posB j₂)),
                Finset.mem_image.2 ⟨posB j₂, Finset.mem_filter.2
                ⟨Finset.mem_univ _, le_rfl, hB_le j₂⟩, rfl⟩,
                pathAdj_iff.2 (Or.inl (by dsimp [q]; omega))⟩
              dsimp only [upperB, q]; simp only [hlt, ↓reduceDIte, hj2, le_rfl]
            · have hlt : j₂.val + 1 < k := by rw [h2]; exact j.isLt
              have hj1 : (⟨j₂.val + 1, hlt⟩ : Fin k) = j := Fin.ext h2
              have hpos_lt : (posB j₂).val < (posB j).val :=
                posB.strictMono (Fin.mk_lt_mk.2 (by omega))
              let q : Fin #B := ⟨(posB j).val - 1, by have := (posB j).isLt; omega⟩
              refine ⟨Sum.inr (Sum.inl (posB j)), Finset.mem_image.2 ⟨posB j, Finset.mem_filter.2
                ⟨Finset.mem_univ _, le_rfl, hB_le j⟩, rfl⟩, Sum.inr (Sum.inl q),
                Finset.mem_image.2 ⟨q, Finset.mem_filter.2
                  ⟨Finset.mem_univ _, by dsimp [q]; omega, ?_⟩, rfl⟩,
                pathAdj_iff.2 (Or.inr (by dsimp [q]; omega))⟩
              dsimp only [upperB, q]; simp only [hlt, ↓reduceDIte, hj1, le_rfl] }

/-- Extend a permutation of `A ∩ B` to a permutation of `B` fixing `B \ A` pointwise. -/
private def extendInterPerm {n : ℕ} (A B : Finset (Fin n)) (π : Equiv.Perm ↥(A ∩ B)) :
    Equiv.Perm ↥B where
  toFun x :=
    if hx : x.1 ∈ A then ⟨(π ⟨x.1, Finset.mem_inter.2 ⟨hx, x.2⟩⟩).1,
      (Finset.mem_inter.1 (π ⟨x.1, Finset.mem_inter.2 ⟨hx, x.2⟩⟩).2).2⟩
    else x
  invFun x :=
    if hx : x.1 ∈ A then ⟨(π.symm ⟨x.1, Finset.mem_inter.2 ⟨hx, x.2⟩⟩).1,
      (Finset.mem_inter.1 (π.symm ⟨x.1, Finset.mem_inter.2 ⟨hx, x.2⟩⟩).2).2⟩
    else x
  left_inv x := by
    by_cases hx : x.1 ∈ A
    · have hπA : (π ⟨x.1, Finset.mem_inter.2 ⟨hx, x.2⟩⟩).1 ∈ A :=
        (Finset.mem_inter.1 (π _).2).1
      apply Subtype.ext
      simp only [hx, hπA, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp [hx]
  right_inv x := by
    by_cases hx : x.1 ∈ A
    · have hπA : (π.symm ⟨x.1, Finset.mem_inter.2 ⟨hx, x.2⟩⟩).1 ∈ A :=
        (Finset.mem_inter.1 (π.symm _).2).1
      apply Subtype.ext
      simp only [hx, hπA, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp [hx]

/-- Post-composing `σ_b` with `extendInterPerm A B π` preserves `interPositions B A σ_b`. -/
private theorem interPositions_trans_extendInterPerm {n : ℕ} (A B : Finset (Fin n))
    (σ_b : Fin #B ≃ B) (π : Equiv.Perm ↥(A ∩ B)) :
    interPositions B A (σ_b.trans (extendInterPerm A B π)) = interPositions B A σ_b := by
  ext q
  simp only [interPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Equiv.trans_apply, extendInterPerm, Equiv.coe_fn_mk]
  split_ifs with hq
  · simp only [hq, iff_true]; exact (Finset.mem_inter.1 (π _).2).1
  · simp [hq]

/-- Post-composing `σ_b` with `extendInterPerm A B π` post-composes `inducedPerm` by `π`
(conjugated via `interOrderEquiv A B σ_a`). -/
private theorem inducedPerm_trans_extendInterPerm {n : ℕ} (A B : Finset (Fin n))
    (σ_a : Fin #A ≃ A) (σ_b : Fin #B ≃ B) (π : Equiv.Perm ↥(A ∩ B)) :
    inducedPerm A B σ_a (σ_b.trans (extendInterPerm A B π)) =
      (inducedPerm A B σ_a σ_b).trans
        ((interOrderEquiv A B σ_a).trans (π.trans (interOrderEquiv A B σ_a).symm)) := by
  apply Equiv.ext
  intro j
  have hpos : interOrderEmb B A (σ_b.trans (extendInterPerm A B π)) = interOrderEmb B A σ_b := by
    have hset := interPositions_trans_extendInterPerm A B σ_b π
    ext i
    simp only [interOrderEmb]
    have huniq := congrFun
      (Finset.orderEmbOfFin_unique (s := interPositions B A σ_b)
        (card_interPositions B A σ_b)
        (f := Finset.orderEmbOfFin (interPositions B A (σ_b.trans (extendInterPerm A B π)))
          (card_interPositions B A (σ_b.trans (extendInterPerm A B π))))
        (fun i => by
          rw [← hset]
          exact Finset.orderEmbOfFin_mem
            (interPositions B A (σ_b.trans (extendInterPerm A B π)))
            (card_interPositions B A (σ_b.trans (extendInterPerm A B π))) i)
        (Finset.orderEmbOfFin _ _).strictMono) i
    exact congrArg Fin.val huniq
  apply (interOrderEquiv A B σ_a).injective
  apply Subtype.ext
  simp only [inducedPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.subtypeEquivRight_apply,
    interOrderEquiv, Equiv.ofBijective_apply, hpos]
  have hqA : (σ_b (interOrderEmb B A σ_b (Equiv.cast (congrArg Fin (congrArg Finset.card
      (Finset.inter_comm A B))) j))).1 ∈ A :=
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ (card_interPositions B A σ_b) _)).2
  simp only [extendInterPerm, Equiv.coe_fn_mk, Equiv.cast_apply] at hqA ⊢
  simp only [hqA, ↓reduceDIte]

/-- Cardinality of `(Fin #A ≃ A) × (Fin #B ≃ B)`. -/
private theorem card_order_prod {n : ℕ} (A B : Finset (Fin n)) :
    Fintype.card ((Fin #A ≃ A) × (Fin #B ≃ B)) = (#A).factorial * (#B).factorial := by
  rw [Fintype.card_prod]
  have eA : (Fin #A ≃ A) ≃ Equiv.Perm (Fin #A) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp))
  have eB : (Fin #B ≃ B) ≃ Equiv.Perm (Fin #B) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp))
  rw [Fintype.card_congr eA, Fintype.card_congr eB, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]

/-- **Lemma (`\label{lemma:obvious_lemma}`, lines 856–861)**:
For any fixed subsets `A, B ⊆ Fin n`, when `(σ_a, σ_b)` is sampled uniformly from
`(Fin #A ≃ A) × (Fin #B ≃ B)`, the induced permutation `inducedPerm A B σ_a σ_b` is exactly
uniformly distributed on `Equiv.Perm (Fin #(A ∩ B))`. -/
theorem lemma_obvious_lemma {n : ℕ} (A B : Finset (Fin n))
    (P : Equiv.Perm (Fin #(A ∩ B)) → Prop) [DecidablePred P] :
    (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
        P (inducedPerm A B p.1 p.2)) : ℝ) / (((#A).factorial * (#B).factorial : ℕ) : ℝ) =
      probPerm #(A ∩ B) P := by
  classical
  let k := #(A ∩ B)
  -- Every permutation `τ : Equiv.Perm (Fin k)` has the same fiber size as `1`.
  have hfiber : ∀ τ : Equiv.Perm (Fin k),
      #{p : (Fin #A ≃ A) × (Fin #B ≃ B) | inducedPerm A B p.1 p.2 = τ} =
      #{p : (Fin #A ≃ A) × (Fin #B ≃ B) | inducedPerm A B p.1 p.2 = 1} := by
    intro τ
    let shift (σ_a : Fin #A ≃ A) (ρ : Equiv.Perm (Fin k)) : Equiv.Perm ↥B :=
      extendInterPerm A B ((interOrderEquiv A B σ_a).symm.trans (ρ.trans (interOrderEquiv A B σ_a)))
    let fwd : (Fin #A ≃ A) × (Fin #B ≃ B) → (Fin #A ≃ A) × (Fin #B ≃ B) :=
      fun p => (p.1, p.2.trans (shift p.1 τ))
    let bwd : (Fin #A ≃ A) × (Fin #B ≃ B) → (Fin #A ≃ A) × (Fin #B ≃ B) :=
      fun p => (p.1, p.2.trans (shift p.1 τ.symm))
    have hshift_ind : ∀ (p : (Fin #A ≃ A) × (Fin #B ≃ B)) (ρ : Equiv.Perm (Fin k)),
        inducedPerm A B p.1 (p.2.trans (shift p.1 ρ)) = (inducedPerm A B p.1 p.2).trans ρ := by
      intro p ρ
      rw [inducedPerm_trans_extendInterPerm]
      ext j
      simp
    have hfb : ∀ p, bwd (fwd p) = p := fun p => by
      ext i
      · rfl
      · simp only [fwd, bwd, Equiv.trans_apply, shift, extendInterPerm, Equiv.coe_fn_mk]
        by_cases h : (p.2 i).1 ∈ A
        · have h' : (interOrderEquiv A B p.1 (τ ((interOrderEquiv A B p.1).symm
              ⟨(p.2 i).1, Finset.mem_inter.2 ⟨h, (p.2 i).2⟩⟩))).1 ∈ A :=
            (Finset.mem_inter.1 (interOrderEquiv A B p.1 _).2).1
          simp [h, h']
        · simp [h]
    have hbf : ∀ p, fwd (bwd p) = p := fun p => by
      ext i
      · rfl
      · simp only [fwd, bwd, Equiv.trans_apply, shift, extendInterPerm, Equiv.coe_fn_mk]
        by_cases h : (p.2 i).1 ∈ A
        · have h' : (interOrderEquiv A B p.1 (τ.symm ((interOrderEquiv A B p.1).symm
              ⟨(p.2 i).1, Finset.mem_inter.2 ⟨h, (p.2 i).2⟩⟩))).1 ∈ A :=
            (Finset.mem_inter.1 (interOrderEquiv A B p.1 _).2).1
          simp [h, h']
        · simp [h]
    refine Finset.card_bij (fun p _ => bwd p) ?_ ?_ ?_
    · intro p hp
      have hτ := (Finset.mem_filter.1 hp).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hshift_ind p τ.symm, hτ]
      ext j; simp
    · intro p₁ _ p₂ _ heq
      have := congrArg fwd heq
      simpa only [hbf] using this
    · intro p hp
      have h1 := (Finset.mem_filter.1 hp).2
      refine ⟨fwd p, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hfb p⟩
      rw [hshift_ind p τ, h1]
      ext j; simp
  set c := #{p : (Fin #A ≃ A) × (Fin #B ≃ B) | inducedPerm A B p.1 p.2 = 1}
  have htot := card_order_prod A B
  have hsum_all : k.factorial * c = (#A).factorial * (#B).factorial := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ((Fin #A ≃ A) × (Fin #B ≃ B))))
      (t := (Finset.univ : Finset (Equiv.Perm (Fin k))))
      (f := fun p => inducedPerm A B p.1 p.2) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, htot] at h1
    have h2 : ∑ τ : Equiv.Perm (Fin k),
        #{p : (Fin #A ≃ A) × (Fin #B ≃ B) | inducedPerm A B p.1 p.2 = τ} = k.factorial * c := by
      calc ∑ τ : Equiv.Perm (Fin k),
            #{p : (Fin #A ≃ A) × (Fin #B ≃ B) | inducedPerm A B p.1 p.2 = τ}
          = ∑ _τ : Equiv.Perm (Fin k), c := Finset.sum_congr rfl fun τ _ => hfiber τ
        _ = k.factorial * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    rw [← h2, ← h1]
  have hsum_P : #{p : (Fin #A ≃ A) × (Fin #B ≃ B) | P (inducedPerm A B p.1 p.2)} =
      #{τ : Equiv.Perm (Fin k) | P τ} * c := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) => P (inducedPerm A B p.1 p.2))
      (t := Finset.univ.filter P)
      (f := fun p => inducedPerm A B p.1 p.2)
      (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
    rw [h1]
    calc ∑ τ ∈ Finset.univ.filter P,
          #{p ∈ Finset.univ.filter (fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
              P (inducedPerm A B p.1 p.2)) | inducedPerm A B p.1 p.2 = τ}
        = ∑ τ ∈ Finset.univ.filter P,
            #{p : (Fin #A ≃ A) × (Fin #B ≃ B) | inducedPerm A B p.1 p.2 = τ} := by
          refine Finset.sum_congr rfl fun τ hτ => congrArg Finset.card (by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hτ).2, h⟩⟩)
      _ = ∑ _τ ∈ Finset.univ.filter P, c := Finset.sum_congr rfl fun τ _ => hfiber τ
      _ = #{τ : Equiv.Perm (Fin k) | P τ} * c := by rw [Finset.sum_const, smul_eq_mul]
  rw [probPerm_eq, hsum_P, ← hsum_all]
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hsum_all
    have hpos := Nat.mul_pos (Nat.factorial_pos #A) (Nat.factorial_pos #B)
    omega
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hkR : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  push_cast
  field_simp [hcR, hkR]
  rfl

end MinorAndUniformity

/-! ### Probability Distribution on `(A, B, σ_a, σ_b)` and Binomial Tail Bounds -/

section RAddParLowerBounds

/-- Exact probability of an event `P A B σ_a σ_b` when `A, B ⊆ Fin n` are drawn independently and
uniformly from `Finset (Fin n)` and `(σ_a, σ_b)` are drawn independently and uniformly from
`(Fin #A ≃ A) × (Fin #B ≃ B)`. -/
noncomputable def probRAddPar (n : ℕ)
    (P : ∀ A B : Finset (Fin n), (Fin #A ≃ A) → (Fin #B ≃ B) → Prop) : ℝ := by
  classical
  exact (1 / (4 : ℝ) ^ n) * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) => P A B p.1 p.2) : ℝ) /
      (((#A).factorial * (#B).factorial : ℕ) : ℝ)

/-- `probRAddPar` is nonnegative. -/
theorem probRAddPar_nonneg (n : ℕ)
    (P : ∀ A B : Finset (Fin n), (Fin #A ≃ A) → (Fin #B ≃ B) → Prop) :
    0 ≤ probRAddPar n P := by
  classical
  unfold probRAddPar
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
  positivity

/-- Monotonicity of `probRAddPar`. -/
theorem probRAddPar_mono {n : ℕ}
    {P Q : ∀ A B : Finset (Fin n), (Fin #A ≃ A) → (Fin #B ≃ B) → Prop}
    (h : ∀ A B σ_a σ_b, P A B σ_a σ_b → Q A B σ_a σ_b) :
    probRAddPar n P ≤ probRAddPar n Q := by
  classical
  unfold probRAddPar
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_)
    (by positivity)
  gcongr
  exact h A B _ _

/-- Complement law for `probRAddPar`. -/
theorem probRAddPar_not (n : ℕ)
    (P : ∀ A B : Finset (Fin n), (Fin #A ≃ A) → (Fin #B ≃ B) → Prop) :
    probRAddPar n (fun A B σ_a σ_b => ¬ P A B σ_a σ_b) = 1 - probRAddPar n P := by
  classical
  unfold probRAddPar
  rw [eq_sub_iff_add_eq, ← mul_add]
  have hsum_add :
      (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) => ¬ P A B p.1 p.2) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ)) +
      (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) => P A B p.1 p.2) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ)) = (4 : ℝ) ^ n := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ A B : Finset (Fin n),
        (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) => ¬ P A B p.1 p.2) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ) +
        (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) => P A B p.1 p.2) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ) = 1 := by
      intro A B
      have htot := card_order_prod A B
      have hden : (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
      rw [← add_div, div_eq_iff hden, one_mul]
      norm_cast
      rw [add_comm]
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ((Fin #A ≃ A) × (Fin #B ≃ B))))
        (p := fun p => P A B p.1 p.2)
      rw [Finset.card_univ, htot] at h1
      convert h1 using 2
    calc ∑ A : Finset (Fin n),
          ((∑ B : Finset (Fin n),
              (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) => ¬ P A B p.1 p.2) : ℝ) /
                (((#A).factorial * (#B).factorial : ℕ) : ℝ)) +
            (∑ B : Finset (Fin n),
              (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) => P A B p.1 p.2) : ℝ) /
                (((#A).factorial * (#B).factorial : ℕ) : ℝ)))
        = ∑ A : Finset (Fin n), ∑ _B : Finset (Fin n), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun B _ => hinner A B
      _ = (4 : ℝ) ^ n := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
            push_cast
            rw [← mul_pow]
            norm_num
  have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have h1 : (1 / (4 : ℝ) ^ n) * (4 : ℝ) ^ n = 1 := by field_simp [h4ne]
  refine (congrArg (fun x => (1 / (4 : ℝ) ^ n) * x) ?_).trans h1
  convert hsum_add using 2
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  congr 3
  ext p
  simp

/-- Exact count of pairs `(A, B) ∈ Finset (Fin n) × Finset (Fin n)` with `#(A ∩ B) = k`:
`n.choose k * 3 ^ (n - k)`. -/
private theorem card_pairs_card_inter_eq (n k : ℕ) :
    #{p : Finset (Fin n) × Finset (Fin n) | #(p.1 ∩ p.2) = k} = n.choose k * 3 ^ (n - k) := by
  classical
  -- Map `(A, B)` to `(A ∩ B, fun x : (Fin n \ (A ∩ B)) => (x ∈ A, x ∈ B))` (3 non-`(T,T)` states).
  have hfib : ∀ I : Finset (Fin n),
      #{p : Finset (Fin n) × Finset (Fin n) | p.1 ∩ p.2 = I} = 3 ^ (n - #I) := by
    intro I
    let e : {p : Finset (Fin n) × Finset (Fin n) // p.1 ∩ p.2 = I} ≃
        (↥(Iᶜ : Finset (Fin n)) → Fin 3) :=
      { toFun := fun ⟨⟨A, B⟩, _⟩ x =>
          if x.1 ∈ A then 1 else if x.1 ∈ B then 2 else 0
        invFun := fun f =>
          ⟨(I ∪ Finset.univ.filter (fun i => ∃ hi : i ∈ Iᶜ, f ⟨i, hi⟩ = 1),
            I ∪ Finset.univ.filter (fun i => ∃ hi : i ∈ Iᶜ, f ⟨i, hi⟩ = 2)),
           by
            ext i
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨h1 | ⟨hi, hf1⟩, h2 | ⟨_, hf2⟩⟩
              · exact h1
              · exact h1
              · exact h2
              · exact absurd (hf1.symm.trans hf2) (by decide)
            · intro hi; exact ⟨Or.inl hi, Or.inl hi⟩⟩
        left_inv := fun ⟨⟨A, B⟩, hAB⟩ => by
          apply Subtype.ext; apply Prod.ext <;> ext i
          · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_compl]
            constructor
            · rintro (hiI | ⟨hi, h1⟩)
              · exact (Finset.mem_inter.1 (hAB.symm ▸ hiI)).1
              · by_contra hiA
                simp only [hiA, ↓reduceIte] at h1
                split_ifs at h1 <;> exact absurd h1 (by decide)
            · intro hiA
              by_cases hiI : i ∈ I
              · exact Or.inl hiI
              · exact Or.inr ⟨hiI, by simp [hiA]⟩
          · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_compl]
            constructor
            · rintro (hiI | ⟨hi, h2⟩)
              · exact (Finset.mem_inter.1 (hAB.symm ▸ hiI)).2
              · by_contra hiB
                by_cases hiA : i ∈ A
                · simp only [hiA, ↓reduceIte] at h2; exact absurd h2 (by decide)
                · simp only [hiA, hiB, ↓reduceIte] at h2; exact absurd h2 (by decide)
            · intro hiB
              by_cases hiI : i ∈ I
              · exact Or.inl hiI
              · have hiA : i ∉ A := fun hA => hiI (hAB ▸ Finset.mem_inter.2 ⟨hA, hiB⟩)
                exact Or.inr ⟨hiI, by simp [hiA, hiB]⟩
        right_inv := fun f => by
          funext x
          have hxI : x.1 ∉ I := Finset.mem_compl.1 x.2
          dsimp only
          match hfx : f x with
          | ⟨0, _⟩ => simp [hxI, hfx]
          | ⟨1, _⟩ => simp [hxI, hfx]
          | ⟨2, _⟩ => simp [hxI, hfx] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) => #(p.1 ∩ p.2) = k)
    (t := (Finset.univ : Finset (Fin n)).powersetCard k)
    (f := fun p => p.1 ∩ p.2)
    (fun p hp => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hp).2⟩)
  rw [hpart]
  calc ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        #{p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) => #(p.1 ∩ p.2) = k) |
            p.1 ∩ p.2 = I}
      = ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          #{p : Finset (Fin n) × Finset (Fin n) | p.1 ∩ p.2 = I} := by
        refine Finset.sum_congr rfl fun I hI => congrArg Finset.card (by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_powersetCard.1 hI).2, h⟩⟩)
    _ = ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, 3 ^ (n - k) :=
        Finset.sum_congr rfl fun I hI => by rw [hfib I, (Finset.mem_powersetCard.1 hI).2]
    _ = n.choose k * 3 ^ (n - k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- Lower tail bound for `#(A ∩ B)` under uniform independent `(A, B)`:
`Pr[#(A ∩ B) < n / 6] ≤ exp (-n / 72)` (via Hoeffding's inequality for `Bin(n, 1/4)`). -/
private theorem prob_card_inter_lt_div_six (n : ℕ) :
    (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) => #(p.1 ∩ p.2) < n / 6) : ℝ) /
      (4 : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / 72) := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) => #(p.1 ∩ p.2) < n / 6)
    (t := (Finset.range (n + 1)).filter fun k => k < n / 6)
    (f := fun p => #(p.1 ∩ p.2))
    (fun p hp => Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))),
       (Finset.mem_filter.1 hp).2⟩)
  have hsum_eq :
      (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) => #(p.1 ∩ p.2) < n / 6) : ℝ) /
        (4 : ℝ) ^ n =
      ∑ k ∈ Finset.range (n + 1) with k < n / 6,
        (n.choose k : ℝ) * (1 / 4 : ℝ) ^ k * (1 - 1 / 4 : ℝ) ^ (n - k) := by
    rw [hpart, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
    have hcard : #{p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) =>
        #(p.1 ∩ p.2) < n / 6) | #(p.1 ∩ p.2) = k} = n.choose k * 3 ^ (n - k) := by
      rw [← card_pairs_card_inter_eq n k]
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hk).2, h⟩⟩
    rw [hcard]
    push_cast
    have h4split : (4 : ℝ) ^ n = (4 : ℝ) ^ k * (4 : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk_le]
    rw [h4split, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, one_div, inv_pow, div_pow]
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h4nk : (4 : ℝ) ^ (n - k) ≠ 0 := by positivity
    field_simp [h4k, h4nk]
  rw [hsum_eq]
  have hsub : (Finset.range (n + 1)).filter (fun k => k < n / 6) ⊆
      (Finset.range (n + 1)).filter (fun k => (n : ℝ) / 12 ≤ (n : ℝ) * (1 / 4) - (k : ℝ)) := by
    intro k hk
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).1, ?_⟩
    have hlt : k < n / 6 := (Finset.mem_filter.1 hk).2
    have h6k : 6 * k ≤ n := by omega
    have h6kR : (6 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6k
    linarith
  have hle1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => k < n / 6),
        (n.choose k : ℝ) * (1 / 4 : ℝ) ^ k * (1 - 1 / 4 : ℝ) ^ (n - k) ≤
      ∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ => (n : ℝ) / 12 ≤ (n : ℝ) * (1 / 4) - (k : ℝ)),
        (n.choose k : ℝ) * (1 / 4 : ℝ) ^ k * (1 - 1 / 4 : ℝ) ^ (n - k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
      have : (0 : ℝ) ≤ 1 - 1 / 4 := by norm_num
      positivity
  have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n (p := 1 / 4) (t := (n : ℝ) / 12)
    (by norm_num) (by norm_num) (by positivity)
  refine hle1.trans (hhoeff.trans ?_)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    refine le_of_eq (congrArg Real.exp ?_)
    field_simp [hnR]
    ring

/-- Lower tail bound for `#(symmDiff A B) < 3` under uniform independent `(A, B)`:
`Pr[#(symmDiff A B) < 3] ≤ exp (-n / 8)` for `n ≥ 12` (via Hoeffding's inequality for
`Bin(n, 1/2)`). -/
private theorem prob_card_symmDiff_lt_three {n : ℕ} (hn : 12 ≤ n) :
    (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
        #(symmDiff p.1 p.2) < 3) : ℝ) / (4 : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / 8) := by
  classical
  -- Bijection `(A, B) ↦ (A, symmDiff A B)` shows `#(symmDiff A B)` has exact `Bin(n, 1/2)` law.
  have hbij : #{p : Finset (Fin n) × Finset (Fin n) | #(symmDiff p.1 p.2) < 3} =
      2 ^ n * #{C : Finset (Fin n) | #C < 3} := by
    let e : Finset (Fin n) × Finset (Fin n) ≃ Finset (Fin n) × Finset (Fin n) :=
      { toFun := fun p => (p.1, symmDiff p.1 p.2)
        invFun := fun p => (p.1, symmDiff p.1 p.2)
        left_inv := fun p => Prod.ext rfl (symmDiff_symmDiff_cancel_left p.1 p.2)
        right_inv := fun p => Prod.ext rfl (symmDiff_symmDiff_cancel_left p.1 p.2) }
    have h1 : #{p : Finset (Fin n) × Finset (Fin n) | #(symmDiff p.1 p.2) < 3} =
        #((Finset.univ : Finset (Finset (Fin n))) ×ˢ
          (Finset.univ.filter fun C : Finset (Fin n) => #C < 3)) := by
      refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩⟩
      · intro p₁ _ p₂ _ h; exact e.injective h
      · intro q hq
        refine ⟨e.symm q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply q⟩
        have hq2 := (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2
        simpa [e, symmDiff_symmDiff_cancel_left] using hq2
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have h2eq : (#(Finset.univ.filter fun C : Finset (Fin n) => #C < 3) : ℝ) / (2 : ℝ) ^ n =
      ∑ k ∈ Finset.range (n + 1) with k < 3,
        (n.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k) := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun C : Finset (Fin n) => #C < 3)
      (t := (Finset.range (n + 1)).filter fun k => k < 3)
      (f := Finset.card)
      (fun C hC => Finset.mem_filter.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))),
         (Finset.mem_filter.1 hC).2⟩)
    rw [hpart, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
    have hcard : #{C ∈ Finset.univ.filter (fun C : Finset (Fin n) => #C < 3) | #C = k} =
        n.choose k := by
      have heq : Finset.filter (fun C : Finset (Fin n) => #C = k)
          (Finset.univ.filter fun C : Finset (Fin n) => #C < 3) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hk).2, h⟩⟩
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard, show (1 - 1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hk_le, one_div, inv_pow, div_eq_mul_inv]
  have hratio : (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
      #(symmDiff p.1 p.2) < 3) : ℝ) / (4 : ℝ) ^ n =
      (#(Finset.univ.filter fun C : Finset (Fin n) => #C < 3) : ℝ) / (2 : ℝ) ^ n := by
    rw [hbij]
    push_cast
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [h4]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hratio, h2eq]
  have hsub : (Finset.range (n + 1)).filter (fun k => k < 3) ⊆
      (Finset.range (n + 1)).filter (fun k => (n : ℝ) / 4 ≤ (n : ℝ) * (1 / 2) - (k : ℝ)) := by
    intro k hk
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).1, ?_⟩
    have hlt : k < 3 := (Finset.mem_filter.1 hk).2
    have h4k : 4 * k ≤ n := by omega
    have h4kR : (4 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4k
    linarith
  have hle1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => k < 3),
        (n.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k) ≤
      ∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ => (n : ℝ) / 4 ≤ (n : ℝ) * (1 / 2) - (k : ℝ)),
        (n.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
      have : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
      positivity
  have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n (p := 1 / 2) (t := (n : ℝ) / 4)
    (by norm_num) (by norm_num) (by positivity)
  refine hle1.trans (hhoeff.trans ?_)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine le_of_eq (congrArg Real.exp ?_)
  field_simp [hnR]
  ring

/-- Helper: fraction of pairs of orderings satisfying a predicate is at most `1`. -/
private theorem order_filter_div_le_one {n : ℕ} (A B : Finset (Fin n))
    (P : (Fin #A ≃ A) × (Fin #B ≃ B) → Prop) [DecidablePred P] :
    (#(Finset.univ.filter P) : ℝ) / (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤ 1 := by
  have hden : (0 : ℝ) < (((#A).factorial * (#B).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [div_le_one hden]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (card_order_prod A B)

/-- Helper: double sum of a constant over all pairs `(A, B) : Finset (Fin n) × Finset (Fin n)`. -/
private theorem sum_const_finset_pairs (n : ℕ) (c : ℝ) :
    (∑ _A : Finset (Fin n), ∑ _B : Finset (Fin n), c) = (4 : ℝ) ^ n * c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul]
  have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  push_cast; rw [← mul_assoc, h4]

/-- **Quantitative exponential tail for `tw(H)`**: for every `n ≥ 6144` and any choice of ordering
`σ_c` for `A ∆ B`,
`Pr[tw(H) < n / 7000] ≤ exp (-n / 72) + 4 * exp (-n / 70)`. -/
theorem lemma_3layers_high_tw_bound {n : ℕ} (hn : 6144 ≤ n)
    (σ_c : ∀ (A B : Finset (Fin n)), (Fin #A ≃ A) → (Fin #B ≃ B) →
      (Fin #(symmDiff A B) ≃ ↥(symmDiff A B))) :
    probRAddPar n (fun A B σ_a σ_b =>
        ((graphH A B σ_a σ_b (σ_c A B σ_a σ_b)).treewidth : ℝ) < (1 / 7000 : ℝ) * n) ≤
      Real.exp (-(n : ℝ) / 72) + 4 * Real.exp (-(n : ℝ) / 70) := by
  classical
  unfold probRAddPar
  have hterm : ∀ A B : Finset (Fin n),
      (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
          ((graphH A B p.1 p.2 (σ_c A B p.1 p.2)).treewidth : ℝ) < (1 / 7000 : ℝ) * n) : ℝ) /
        (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
      (if #(A ∩ B) < n / 6 then 1 else 0) + 4 * Real.exp (-(n : ℝ) / 70) := by
    intro A B
    by_cases hsmall : #(A ∩ B) < n / 6
    · simp only [hsmall, ↓reduceIte]
      linarith [order_filter_div_le_one A B (fun p =>
          ((graphH A B p.1 p.2 (σ_c A B p.1 p.2)).treewidth : ℝ) < (1 / 7000 : ℝ) * n),
        Real.exp_pos (-(n : ℝ) / 70)]
    · simp only [hsmall, ↓reduceIte, zero_add]
      have hk_ge : n / 6 ≤ #(A ∩ B) := by omega
      have hk1024 : 1024 ≤ #(A ∩ B) := by omega
      have hmono : (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
            ((graphH A B p.1 p.2 (σ_c A B p.1 p.2)).treewidth : ℝ) < (1 / 7000 : ℝ) * n) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
          (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
            ((graphGStar #(A ∩ B) (inducedPerm A B p.1 p.2)).treewidth : ℝ) <
              (1 / 1024 : ℝ) * #(A ∩ B)) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ) := by
        refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_))
          (by positivity)
        have hH := (Finset.mem_filter.1 hp).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have h1 : ((graphGStar #(A ∩ B) (inducedPerm A B p.1 p.2)).treewidth : ℝ) ≤
            ((graphG #(A ∩ B) (inducedPerm A B p.1 p.2)).treewidth : ℝ) := by
          exact_mod_cast graphGStar_treewidth_le_graphG _ _
        have h2 : ((graphG #(A ∩ B) (inducedPerm A B p.1 p.2)).treewidth : ℝ) ≤
            ((graphH A B p.1 p.2 (σ_c A B p.1 p.2)).treewidth : ℝ) := by
          exact_mod_cast minorH_treewidth_le_graphH A B p.1 p.2 (σ_c A B p.1 p.2)
        have hnk : 1024 * n ≤ 7000 * #(A ∩ B) := by omega
        have hnkR : (1024 * n : ℝ) ≤ 7000 * (#(A ∩ B) : ℝ) := by exact_mod_cast hnk
        linarith
      have hobv := lemma_obvious_lemma A B (fun τ =>
        ((graphGStar #(A ∩ B) τ).treewidth : ℝ) < (1 / 1024 : ℝ) * #(A ∩ B))
      have hmono' : (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
            ((graphH A B p.1 p.2 (σ_c A B p.1 p.2)).treewidth : ℝ) < (1 / 7000 : ℝ) * n) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
          probPerm #(A ∩ B) (fun τ =>
            ((graphGStar #(A ∩ B) τ).treewidth : ℝ) < (1 / 1024 : ℝ) * #(A ∩ B)) := by
        refine hmono.trans_eq ?_
        convert hobv
      refine hmono'.trans ((lemma_expander_whp_bound hk1024).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      have h7k : n ≤ 7 * #(A ∩ B) := by omega
      have h7kR : (n : ℝ) ≤ 7 * (#(A ∩ B) : ℝ) := by exact_mod_cast h7k
      linarith
  have hsum_le :
      (1 / (4 : ℝ) ^ n) * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
            ((graphH A B p.1 p.2 (σ_c A B p.1 p.2)).treewidth : ℝ) < (1 / 7000 : ℝ) * n) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
      (1 / (4 : ℝ) ^ n) * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        ((if #(A ∩ B) < n / 6 then (1 : ℝ) else 0) + 4 * Real.exp (-(n : ℝ) / 70)) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => hterm A B) (by positivity)
  refine hsum_le.trans ?_
  have hprod_sum :
      (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if #(A ∩ B) < n / 6 then (1 : ℝ) else 0) =
      (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
        #(p.1 ∩ p.2) < n / 6) : ℝ) := by
    rw [← Fintype.sum_prod_type', Finset.sum_boole]
  simp_rw [Finset.sum_add_distrib]
  rw [hprod_sum, sum_const_finset_pairs, mul_add]
  have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hsecond : (1 / (4 : ℝ) ^ n) * ((4 : ℝ) ^ n * (4 * Real.exp (-(n : ℝ) / 70))) =
      4 * Real.exp (-(n : ℝ) / 70) := by field_simp [h4ne]
  have hfirst : (1 / (4 : ℝ) ^ n) *
      (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
        #(p.1 ∩ p.2) < n / 6) : ℝ) ≤ Real.exp (-(n : ℝ) / 72) := by
    rw [one_div_mul_eq_div]
    exact prob_card_inter_lt_div_six n
  linarith

/-- Helper: `c * exp (-n / d)` tends to `0` as `n → ∞` for `d > 0`. -/
private theorem tendsto_const_mul_exp_neg_div (c : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => c * Real.exp (-(n : ℝ) / d)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => -(n : ℝ) / d) atTop atBot := by
    have hdiv : Tendsto (fun x : ℝ => x / d) atTop atTop :=
      Filter.tendsto_id.atTop_div_const hd
    have hneg : Tendsto (fun x : ℝ => -(x / d)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hdiv
    simpa only [Function.comp_def, neg_div] using hneg.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul c

/-- **Lemma (`\label{lemma:3layers_high_tw}`, lines 863–868)**:
There is a constant `α > 0` such that, for any family of orderings `σ_c` for `A ∆ B`, when
`A, B, σ_a, σ_b` are chosen independently and uniformly at random,
`Pr[tw(graphH A B σ_a σ_b (σ_c n A B σ_a σ_b)) < α n] → 0`. -/
theorem lemma_3layers_high_tw
    (σ_c : ∀ n (A B : Finset (Fin n)), (Fin #A ≃ A) → (Fin #B ≃ B) →
      (Fin #(symmDiff A B) ≃ ↥(symmDiff A B))) :
    ∃ α > (0 : ℝ),
      Tendsto (fun n => probRAddPar n (fun A B σ_a σ_b =>
          ((graphH A B σ_a σ_b (σ_c n A B σ_a σ_b)).treewidth : ℝ) < α * n))
        atTop (𝓝 0) := by
  refine ⟨1 / 7000, by norm_num, ?_⟩
  have htend : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) / 72) + 4 * Real.exp (-(n : ℝ) / 70))
      atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      (tendsto_const_mul_exp_neg_div 1 (by norm_num : (0 : ℝ) < 72)).add
        (tendsto_const_mul_exp_neg_div 4 (by norm_num : (0 : ℝ) < 70))
  refine squeeze_zero' (Eventually.of_forall fun n => probRAddPar_nonneg n _) ?_ htend
  filter_upwards [eventually_ge_atTop 6144] with n hn
  exact lemma_3layers_high_tw_bound hn (σ_c n)

/-- **Theorem 2 / `\label{theorem:hard_formulas_3layers}` (general `σ_c` version, lines 279–281,
301–306, 877–895)**:
There is a universal constant `α > 0` such that, for *any* rule `σ_c` choosing the ordering of
`A ∆ B` (including both `idOrder` and `favorableOrder`), with probability tending to `1` as
`n → ∞` over uniform `(A, B, σ_a, σ_b)`, every resolution refutation of
`rAddPar A B σ_a σ_b (σ_c n A B σ_a σ_b)` has length at least `2 ^ (α * n)`. -/
theorem theorem_hard_formulas_3layers_general :
    ∃ α > (0 : ℝ),
      ∀ (σ_c : ∀ n (A B : Finset (Fin n)), (Fin #A ≃ A) → (Fin #B ≃ B) →
          (Fin #(symmDiff A B) ≃ ↥(symmDiff A B))),
        Tendsto (fun n => probRAddPar n (fun A B σ_a σ_b =>
            ∀ s : ℕ, (rAddPar A B σ_a σ_b (σ_c n A B σ_a σ_b)).RefutableInSize s →
              (2 : ℝ) ^ (α * n) ≤ s))
          atTop (𝓝 1) := by
  obtain ⟨α₀, hα₀, N₀, hlin⟩ := linear_tw_resolution_lower_bound 3 (by omega)
    (c := (1 / 25000 : ℝ)) (by norm_num)
  refine ⟨α₀ / 4, by positivity, fun σ_c => ?_⟩
  have hcomp : Tendsto (fun n => probRAddPar n (fun A B σ_a σ_b =>
      ¬ ∀ s : ℕ, (rAddPar A B σ_a σ_b (σ_c n A B σ_a σ_b)).RefutableInSize s →
        (2 : ℝ) ^ ((α₀ / 4) * n) ≤ s))
      atTop (𝓝 0) := by
    have htend : Tendsto (fun n : ℕ =>
        Real.exp (-(n : ℝ) / 72) + Real.exp (-(n : ℝ) / 8) + 4 * Real.exp (-(n : ℝ) / 70))
        atTop (𝓝 0) := by
      simpa only [one_mul, add_zero] using
        ((tendsto_const_mul_exp_neg_div 1 (by norm_num : (0 : ℝ) < 72)).add
          (tendsto_const_mul_exp_neg_div 1 (by norm_num : (0 : ℝ) < 8))).add
            (tendsto_const_mul_exp_neg_div 4 (by norm_num : (0 : ℝ) < 70))
    refine squeeze_zero' (Eventually.of_forall fun n => probRAddPar_nonneg n _) ?_ htend
    filter_upwards [eventually_ge_atTop (max 300000 (4 * N₀ + 100))] with n hn
    have hn200k : 300000 ≤ n := le_trans (le_max_left _ _) hn
    have hnN0 : 4 * N₀ + 100 ≤ n := le_trans (le_max_right _ _) hn
    classical
    unfold probRAddPar
    have hterm : ∀ A B : Finset (Fin n),
        (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
            ¬ ∀ s : ℕ, (rAddPar A B p.1 p.2 (σ_c n A B p.1 p.2)).RefutableInSize s →
              (2 : ℝ) ^ ((α₀ / 4) * n) ≤ s) : ℝ) /
          (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
        (if #(A ∩ B) < n / 6 then (1 : ℝ) else 0) +
        (if #(symmDiff A B) < 3 then (1 : ℝ) else 0) +
        4 * Real.exp (-(n : ℝ) / 70) := by
      intro A B
      have hle1 := order_filter_div_le_one A B (fun p =>
          ¬ ∀ s : ℕ, (rAddPar A B p.1 p.2 (σ_c n A B p.1 p.2)).RefutableInSize s →
            (2 : ℝ) ^ ((α₀ / 4) * n) ≤ s)
      by_cases hsmall : #(A ∩ B) < n / 6
      · simp only [hsmall, ↓reduceIte]
        have hnonneg : 0 ≤ (if #(symmDiff A B) < 3 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith [Real.exp_pos (-(n : ℝ) / 70)]
      · by_cases hCsmall : #(symmDiff A B) < 3
        · simp only [hsmall, hCsmall, ↓reduceIte, zero_add]
          linarith [Real.exp_pos (-(n : ℝ) / 70)]
        · simp only [hsmall, hCsmall, ↓reduceIte, zero_add]
          have hk_ge : n / 6 ≤ #(A ∩ B) := by omega
          have hk1024 : 1024 ≤ #(A ∩ B) := by omega
          have hA : 3 ≤ #A := by
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
            omega
          have hB : 3 ≤ #B := by
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
            omega
          have hC : 3 ≤ #(symmDiff A B) := by omega
          have hA_le : #A ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
          have hB_le : #B ≤ n := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
          have hC_le : #(symmDiff A B) ≤ n :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          have hA_ge : n / 6 ≤ #A :=
            hk_ge.trans (Finset.card_le_card Finset.inter_subset_left)
          have hB_ge : n / 6 ≤ #B :=
            hk_ge.trans (Finset.card_le_card Finset.inter_subset_right)
          have hVcard : Fintype.card (RAddParVertex A B) =
              (#A - 2) + (#B - 2) + (#(symmDiff A B) - 2) := by
            simp only [Fintype.card_sum, Fintype.card_fin]; omega
          have hV_ge_n4 : n / 4 ≤ Fintype.card (RAddParVertex A B) := by omega
          have hV_le_3n : Fintype.card (RAddParVertex A B) ≤ 3 * n := by omega
          have hmono : (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
                ¬ ∀ s : ℕ, (rAddPar A B p.1 p.2 (σ_c n A B p.1 p.2)).RefutableInSize s →
                  (2 : ℝ) ^ ((α₀ / 4) * n) ≤ s) : ℝ) /
              (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
              (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
                ((graphGStar #(A ∩ B) (inducedPerm A B p.1 p.2)).treewidth : ℝ) <
                  (1 / 1024 : ℝ) * #(A ∩ B)) : ℝ) /
              (((#A).factorial * (#B).factorial : ℕ) : ℝ) := by
            gcongr with p _
            intro hfail
            by_contra htw_ge
            push Not at htw_ge
            apply hfail
            intro s hs
            have htseitin := rAddPar_refutableInSize_imp_tseitin A B hA hB hC
              p.1 p.2 (σ_c n A B p.1 p.2) hs
            have htw_G : (1 / 1024 : ℝ) * #(A ∩ B) ≤
                ((graphG #(A ∩ B) (inducedPerm A B p.1 p.2)).treewidth : ℝ) :=
              htw_ge.trans (by exact_mod_cast graphGStar_treewidth_le_graphG _ _)
            have htw_H : ((graphG #(A ∩ B) (inducedPerm A B p.1 p.2)).treewidth : ℝ) ≤
                ((graphH A B p.1 p.2 (σ_c n A B p.1 p.2)).treewidth : ℝ) := by
              exact_mod_cast minorH_treewidth_le_graphH A B p.1 p.2 (σ_c n A B p.1 p.2)
            have htw_radd : ((graphH A B p.1 p.2 (σ_c n A B p.1 p.2)).treewidth : ℝ) ≤
                ((Multigraph.toSimpleGraph
                  (rAddParEnds A B hA hB hC p.1 p.2 (σ_c n A B p.1 p.2))).treewidth : ℝ) + 6 := by
              exact_mod_cast graphH_treewidth_le_rAddParEnds_add_six A B hA hB hC
                p.1 p.2 (σ_c n A B p.1 p.2)
            have hnk : 1024 * n ≤ 7000 * #(A ∩ B) := by omega
            have hnkR : (1024 * n : ℝ) ≤ 7000 * (#(A ∩ B) : ℝ) := by exact_mod_cast hnk
            have hnR : (300000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200k
            have hV3nR : (Fintype.card (RAddParVertex A B) : ℝ) ≤ 3 * (n : ℝ) := by
              exact_mod_cast hV_le_3n
            have htw_lin : (1 / 25000 : ℝ) * (Fintype.card (RAddParVertex A B) : ℝ) ≤
                ((Multigraph.toSimpleGraph
                  (rAddParEnds A B hA hB hC p.1 p.2 (σ_c n A B p.1 p.2))).treewidth : ℝ) := by
              linarith
            have hN0_V : N₀ ≤ Fintype.card (RAddParVertex A B) := by omega
            have hlb := hlin (RAddParVertex A B) (RAddParEdge n A B)
              (rAddParEnds A B hA hB hC p.1 p.2 (σ_c n A B p.1 p.2))
              (rAddParCharge A B hC) hN0_V
              (rAddParEnds_connected A B hA hB hC p.1 p.2 (σ_c n A B p.1 p.2))
              (rAddParEnds_loopless A B hA hB hC p.1 p.2 (σ_c n A B p.1 p.2))
              (fun v => (rAddParEnds_degree_eq_three A B hA hB hC p.1 p.2
                (σ_c n A B p.1 p.2) v).le)
              htw_lin s htseitin
            have hV_ge_R : (n : ℝ) / 4 ≤ (Fintype.card (RAddParVertex A B) : ℝ) := by
              have : n ≤ 4 * Fintype.card (RAddParVertex A B) := by omega
              have hR : (n : ℝ) ≤ 4 * (Fintype.card (RAddParVertex A B) : ℝ) := by
                exact_mod_cast this
              linarith
            have hexp_le : (2 : ℝ) ^ ((α₀ / 4) * n) ≤
                (2 : ℝ) ^ (α₀ * (Fintype.card (RAddParVertex A B) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
            exact hexp_le.trans hlb
          have hobv := lemma_obvious_lemma A B (fun τ =>
            ((graphGStar #(A ∩ B) τ).treewidth : ℝ) < (1 / 1024 : ℝ) * #(A ∩ B))
          have hmono' : (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
                ¬ ∀ s : ℕ, (rAddPar A B p.1 p.2 (σ_c n A B p.1 p.2)).RefutableInSize s →
                  (2 : ℝ) ^ ((α₀ / 4) * n) ≤ s) : ℝ) /
              (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
              probPerm #(A ∩ B) (fun τ =>
                ((graphGStar #(A ∩ B) τ).treewidth : ℝ) < (1 / 1024 : ℝ) * #(A ∩ B)) := by
            refine hmono.trans_eq ?_
            convert hobv
          refine hmono'.trans ((lemma_expander_whp_bound hk1024).trans ?_)
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          have h7k : n ≤ 7 * #(A ∩ B) := by omega
          have h7kR : (n : ℝ) ≤ 7 * (#(A ∩ B) : ℝ) := by exact_mod_cast h7k
          linarith
    have hsum_le :
        (1 / (4 : ℝ) ^ n) * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
              ¬ ∀ s : ℕ, (rAddPar A B p.1 p.2 (σ_c n A B p.1 p.2)).RefutableInSize s →
                (2 : ℝ) ^ ((α₀ / 4) * n) ≤ s) : ℝ) /
            (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
        (1 / (4 : ℝ) ^ n) * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          ((if #(A ∩ B) < n / 6 then (1 : ℝ) else 0) +
           (if #(symmDiff A B) < 3 then (1 : ℝ) else 0) +
           4 * Real.exp (-(n : ℝ) / 70)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => hterm A B) (by positivity)
    have hfinal :
        (1 / (4 : ℝ) ^ n) * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          (#(Finset.univ.filter fun p : (Fin #A ≃ A) × (Fin #B ≃ B) =>
              ¬ ∀ s : ℕ, (rAddPar A B p.1 p.2 (σ_c n A B p.1 p.2)).RefutableInSize s →
                (2 : ℝ) ^ ((α₀ / 4) * n) ≤ s) : ℝ) /
            (((#A).factorial * (#B).factorial : ℕ) : ℝ) ≤
        Real.exp (-(n : ℝ) / 72) + Real.exp (-(n : ℝ) / 8) + 4 * Real.exp (-(n : ℝ) / 70) := by
      refine hsum_le.trans ?_
      simp_rw [Finset.sum_add_distrib]
      have hprod1 : (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          if #(A ∩ B) < n / 6 then (1 : ℝ) else 0) =
          (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
            #(p.1 ∩ p.2) < n / 6) : ℝ) := by
        rw [← Fintype.sum_prod_type', Finset.sum_boole]
      have hprod2 : (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          if #(symmDiff A B) < 3 then (1 : ℝ) else 0) =
          (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
            #(symmDiff p.1 p.2) < 3) : ℝ) := by
        rw [← Fintype.sum_prod_type', Finset.sum_boole]
      rw [hprod1, hprod2, sum_const_finset_pairs, mul_add, mul_add]
      have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
      have h1 : (1 / (4 : ℝ) ^ n) *
          (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
            #(p.1 ∩ p.2) < n / 6) : ℝ) ≤ Real.exp (-(n : ℝ) / 72) := by
        rw [one_div_mul_eq_div]; exact prob_card_inter_lt_div_six n
      have h2 : (1 / (4 : ℝ) ^ n) *
          (#(Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
            #(symmDiff p.1 p.2) < 3) : ℝ) ≤ Real.exp (-(n : ℝ) / 8) := by
        rw [one_div_mul_eq_div]; exact prob_card_symmDiff_lt_three (by omega)
      have h3 : (1 / (4 : ℝ) ^ n) * ((4 : ℝ) ^ n * (4 * Real.exp (-(n : ℝ) / 70))) =
          4 * Real.exp (-(n : ℝ) / 70) := by field_simp [h4ne]
      linarith
    convert hfinal using 2
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    congr 3; ext p; simp
  have h1 : Tendsto (fun n => 1 - probRAddPar n (fun A B σ_a σ_b =>
      ¬ ∀ s : ℕ, (rAddPar A B σ_a σ_b (σ_c n A B σ_a σ_b)).RefutableInSize s →
        (2 : ℝ) ^ ((α₀ / 4) * n) ≤ s))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hcomp
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  rw [probRAddPar_not]
  ring

/-- **Theorem 2 / `\label{theorem:hard_formulas_3layers}` (lines 279–281, 877–879)**:
With probability tending to `1` as `n → ∞` over uniform `(A, B, σ_a, σ_b)`, every resolution
refutation of `\rAddPar(a, b)` (using canonical identity order `idOrder` on `A ∆ B`) has length
at least `2 ^ (α * n)`. -/
theorem theorem_hard_formulas_3layers :
    ∃ α > (0 : ℝ),
      Tendsto (fun n => probRAddPar n (fun A B σ_a σ_b =>
          ∀ s : ℕ, (rAddParId A B σ_a σ_b).RefutableInSize s → (2 : ℝ) ^ (α * n) ≤ s))
        atTop (𝓝 1) := by
  obtain ⟨α, hα, hgen⟩ := theorem_hard_formulas_3layers_general
  exact ⟨α, hα, hgen fun _ A B _ _ => idOrder (symmDiff A B)⟩

/-- **Favorable-ordering hardness (Section `\label{sec:fav}`, lines 301–306, 886–895)**:
Even when `σ_c` is chosen favorably (`favorableOrder A B σ_a σ_b`), with probability tending to
`1` as `n → ∞` over uniform `(A, B, σ_a, σ_b)`, every resolution refutation of
`rAddPar A B σ_a σ_b (favorableOrder A B σ_a σ_b)` has length at least `2 ^ (α * n)`. -/
theorem theorem_hard_formulas_3layers_favorable :
    ∃ α > (0 : ℝ),
      Tendsto (fun n => probRAddPar n (fun A B σ_a σ_b =>
          ∀ s : ℕ, (rAddPar A B σ_a σ_b (favorableOrder A B σ_a σ_b)).RefutableInSize s →
            (2 : ℝ) ^ (α * n) ≤ s))
        atTop (𝓝 1) := by
  obtain ⟨α, hα, hgen⟩ := theorem_hard_formulas_3layers_general
  exact ⟨α, hα, hgen fun _ A B σ_a σ_b => favorableOrder A B σ_a σ_b⟩

end RAddParLowerBounds

end Papers.arxiv_2402_00542
