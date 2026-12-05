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

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2409_03113.InfinitePathsHelpers

import PaperLib.Combinatorics.SimpleGraph.KonigRay
import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.Primrec.Code
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Interval
import Papers.arxiv_2409_03113.SeparationFamilyBase
import TauCeti.Computability.RecursiveIn

/-!
# Computing Infinite Paths by Separation (Section 4)

Formalizes Theorems 4.1, 4.2, and Lemma 4.3 (`main.tex` L613–672)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Proposition 4.4 and the
Remark (L676–685) are in `Papers/arxiv_2409_03113/InfiniteGeodesicPaths.lean`:
* Lemma 4.3: `not_infinite_comp_iff_exists_ballEdges_mem_sep_on_z`
  exhibits a counterexample on `ℤ` to the unrestricted `E_{v,r} ∈ sep(G)` equivalence (`main.tex`
  L650), while `incidentPairCutAlgo` and `exists_incidentPairCutCode` establish the uniform
  `sep(G)`-oracle decision procedure on connected vertex cuts (sufficient for Theorem 4.1).
* Theorem 4.1: uniform reductions `Path(G) ≤ᵀ sep(G)` for all
  connected infinite highly computable graphs, and `sep(G) ≡ᵀ Path(G)` when `G` is a tree.
* Theorem 4.2: decidability of
  `NatExtensiblePaths G` and existence of a computable ray when `G` has finitely many ends.

## Source Notes

* Note (`main.tex` L650, proof of Lemma 4.3 `\label{sep-y-vecinos}`):
  the claim that for `E ∈ sep(G)`, `C_v` is infinite iff `∃ r, E_{v, r} ∈ sep(G)` does not hold for
  arbitrary finite `E ∈ sep(G)` (witnessed by `not_infinite_comp_iff_exists_ballEdges_mem_sep_on_z`
  on `ℤ` with `E = {s(-1, 0), s(1, 2)}`, `v = 0`). Theorem 4.1 (`Path(G) ≤ᵀ sep(G)`) invokes the
  criterion when `E` consists of all edges incident to a finite connected path, where it holds
  unconditionally (`infCompAtIncident_of_connected_cut` and `incidentPairCutAlgo_eq`).
-/

public section

open Encodable Denumerable Set
open TauCeti.Oracle.Single (Code)
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

private abbrev encodeSym2Finset (F : Sym2NatFinset) : ℕ :=
  @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable F

/-- Encoding induced by `Primcodable α`, agreeing definitionally with `Primrec.encode` and
`Computable.encode`. -/
abbrev primEncode {α : Type} [inst : Primcodable α] (a : α) : ℕ :=
  @encode α inst.toEncodable a

private lemma pbind_some (a : ℕ) (f : ℕ →. ℕ) :
    (Part.some a >>= f) = f a := Part.bind_some a f

private lemma ppair_some (a b : ℕ) :
    (Nat.pair <$> Part.some a <*> Part.some b) = Part.some (Nat.pair a b) := by
  rw [Part.map_eq_map, Part.map_some]
  change Part.bind (Part.some (Nat.pair a)) (fun f ↦ Part.map f (Part.some b)) = _
  rw [Part.bind_some, Part.map_some]

private lemma sepSet_mono_subset {G : Graph ℕ (Sym2 ℕ)} {F₁ F₂ : Set (Sym2 ℕ)}
    (hF₂E : F₂ ⊆ E(G)) (hF₂fin : F₂.Finite) (hsub : F₁ ⊆ F₂) (h1 : F₁ ∈ G.sepSet) :
    F₂ ∈ G.sepSet :=
  Graph.mem_sepSet_iff.mpr ⟨hF₂E, hF₂fin,
    (Graph.mem_sepSet_iff.mp h1).2.2.trans (G.infCompCount_mono hsub hF₂fin)⟩

/-! ### 1. Counterexample to the Unrestricted L650 Criterion -/

section Lemma43Counterexample

private def zLineSubGraph : SubNatSimpleGraph where
  verts := Set.univ
  graph :=
    { Adj := fun u v ↦
        Denumerable.ofNat ℤ v = Denumerable.ofNat ℤ u + 1 ∨
        Denumerable.ofNat ℤ u = Denumerable.ofNat ℤ v + 1
      symm := ⟨fun _ _ h ↦ Or.symm h⟩
      loopless := ⟨fun u h ↦ by rcases h with h | h <;> omega⟩ }
  mem_of_adj _ := ⟨Set.mem_univ _, Set.mem_univ _⟩

private lemma zLineSubGraph_connected : zLineSubGraph.toGraph.Connected := by
  have hv : ∀ z : ℤ, encode z ∈ V(zLineSubGraph.toGraph) := fun _ ↦
    zLineSubGraph.vertexSet_toGraph ▸ Set.mem_univ _
  have hreach : ∀ k : ℕ, zLineSubGraph.toGraph.Reachable (encode (0 : ℤ)) (encode (k : ℤ)) ∧
      zLineSubGraph.toGraph.Reachable (encode (0 : ℤ)) (encode (-(k : ℤ))) := fun k ↦ by
    induction k with
    | zero =>
      exact ⟨by simpa using Graph.Reachable.refl (hv 0), by simpa using Graph.Reachable.refl (hv 0)⟩
    | succ k ih =>
      refine ⟨ih.1.trans (Graph.IsLink.reachable (e := s(encode (k : ℤ),
        encode ((k + 1 : ℕ) : ℤ))) ?_), ih.2.trans (Graph.IsLink.reachable (e := s(encode
          (-(k : ℤ)), encode (-((k + 1 : ℕ) : ℤ)))) ?_)⟩
      · refine zLineSubGraph.toGraph_isLink.mpr ⟨Set.mem_univ _, Set.mem_univ _, .inl ?_, rfl⟩
        rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; push_cast; omega
      · refine zLineSubGraph.toGraph_isLink.mpr ⟨Set.mem_univ _, Set.mem_univ _, .inr ?_, rfl⟩
        rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; push_cast; omega
  refine Graph.connected_iff_forall_reachable.mpr ⟨⟨encode (0 : ℤ), hv _⟩, fun a b _ _ ↦ ?_⟩
  have hZ : ∀ z : ℤ, zLineSubGraph.toGraph.Reachable (encode (0 : ℤ)) (encode z) := fun z ↦ by
    rcases le_or_gt 0 z with hz | hz
    · rw [← Int.toNat_of_nonneg hz]; exact (hreach z.toNat).1
    · rw [show z = -(((-z).toNat : ℕ) : ℤ) by omega]; exact (hreach (-z).toNat).2
  have ha := hZ (Denumerable.ofNat ℤ a); have hb := hZ (Denumerable.ofNat ℤ b)
  rw [Denumerable.encode_ofNat] at ha hb; exact ha.symm.trans hb

private lemma zLineSubGraph_edge_mem_sep (a : ℤ) :
    ({s(encode a, encode (a + 1))} : Set (Sym2 ℕ)) ∈ zLineSubGraph.sep := by
  let e₀ : Sym2 ℕ := s(encode a, encode (a + 1))
  have he₀ : e₀ ∈ E(zLineSubGraph.toGraph) := by
    rw [zLineSubGraph.edgeSet_toGraph, SimpleGraph.mem_edgeSet]
    exact .inl (by rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode])
  rw [zLineSubGraph.sep_def, Graph.mem_sepSet_iff]
  refine ⟨Set.singleton_subset_iff.mpr he₀, Set.finite_singleton e₀, ?_⟩
  let H := zLineSubGraph.toGraph.deleteEdges ({e₀} : Set (Sym2 ℕ))
  have hvH : ∀ z : ℤ, encode z ∈ V(H) := fun _ ↦
    by rw [Graph.vertexSet_deleteEdges, zLineSubGraph.vertexSet_toGraph]; exact Set.mem_univ _
  let Spos : Set ℕ := encode '' {z : ℤ | a + 1 ≤ z}
  have hcut : H.edgeCut Spos = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
    obtain ⟨_, v, hl, ⟨x, hx, rfl⟩, hv⟩ := Graph.mem_edgeCut_iff.mp he
    rw [Graph.deleteEdges_isLink, zLineSubGraph.toGraph_isLink] at hl
    obtain ⟨⟨_, _, hadj, hse⟩, hneF⟩ := hl
    dsimp only [Set.mem_ofPred_eq] at hx; set y := Denumerable.ofNat ℤ v
    have hy : y < a + 1 := by
      by_contra hge; exact hv ⟨y, not_lt.mp hge, Denumerable.encode_ofNat v⟩
    dsimp only [zLineSubGraph] at hadj; rw [Denumerable.ofNat_encode] at hadj
    have hxy : x = a + 1 ∧ y = a := by omega
    apply hneF
    rw [Set.mem_singleton_iff, hse, show v = encode y from (Denumerable.encode_ofNat v).symm,
      hxy.1, hxy.2]; exact Sym2.eq_swap
  let C0 := H.connectedComponentOf (encode a) (hvH a)
  let C1 := H.connectedComponentOf (encode (a + 1)) (hvH (a + 1))
  have hne : C0 ≠ C1 := fun heq ↦ by
    have hr := (H.connectedComponentOf_eq_connectedComponentOf_iff (hvH _) (hvH _)).mp heq
    obtain ⟨z, hz, hze⟩ :=
      hr.symm.mem_of_edgeCut_eq_empty hcut ⟨a + 1, show a + 1 ≤ a + 1 from le_rfl, rfl⟩
    dsimp only [Set.mem_ofPred_eq] at hz; have := encode_injective hze; omega
  have hRayInf : ∀ (s : ℤ) (d : ℤ), (d = 1 ∨ d = -1) →
      (∀ k : ℕ, s(encode (s + d * k), encode (s + d * (k + 1 : ℕ))) ≠ e₀) →
      E((H.connectedComponentOf (encode s) (hvH s)).1).Infinite := by
    intro s d hd hne0
    have hreach : ∀ k : ℕ, H.Reachable (encode s) (encode (s + d * k)) := fun k ↦ by
      induction k with
      | zero => simpa using Graph.Reachable.refl (hvH s)
      | succ k ih =>
        refine ih.trans (Graph.IsLink.reachable (e := s(encode (s + d * k),
          encode (s + d * (k + 1 : ℕ)))) ?_)
        rw [Graph.deleteEdges_isLink, zLineSubGraph.toGraph_isLink]
        refine ⟨⟨Set.mem_univ _, Set.mem_univ _, ?_, rfl⟩, hne0 k⟩
        rcases hd with rfl | rfl
        · exact .inl (by rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; push_cast; omega)
        · exact .inr (by rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; push_cast; omega)
    have hinj : Function.Injective (fun k : ℕ ↦ encode (s + d * k)) := fun _ _ h ↦ by
      have := encode_injective h; rcases hd with rfl | rfl <;> omega
    exact (H.connectedComponentOf (encode s)
      (hvH s)).2.connected.infinite_edgeSet_of_infinite_vertexSet
      ((Set.infinite_univ.image hinj.injOn).mono fun _ hw ↦ by
        rcases hw with ⟨k, _, rfl⟩
        exact (H.mem_vertexSet_connectedComponentOf_iff (hvH _)).mpr (hreach k))
  have hC0_inf : E(C0.1).Infinite := hRayInf a (-1) (.inr rfl) fun k hmem ↦ by
    rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := encode_injective h1; have := encode_injective h2; omega)
  have hC1_inf : E(C1.1).Infinite := hRayInf (a + 1) 1 (.inl rfl) fun k hmem ↦ by
    rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := encode_injective h1; have := encode_injective h2; omega)
  have hinj2 : Function.Injective (fun b : Bool ↦
      if b then (⟨C0, hC0_inf⟩ : {C : H.ConnectedComponent // E(C.1).Infinite})
      else ⟨C1, hC1_inf⟩) := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> first | rfl | exact absurd (Subtype.mk.inj h) hne |
      exact absurd (Subtype.mk.inj h).symm hne
  rw [Graph.infCompCount_def]
  calc (2 : ℕ∞) = ENat.card Bool := by simp
    _ ≤ _ := ENat.card_le_card_of_injective hinj2

/-- **Counterexample to the proof claim at `main.tex` L650**: on `ℤ` with
`E = {s(-1, 0), s(1, 2)}` and `v = 0`, we have `E ∈ sep(ℤ)` and the component `C₀ = {0, 1}` is
finite, yet `E_{0, 1} = walkEdgeSet zLineSubGraph E 0 2 = {s(0, 1)} ∈ sep(ℤ)`. -/
theorem not_infinite_comp_iff_exists_ballEdges_mem_sep_on_z :
    ∃ (G : SubNatSimpleGraph) (E : Sym2NatFinset) (v : ℕ) (hv : v ∈ DelV G E),
      G.toGraph.Connected ∧ (E : Set (Sym2 ℕ)) ∈ G.sep ∧ v ∈ incidentVerts G E ∧
      ¬ E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv).1).Infinite ∧
      ∃ r : ℕ, walkEdgeSet G E v (r + 1) ∈ G.sep := by
  let eL : Sym2 ℕ := s(encode (-1 : ℤ), encode (0 : ℤ))
  let eR : Sym2 ℕ := s(encode (1 : ℤ), encode (2 : ℤ))
  let E : Sym2NatFinset := ({eL, eR} : Finset (Sym2 ℕ))
  let v : ℕ := encode (0 : ℤ)
  have hv : v ∈ DelV zLineSubGraph E := mem_delVerts.mpr (Set.mem_univ _)
  have heL_G : eL ∈ E(zLineSubGraph.toGraph) := by
    rw [zLineSubGraph.edgeSet_toGraph, SimpleGraph.mem_edgeSet]
    exact .inl (by rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; decide)
  have heR_G : eR ∈ E(zLineSubGraph.toGraph) := by
    rw [zLineSubGraph.edgeSet_toGraph, SimpleGraph.mem_edgeSet]
    exact .inl (by rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; decide)
  have hE_sub : (E : Set (Sym2 ℕ)) ⊆ E(zLineSubGraph.toGraph) := fun e he ↦ by
    simp only [E, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he; rcases he with rfl | rfl <;> assumption
  have hE_sep : (E : Set (Sym2 ℕ)) ∈ zLineSubGraph.sep :=
    zLineSubGraph.sep_def ▸ sepSet_mono_subset (F₁ := {eR}) hE_sub E.finite_toSet
      (Set.singleton_subset_iff.mpr (by simp [E, eR]))
      (zLineSubGraph.sep_def ▸ zLineSubGraph_edge_mem_sep 1)
  have hv_inc : v ∈ incidentVerts zLineSubGraph E :=
    mem_incidentVerts_iff.mpr ⟨eL, ⟨by simp [E, eL], heL_G⟩, encode (-1 : ℤ),
      zLineSubGraph.toGraph_isLink.mpr ⟨Set.mem_univ _, Set.mem_univ _, .inr (by
        rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; decide), Sym2.eq_swap⟩⟩
  have hVsub :
      V(((zLineSubGraph.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf
        v hv).1) ⊆ {encode (0 : ℤ), encode (1 : ℤ)} := fun w hw ↦ by
    let H := zLineSubGraph.toGraph.deleteEdges (E : Set (Sym2 ℕ))
    have hcut : H.edgeCut {encode (0 : ℤ), encode (1 : ℤ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he ↦ by
        obtain ⟨x, y, hl, hx, hy⟩ := Graph.mem_edgeCut_iff.mp he
        rw [Graph.deleteEdges_isLink, zLineSubGraph.toGraph_isLink] at hl
        obtain ⟨⟨_, _, hadj, rfl⟩, hneE⟩ := hl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy; apply hneE
        have hyn : Denumerable.ofNat ℤ y ≠ 0 ∧ Denumerable.ofNat ℤ y ≠ 1 :=
          ⟨fun h ↦ hy (.inl (by rw [← Denumerable.encode_ofNat (α := ℤ) y, h])),
           fun h ↦ hy (.inr (by rw [← Denumerable.encode_ofNat (α := ℤ) y, h]))⟩
        rcases hx with rfl | rfl <;>
          (dsimp only [zLineSubGraph] at hadj; rw [Denumerable.ofNat_encode] at hadj)
        · have hy1 : y = encode (-1 : ℤ) := by
            rw [← Denumerable.encode_ofNat (α := ℤ) y]; congr 1; omega
          subst hy1; simp [E, eL, Sym2.eq_swap]
        · have hy2 : y = encode (2 : ℤ) := by
            rw [← Denumerable.encode_ofNat (α := ℤ) y]; congr 1; omega
          subst hy2; simp [E, eR]
    exact ((H.mem_vertexSet_connectedComponentOf_iff hv).mp hw).mem_of_edgeCut_eq_empty
      hcut (.inl rfl)
  have hC_fin :
      ¬ E(((zLineSubGraph.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf
        v hv).1).Infinite := by
    let C := (zLineSubGraph.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf v hv
    have hEsub : E(C.1) ⊆ {s(encode (0 : ℤ), encode (1 : ℤ))} := fun e he ↦ by
      obtain ⟨_, _, hl⟩ := C.1.exists_isLink_of_mem_edgeSet he
      have hne := zLineSubGraph.toGraph_isLink.mp (hl.mono (C.2.le.trans Graph.deleteEdges_le))
      rcases hVsub hl.left_mem with rfl | rfl <;> rcases hVsub hl.right_mem with rfl | rfl
      · exact absurd hne.2.2.1 (zLineSubGraph.graph.loopless.irrefl _)
      · exact hne.2.2.2
      · exact hne.2.2.2.trans Sym2.eq_swap
      · exact absurd hne.2.2.1 (zLineSubGraph.graph.loopless.irrefl _)
    exact fun hinf ↦ hinf ((Set.finite_singleton _).subset hEsub)
  have hball : walkEdgeSet zLineSubGraph E v 2 = {s(encode (0 : ℤ), encode (1 : ℤ))} := by
    ext e; rw [walkEdgeSet_succ]; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, u, hd, w, hl⟩
      have huR : (zLineSubGraph.toGraph.deleteEdges (E : Set (Sym2 ℕ))).Reachable v u.1 :=
        delSG_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
          (lt_of_le_of_lt hd (ENat.natCast_lt_top 1)).ne)
      have huV := hVsub ((Graph.mem_vertexSet_connectedComponentOf_iff hv).mpr huR)
      have hwV := hVsub ((Graph.mem_vertexSet_connectedComponentOf_iff hv).mpr
        (huR.trans hl.reachable))
      rw [Graph.deleteEdges_isLink, zLineSubGraph.toGraph_isLink] at hl
      obtain ⟨⟨_, _, hadj, rfl⟩, _⟩ := hl
      rcases huV with hu0 | hu1 <;> rcases hwV with hw0 | hw1
      · rw [hu0, hw0] at hadj; exact absurd hadj (zLineSubGraph.graph.loopless.irrefl _)
      · rw [hu0, hw1]
      · rw [hu1, hw0]; exact Sym2.eq_swap
      · rw [hu1, hw1] at hadj; exact absurd hadj (zLineSubGraph.graph.loopless.irrefl _)
    · rintro rfl
      refine ⟨hv, ⟨v, hv⟩, by simp, encode (1 : ℤ), (Graph.deleteEdges_isLink ..).mpr
        ⟨zLineSubGraph.toGraph_isLink.mpr ⟨Set.mem_univ _, Set.mem_univ _, .inl (by
          rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; decide), rfl⟩, fun hmem ↦ ?_⟩⟩
      simp only [E, eL, eR, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
      · have := encode_injective h1; omega
      · have := encode_injective h2; omega
      · have := encode_injective h1; omega
      · have := encode_injective h1; omega
  exact ⟨zLineSubGraph, E, v, hv, zLineSubGraph_connected, hE_sep, hv_inc, hC_fin, 1,
    hball ▸ zLineSubGraph_edge_mem_sep 0⟩

end Lemma43Counterexample

/-! ### 2. Lemma 4.3 (Sharp Connected-Cut Uniform Oracle Algorithm) -/

private lemma recursiveIn_bind {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : β →. σ}
    (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ (f a).bind g) := by
  refine (Nat.RecursiveIn.comp hg hf).of_eq fun n ↦ ?_
  cases decode (α := α) n with
  | none => simp
  | some a =>
    ext y
    simp only [Part.coe_some, Part.bind_some, Part.bind_eq_bind, Part.bind_map, encodek,
      Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨fun ⟨b, hb, c, hc, h⟩ ↦ ⟨c, Part.mem_bind_iff.mpr ⟨b, hb, hc⟩, h⟩,
      fun ⟨c, hbc, h⟩ ↦ let ⟨b, hb, hc⟩ := Part.mem_bind_iff.mp hbc; ⟨b, hb, c, hc, h⟩⟩

section Lemma43UniformRepair

private lemma recursiveIn_eval_bool {α : Type} [Primcodable α] (O : ℕ →. ℕ) (e : Code) :
    RecursiveIn {O} (fun a : α ↦ (Code.eval O e (primEncode a)).map fun y ↦ decide (y = 1)) := by
  have hcomp : RecursiveIn {O} (fun a : α ↦ Code.eval O e (primEncode a)) :=
    (recursiveIn_bind (Computable.encode (α := α)).computableIn.recursiveIn
      (RecursiveIn.iff_nat.mpr (Code.recursiveIn_eval O e))).of_eq fun a ↦
        Part.bind_some (primEncode a) (Code.eval O e)
  have hdec : RecursiveIn {O} (fun y : ℕ ↦ Part.some (decide (y = 1))) :=
    ((Primrec.eq.comp Primrec.id (Primrec.const 1)).decide).computableIn.recursiveIn
  exact (recursiveIn_bind hcomp hdec).of_eq fun a ↦ by ext b; simp [Part.mem_bind_iff,
    Part.mem_map_iff, eq_comm]

private lemma partrec_boolToNat {α : Type} [Primcodable α] {f : α →. Bool} (hf : Partrec f) :
    Partrec (fun a ↦ (f a).map fun b ↦ if b then (1 : ℕ) else 0) :=
  have hc : Computable (fun q : α × Bool ↦ if q.2 then (1 : ℕ) else 0) :=
    (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).to_comp.of_eq
      fun ⟨_, b⟩ ↦ by cases b <;> rfl
  hf.map hc.to₂

private def cutSepStep (p : NatGraphCode × Sym2NatFinset × ℕ) (m : ℕ) : ℕ :=
  match tryFilterEdges (p.1, m.unpair.2) p.2.1 with
  | none => 0
  | some eL =>
    match tryBallStable (((p.1, m.unpair.2), eL), m.unpair.1) p.2.2 with
    | none => 0
    | some r => if r.1 = true then 1 else 2 + encodeSym2Finset r.2.toFinset

private lemma primrec_cutSepFilter :
    Primrec fun q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ ↦
      tryFilterEdges (q.1.1, q.2.unpair.2) q.1.2.1 :=
  primrec₂_tryFilterEdges.comp
    ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))

private lemma primrec_cutSepBall :
    Primrec fun t : ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ) ↦
      tryBallStable (((t.1.1.1, t.1.2.unpair.2), t.2), t.1.2.unpair.1) t.1.1.2.2 := by
  have hc : Primrec fun t : ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ) ↦ t.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec fun t : ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ) ↦
      t.1.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have hr : Primrec fun t : ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ) ↦
      t.1.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have hv : Primrec fun t : ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ) ↦
      t.1.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  exact primrec₂_tryBallStable.comp (((hc.pair hs).pair Primrec.snd).pair hr) hv

private lemma primrec_cutSepRes :
    Primrec fun r : Bool × List (Sym2 ℕ) ↦
      if r.1 = true then 1 else 2 + encodeSym2Finset r.2.toFinset :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (Primrec.const 1)
    (Primrec.nat_add.comp (Primrec.const 2)
      ((@Primrec.encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset)).comp
        (primrec_listToFinset.comp Primrec.snd)))).of_eq fun r ↦ by cases r.1 <;> rfl

private def cutSepInner (t : ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ)) : ℕ :=
  Option.casesOn (tryBallStable (((t.1.1.1, t.1.2.unpair.2), t.2), t.1.2.unpair.1) t.1.1.2.2)
    0 (fun r ↦ if r.1 = true then 1 else 2 + encodeSym2Finset r.2.toFinset)

private lemma primrec_cutSepInner : Primrec cutSepInner :=
  Primrec.option_casesOn (α := ((NatGraphCode × Sym2NatFinset × ℕ) × ℕ) × List (Sym2 ℕ))
    primrec_cutSepBall (Primrec.const 0) (primrec_cutSepRes.comp Primrec.snd).to₂

private lemma primrec₂_cutSepStep : Primrec₂ cutSepStep :=
  (Primrec.option_casesOn (α := (NatGraphCode × Sym2NatFinset × ℕ) × ℕ)
    primrec_cutSepFilter (Primrec.const 0) primrec_cutSepInner.to₂).to₂.of_eq fun p m ↦ by
      dsimp only [cutSepStep]
      cases h1 : tryFilterEdges (p.1, m.unpair.2) p.2.1 with
      | none => rfl
      | some eL =>
        dsimp only [cutSepInner]
        cases tryBallStable (((p.1, m.unpair.2), eL), m.unpair.1) p.2.2 <;> rfl

private lemma not_infinite_comp_of_walkEdgeSet_eq {G : SubNatSimpleGraph}
    (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    {E : Set (Sym2 ℕ)} {v : ℕ} (hv : v ∈ DelV G E) {r : ℕ}
    (heq : walkEdgeSet G E v r = walkEdgeSet G E v (r + 1)) :
    ¬ E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1).Infinite := by
  let H := G.toGraph.deleteEdges E
  let Cv := H.connectedComponentOf v hv
  have hle := (walkEdgeSet_stable_imp hv heq).2.1
  let _ : (delSG G E).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc E u).fintype
  have hVfin : V(Cv.1).Finite := by
    refine (((delSG G E).finite_metricBall ⟨v, hv⟩ r).image Subtype.val).subset fun w hw ↦ ?_
    have hreach := (H.mem_vertexSet_connectedComponentOf_iff hv).mp hw
    exact ⟨⟨w, hreach.right_mem⟩, SimpleGraph.mem_metricBall_iff.mpr
      (hle ⟨w, hreach.right_mem⟩ (delSG_reachable_iff.mpr hreach)), rfl⟩
  exact Set.not_infinite.mpr ((hVfin.biUnion fun u hu ↦ hloc u
    (Graph.deleteEdges_le.vertexSet_mono (Cv.2.le.vertexSet_mono hu))).subset fun e he ↦ by
    obtain ⟨x, _, hl⟩ := Cv.1.exists_isLink_of_mem_edgeSet he
    exact Set.mem_biUnion hl.left_mem ((G.toGraph.mem_incidenceSet x e).mpr
      (hl.inc_left.mono (Cv.2.le.trans Graph.deleteEdges_le))))

private lemma exists_walkEdgeSet_stable_of_not_infinite {G : SubNatSimpleGraph}
    {E : Set (Sym2 ℕ)} {v : ℕ} (hv : v ∈ DelV G E)
    (hfin : ¬ E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1).Infinite) :
    ∃ r : ℕ, walkEdgeSet G E v r = walkEdgeSet G E v (r + 1) := by
  classical
  have hfin' : E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1).Finite :=
    Set.not_infinite.mp hfin
  let B : Finset (Sym2 ℕ) := hfin'.toFinset
  have hsub : ∀ n, walkEdgeSet G E v n ⊆
      E(((G.toGraph.deleteEdges E).connectedComponentOf v hv).1) := fun n e he ↦ by
    cases n with
    | zero => rw [walkEdgeSet_zero] at he; exact he.elim
    | succ k =>
      rw [walkEdgeSet_succ] at he
      obtain ⟨_, u, hud, w, hl⟩ := he
      have huR : (G.toGraph.deleteEdges E).Reachable v u.1 :=
        delSG_reachable_iff.mp (SimpleGraph.edist_ne_top_iff_reachable.mp
          (lt_of_le_of_lt hud (ENat.natCast_lt_top k)).ne)
      exact mem_edgeSet_connectedComponent_of_isLink hl
        (((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mpr huR)
        (((G.toGraph.deleteEdges E).mem_vertexSet_connectedComponentOf_iff hv).mpr
          (huR.trans hl.reachable))
  by_contra hno; push Not at hno
  have hcard : ∀ n, n ≤ (hfin'.subset (hsub n)).toFinset.card := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hss : (hfin'.subset (hsub k)).toFinset ⊂ (hfin'.subset (hsub (k + 1))).toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he ↦ (Set.Finite.mem_toFinset _).mpr (walkEdgeSet_mono (Nat.le_succ k)
          ((Set.Finite.mem_toFinset _).mp he)), fun heq ↦ hno k ?_⟩
        ext e; simpa only [Set.Finite.mem_toFinset] using Finset.ext_iff.mp heq e
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Finset.card_lt_card hss))
  have hle1 := hcard (B.card + 1)
  have hle2 : (hfin'.subset (hsub (B.card + 1))).toFinset.card ≤ B.card :=
    Finset.card_le_card fun e he ↦ hfin'.mem_toFinset.mpr
      (hsub (B.card + 1) ((Set.Finite.mem_toFinset _).mp he))
  omega

private lemma exists_cutSepStep_ready {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hloc : ∀ v ∈ V(G.toGraph), (G.toGraph.incidenceSet v).Finite)
    (E : Sym2NatFinset) {v : ℕ} (hvG : v ∈ G.verts) (r : ℕ) :
    ∃ s : ℕ, ∃ res : Bool × List (Sym2 ℕ),
      cutSepStep (c, E, v) (Nat.pair r s) =
        (if res.1 = true then 1 else 2 + encodeSym2Finset res.2.toFinset) ∧
      (res.1 = true ↔ walkEdgeSet G E v r = walkEdgeSet G E v (r + 1)) ∧
      (∀ e, e ∈ res.2 ↔ e ∈ walkEdgeSet G E v (r + 1)) := by
  let F := (E : Set (Sym2 ℕ)) ∩ E(G.toGraph)
  let _ : (delSG G F).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc F u).fintype
  have hvF : v ∈ DelV G F := mem_delVerts.mpr hvG
  let U : Set ℕ := Subtype.val '' (delSG G F).metricBall ⟨v, hvF⟩ (r + 1)
  obtain ⟨B, s, hcr, hcov, hEB⟩ :=
    exists_codeReady_covering hc U (((delSG G F).finite_metricBall ⟨v, hvF⟩ (r + 1)).image _) E
  obtain ⟨eL, heL⟩ := tryFilterEdges_ready hcr hEB
  have heL_iff := tryFilterEdges_eq_some hc heL
  obtain ⟨res, hres⟩ := tryBallStable_ready hc hvG heL_iff (n := r) fun w hw ↦
    have hwU := hcov w.1 ⟨w, SimpleGraph.mem_metricBall_iff.mpr hw, rfl⟩
    tryNeighbors_ready hc hcr hwU.1 hwU.2
  have hspec := tryBallStable_eq_some hc hvG heL_iff hres
  simp only [walkEdgeSet_eq_inter_edgeSet] at hspec
  refine ⟨s, res, ?_, hspec.1, hspec.2⟩
  dsimp only [cutSepStep]
  simp only [Nat.unpair_pair, heL, hres]

private lemma cutSepStep_ne_zero_spec {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) {E : Sym2NatFinset} {v m : ℕ} (hvG : v ∈ G.verts)
    (hne : cutSepStep (c, E, v) m ≠ 0) :
    (cutSepStep (c, E, v) m = 1 ∧
      walkEdgeSet G E v m.unpair.1 = walkEdgeSet G E v (m.unpair.1 + 1)) ∨
    (∃ F : Sym2NatFinset,
      cutSepStep (c, E, v) m = 2 + encodeSym2Finset F ∧
      (F : Set (Sym2 ℕ)) = walkEdgeSet G E v (m.unpair.1 + 1)) := by
  dsimp only [cutSepStep] at hne ⊢
  cases hf : tryFilterEdges (c, m.unpair.2) E with
  | none => simp only [hf] at hne; exact absurd rfl hne
  | some eL =>
    simp only [hf] at hne ⊢
    cases hs : tryBallStable (((c, m.unpair.2), eL), m.unpair.1) v with
    | none => simp only [hs] at hne; exact absurd rfl hne
    | some res =>
      have hspec := tryBallStable_eq_some hc hvG (tryFilterEdges_eq_some hc hf) hs
      simp only [walkEdgeSet_eq_inter_edgeSet] at hspec
      cases hr1 : res.1 with
      | true => exact .inl ⟨by simp [hr1], hspec.1.mp hr1⟩
      | false =>
        refine .inr ⟨res.2.toFinset, by simp [hr1], ?_⟩
        ext e; simp only [List.coe_toFinset, Set.mem_ofPred_eq]; exact hspec.2 e

/-- **Lemma 4.3 (`\label{sep-y-vecinos}`, sharp connected-cut uniform code)**: there is a single
oracle code `e : TauCeti.Oracle.Single.Code` which, given oracle `(sepSetCode G).oracle` and input
`primEncode (c, E, v)` where `c` realizes a connected infinite highly computable graph `G`,
`S ⊆ G.verts` is nonempty finite connected, `E` consists of all edges incident to `S`, and
`v ∈ G.verts \ S` is adjacent to `S`, outputs `Part.some 1` iff `(E, v) ∈ incidentPairSet G`. -/
theorem exists_incidentPairCutCode :
    ∃ e : TauCeti.Oracle.Single.Code,
      ∀ {G : SubNatSimpleGraph} {c : NatGraphCode},
        RealizesCode c G → G.toGraph.Connected → V(G.toGraph).Infinite →
        (∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite) →
        ∀ {S : Finset ℕ}, S.Nonempty → (S : Set ℕ) ⊆ G.verts →
          (G.graph.induce (S : Set ℕ)).Connected →
        ∀ {E : Sym2NatFinset},
          (E : Set (Sym2 ℕ)) = {e ∈ E(G.toGraph) | ∃ u ∈ S, G.toGraph.Inc e u} →
        ∀ {v : ℕ}, v ∈ G.verts → v ∉ S → (∃ s ∈ S, G.graph.Adj s v) →
          ∃ b : Bool,
            Code.eval (sepSetCode G).oracle e (primEncode (c, E, v)) =
              Part.some (if b then 1 else 0) ∧
            (b = true ↔ (E, v) ∈ incidentPairSet G) := by
  classical
  obtain ⟨cId, hId⟩ := scode_of_computable (Computable.id (α := ℕ))
  obtain ⟨cFlip, hFlip⟩ := scode_of_computable
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp
  obtain ⟨cSub2, hSub2⟩ := scode_of_computable
    (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)).to_comp
  obtain ⟨cEq0, hEq0⟩ := scode_of_computable
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0)).to_comp
  obtain ⟨cEq1, hEq1⟩ := scode_of_computable
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
      (Primrec.const 1) (Primrec.const 0)).to_comp
  obtain ⟨cNe1, hNe1⟩ := scode_of_computable
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
      (Primrec.const 0) (Primrec.const 1)).to_comp
  have hId' : ∀ O n, Code.eval O cId n = Part.some n := hId
  have hFlip' : ∀ O n, Code.eval O cFlip n = Part.some (1 - n) := hFlip
  have hSub2' : ∀ O n, Code.eval O cSub2 n = Part.some (n - 2) := hSub2
  have hEq0' : ∀ O n, Code.eval O cEq0 n = Part.some (if n = 0 then 1 else 0) := hEq0
  have hEq1' : ∀ O n, Code.eval O cEq1 n = Part.some (if n = 1 then 1 else 0) := hEq1
  have hNe1' : ∀ O n, Code.eval O cNe1 n = Part.some (if n = 1 then 0 else 1) := hNe1
  obtain ⟨cProjE, hProjE⟩ := scode_of_computable
    (f := fun p : NatGraphCode × Sym2NatFinset × ℕ ↦ encodeSym2Finset p.2.1)
    ((@Primrec.encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset)).comp
      (Primrec.fst.comp Primrec.snd)).to_comp
  obtain ⟨cNotSep, hNotSep⟩ := scode_of_partrec (partrec_boolToNat partrec_cutInfNotSepCode)
  obtain ⟨cStepK, hStepK⟩ := scode_of_computable
    (f := fun q : (NatGraphCode × Sym2NatFinset × ℕ) × ℕ ↦ cutSepStep q.1 q.2)
    primrec₂_cutSepStep.to_comp
  let cOne := Code.comp Code.succ Code.zero
  let cQueryK := Code.comp cFlip (Code.comp Code.oracle (Code.comp cSub2 cStepK))
  obtain ⟨cBranchNZ, hBranchNZ1, hBranchNZ0⟩ :=
    scode_cond_exists (Code.comp cEq1 cStepK) Code.zero cQueryK
  obtain ⟨cStep, hStep1, hStep0⟩ := scode_cond_exists (Code.comp cEq0 cStepK) cOne cBranchNZ
  let cFind := Code.comp (Code.rfind' cStep) (Code.pair cId Code.zero)
  let cSepBranch := Code.comp cNe1 (Code.comp cStepK (Code.pair cId cFind))
  let cQueryE := Code.comp Code.oracle cProjE
  obtain ⟨cMain, hMain1, hMain0⟩ := scode_cond_exists cQueryE cSepBranch cNotSep
  refine ⟨cMain, fun {G c} hc hconn hinf hloc {S} hSne hSV hSconn {E} hE {v} hvG hvS hs_adj ↦ ?_⟩
  let O := (sepSetCode G).oracle
  have hO_sep : ∀ F : Sym2NatFinset,
      O (encodeSym2Finset F) = Part.some (if (F : Set (Sym2 ℕ)) ∈ G.sep then 1 else 0) := fun F ↦ by
    dsimp only [O]; rw [Set.oracle_apply, Part.some_inj]
    by_cases hmem : (F : Set (Sym2 ℕ)) ∈ G.sep
    · rw [Set.indicator_of_mem ((encode_mem_sepSetCode_iff F).mpr hmem)]
      simp only [hmem, ↓reduceIte]; rfl
    · rw [Set.indicator_of_notMem (mt (encode_mem_sepSetCode_iff F).mp hmem)]
      simp only [hmem, ↓reduceIte]
  have hQueryE : Code.eval O cQueryE (primEncode (c, E, v)) =
      Part.some (if (E : Set (Sym2 ℕ)) ∈ G.sep then 1 else 0) := by
    rw [Code.eval_comp, hProjE, pbind_some, Code.eval_oracle, hO_sep]
  have hEsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) := fun e he ↦ by rw [hE] at he; exact he.1
  obtain ⟨s₀, hs₀S, hadj₀⟩ := hs_adj
  have hv_inc : v ∈ incidentVerts G E := by
    have hl := G.toGraph_isLink.mpr ⟨hSV hs₀S, hvG, hadj₀, rfl⟩
    exact mem_incidentVerts_iff.mpr
      ⟨s(s₀, v), ⟨by rw [hE]; exact ⟨hl.edge_mem, s₀, hs₀S, hl.inc_left⟩, hl.edge_mem⟩,
        hl.inc_right⟩
  have hv_del : v ∈ DelV G E := mem_delVerts.mpr hvG
  by_cases hEsep : (E : Set (Sym2 ℕ)) ∈ G.sep
  · simp only [hEsep, ↓reduceIte] at hQueryE
    have hstep_eval : ∀ m : ℕ, Code.eval O cStep (Nat.pair (primEncode (c, E, v)) m) =
        Part.some (let k := cutSepStep (c, E, v) m
          if k = 0 then 1 else if k = 1 then 0 else if k - 2 ∈ sepSetCode G then 0 else 1) := by
      intro m
      have hpair : Nat.pair (primEncode (c, E, v)) m = primEncode ((c, E, v), m) := rfl
      have hk : Code.eval O cStepK (Nat.pair (primEncode (c, E, v)) m) =
          Part.some (cutSepStep (c, E, v) m) := by rw [hpair, hStepK]
      set k := cutSepStep (c, E, v) m
      by_cases hk0 : k = 0
      · rw [hStep1 O (Nat.pair (primEncode (c, E, v)) m)
          (by rw [Code.eval_comp, hk, pbind_some, hEq0']; simp [hk0])]
        simp [cOne, Code.eval_comp, Code.eval_succ, Code.eval_zero, pbind_some, hk0]
      · rw [hStep0 O (Nat.pair (primEncode (c, E, v)) m)
          (by rw [Code.eval_comp, hk, pbind_some, hEq0']; simp [hk0])]
        by_cases hk1 : k = 1
        · rw [hBranchNZ1 O (Nat.pair (primEncode (c, E, v)) m)
            (by rw [Code.eval_comp, hk, pbind_some, hEq1']; simp [hk1]), Code.eval_zero]
          simp [hk1]
        · rw [hBranchNZ0 O (Nat.pair (primEncode (c, E, v)) m)
            (by rw [Code.eval_comp, hk, pbind_some, hEq1']; simp [hk1])]
          simp only [cQueryK, Code.eval_comp, hk, pbind_some, hSub2', Code.eval_oracle, O,
            Set.oracle_apply, hFlip', hk0, hk1, ↓reduceIte]
          by_cases hm : k - 2 ∈ sepSetCode G
          · rw [Set.indicator_of_mem hm]; simp [hm]
          · rw [Set.indicator_of_notMem hm]; simp [hm]
    have hex_zero : ∃ m : ℕ, Code.eval O cStep (Nat.pair (primEncode (c, E, v)) m) = Part.some 0 :=
      by
      by_cases hCinf : E(((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).connectedComponentOf
          v hv_del).1).Infinite
      · obtain ⟨r, hr_sep⟩ := exists_walkEdgeSet_mem_sep_of_infinite_comp_of_connected_cut
          hloc hE hEsep hvS hv_del hCinf
        obtain ⟨s, res, hst, hst1, hst2⟩ := exists_cutSepStep_ready hc hloc E hvG r
        have hr1 : res.1 = false := by
          by_contra h
          exact not_infinite_comp_of_walkEdgeSet_eq hloc hv_del
            (hst1.mp (Bool.eq_true_of_not_eq_false h)) hCinf
        rw [hr1] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst
        have hFmem : encodeSym2Finset res.2.toFinset ∈ sepSetCode G := by
          rw [encode_mem_sepSetCode_iff]; convert hr_sep using 1
          ext e; simp only [List.coe_toFinset, Set.mem_ofPred_eq]; exact hst2 e
        exact ⟨Nat.pair r s, by rw [hstep_eval]; simp [hst, hFmem]⟩
      · obtain ⟨r, hr_eq⟩ := exists_walkEdgeSet_stable_of_not_infinite hv_del hCinf
        obtain ⟨s, res, hst, hst1, _⟩ := exists_cutSepStep_ready hc hloc E hvG r
        rw [hst1.mpr hr_eq] at hst
        exact ⟨Nat.pair r s, by rw [hstep_eval]; simp [hst]⟩
    have hfind_dom : (Code.eval O cFind (primEncode (c, E, v))).Dom := by
      dsimp only [cFind]
      rw [Code.eval_comp, Code.eval_pair, hId', Code.eval_zero, ppair_some, pbind_some,
        Code.eval_rfind']
      let p : ℕ →. Bool := fun n ↦
        (fun m ↦ decide (m = 0)) <$> Code.eval O cStep (Nat.pair (primEncode (c, E, v)) (n + 0))
      have hd : (Nat.rfind p).Dom := by
        refine (@Nat.rfind_dom p).mpr ?_
        obtain ⟨m, hm⟩ := hex_zero
        exact ⟨m, by dsimp only [p]; rw [Nat.add_zero, hm]; simp,
          fun {k} _ ↦ by dsimp only [p]; rw [Nat.add_zero, hstep_eval]; simp⟩
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
      exact Part.dom_iff_mem.mpr ⟨y + 0, Part.mem_map _ hy⟩
    obtain ⟨m₀, hm₀⟩ := Part.dom_iff_mem.mp hfind_dom
    have hm₀_eq := Part.eq_some_iff.mpr hm₀
    have hm₀_zero : Code.eval O cStep (Nat.pair (primEncode (c, E, v)) m₀) = Part.some 0 := by
      simp only [cFind, Code.eval_comp, Code.eval_pair, hId', Code.eval_zero, ppair_some,
        pbind_some, Code.eval_rfind', Nat.add_zero, Part.mem_map_iff] at hm₀
      obtain ⟨m', hm', rfl⟩ := hm₀
      have hspec := Nat.rfind_spec hm'
      rw [hstep_eval] at hspec ⊢; simpa using hspec
    have hk_ne0 : cutSepStep (c, E, v) m₀ ≠ 0 := fun h0 ↦ by
      rw [hstep_eval] at hm₀_zero; simp [h0] at hm₀_zero
    have hpair_eq : Nat.pair (primEncode (c, E, v)) m₀ = primEncode ((c, E, v), m₀) := rfl
    have heval_main : Code.eval O cMain (primEncode (c, E, v)) =
        Part.some (if cutSepStep (c, E, v) m₀ = 1 then 0 else 1) := by
      rw [hMain1 O _ hQueryE]
      simp only [cSepBranch, Code.eval_comp, Code.eval_pair, hId', hm₀_eq, ppair_some,
        pbind_some, hpair_eq, hStepK, hNe1']
    rcases cutSepStep_ne_zero_spec hc hvG hk_ne0 with ⟨hk1, hstab⟩ | ⟨F, hkF, hFeq⟩
    · have hnotmem : (E, v) ∉ incidentPairSet G := fun hm ↦
        not_infinite_comp_of_walkEdgeSet_eq hloc hv_del hstab (mem_incidentPairSet_iff.mp hm).2.2.2
      exact ⟨false, by simpa [hk1] using heval_main, by simp [hnotmem]⟩
    · have hkne1 : cutSepStep (c, E, v) m₀ ≠ 1 := by omega
      have hFmem : encodeSym2Finset F ∈ sepSetCode G := by
        rw [hstep_eval, hkF] at hm₀_zero
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
          show 2 + encodeSym2Finset F ≠ 1 by omega, Nat.add_sub_cancel_left] at hm₀_zero
        by_contra hno; simp only [hno, ↓reduceIte] at hm₀_zero
        exact absurd (Part.some_inj.mp hm₀_zero) (by decide)
      have hmem : (E, v) ∈ incidentPairSet G :=
        (infCompAtIncident_of_connected_cut hconn hloc hSne hSV hSconn hE hvG hvS
          ⟨s₀, hs₀S, hadj₀⟩).mpr (.inr ⟨hEsep, m₀.unpair.1,
            hFeq ▸ (encode_mem_sepSetCode_iff F).mp hFmem⟩)
      exact ⟨true, by simpa [hkne1] using heval_main, by simp [hmem]⟩
  · simp only [hEsep, ↓reduceIte] at hQueryE
    obtain ⟨b, hb_eq, hb_iff⟩ :=
      (infCompAtIncident_of_not_sep hconn hinf hloc hEsub hEsep hv_inc hv_del).2.2 c hc
    refine ⟨b, by rw [hMain0 O _ hQueryE, hNotSep, hb_eq, Part.map_some], ?_⟩
    rw [mem_incidentPairSet_iff, hb_iff]
    exact ⟨fun h ↦ ⟨hEsub, hv_inc, hv_del, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩

/-- Single oracle code implementing the sharp connected-cut Lemma 4.3 decision procedure. -/
noncomputable def incidentPairCutCode : TauCeti.Oracle.Single.Code :=
  exists_incidentPairCutCode.choose

/-- Uniform oracle algorithm for Lemma 4.3 on connected vertex cuts. -/
noncomputable def incidentPairCutAlgo (O : ℕ →. ℕ) (p : NatGraphCode × Sym2NatFinset × ℕ) :
    Part Bool :=
  (Code.eval O incidentPairCutCode (primEncode p)).map fun y ↦ decide (y = 1)

theorem recursiveIn_incidentPairCutAlgo (O : ℕ →. ℕ) :
    RecursiveIn {O} (incidentPairCutAlgo O) :=
  recursiveIn_eval_bool O incidentPairCutCode

/-- **Lemma 4.3 (`\label{sep-y-vecinos}`, sharp connected-cut correctness)**: `incidentPairCutAlgo`
decides `(E, v) ∈ incidentPairSet G` uniformly in `c` with oracle `(sepSetCode G).oracle` whenever
`E` is the cut of a nonempty finite connected `S ⊆ G.verts` and `v ∈ G.verts \ S` is adjacent to
`S`. -/
theorem incidentPairCutAlgo_eq {G : SubNatSimpleGraph} {c : NatGraphCode}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite)
    (hloc : ∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite)
    {S : Finset ℕ} (hSne : S.Nonempty) (hSV : (S : Set ℕ) ⊆ G.verts)
    (hSconn : (G.graph.induce (S : Set ℕ)).Connected) {E : Sym2NatFinset}
    (hE : (E : Set (Sym2 ℕ)) = {e ∈ E(G.toGraph) | ∃ u ∈ S, G.toGraph.Inc e u})
    {v : ℕ} (hvG : v ∈ G.verts) (hvS : v ∉ S) (hs_adj : ∃ s ∈ S, G.graph.Adj s v)
    [Decidable ((E, v) ∈ incidentPairSet G)] :
    incidentPairCutAlgo (sepSetCode G).oracle (c, E, v) =
      Part.some (decide ((E, v) ∈ incidentPairSet G)) := by
  obtain ⟨b, hb_eq, hb_iff⟩ :=
    exists_incidentPairCutCode.choose_spec hc hconn hinf hloc hSne hSV hSconn hE hvG hvS hs_adj
  rw [incidentPairCutAlgo, incidentPairCutCode, hb_eq, Part.map_some, Part.some_inj]
  cases b with
  | false => exact (decide_eq_false (mt hb_iff.mpr (by decide))).symm
  | true => exact (decide_eq_true (hb_iff.mp rfl)).symm

end Lemma43UniformRepair

/-! ### 3. Theorem 4.1 (`Path(G) ≤ᵀ sep(G)` and `sep(G) ≡ᵀ Path(G)` for Trees) -/

section Theorem41

private lemma connected_induce_of_path {G : SubNatSimpleGraph} {l : List ℕ} (hne : l ≠ [])
    (hadj : ∀ i (hi : i + 1 < l.length), G.graph.Adj l[i] l[i + 1]) :
    (G.graph.induce (l.toFinset : Set ℕ)).Connected := by
  have hpos : 0 < l.length := List.length_pos_iff_ne_nil.mpr hne
  let v₀ : (l.toFinset : Set ℕ) := ⟨l[0], by simp [List.getElem_mem hpos]⟩
  have _ : Nonempty (l.toFinset : Set ℕ) := ⟨v₀⟩
  have hreach : ∀ i (hi : i < l.length),
      (G.graph.induce (l.toFinset : Set ℕ)).Reachable v₀
        ⟨l[i], by simp [List.getElem_mem hi]⟩ := fun i ↦ by
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl v₀
    | succ k ih =>
      intro hk1; exact (ih (Nat.lt_of_succ_lt hk1)).trans (SimpleGraph.Adj.reachable (hadj k hk1))
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp x.2)
  obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp y.2)
  have hx : x = ⟨l[i], by simp [List.getElem_mem hi]⟩ := Subtype.ext hxi.symm
  have hy : y = ⟨l[j], by simp [List.getElem_mem hj]⟩ := Subtype.ext hyj.symm
  rw [hx, hy]; exact (hreach i hi).symm.trans (hreach j hj)

private lemma partrec_pathPack :
    Partrec (fun p : NatGraphCode × List ℕ ↦
      (incidentEdgesOfFinsetCode (p.1, p.2.toFinset)).bind fun E ↦
        (neighborsNotInCode (p.1, (p.2[p.2.length - 1]?).getD 0, p.2)).map fun U ↦
          Nat.pair (primEncode (p.1, E, U)) U.length) := by
  have hlast : Primrec (fun l : List ℕ ↦ (l[l.length - 1]?).getD 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))) (Primrec.const 0)
  have h1 : Partrec (fun p : NatGraphCode × List ℕ ↦
      incidentEdgesOfFinsetCode (p.1, p.2.toFinset)) :=
    partrec_incidentEdgesOfFinsetCode.comp
      (Computable.fst.pair (primrec_listToFinset.to_comp.comp Computable.snd))
  have h2 : Partrec (fun t : (NatGraphCode × List ℕ) × Sym2NatFinset ↦
      neighborsNotInCode (t.1.1, (t.1.2[t.1.2.length - 1]?).getD 0, t.1.2)) :=
    partrec_neighborsNotInCode.comp
      ((Computable.fst.comp Computable.fst).pair
        ((hlast.to_comp.comp (Computable.snd.comp Computable.fst)).pair
          (Computable.snd.comp Computable.fst)))
  have hmap : Primrec (fun q : ((NatGraphCode × List ℕ) × Sym2NatFinset) × List ℕ ↦
      Nat.pair (primEncode (q.1.1.1, q.1.2, q.2)) q.2.length) :=
    Primrec.encode.comp
      ((Primrec.encode.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).pair
        (Primrec.list_length.comp Primrec.snd))
  exact h1.bind (h2.map hmap.to_comp.to₂).to₂

private lemma primrec_pathExtract :
    Primrec (fun q : (NatGraphCode × Sym2NatFinset × List ℕ) × ℕ ↦
      primEncode (q.1.1, q.1.2.1, (q.1.2.2[q.2]?).getD 0)) :=
  Primrec.encode.comp ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
        (Primrec.const 0))))

/-- **Theorem 4.1, Part 1 (uniform code)**: there is a single oracle code
`e : TauCeti.Oracle.Single.Code` deciding `l ∈ NatExtensiblePaths G` uniformly in `c` with oracle
`(sepSetCode G).oracle` for every connected infinite highly computable graph `G`. -/
theorem exists_pathFromSepCode :
    ∃ e : TauCeti.Oracle.Single.Code,
      ∀ {G : SubNatSimpleGraph} {c : NatGraphCode},
        RealizesCode c G → G.toGraph.Connected → V(G.toGraph).Infinite →
        (∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite) →
        ∀ l : List ℕ,
          ∃ b : Bool,
            Code.eval (sepSetCode G).oracle e (encode (c, l)) = Part.some (if b then 1 else 0) ∧
            (b = true ↔ l ∈ NatExtensiblePaths G) := by
  classical
  obtain ⟨cSimple, hSimple⟩ := scode_of_partrec (partrec_boolToNat partrec_simplePathCode)
  obtain ⟨cPack, hPack⟩ := scode_of_partrec partrec_pathPack
  obtain ⟨cExtract, hExtract⟩ := scode_of_computable primrec_pathExtract.to_comp
  obtain ⟨cLoop, hLoop⟩ := scode_anyLoop_exists (Code.comp incidentPairCutCode cExtract)
  obtain ⟨cMain, hMain1, hMain0⟩ :=
    scode_cond_exists cSimple (Code.comp cLoop cPack) Code.zero
  refine ⟨cMain, fun {G c} hc hconn hinf hloc l ↦ ?_⟩
  let O := (sepSetCode G).oracle
  obtain ⟨bs, hbs_eq, hbs_iff⟩ := simplePathCode_eq hc l
  have hS_eval : Code.eval O cSimple (encode (c, l)) = Part.some (if bs then 1 else 0) := by
    rw [hSimple, hbs_eq, Part.map_some]
  cases bs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hS_eval
    refine ⟨false, by rw [hMain0 O _ hS_eval, Code.eval_zero]; rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro hl; obtain ⟨r, hne, hr⟩ := mem_natExtensiblePaths_iff.mp hl
    refine absurd (hbs_iff.mpr ⟨hne, ?_, fun v hv ↦ ?_, fun i hi ↦ ?_⟩) (by decide)
    · rw [List.nodup_iff_injective_getElem]
      exact fun i j hij ↦ Fin.ext (r.injective (Subtype.ext
        ((hr i.1 i.2).trans (hij.trans (hr j.1 j.2).symm))))
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; rw [← hr i hi]; exact (r.1 i).2
    · rw [← hr i (Nat.lt_of_succ_lt hi), ← hr (i + 1) hi]
      exact (G.inducedSimpleGraph_adj _ _).mp (r.adj i)
  | true =>
    simp only [↓reduceIte] at hS_eval
    obtain ⟨hne, hnd, hV, hadj⟩ := hbs_iff.mp rfl
    have hSV : (l.toFinset : Set ℕ) ⊆ G.verts := fun v hv ↦ hV v (List.mem_toFinset.mp hv)
    obtain ⟨E, hE_eq, hE_set⟩ := incidentEdgesOfFinsetCode_eq hc hSV
    have hlast_eq : (l[l.length - 1]?).getD 0 = l.getLast hne := by
      rw [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hne) zero_lt_one),
        Option.getD_some, List.getLast_eq_getElem]
    obtain ⟨U, hU_eq, _, hU_mem⟩ := neighborsNotInCode_eq hc (l.getLast hne) l
    have hSne : l.toFinset.Nonempty :=
      let ⟨v, hv⟩ := List.exists_mem_of_ne_nil l hne; ⟨v, List.mem_toFinset.mpr hv⟩
    have hSconn := connected_induce_of_path hne hadj
    have hE_list : (E : Set (Sym2 ℕ)) = {e ∈ E(G.toGraph) | ∃ u ∈ l, G.toGraph.Inc e u} := by
      rw [hE_set]; ext e; simp
    have hstep_ok : ∀ k < U.length,
        Code.eval O (Code.comp incidentPairCutCode cExtract) (Nat.pair (primEncode (c, E, U)) k) =
          Part.some (if (E, U[k]!) ∈ incidentPairSet G then 1 else 0) := fun k hk ↦ by
      have hpair : Nat.pair (primEncode (c, E, U)) k = primEncode ((c, E, U), k) := rfl
      have hget : (U[k]?).getD 0 = U[k] := by rw [List.getElem?_eq_getElem hk, Option.getD_some]
      have hget! : U[k]! = U[k] := by simp [hk]
      have hu := (hU_mem U[k]).mp (List.getElem_mem hk)
      obtain ⟨bi, hbi_eq, hbi_iff⟩ :=
        exists_incidentPairCutCode.choose_spec hc hconn hinf hloc hSne hSV hSconn hE_set
          (G.mem_of_adj hu.1).2 (by simp [hu.2])
          ⟨l.getLast hne, List.mem_toFinset.mpr (List.getLast_mem hne), hu.1⟩
      rw [Code.eval_comp, hpair, hExtract, pbind_some, hget, hget!, incidentPairCutCode, hbi_eq]
      cases bi with
      | false =>
        have hnm : (E, U[k]) ∉ incidentPairSet G := mt hbi_iff.mpr (by decide)
        simp [hnm]
      | true => simp [hbi_iff.mp rfl]
    obtain ⟨b, hb_eq, hb_iff⟩ := hLoop O (primEncode (c, E, U)) U.length fun k hk ↦
      ⟨decide ((E, U[k]!) ∈ incidentPairSet G), by
        rw [hstep_ok k hk]; by_cases h : (E, U[k]!) ∈ incidentPairSet G <;> simp⟩
    refine ⟨b, ?_, ?_⟩
    · rw [hMain1 O _ hS_eval, Code.eval_comp, hPack, hE_eq, Part.bind_some, hlast_eq, hU_eq,
        Part.map_some, pbind_some, hb_eq]
    · rw [hb_iff, mem_natExtensiblePaths_iff_exists_neighbor_infinite_comp hloc hne hnd hV hadj
        hE_list]
      constructor
      · rintro ⟨k, hk, hk1⟩
        rw [hstep_ok k hk, Part.some_inj] at hk1
        have hmem : (E, U[k]!) ∈ incidentPairSet G := by
          by_contra hno; simp only [hno, ↓reduceIte] at hk1; exact absurd hk1 (by decide)
        rw [show U[k]! = U[k] by simp [hk]] at hmem
        have hu := (hU_mem U[k]).mp (List.getElem_mem hk)
        exact ⟨U[k], (G.mem_of_adj hu.1).2, hu.2, hu.1, (mem_incidentPairSet_iff.mp hmem).2.2⟩
      · rintro ⟨u, huG, hu_not, hadj_last, hu_del, hinfC⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hU_mem u).mpr ⟨hadj_last, hu_not⟩)
        have hEsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) :=
          fun e he ↦ by rw [hE_set] at he; exact he.1
        have hl := G.toGraph_isLink.mpr ⟨hV _ (List.getLast_mem hne), huG, hadj_last, rfl⟩
        have hmem : (E, U[k]!) ∈ incidentPairSet G := by
          rw [show U[k]! = U[k] by simp [hk], mem_incidentPairSet_iff]
          exact ⟨hEsub, mem_incidentVerts_iff.mpr ⟨s(l.getLast hne, U[k]),
            ⟨by rw [hE_list]; exact ⟨hl.edge_mem, _, List.getLast_mem hne, hl.inc_left⟩,
              hl.edge_mem⟩, hl.inc_right⟩, hu_del, hinfC⟩
        exact ⟨k, hk, by rw [hstep_ok k hk]; simp only [hmem, ↓reduceIte]⟩

/-- Single oracle code deciding `NatExtensiblePaths G` uniformly from `(sepSetCode G).oracle`. -/
noncomputable def pathFromSepCode : TauCeti.Oracle.Single.Code :=
  exists_pathFromSepCode.choose

/-- Uniform oracle algorithm for Theorem 4.1 (`Path(G) ≤ᵀ sep(G)`). -/
noncomputable def pathAlgo (O : ℕ →. ℕ) (p : NatGraphCode × List ℕ) : Part Bool :=
  (Code.eval O pathFromSepCode (encode p)).map fun y ↦ decide (y = 1)

theorem recursiveIn_pathAlgo (O : ℕ →. ℕ) : RecursiveIn {O} (pathAlgo O) :=
  recursiveIn_eval_bool O pathFromSepCode

theorem pathAlgo_eq {G : SubNatSimpleGraph} {c : NatGraphCode}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite)
    (hloc : ∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite) (l : List ℕ)
    [Decidable (l ∈ NatExtensiblePaths G)] :
    pathAlgo (sepSetCode G).oracle (c, l) = Part.some (decide (l ∈ NatExtensiblePaths G)) := by
  obtain ⟨b, hb_eq, hb_iff⟩ := exists_pathFromSepCode.choose_spec hc hconn hinf hloc l
  rw [pathAlgo, pathFromSepCode, hb_eq, Part.map_some, Part.some_inj]
  cases b with
  | false => exact (decide_eq_false (mt hb_iff.mpr (by decide))).symm
  | true => exact (decide_eq_true (hb_iff.mp rfl)).symm

theorem turingReducible_path_sep {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite) :
    (pathCodeSet G).oracle ≤ᵀ (sepSetCode G).oracle := by
  classical
  have hloc := ((isHighlyComputable_def G).mp hG).2.1
  obtain ⟨c₀, hc₀⟩ := hG.exists_realizesCode
  have hdec : ComputableIn {(sepSetCode G).oracle}
      (fun l : List ℕ ↦ decide (l ∈ NatExtensiblePaths G)) :=
    (recursiveIn_bind ((Computable.const c₀).pair Computable.id).computableIn.recursiveIn
      (recursiveIn_pathAlgo (sepSetCode G).oracle)).of_eq fun l ↦
      (Part.bind_some (c₀, l) (pathAlgo (sepSetCode G).oracle)).trans
        (pathAlgo_eq hc₀ hconn hinf hloc l)
  have hraw := turingReducible_encodable_of_computableIn_bool hdec
    (p := (· ∈ NatExtensiblePaths G)) (fun _ ↦ decide_eq_true_iff)
  rwa [← pathCodeSet_def] at hraw

private lemma exists_edge_split_of_not_reachable {G : SubNatSimpleGraph} {E : Set (Sym2 ℕ)}
    {x y : G.verts} (p : G.inducedSimpleGraph.Walk x y) (hp : p.IsPath)
    (hnot : ¬ (G.toGraph.deleteEdges E).Reachable x.1 y.1) :
    ∃ (e : Sym2 ℕ) (a b : ℕ), e ∈ E ∧ G.toGraph.IsLink e a b ∧
      e ∈ (p.edges.map fun s ↦ s.map Subtype.val) ∧
      (G.toGraph.deleteEdges {e}).Reachable x.1 a ∧
      (G.toGraph.deleteEdges {e}).Reachable b y.1 := by
  induction p with
  | @nil x => exact absurd (Graph.Reachable.refl (mem_delVerts.mpr x.2)) hnot
  | @cons x w y hadj q ih =>
    have hnd := hp.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hlink_xw : G.toGraph.IsLink s(x.1, w.1) x.1 w.1 :=
      G.toGraph_isLink.mpr ⟨x.2, w.2, (G.inducedSimpleGraph_adj x w).mp hadj, rfl⟩
    have hnot_q : ∀ {a' b' : G.verts}, s(a', b') ∈ q.edges → s(a'.1, b'.1) ≠ s(x.1, w.1) := by
      intro a' b' hm heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact hnd.1 (Subtype.ext ha ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges q hm)
      · exact hnd.1 (Subtype.ext hb ▸ SimpleGraph.Walk.snd_mem_support_of_mem_edges q hm)
    by_cases hxwE : s(x.1, w.1) ∈ E
    · have hwalk : ∀ {u v : G.verts} (r : G.inducedSimpleGraph.Walk u v),
          (∀ s ∈ r.edges, s.map Subtype.val ≠ s(x.1, w.1)) →
          (G.toGraph.deleteEdges {s(x.1, w.1)}).Reachable u.1 v.1 := by
        intro u v r; induction r with
        | @nil u => intro _; exact Graph.Reachable.refl (mem_delVerts.mpr u.2)
        | @cons u' z' v' h' r' ihr =>
          intro hne
          exact (((Graph.deleteEdges_isLink ..).mpr ⟨G.toGraph_isLink.mpr
            ⟨u'.2, z'.2, (G.inducedSimpleGraph_adj u' z').mp h', rfl⟩,
            hne s(u', z') (by simp)⟩).reachable).trans (ihr fun s hs ↦ hne s (by simp [hs]))
      refine ⟨s(x.1, w.1), x.1, w.1, hxwE, hlink_xw, by simp,
        Graph.Reachable.refl (mem_delVerts.mpr x.2), hwalk q fun s hs ↦ ?_⟩
      induction s using Sym2.ind with | _ a' b' => exact hnot_q hs
    · have hxw_del := ((Graph.deleteEdges_isLink ..).mpr ⟨hlink_xw, hxwE⟩).reachable
      obtain ⟨e, a, b, heE, hle, he_in, hra, hrb⟩ := ih hp.of_cons fun hr ↦ hnot (hxw_del.trans hr)
      have hne_e : s(x.1, w.1) ≠ e := by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he_in
        induction s using Sym2.ind with | _ a' b' => exact (hnot_q hs).symm
      exact ⟨e, a, b, heE, hle, List.mem_cons_of_mem _ he_in,
        ((Graph.deleteEdges_isLink ..).mpr ⟨hlink_xw, hne_e⟩).reachable.trans hra, hrb⟩

/-- **Tree separation criterion (Theorem 4.1, Part 2)**: for a locally finite tree `G`, a finite
edge set `E` belongs to `G.sep` iff `E ⊆ E(G.toGraph)` and some edge `e = s(a, b) ∈ E` has both
oriented 2-vertex paths `[a, b]` and `[b, a]` in `NatExtensiblePaths G`. -/
theorem mem_sep_iff_exists_edge_extensible_of_isTree {G : SubNatSimpleGraph}
    (hTree : G.toGraph.IsTree) (hloc : ∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite)
    (E : Sym2NatFinset) :
    (E : Set (Sym2 ℕ)) ∈ G.sep ↔
      (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) ∧
      ∃ e ∈ E,
        [(sym2NatEquiv e).1, (sym2NatEquiv e).1 + (sym2NatEquiv e).2] ∈ NatExtensiblePaths G ∧
        [(sym2NatEquiv e).1 + (sym2NatEquiv e).2, (sym2NatEquiv e).1] ∈ NatExtensiblePaths G := by
  obtain ⟨hconn, hforest⟩ := (Graph.isTree_def G.toGraph).mp hTree
  constructor
  · intro hsep
    rw [G.sep_def, Graph.mem_sepSet_iff, Graph.infCompCount_def] at hsep
    obtain ⟨hEsub, _, h2le⟩ := hsep; refine ⟨hEsub, ?_⟩
    have _ : Nontrivial {C : (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).ConnectedComponent //
        E(C.1).Infinite} :=
      not_subsingleton_iff_nontrivial.mp fun _ ↦ absurd (h2le.trans ENat.card_le_one) (by decide)
    obtain ⟨D₁, D₂, hD12⟩ := exists_pair_ne
      {C : (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).ConnectedComponent // E(C.1).Infinite}
    obtain ⟨u₁, hu₁⟩ := D₁.1.2.nonempty; obtain ⟨u₂, hu₂⟩ := D₂.1.2.nonempty
    have hu₁G : u₁ ∈ G.verts := mem_delVerts.mp (D₁.1.2.le.vertexSet_mono hu₁)
    have hu₂G : u₂ ∈ G.verts := mem_delVerts.mp (D₂.1.2.le.vertexSet_mono hu₂)
    have hnotR : ¬ (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).Reachable u₁ u₂ := fun hr ↦
      hD12 (Subtype.ext (Graph.ConnectedComponent.eq_of_mem_of_mem (by
        rw [D₁.1.eq_connectedComponentOf hu₁]
        exact ((G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).mem_vertexSet_connectedComponentOf_iff
          _).mpr hr) hu₂))
    have hGreach : G.inducedSimpleGraph.Reachable ⟨u₁, hu₁G⟩ ⟨u₂, hu₂G⟩ := by
      obtain ⟨p⟩ := delSG_reachable_iff (G := G) (E := ∅)
        (u := ⟨u₁, mem_delVerts.mpr hu₁G⟩) (v := ⟨u₂, mem_delVerts.mpr hu₂G⟩).mpr
        (by simpa using hconn.reachable (G.vertexSet_toGraph ▸ hu₁G) (G.vertexSet_toGraph ▸ hu₂G))
      have hlift : ∀ {x y : DelV G ∅}, (delSG G ∅).Walk x y →
          G.inducedSimpleGraph.Reachable ⟨x.1, mem_delVerts.mp x.2⟩ ⟨y.1, mem_delVerts.mp y.2⟩ := by
        intro x y q; induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x z y hq _ ih =>
          exact (SimpleGraph.Adj.reachable ((G.inducedSimpleGraph_adj _ _).mpr
            (delSG_adj.mp hq).1)).trans ih
      exact hlift p
    obtain ⟨p, hp⟩ := hGreach.exists_isPath
    obtain ⟨e, a, b, heE, hle, _, hra, hrb⟩ := exists_edge_split_of_not_reachable p hp hnotR
    have hnot_ab := (hforest.isBridge hle.edge_mem).not_reachable_deleteEdges hle
    have ha_del : a ∈ DelV G {e} := mem_delVerts.mpr (G.vertexSet_toGraph ▸ hle.left_mem)
    have hb_del : b ∈ DelV G {e} := mem_delVerts.mpr (G.vertexSet_toGraph ▸ hle.right_mem)
    have hle_e : G.toGraph.deleteEdges (E : Set (Sym2 ℕ)) ≤ G.toGraph.deleteEdges {e} :=
      ⟨fun _ h ↦ h, fun _ _ _ hl ↦ (Graph.deleteEdges_isLink ..).mpr
        ⟨((Graph.deleteEdges_isLink ..).mp hl).1,
          fun h ↦ ((Graph.deleteEdges_isLink ..).mp hl).2 (h ▸ heE)⟩⟩
    have hInfComp : ∀ (D : {C : (G.toGraph.deleteEdges (E : Set (Sym2 ℕ))).ConnectedComponent //
        E(C.1).Infinite}) {u z : ℕ} (hu : u ∈ V(D.1.1)) (hz : z ∈ DelV G {e}),
        (G.toGraph.deleteEdges {e}).Reachable z u →
        E(((G.toGraph.deleteEdges {e}).connectedComponentOf z hz).1).Infinite := by
      intro D u z hu hz hzu
      exact D.2.mono fun f hf ↦ by
        obtain ⟨x, y, hlf⟩ := D.1.1.exists_isLink_of_mem_edgeSet hf
        have hlf' := Graph.IsLink.mono (D.1.2.le.trans hle_e) hlf
        have hzx := hzu.trans (Graph.Reachable.mono (D.1.2.le.trans hle_e)
          (D.1.2.connected.reachable hu hlf.left_mem))
        exact mem_edgeSet_connectedComponent_of_isLink hlf'
          (((G.toGraph.deleteEdges {e}).mem_vertexSet_connectedComponentOf_iff hz).mpr hzx)
          (((G.toGraph.deleteEdges {e}).mem_vertexSet_connectedComponentOf_iff hz).mpr
            (hzx.trans hlf'.reachable))
    have hmk : ∀ {x y : ℕ} (hx : x ∈ DelV G {e}) (hy : y ∈ DelV G {e}),
        G.graph.Adj x y → ¬ (G.toGraph.deleteEdges {e}).Reachable x y →
        E(((G.toGraph.deleteEdges {e}).connectedComponentOf y hy).1).Infinite →
        [x, y] ∈ NatExtensiblePaths G := by
      intro x y hx hy hadj_xy hnr hinfy
      obtain ⟨ρ, hρ0, hρC⟩ := exists_ray_starting_at_of_infinite_component hloc hy hinfy
      have hx_not : ∀ n, (ρ.1 n).1 ≠ x := fun n heq ↦
        hnr (heq ▸ ((G.toGraph.deleteEdges {e}).mem_vertexSet_connectedComponentOf_iff hy).mp
          (hρC n)).symm
      let rf : ℕ → G.verts := fun n ↦ match n with
        | 0 => ⟨x, mem_delVerts.mp hx⟩
        | k + 1 => ⟨(ρ.1 k).1, mem_delVerts.mp (ρ.1 k).2⟩
      refine mem_natExtensiblePaths_iff.mpr ⟨⟨rf, fun m n hmn ↦ ?_, fun n ↦ ?_⟩,
        List.cons_ne_nil _ _, fun i hi ↦ ?_⟩
      · cases m <;> cases n
        · rfl
        · exact absurd (congrArg (Subtype.val : G.verts → ℕ) hmn).symm (hx_not _)
        · exact absurd (congrArg (Subtype.val : G.verts → ℕ) hmn) (hx_not _)
        · exact congrArg Nat.succ (ρ.injective (Subtype.ext (congrArg (Subtype.val : G.verts →
          ℕ) hmn)))
      · cases n with
        | zero => rw [G.inducedSimpleGraph_adj]; dsimp only [rf]; rw [hρ0]; exact hadj_xy
        | succ k => rw [G.inducedSimpleGraph_adj]; exact (delSG_adj.mp (ρ.adj k)).1
      · rcases i with _ | _ | i <;> first | rfl | exact hρ0 | simp at hi
    obtain ⟨_, _, hadj_ab, he_ab⟩ := G.toGraph_isLink.mp hle
    have hab_ext := hmk ha_del hb_del hadj_ab hnot_ab (hInfComp D₂ hu₂ hb_del hrb)
    have hba_ext := hmk hb_del ha_del hadj_ab.symm (fun hr ↦ hnot_ab hr.symm)
      (hInfComp D₁ hu₁ ha_del hra.symm)
    refine ⟨e, Finset.mem_coe.mp heE, ?_⟩
    rcases Sym2.eq_iff.mp ((sym2NatEquiv_eta e).trans he_ab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]; exact ⟨hab_ext, hba_ext⟩
    · rw [h2, h1]; exact ⟨hba_ext, hab_ext⟩
  · rintro ⟨hEsub, e, heE, hab, hba⟩
    let a := (sym2NatEquiv e).1; let b := a + (sym2NatEquiv e).2
    have he_eq : s(a, b) = e := sym2NatEquiv_eta e
    have heG : e ∈ E(G.toGraph) := hEsub heE
    have hadj : G.graph.Adj a b := by
      rw [← he_eq, G.edgeSet_toGraph, SimpleGraph.mem_edgeSet] at heG; exact heG
    have hnot_ab := (hforest.isBridge heG).not_reachable_deleteEdges
      (G.toGraph_isLink.mpr ⟨(G.mem_of_adj hadj).1, (G.mem_of_adj hadj).2, hadj, he_eq.symm⟩)
    obtain ⟨r₁, _, hr₁⟩ := mem_natExtensiblePaths_iff.mp hab
    obtain ⟨r₂, _, hr₂⟩ := mem_natExtensiblePaths_iff.mp hba
    have hr₁0 : (r₁.1 0).1 = a := hr₁ 0 (by simp); have hr₁1 : (r₁.1 1).1 = b := hr₁ 1 (by simp)
    have hr₂0 : (r₂.1 0).1 = b := hr₂ 0 (by simp); have hr₂1 : (r₂.1 1).1 = a := hr₂ 1 (by simp)
    have hinf2 : 2 ≤ G.toGraph.infCompCount {e} := by
      refine two_le_infCompCount_of_rays (fun n ↦ (r₁.1 (n + 1)).1) (fun n ↦ (r₂.1 (n + 1)).1)
        (fun m n h ↦ by have := r₁.injective (Subtype.ext h); omega)
        (fun m n h ↦ by have := r₂.injective (Subtype.ext h); omega)
        (fun n ↦ (r₁.1 (n + 1)).2) (fun n ↦ (r₂.1 (n + 1)).2)
        (fun n ↦ ⟨(G.inducedSimpleGraph_adj _ _).mp (r₁.adj (n + 1)), fun hm ↦ ?_⟩)
        (fun n ↦ ⟨(G.inducedSimpleGraph_adj _ _).mp (r₂.adj (n + 1)), fun hm ↦ ?_⟩)
        (by rw [hr₁1, hr₂1]; exact fun hr ↦ hnot_ab hr.symm)
      · rw [Set.mem_singleton_iff, ← he_eq, Sym2.eq_iff] at hm
        rcases hm with ⟨h1, _⟩ | ⟨_, h1⟩ <;>
          (have := r₁.injective (Subtype.ext (h1.trans hr₁0.symm)); omega)
      · rw [Set.mem_singleton_iff, ← he_eq, Sym2.eq_iff] at hm
        rcases hm with ⟨_, h1⟩ | ⟨h1, _⟩ <;>
          (have := r₂.injective (Subtype.ext (h1.trans hr₂0.symm)); omega)
    rw [G.sep_def]
    exact sepSet_mono_subset hEsub E.finite_toSet (Set.singleton_subset_iff.mpr heE)
      (Graph.mem_sepSet_iff.mpr ⟨Set.singleton_subset_iff.mpr heG, Set.finite_singleton e, hinf2⟩)

private lemma primrec_sepPack :
    Primrec (fun p : NatGraphCode × Sym2NatFinset ↦
      Nat.pair (primEncode (finsetToList p.2)) (finsetToList p.2).length) :=
  Primrec.encode.comp
    ((Primrec.encode.comp (primrec_finsetToList.comp Primrec.snd)).pair
      (Primrec.list_length.comp (primrec_finsetToList.comp Primrec.snd)))

private lemma primrec_sepGetEdge :
    Primrec (fun q : List (Sym2 ℕ) × ℕ ↦ (q.1[q.2]?).getD s(0, 0)) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const s(0, 0))

private lemma primrec_sepEncAB :
    Primrec (fun q : List (Sym2 ℕ) × ℕ ↦
      encode [(sym2NatEquiv ((q.1[q.2]?).getD s(0, 0))).1,
        (sym2NatEquiv ((q.1[q.2]?).getD s(0, 0))).1 +
          (sym2NatEquiv ((q.1[q.2]?).getD s(0, 0))).2]) := by
  have ha := Primrec.fst.comp (primrec_sym2NatEquiv.comp primrec_sepGetEdge)
  have hb := Primrec.nat_add.comp ha
    (Primrec.snd.comp (primrec_sym2NatEquiv.comp primrec_sepGetEdge))
  exact Primrec.encode.comp
    (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (Primrec.const [])))

private lemma primrec_sepEncBA :
    Primrec (fun q : List (Sym2 ℕ) × ℕ ↦
      encode [(sym2NatEquiv ((q.1[q.2]?).getD s(0, 0))).1 +
        (sym2NatEquiv ((q.1[q.2]?).getD s(0, 0))).2,
        (sym2NatEquiv ((q.1[q.2]?).getD s(0, 0))).1]) := by
  have ha := Primrec.fst.comp (primrec_sym2NatEquiv.comp primrec_sepGetEdge)
  have hb := Primrec.nat_add.comp ha
    (Primrec.snd.comp (primrec_sym2NatEquiv.comp primrec_sepGetEdge))
  exact Primrec.encode.comp
    (Primrec.list_cons.comp hb (Primrec.list_cons.comp ha (Primrec.const [])))

/-- **Theorem 4.1, Part 2 (uniform code for trees)**: there is a single oracle code
`e : TauCeti.Oracle.Single.Code` deciding `(E : Set (Sym2 ℕ)) ∈ G.sep` uniformly in `c` with oracle
`(pathCodeSet G).oracle` for every highly computable tree `G`. -/
theorem exists_sepFromPathCode :
    ∃ e : TauCeti.Oracle.Single.Code,
      ∀ {G : SubNatSimpleGraph} {c : NatGraphCode},
        RealizesCode c G → G.toGraph.IsTree →
        (∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite) →
        ∀ E : Sym2NatFinset,
          ∃ b : Bool,
            Code.eval (pathCodeSet G).oracle e (primEncode (c, E)) =
              Part.some (if b then 1 else 0) ∧
            (b = true ↔ (E : Set (Sym2 ℕ)) ∈ G.sep) := by
  classical
  obtain ⟨cSub, hSub⟩ := scode_of_partrec (partrec_boolToNat partrec_edgeSubsetGraphCode)
  obtain ⟨cPack, hPack⟩ := scode_of_computable primrec_sepPack.to_comp
  obtain ⟨cEncAB, hEncAB⟩ := scode_of_computable primrec_sepEncAB.to_comp
  obtain ⟨cEncBA, hEncBA⟩ := scode_of_computable primrec_sepEncBA.to_comp
  obtain ⟨cStep, hStep1, hStep0⟩ := scode_cond_exists
    (Code.comp Code.oracle cEncAB) (Code.comp Code.oracle cEncBA) Code.zero
  obtain ⟨cLoop, hLoop⟩ := scode_anyLoop_exists cStep
  obtain ⟨cMain, hMain1, hMain0⟩ := scode_cond_exists cSub (Code.comp cLoop cPack) Code.zero
  refine ⟨cMain, fun {G c} hc hTree hloc E ↦ ?_⟩
  let O := (pathCodeSet G).oracle
  have hO_path : ∀ l : List ℕ,
      O (encode l) = Part.some (if l ∈ NatExtensiblePaths G then 1 else 0) := fun l ↦ by
    dsimp only [O]; rw [Set.oracle_apply, Part.some_inj]
    by_cases hm : l ∈ NatExtensiblePaths G
    · rw [Set.indicator_of_mem (mem_pathCodeSet_iff.mpr ⟨l, rfl, hm⟩)]; simp [hm]
    · have hnm : encode l ∉ pathCodeSet G := fun h ↦ by
        obtain ⟨l', hl', hmem⟩ := mem_pathCodeSet_iff.mp h; exact hm (encode_injective hl' ▸ hmem)
      rw [Set.indicator_of_notMem hnm]; simp [hm]
  have hSub_eval : Code.eval O cSub (primEncode (c, E)) =
      Part.some (if (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) then 1 else 0) := by
    rw [hSub, edgeSubsetGraphCode_eq hc E, Part.map_some]
    by_cases h : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) <;> simp
  by_cases hEsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph)
  · simp only [hEsub, ↓reduceIte] at hSub_eval
    let eL := finsetToList E
    have hstep_ok : ∀ k < eL.length, Code.eval O cStep (Nat.pair (primEncode eL) k) =
        Part.some (let e := eL[k]!
          if [(sym2NatEquiv e).1, (sym2NatEquiv e).1 + (sym2NatEquiv e).2] ∈
              NatExtensiblePaths G ∧
             [(sym2NatEquiv e).1 + (sym2NatEquiv e).2, (sym2NatEquiv e).1] ∈
              NatExtensiblePaths G then 1 else 0) := fun k hk ↦ by
      have hpair : Nat.pair (primEncode eL) k = primEncode (eL, k) := rfl
      have hget : (eL[k]?).getD s(0, 0) = eL[k] := by
        rw [List.getElem?_eq_getElem hk, Option.getD_some]
      rw [show eL[k]! = eL[k] by simp [hk]]
      have hq1 : Code.eval O (Code.comp Code.oracle cEncAB) (Nat.pair (primEncode eL) k) =
          Part.some (if [(sym2NatEquiv eL[k]).1,
            (sym2NatEquiv eL[k]).1 + (sym2NatEquiv eL[k]).2] ∈ NatExtensiblePaths G
            then 1 else 0) := by
        rw [Code.eval_comp, hpair, hEncAB, hget, pbind_some, Code.eval_oracle, hO_path]
      have hq2 : Code.eval O (Code.comp Code.oracle cEncBA) (Nat.pair (primEncode eL) k) =
          Part.some (if [(sym2NatEquiv eL[k]).1 + (sym2NatEquiv eL[k]).2,
            (sym2NatEquiv eL[k]).1] ∈ NatExtensiblePaths G then 1 else 0) := by
        rw [Code.eval_comp, hpair, hEncBA, hget, pbind_some, Code.eval_oracle, hO_path]
      by_cases h1 : [(sym2NatEquiv eL[k]).1,
          (sym2NatEquiv eL[k]).1 + (sym2NatEquiv eL[k]).2] ∈ NatExtensiblePaths G
      · simp only [h1, ↓reduceIte] at hq1; rw [hStep1 O _ hq1, hq2]
        by_cases h2 : [(sym2NatEquiv eL[k]).1 + (sym2NatEquiv eL[k]).2,
            (sym2NatEquiv eL[k]).1] ∈ NatExtensiblePaths G <;> simp [h1, h2]
      · simp only [h1, ↓reduceIte] at hq1; rw [hStep0 O _ hq1, Code.eval_zero]; simp [h1]
    obtain ⟨b, hb_eq, hb_iff⟩ := hLoop O (primEncode eL) eL.length fun k hk ↦ by
      refine ⟨decide ([(sym2NatEquiv eL[k]!).1,
          (sym2NatEquiv eL[k]!).1 + (sym2NatEquiv eL[k]!).2] ∈ NatExtensiblePaths G ∧
        [(sym2NatEquiv eL[k]!).1 + (sym2NatEquiv eL[k]!).2,
          (sym2NatEquiv eL[k]!).1] ∈ NatExtensiblePaths G), ?_⟩
      rw [hstep_ok k hk]; split_ifs <;> simp_all
    refine ⟨b, ?_, ?_⟩
    · rw [hMain1 O _ hSub_eval, Code.eval_comp, hPack, pbind_some, hb_eq]
    · rw [hb_iff, mem_sep_iff_exists_edge_extensible_of_isTree hTree hloc E]
      constructor
      · rintro ⟨k, hk, hk1⟩
        rw [hstep_ok k hk, show eL[k]! = eL[k] by simp [hk], Part.some_inj] at hk1
        refine ⟨hEsub, eL[k], mem_finsetToList.mp (List.getElem_mem hk), ?_⟩
        by_contra hno; simp only [hno, ↓reduceIte] at hk1; exact absurd hk1 (by decide)
      · rintro ⟨_, e, heE, hboth⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (mem_finsetToList.mpr heE)
        have hk' : k < eL.length := hk
        exact ⟨k, hk', by
          rw [hstep_ok k hk', show eL[k]! = eL[k] by simp [hk']]
          simp only [eL, hboth, and_self, ↓reduceIte]⟩
  · simp only [hEsub, ↓reduceIte] at hSub_eval
    refine ⟨false, by rw [hMain0 O _ hSub_eval, Code.eval_zero]; rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro hsep; rw [G.sep_def, Graph.mem_sepSet_iff] at hsep; exact hEsub hsep.1

/-- Single oracle code deciding `G.sep` uniformly from `(pathCodeSet G).oracle` on trees. -/
noncomputable def sepFromPathCode : TauCeti.Oracle.Single.Code :=
  exists_sepFromPathCode.choose

/-- Uniform oracle algorithm for Theorem 4.1 (`sep(G) ≤ᵀ Path(G)` on trees). -/
noncomputable def sepFromPathAlgo (O : ℕ →. ℕ) (p : NatGraphCode × Sym2NatFinset) : Part Bool :=
  (Code.eval O sepFromPathCode (primEncode p)).map fun y ↦ decide (y = 1)

theorem recursiveIn_sepFromPathAlgo (O : ℕ →. ℕ) : RecursiveIn {O} (sepFromPathAlgo O) :=
  recursiveIn_eval_bool O sepFromPathCode

theorem sepFromPathAlgo_eq {G : SubNatSimpleGraph} {c : NatGraphCode}
    (hc : RealizesCode c G) (hTree : G.toGraph.IsTree)
    (hloc : ∀ w ∈ V(G.toGraph), (G.toGraph.incidenceSet w).Finite) (E : Sym2NatFinset)
    [Decidable ((E : Set (Sym2 ℕ)) ∈ G.sep)] :
    sepFromPathAlgo (pathCodeSet G).oracle (c, E) =
      Part.some (decide ((E : Set (Sym2 ℕ)) ∈ G.sep)) := by
  obtain ⟨b, hb_eq, hb_iff⟩ := exists_sepFromPathCode.choose_spec hc hTree hloc E
  rw [sepFromPathAlgo, sepFromPathCode, hb_eq, Part.map_some, Part.some_inj]
  cases b with
  | false => exact (decide_eq_false (mt hb_iff.mpr (by decide))).symm
  | true => exact (decide_eq_true (hb_iff.mp rfl)).symm

theorem turingReducible_sep_path_of_isTree {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hTree : G.toGraph.IsTree) :
    (sepSetCode G).oracle ≤ᵀ (pathCodeSet G).oracle := by
  classical
  have hloc := ((isHighlyComputable_def G).mp hG).2.1
  obtain ⟨c₀, hc₀⟩ := hG.exists_realizesCode
  have hdec : ComputableIn {(pathCodeSet G).oracle}
      (fun E : Sym2NatFinset ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sep)) :=
    (recursiveIn_bind ((Computable.const c₀).pair Computable.id).computableIn.recursiveIn
      (recursiveIn_sepFromPathAlgo (pathCodeSet G).oracle)).of_eq fun E ↦
      (Part.bind_some (c₀, E) (sepFromPathAlgo (pathCodeSet G).oracle)).trans
        (sepFromPathAlgo_eq hc₀ hTree hloc E)
  have hraw := @turingReducible_encodable_of_computableIn_bool Sym2NatFinset
    (Primcodable.ofDenumerable Sym2NatFinset) (fun E ↦ (E : Set (Sym2 ℕ)) ∈ G.sep)
    (fun E ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sep)) (pathCodeSet G) hdec
    (fun _ ↦ decide_eq_true_iff)
  rwa [show {n : ℕ | ∃ x : Sym2NatFinset, encodeSym2Finset x = n ∧ (x : Set (Sym2 ℕ)) ∈ G.sep} =
    sepSetCode G by rw [sepSetCode_def]] at hraw

/-- **Theorem 4.1** (`\label{thm:sep-vs-path}`, `main.tex`
L629–634): for every highly computable connected infinite graph `G`, `Path(G) ≤ᵀ sep(G)` uniformly
in a code `c` for `G`; if moreover `G.toGraph.IsTree`, then `sep(G) ≡ᵀ Path(G)` uniformly in `c`.
-/
theorem theorem_4_1 {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite) :
    ((∀ O : ℕ →. ℕ, RecursiveIn {O} (pathAlgo O)) ∧
      (∀ c : NatGraphCode, RealizesCode c G → ∀ l : List ℕ,
        ∃ b : Bool,
          Code.eval (sepSetCode G).oracle pathFromSepCode (encode (c, l)) =
            Part.some (if b then 1 else 0) ∧
          (b = true ↔ l ∈ NatExtensiblePaths G)) ∧
      (pathCodeSet G).oracle ≤ᵀ (sepSetCode G).oracle) ∧
    (G.toGraph.IsTree →
      (∀ O : ℕ →. ℕ, RecursiveIn {O} (sepFromPathAlgo O)) ∧
      (∀ c : NatGraphCode, RealizesCode c G → ∀ E : Sym2NatFinset,
        ∃ b : Bool,
          Code.eval (pathCodeSet G).oracle sepFromPathCode (primEncode (c, E)) =
            Part.some (if b then 1 else 0) ∧
          (b = true ↔ (E : Set (Sym2 ℕ)) ∈ G.sep)) ∧
      (sepSetCode G).oracle ≤ᵀ (pathCodeSet G).oracle ∧
      TuringEquivalent (sepSetCode G).oracle (pathCodeSet G).oracle) := by
  have hloc := ((isHighlyComputable_def G).mp hG).2.1
  refine ⟨⟨recursiveIn_pathAlgo, fun c hc l ↦
      exists_pathFromSepCode.choose_spec hc hconn hinf hloc l,
      turingReducible_path_sep hG hconn hinf⟩, fun hTree ↦ ?_⟩
  have h1 := turingReducible_sep_path_of_isTree hG hTree
  have h2 := turingReducible_path_sep hG hconn hinf
  exact ⟨recursiveIn_sepFromPathAlgo, fun c hc E ↦
    exists_sepFromPathCode.choose_spec hc hTree hloc E, h1, ⟨h1, h2⟩⟩

theorem theorem_4_1_graph_isTree {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hTree : G.graph.IsTree) :
    (sepSetCode G).oracle ≤ᵀ (pathCodeSet G).oracle ∧
    TuringEquivalent (sepSetCode G).oracle (pathCodeSet G).oracle := by
  have hVuniv : G.verts = Set.univ := by
    ext u; simp only [Set.mem_univ, iff_true]
    obtain ⟨p⟩ := hTree.1 u (u + 1)
    cases p with
    | cons hadj _ => exact (G.mem_of_adj hadj).1
  have hIso : G.inducedSimpleGraph ≃g G.graph :=
    { toFun := Subtype.val, invFun := fun u ↦ ⟨u, hVuniv ▸ Set.mem_univ u⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_rel_iff' := fun {a b} ↦ (G.inducedSimpleGraph_adj a b).symm }
  have hG_toTree : G.toGraph.IsTree := graph_isTree_of_induced_isTree
    ⟨(SimpleGraph.Iso.connected_iff hIso).mpr hTree.1,
      fun _ c hc ↦ hTree.2 (c.map hIso.toHom) (hc.map hIso.injective)⟩
  exact ((theorem_4_1 hG ((Graph.isTree_def G.toGraph).mp hG_toTree).1
    (by rw [G.vertexSet_toGraph, hVuniv]; exact Set.infinite_univ)).2 hG_toTree).2.2

end Theorem41

/-! ### 4. Theorem 4.2 (Decidability of `Path(G)` and Computable Rays for Finite Ends) -/

section Theorem42

theorem computablePred_pathCodeSet_of_finite_ends {G : SubNatSimpleGraph}
    (hG : IsHighlyComputable G) (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite)
    (hends : G.ends < ⊤) :
    ComputablePred (· ∈ pathCodeSet G) := by
  classical
  have hfSep : Computable (fun E : Sym2NatFinset ↦ decide ((E : Set (Sym2 ℕ)) ∈ G.sep)) :=
    computablePred_iff_computable_decide.mp (computablePred_sep_of_finite_ends hG hconn hends)
  have hSepCode : ComputablePred (· ∈ sepSetCode G) := by
    rw [computablePred_iff_computable_decide]
    refine (hfSep.comp (Computable.ofNat Sym2NatFinset)).of_eq fun n ↦ ?_
    simp only [decide_eq_decide]
    rw [← encode_mem_sepSetCode_iff (Denumerable.ofNat Sym2NatFinset n),
      show @encode Sym2NatFinset (Primcodable.ofDenumerable Sym2NatFinset).toEncodable
        (Denumerable.ofNat Sym2NatFinset n) = n from Denumerable.encode_ofNat n]
  exact (Set.turingReducible_empty_iff (pathCodeSet G)).mp
    ((turingReducible_path_sep hG hconn hinf).trans
      ((Set.turingReducible_empty_iff (sepSetCode G)).mpr hSepCode))

theorem computablePred_natExtensiblePaths_of_finite_ends {G : SubNatSimpleGraph}
    (hG : IsHighlyComputable G) (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite)
    (hends : G.ends < ⊤) :
    ComputablePred (· ∈ NatExtensiblePaths G) := by
  classical
  rw [computablePred_iff_computable_decide]
  have hcode : Computable (fun n : ℕ ↦ decide (n ∈ pathCodeSet G)) :=
    computablePred_iff_computable_decide.mp
      (computablePred_pathCodeSet_of_finite_ends hG hconn hinf hends)
  refine (hcode.comp (Computable.encode (α := List ℕ))).of_eq fun l ↦ ?_
  simp only [decide_eq_decide, mem_pathCodeSet_iff]
  exact ⟨fun ⟨_, hl', hmem⟩ ↦ encode_injective hl' ▸ hmem, fun h ↦ ⟨l, rfl, h⟩⟩

/-- **Theorem 4.2** (`\label{paths-is-decidable-for-finitely-many-ends}`,
`main.tex` L637–639): if `G` is a connected infinite highly
computable graph with finitely many ends, then `NatExtensiblePaths G` (and `pathCodeSet G`) is
decidable, and `G` admits a computable infinite simple path. -/
theorem theorem_4_2 {G : SubNatSimpleGraph} (hG : IsHighlyComputable G)
    (hconn : G.toGraph.Connected) (hinf : V(G.toGraph).Infinite) (hends : G.ends < ⊤) :
    ComputablePred (· ∈ NatExtensiblePaths G) ∧
    ComputablePred (· ∈ pathCodeSet G) ∧
    ∃ r : G.inducedSimpleGraph.Ray, Computable (fun n : ℕ ↦ (r.1 n).1) := by
  classical
  have hP := computablePred_natExtensiblePaths_of_finite_ends hG hconn hinf hends
  have hC := computablePred_pathCodeSet_of_finite_ends hG hconn hinf hends
  refine ⟨hP, hC, ?_⟩
  let decP : List ℕ → Bool := fun l ↦ decide (l ∈ NatExtensiblePaths G)
  have hdecP_comp : Computable decP := computablePred_iff_computable_decide.mp hP
  have hdecP_iff : ∀ l, l ∈ NatExtensiblePaths G ↔ decP l = true := fun l ↦ by simp [decP]
  have hloc := ((isHighlyComputable_def G).mp hG).2.1
  obtain ⟨v₀, hv₀⟩ := hconn.nonempty
  have hv₀_del : v₀ ∈ DelV G ∅ := mem_delVerts.mpr (G.vertexSet_toGraph ▸ hv₀)
  have hC0_inf : E(((G.toGraph.deleteEdges ∅).connectedComponentOf v₀ hv₀_del).1).Infinite := by
    have hsub : G.toGraph.deleteEdges ∅ = G.toGraph := Graph.deleteEdges_empty
    have hVinf : V(((G.toGraph.deleteEdges ∅).connectedComponentOf v₀ hv₀_del).1).Infinite :=
      hinf.mono fun w hw ↦
        ((G.toGraph.deleteEdges ∅).mem_vertexSet_connectedComponentOf_iff hv₀_del).mpr
          (hsub.symm ▸ hconn.reachable hv₀ hw)
    exact ((G.toGraph.deleteEdges ∅).connectedComponentOf
      v₀ hv₀_del).2.connected.infinite_edgeSet_of_infinite_vertexSet hVinf
  obtain ⟨ρ₀, hρ₀0, _⟩ := exists_ray_starting_at_of_infinite_component hloc hv₀_del hC0_inf
  have hv₀_ext : [v₀] ∈ NatExtensiblePaths G :=
    mem_natExtensiblePaths_iff.mpr ⟨⟨fun n ↦ ⟨(ρ₀.1 n).1, mem_delVerts.mp (ρ₀.1 n).2⟩,
      fun _ _ h ↦ ρ₀.injective (Subtype.ext (congrArg (Subtype.val : G.verts → ℕ) h)),
      fun n ↦ (G.inducedSimpleGraph_adj _ _).mpr (delSG_adj.mp (ρ₀.adj n)).1⟩,
      List.cons_ne_nil _ _, fun i hi ↦ by cases i with | zero => exact hρ₀0 | succ _ => simp at hi⟩
  let stepPred : List ℕ → ℕ → Bool := fun l u ↦ if decP l then decP (l ++ [u]) else true
  have hstep_ex : ∀ l : List ℕ, ∃ u : ℕ, stepPred l u = true := fun l ↦ by
    dsimp only [stepPred]; cases hd : decP l with
    | false => exact ⟨0, rfl⟩
    | true =>
      obtain ⟨r, _, hr⟩ := mem_natExtensiblePaths_iff.mp ((hdecP_iff l).mpr hd)
      refine ⟨(r.1 l.length).1, (hdecP_iff _).mp (mem_natExtensiblePaths_iff.mpr ⟨r, by simp, ?_⟩)⟩
      intro i hi; simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < l.length
      · rw [List.getElem_append_left hilt]; exact hr i hilt
      · obtain rfl : i = l.length := by omega
        simp [List.getElem_append_right (le_refl l.length)]
  let nextVert : List ℕ → ℕ := fun l ↦ Nat.find (hstep_ex l)
  have hnext_comp : Computable nextVert := by
    have hstep_c : Computable (fun p : List ℕ × ℕ ↦ stepPred p.1 p.2) :=
      ((Primrec.cond Primrec.fst Primrec.snd (Primrec.const true)).to_comp.comp
        ((hdecP_comp.comp Computable.fst).pair (hdecP_comp.comp (Computable.list_append.comp
          Computable.fst (Primrec.list_cons.to_comp.comp Computable.snd
            (Computable.const [])))))).of_eq fun p ↦ by
        dsimp only [stepPred]; cases decP p.1 <;> rfl
    have hstep_comp : Partrec₂ (fun (l : List ℕ) (u : ℕ) ↦ Part.some (stepPred l u)) :=
      hstep_c.partrec.to₂
    refine (Partrec.rfind hstep_comp).of_eq fun l ↦ ?_
    change Nat.rfind (fun u ↦ Part.some (stepPred l u)) = Part.some (nextVert l)
    rw [Part.eq_some_iff]
    exact (@Nat.mem_rfind (fun u ↦ Part.some (stepPred l u)) (nextVert l)).mpr
      ⟨by simp [nextVert, Nat.find_spec (hstep_ex l)], fun {m} hm ↦ by
        simp [Bool.eq_false_iff.mpr (Nat.find_min (hstep_ex l) hm)]⟩
  let pref : ℕ → List ℕ := fun n ↦ Nat.rec [v₀] (fun _ acc ↦ acc ++ [nextVert acc]) n
  have hpref_comp : Computable pref :=
    Computable.nat_rec Computable.id (Computable.const [v₀])
      (Computable.list_append.comp (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp (hnext_comp.comp (Computable.snd.comp Computable.snd))
          (Computable.const []))).to₂
  have hpref_prop : ∀ n : ℕ, (pref n).length = n + 1 ∧ pref n ∈ NatExtensiblePaths G := fun n ↦ by
    induction n with
    | zero => exact ⟨rfl, hv₀_ext⟩
    | succ k ih =>
      refine ⟨by simp [pref, ih.1], ?_⟩
      have hspec := Nat.find_spec (hstep_ex (pref k))
      have hres : decP (pref k ++ [nextVert (pref k)]) = true := by
        simpa [stepPred, nextVert, (hdecP_iff (pref k)).mp ih.2] using hspec
      exact (hdecP_iff _).mpr hres
  have hpref_get : ∀ m n (hmn : m ≤ n),
      (pref n)[m]'(by rw [(hpref_prop n).1]; omega) =
        (pref m)[m]'(by rw [(hpref_prop m).1]; omega) := fun m n hmn ↦ by
    induction hmn with
    | refl => rfl
    | @step k hmk ih =>
      have hle : m ≤ k := hmk
      have hk : m < (pref k).length := by rw [(hpref_prop k).1]; omega
      change (pref k ++ [nextVert (pref k)])[m]'(by simp; omega) = _
      rw [List.getElem_append_left hk]; exact ih
  let f : ℕ → ℕ := fun n ↦ ((pref n)[n]?).getD 0
  have hf_comp : Computable f := Primrec.option_getD.to_comp.comp
    (Computable.list_getElem?.comp hpref_comp Computable.id) (Computable.const 0)
  have hf_eq : ∀ n, f n = (pref n)[n]'(by rw [(hpref_prop n).1]; omega) := fun n ↦ by
    dsimp only [f]; rw [List.getElem?_eq_getElem (by rw [(hpref_prop n).1]; omega),
      Option.getD_some]
  have hf_mem : ∀ n, f n ∈ G.verts := fun n ↦ by
    obtain ⟨r, _, hr⟩ := mem_natExtensiblePaths_iff.mp (hpref_prop n).2
    rw [hf_eq n, ← hr n (by rw [(hpref_prop n).1]; omega)]; exact (r.1 n).2
  have hf_inj : Function.Injective (fun n : ℕ ↦ (⟨f n, hf_mem n⟩ : G.verts)) := fun m n h ↦ by
    obtain ⟨r, _, hr⟩ := mem_natExtensiblePaths_iff.mp (hpref_prop (max m n)).2
    have hrm : (r.1 m).1 = f m := by
      rw [hr m (by rw [(hpref_prop (max m n)).1]; omega), hpref_get m _ (le_max_left _ _),
        ← hf_eq m]
    have hrn : (r.1 n).1 = f n := by
      rw [hr n (by rw [(hpref_prop (max m n)).1]; omega), hpref_get n _ (le_max_right _ _),
        ← hf_eq n]
    exact r.injective (Subtype.ext (hrm.trans ((congrArg Subtype.val h).trans hrn.symm)))
  have hf_adj : ∀ n, G.inducedSimpleGraph.Adj ⟨f n, hf_mem n⟩ ⟨f (n + 1), hf_mem (n + 1)⟩ := by
    intro n; obtain ⟨r, _, hr⟩ := mem_natExtensiblePaths_iff.mp (hpref_prop (n + 1)).2
    have h0 : (⟨f n, hf_mem n⟩ : G.verts) = r.1 n := (Subtype.ext (by
      rw [hr n (by rw [(hpref_prop (n + 1)).1]; omega), hpref_get n _ (Nat.le_succ n),
        ← hf_eq n])).symm
    have h1 : (⟨f (n + 1), hf_mem (n + 1)⟩ : G.verts) = r.1 (n + 1) := (Subtype.ext (by
      rw [hr (n + 1) (by rw [(hpref_prop (n + 1)).1]; omega), ← hf_eq (n + 1)])).symm
    rw [h0, h1]; exact r.adj n
  exact ⟨⟨fun n ↦ ⟨f n, hf_mem n⟩, hf_inj, hf_adj⟩, hf_comp⟩

end Theorem42

end Papers.arxiv_2409_03113
