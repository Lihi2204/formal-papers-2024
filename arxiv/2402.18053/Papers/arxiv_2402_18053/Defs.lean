module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Kritschgau, tahda queer, Cyrus
   Young, Wohua Zhou, "Note on vertex disjoint rainbow triangles in edge-colored graphs",
   arXiv:2402.18053, https://arxiv.org/abs/2402.18053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ColorSaturation
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Core Definitions and Conjecture for Vertex-Disjoint Rainbow Cliques

This module defines vertex-disjoint rainbow cliques (`HasVertexDisjointRainbowCliques`), proper
`mK₃` subgraphs (`HasProperMK3`), and the Kritschgau–queer–Young–Zhou conjecture
(`kritschgauQueerYoungZhouConjecture`) on top of `SimpleGraph.EdgeLabeling` and
`PaperLib.Combinatorics.EdgeColoring.ColorSaturation`.

## Main declarations

- `HasVertexDisjointRainbowCliques`: existence of `m` pairwise vertex-disjoint `k`-cliques in
  `G` whose induced subgraphs are rainbow under `C`, with `_def`, `_iff`, base cases (`zero`,
  `one_iff`), monotonicity (`mono_left`, `mono_graph`), functoriality
  (`compRight_of_injective`, `pullback_of_injective`), and `mul_card_le`.
- `HasProperMK3`: specialization `HasVertexDisjointRainbowCliques C m 3` for vertex-disjoint
  rainbow triangles, with `_def`, `_iff`, base cases, `three_mul_le_card`, functoriality, and
  explicit triple characterization `hasProperMK3_iff_triangles`.
- `kritschgauQueerYoungZhouConjecture`: open conjecture asserting that for `m ≥ 1` and
  `n ≥ 5m + 2`, `e(G) + c(G) > n.choose 2 + m * n - (m + 1).choose 2` forces `HasProperMK3 C m`,
  together with `kritschgauQueerYoungZhouConjecture_def` and
  `kritschgauQueerYoungZhouConjecture_iff_fin`.
- Benchmark witnesses `exists_hasProperMK3_two_fin_six` and `not_hasProperMK3_one_bot`.

## Source correspondence

Corresponds to Section 1 of `arXiv:2402.18053` (Kritschgau, queer, Young, Zhou):
- Definitions of rainbow graphs, vertex-disjoint subgraphs, and proper `mK₃`.
- The main conjecture on `e(G) + c(G)` forcing a proper `mK₃`.

## Formalization notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2402_18053

section VertexDisjointRainbowCliques

variable {V V' K K' : Type*} {G G' : SimpleGraph V} {H : SimpleGraph V'}

/-- An edge labeling `C` of `G` has `m` **vertex-disjoint rainbow `k`-cliques** if there exist
`m` pairwise disjoint `k`-cliques `f 0, ..., f (m - 1)` in `G` each inducing a rainbow labeling. -/
def HasVertexDisjointRainbowCliques (C : G.EdgeLabeling K) (m k : ℕ) : Prop :=
  ∃ f : Fin m → Finset V,
    (∀ i, G.IsNClique k (f i)) ∧
    (∀ i, Function.Injective (C.pullback (SimpleGraph.Embedding.induce (f i : Set V)).toHom)) ∧
    Pairwise fun i j ↦ Disjoint (f i) (f j)

/-- Definitional expansion of `HasVertexDisjointRainbowCliques`. -/
lemma hasVertexDisjointRainbowCliques_def (C : G.EdgeLabeling K) (m k : ℕ) :
    HasVertexDisjointRainbowCliques C m k =
      ∃ f : Fin m → Finset V,
        (∀ i, G.IsNClique k (f i)) ∧
        (∀ i, Function.Injective
          (C.pullback (SimpleGraph.Embedding.induce (f i : Set V)).toHom)) ∧
        Pairwise fun i j ↦ Disjoint (f i) (f j) := rfl

/-- Characterization of `HasVertexDisjointRainbowCliques`. -/
lemma hasVertexDisjointRainbowCliques_iff {C : G.EdgeLabeling K} {m k : ℕ} :
    HasVertexDisjointRainbowCliques C m k ↔
      ∃ f : Fin m → Finset V,
        (∀ i, G.IsNClique k (f i)) ∧
        (∀ i, Function.Injective
          (C.pullback (SimpleGraph.Embedding.induce (f i : Set V)).toHom)) ∧
        Pairwise fun i j ↦ Disjoint (f i) (f j) := Iff.rfl

/-- Every edge labeling trivially has `0` vertex-disjoint rainbow `k`-cliques. -/
@[simp]
lemma hasVertexDisjointRainbowCliques_zero (C : G.EdgeLabeling K) (k : ℕ) :
    HasVertexDisjointRainbowCliques C 0 k :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Having `1` vertex-disjoint rainbow `k`-clique is equivalent to `C.HasRainbowClique k`. -/
theorem hasVertexDisjointRainbowCliques_one_iff {C : G.EdgeLabeling K} {k : ℕ} :
    HasVertexDisjointRainbowCliques C 1 k ↔ C.HasRainbowClique k := by
  rw [EdgeLabeling.hasRainbowClique_iff_exists_isNClique, hasVertexDisjointRainbowCliques_iff]
  constructor
  · rintro ⟨f, hclq, hrb, _⟩
    exact ⟨f 0, hclq 0, hrb 0⟩
  · rintro ⟨s, hclq, hrb⟩
    refine ⟨fun _ ↦ s, fun _ ↦ hclq, fun _ ↦ hrb, fun i j hij ↦ ?_⟩
    exact absurd (Subsingleton.elim i j) hij

/-- Decreasing the number of cliques preserves `HasVertexDisjointRainbowCliques`. -/
lemma HasVertexDisjointRainbowCliques.mono_left {C : G.EdgeLabeling K} {m' m k : ℕ} (hm : m' ≤ m)
    (hC : HasVertexDisjointRainbowCliques C m k) : HasVertexDisjointRainbowCliques C m' k := by
  obtain ⟨f, hclq, hrb, hdisj⟩ := hC
  refine ⟨fun i ↦ f (Fin.castLE hm i), fun i ↦ hclq _, fun i ↦ hrb _, fun i j hij ↦ ?_⟩
  exact hdisj (fun h ↦ hij (Fin.castLE_injective hm h))

/-- Pulling back `HasVertexDisjointRainbowCliques` along an injective graph homomorphism yields
vertex-disjoint rainbow cliques in the codomain graph. -/
theorem HasVertexDisjointRainbowCliques.pullback_of_injective {C' : H.EdgeLabeling K}
    {f : G →g H} (hf : Function.Injective f) {m k : ℕ}
    (hC : HasVertexDisjointRainbowCliques (C'.pullback f) m k) :
    HasVertexDisjointRainbowCliques C' m k := by
  classical
  obtain ⟨g, hclq, hrb, hdisj⟩ := hC
  let e : V ↪ V' := ⟨f, hf⟩
  refine ⟨fun i ↦ (g i).map e, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro _ hx _ hy hne
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact f.map_adj ((hclq i).isClique ha hb (fun h ↦ hne (congrArg f h)))
    · rw [Finset.card_map, (hclq i).card_eq]
  · intro e₁ e₂ hcol
    obtain ⟨x₁, hx₁⟩ := e₁
    obtain ⟨x₂, hx₂⟩ := e₂
    induction x₁ using Sym2.ind with | _ u₁ v₁ =>
    induction x₂ using Sym2.ind with | _ u₂ v₂ =>
    obtain ⟨a₁, ha₁, hau₁⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u₁.2)
    obtain ⟨b₁, hb₁, hbv₁⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v₁.2)
    obtain ⟨a₂, ha₂, hau₂⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u₂.2)
    obtain ⟨b₂, hb₂, hbv₂⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v₂.2)
    change f a₁ = u₁.1 at hau₁
    change f b₁ = v₁.1 at hbv₁
    change f a₂ = u₂.1 at hau₂
    change f b₂ = v₂.1 at hbv₂
    have hab₁ : G.Adj a₁ b₁ := (hclq i).isClique ha₁ hb₁ fun h ↦ by
      have hx₁' : H.Adj u₁.1 v₁.1 := hx₁
      rw [← hau₁, ← hbv₁, h] at hx₁'
      exact H.loopless.irrefl (f b₁) hx₁'
    have hab₂ : G.Adj a₂ b₂ := (hclq i).isClique ha₂ hb₂ fun h ↦ by
      have hx₂' : H.Adj u₂.1 v₂.1 := hx₂
      rw [← hau₂, ← hbv₂, h] at hx₂'
      exact H.loopless.irrefl (f b₂) hx₂'
    have ha₁b₁ : (G.induce (g i : Set V)).Adj ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ := hab₁
    have ha₂b₂ : (G.induce (g i : Set V)).Adj ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩ := hab₂
    have hmap₁ : f.mapEdgeSet ((Embedding.induce (g i : Set V)).toHom.mapEdgeSet
        ⟨s(⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩), ha₁b₁⟩) =
        (Embedding.induce ((g i).map e : Set V')).toHom.mapEdgeSet ⟨s(u₁, v₁), hx₁⟩ := by
      apply Subtype.ext; change s(f a₁, f b₁) = s(u₁.1, v₁.1); rw [hau₁, hbv₁]
    have hmap₂ : f.mapEdgeSet ((Embedding.induce (g i : Set V)).toHom.mapEdgeSet
        ⟨s(⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩), ha₂b₂⟩) =
        (Embedding.induce ((g i).map e : Set V')).toHom.mapEdgeSet ⟨s(u₂, v₂), hx₂⟩ := by
      apply Subtype.ext; change s(f a₂, f b₂) = s(u₂.1, v₂.1); rw [hau₂, hbv₂]
    have heq := hrb i (by
      change C' (f.mapEdgeSet ((Embedding.induce (g i : Set V)).toHom.mapEdgeSet
          ⟨s(⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩), ha₁b₁⟩)) =
        C' (f.mapEdgeSet ((Embedding.induce (g i : Set V)).toHom.mapEdgeSet
          ⟨s(⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩), ha₂b₂⟩))
      rw [hmap₁, hmap₂]
      exact hcol)
    have hsym := congrArg (Sym2.map (fun x : ↑(g i : Set V) ↦ f x.1) ∘ Subtype.val) heq
    have hpair : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := by
      simpa [Sym2.map_mk, hau₁, hbv₁, hau₂, hbv₂] using hsym
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
  · dsimp only
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    obtain ⟨a, ha, rfl⟩ := hx₁
    obtain ⟨b, hb, hfab⟩ := hx₂
    exact Finset.disjoint_left.mp (hdisj hij) ha ((hf hfab) ▸ hb)

/-- Monotonicity of `HasVertexDisjointRainbowCliques` under supergraph inclusion `G ≤ G'`. -/
lemma HasVertexDisjointRainbowCliques.mono_graph {h : G ≤ G'} {C' : G'.EdgeLabeling K}
    {m k : ℕ} (hC : HasVertexDisjointRainbowCliques (C'.pullback (Hom.ofLE h)) m k) :
    HasVertexDisjointRainbowCliques C' m k :=
  hC.pullback_of_injective Function.injective_id

/-- Post-composing with an injective color map preserves `HasVertexDisjointRainbowCliques`. -/
lemma HasVertexDisjointRainbowCliques.compRight_of_injective {C : G.EdgeLabeling K} {m k : ℕ}
    (hC : HasVertexDisjointRainbowCliques C m k) {g : K → K'} (hg : Function.Injective g) :
    HasVertexDisjointRainbowCliques (C.compRight g) m k := by
  obtain ⟨f, hclq, hrb, hdisj⟩ := hC
  refine ⟨f, hclq, fun i e₁ e₂ he ↦ hrb i (hg he), hdisj⟩

/-- Vertex-count bound: `m` vertex-disjoint `k`-cliques require at least `m * k` vertices. -/
theorem HasVertexDisjointRainbowCliques.mul_card_le [Fintype V] {C : G.EdgeLabeling K}
    {m k : ℕ} (hC : HasVertexDisjointRainbowCliques C m k) : m * k ≤ Fintype.card V := by
  classical
  obtain ⟨f, hclq, -, hdisj⟩ := hC
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) f :=
    fun i _ j _ hij ↦ hdisj hij
  calc m * k = ∑ _i : Fin m, k := by simp
    _ = ∑ i : Fin m, #(f i) := Finset.sum_congr rfl fun i _ ↦ (hclq i).card_eq.symm
    _ = #(Finset.univ.biUnion f) := (Finset.card_biUnion hpw).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

end VertexDisjointRainbowCliques

section ProperMK3

variable {V V' K K' : Type*} {G : SimpleGraph V} {H : SimpleGraph V'}

/-- An edge-colored graph `(G, C)` admits a **proper `mK₃`** if it contains `m` vertex-disjoint
rainbow triangles. -/
def HasProperMK3 (C : G.EdgeLabeling K) (m : ℕ) : Prop :=
  HasVertexDisjointRainbowCliques C m 3

/-- Definitional expansion of `HasProperMK3`. -/
lemma hasProperMK3_def (C : G.EdgeLabeling K) (m : ℕ) :
    HasProperMK3 C m = HasVertexDisjointRainbowCliques C m 3 := rfl

/-- Characterization of `HasProperMK3`. -/
lemma hasProperMK3_iff {C : G.EdgeLabeling K} {m : ℕ} :
    HasProperMK3 C m ↔ HasVertexDisjointRainbowCliques C m 3 := Iff.rfl

/-- Every edge labeling trivially admits a proper `0K₃`. -/
@[simp]
lemma hasProperMK3_zero (C : G.EdgeLabeling K) : HasProperMK3 C 0 :=
  hasVertexDisjointRainbowCliques_zero C 3

/-- Admitting a proper `1K₃` is equivalent to containing a rainbow `3`-clique. -/
theorem hasProperMK3_one_iff {C : G.EdgeLabeling K} :
    HasProperMK3 C 1 ↔ C.HasRainbowClique 3 :=
  hasVertexDisjointRainbowCliques_one_iff

/-- Decreasing `m` preserves `HasProperMK3`. -/
lemma HasProperMK3.mono {C : G.EdgeLabeling K} {m' m : ℕ} (hm : m' ≤ m)
    (hC : HasProperMK3 C m) : HasProperMK3 C m' :=
  HasVertexDisjointRainbowCliques.mono_left hm hC

/-- Post-composing with an injective color map preserves `HasProperMK3`. -/
lemma HasProperMK3.compRight_of_injective {C : G.EdgeLabeling K} {m : ℕ}
    (hC : HasProperMK3 C m) {g : K → K'} (hg : Function.Injective g) :
    HasProperMK3 (C.compRight g) m :=
  HasVertexDisjointRainbowCliques.compRight_of_injective hC hg

/-- Pulling back `HasProperMK3` along an injective graph homomorphism yields `HasProperMK3` in the
codomain graph. -/
theorem HasProperMK3.pullback_of_injective {C' : H.EdgeLabeling K} {f : G →g H}
    (hf : Function.Injective f) {m : ℕ} (hC : HasProperMK3 (C'.pullback f) m) :
    HasProperMK3 C' m :=
  HasVertexDisjointRainbowCliques.pullback_of_injective hf hC

/-- A graph admitting a proper `mK₃` has at least `3 * m` vertices. -/
theorem HasProperMK3.three_mul_le_card [Fintype V] {C : G.EdgeLabeling K} {m : ℕ}
    (hC : HasProperMK3 C m) : 3 * m ≤ Fintype.card V := by
  simpa [Nat.mul_comm] using HasVertexDisjointRainbowCliques.mul_card_le hC

private lemma rainbow_triangle_of_tuple [DecidableEq V] {C : G.EdgeLabeling K} {s : Finset V}
    {u v w : V} (hs : s = {u, v, w}) (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hc₁ : C.get u v huv ≠ C.get u w huw) (hc₂ : C.get u v huv ≠ C.get v w hvw)
    (hc₃ : C.get u w huw ≠ C.get v w hvw) :
    G.IsNClique 3 s ∧
      Function.Injective (C.pullback (SimpleGraph.Embedding.induce (s : Set V)).toHom) := by
  subst hs
  refine ⟨SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩, ?_⟩
  have hmem : ∀ a b : ↑(({u, v, w} : Finset V) : Set V), a.1 ≠ b.1 →
      s(a.1, b.1) = s(u, v) ∨ s(a.1, b.1) = s(u, w) ∨ s(a.1, b.1) = s(v, w) := by
    intro a b hne
    have ha : a.1 = u ∨ a.1 = v ∨ a.1 = w := by simpa using a.2
    have hb : b.1 = u ∨ b.1 = v ∨ b.1 = w := by simpa using b.2
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · exact Or.inl (by rw [ha, hb])
    · exact Or.inr (Or.inl (by rw [ha, hb]))
    · exact Or.inl (by rw [ha, hb, Sym2.eq_swap])
    · exact absurd (ha.trans hb.symm) hne
    · exact Or.inr (Or.inr (by rw [ha, hb]))
    · exact Or.inr (Or.inl (by rw [ha, hb, Sym2.eq_swap]))
    · exact Or.inr (Or.inr (by rw [ha, hb, Sym2.eq_swap]))
    · exact absurd (ha.trans hb.symm) hne
  have hcol_ne : ∀ {e₁ e₂ : Sym2 V},
      (e₁ = s(u, v) ∧ e₂ = s(u, w)) ∨ (e₁ = s(u, v) ∧ e₂ = s(v, w)) ∨
      (e₁ = s(u, w) ∧ e₂ = s(v, w)) ∨ (e₁ = s(u, w) ∧ e₂ = s(u, v)) ∨
      (e₁ = s(v, w) ∧ e₂ = s(u, v)) ∨ (e₁ = s(v, w) ∧ e₂ = s(u, w)) →
      ∀ (h₁ : e₁ ∈ G.edgeSet) (h₂ : e₂ ∈ G.edgeSet), C ⟨e₁, h₁⟩ ≠ C ⟨e₂, h₂⟩ := by
    intro e₁ e₂ h h₁ h₂
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      subst h1 h2
    exacts [hc₁, hc₂, hc₃, hc₁.symm, hc₂.symm, hc₃.symm]
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have he₁' : G.Adj a₁.1 b₁.1 := he₁
  have he₂' : G.Adj a₂.1 b₂.1 := he₂
  have hpair : s(a₁.1, b₁.1) = s(a₂.1, b₂.1) := by
    rcases hmem a₁ b₁ he₁'.ne with h₁ | h₁ | h₁ <;>
      rcases hmem a₂ b₂ he₂'.ne with h₂ | h₂ | h₂
    · exact h₁.trans h₂.symm
    · exact absurd hcol (hcol_ne (Or.inl ⟨h₁, h₂⟩) he₁' he₂')
    · exact absurd hcol (hcol_ne (Or.inr (Or.inl ⟨h₁, h₂⟩)) he₁' he₂')
    · exact absurd hcol (hcol_ne (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, h₂⟩)))) he₁' he₂')
    · exact h₁.trans h₂.symm
    · exact absurd hcol (hcol_ne (Or.inr (Or.inr (Or.inl ⟨h₁, h₂⟩))) he₁' he₂')
    · exact absurd hcol (hcol_ne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, h₂⟩))))) he₁' he₂')
    · exact absurd hcol (hcol_ne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, h₂⟩))))) he₁' he₂')
    · exact h₁.trans h₂.symm
  apply Subtype.ext
  rcases Sym2.eq_iff.mp hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)

/-- Explicit triangle-tuple characterization of `HasProperMK3 C m`. -/
theorem hasProperMK3_iff_triangles {C : G.EdgeLabeling K} {m : ℕ} :
    HasProperMK3 C m ↔
      ∃ u v w : Fin m → V,
        (∀ i, ∃ (huv : G.Adj (u i) (v i)) (huw : G.Adj (u i) (w i)) (hvw : G.Adj (v i) (w i)),
          C.get (u i) (v i) huv ≠ C.get (u i) (w i) huw ∧
          C.get (u i) (v i) huv ≠ C.get (v i) (w i) hvw ∧
          C.get (u i) (w i) huw ≠ C.get (v i) (w i) hvw) ∧
        Pairwise fun i j ↦
          Disjoint ({u i, v i, w i} : Set V) ({u j, v j, w j} : Set V) := by
  classical
  constructor
  · rintro ⟨f, hclq, hrb, hdisj⟩
    let e : ∀ i, ↥(f i) ≃ Fin 3 := fun i ↦ Finset.equivFinOfCardEq (hclq i).card_eq
    let g : ∀ i, Fin 3 → V := fun i a ↦ ((e i).symm a).1
    have hg_inj : ∀ i, Function.Injective (g i) :=
      fun i a b h ↦ (e i).symm.injective (Subtype.ext h)
    have hne_col : ∀ i {a b c d : Fin 3} (hab : G.Adj (g i a) (g i b))
        (hcd : G.Adj (g i c) (g i d)), s(a, b) ≠ s(c, d) → C.get _ _ hab ≠ C.get _ _ hcd := by
      intro i a b c d hab hcd hsne hcol
      have heq := hrb i (a₁ := ⟨s((e i).symm a, (e i).symm b), hab⟩)
        (a₂ := ⟨s((e i).symm c, (e i).symm d), hcd⟩) hcol
      have hsym := congrArg (Sym2.map Subtype.val ∘ Subtype.val) heq
      simp only [Function.comp_apply, Sym2.map_mk] at hsym
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsne (by rw [hg_inj i h1, hg_inj i h2])
      · exact hsne (by rw [hg_inj i h1, hg_inj i h2, Sym2.eq_swap])
    refine ⟨fun i ↦ g i 0, fun i ↦ g i 1, fun i ↦ g i 2, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have huv : G.Adj (g i 0) (g i 1) :=
        (hclq i).isClique ((e i).symm 0).2 ((e i).symm 1).2 ((hg_inj i).ne (by decide))
      have huw : G.Adj (g i 0) (g i 2) :=
        (hclq i).isClique ((e i).symm 0).2 ((e i).symm 2).2 ((hg_inj i).ne (by decide))
      have hvw : G.Adj (g i 1) (g i 2) :=
        (hclq i).isClique ((e i).symm 1).2 ((e i).symm 2).2 ((hg_inj i).ne (by decide))
      refine ⟨huv, huw, hvw, hne_col i huv huw ?_, hne_col i huv hvw ?_,
        hne_col i huw hvw ?_⟩ <;> decide
    · dsimp only
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hx_fi : x ∈ f i := by rcases hx1 with rfl | rfl | rfl <;> exact ((e i).symm _).2
      have hx_fj : x ∈ f j := by rcases hx2 with rfl | rfl | rfl <;> exact ((e j).symm _).2
      exact Finset.disjoint_left.mp (hdisj hij) hx_fi hx_fj
  · rintro ⟨u, v, w, htri, hdisj⟩
    refine ⟨fun i ↦ {u i, v i, w i}, ?_, ?_, fun i j hij ↦ ?_⟩
    · intro i
      obtain ⟨huv, huw, hvw, hc₁, hc₂, hc₃⟩ := htri i
      exact (rainbow_triangle_of_tuple rfl huv huw hvw hc₁ hc₂ hc₃).1
    · intro i
      obtain ⟨huv, huw, hvw, hc₁, hc₂, hc₃⟩ := htri i
      exact (rainbow_triangle_of_tuple rfl huv huw hvw hc₁ hc₂ hc₃).2
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        Set.disjoint_left.mp (hdisj hij) (by simpa using hx1) (by simpa using hx2)

end ProperMK3

section Conjecture

/-- **Kritschgau–queer–Young–Zhou conjecture**: for every `m ≥ 1`, every finite edge-colored
graph `(G, C)` on `n ≥ 5m + 2` vertices satisfying
`e(G) + c(G) > n.choose 2 + m * n - (m + 1).choose 2` admits a proper `mK₃`. -/
def kritschgauQueerYoungZhouConjecture : Prop :=
  ∀ {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Type} [DecidableEq K]
    (C : G.EdgeLabeling K),
    1 ≤ m →
    5 * m + 2 ≤ Fintype.card V →
    (Fintype.card V).choose 2 + m * Fintype.card V - (m + 1).choose 2 <
      #G.edgeFinset + #C.colorFinset →
    HasProperMK3 C m

/-- Definitional expansion of `kritschgauQueerYoungZhouConjecture`. -/
lemma kritschgauQueerYoungZhouConjecture_def :
    kritschgauQueerYoungZhouConjecture =
      (∀ {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
        {G : SimpleGraph V} [DecidableRel G.Adj] {K : Type} [DecidableEq K]
        (C : G.EdgeLabeling K),
        1 ≤ m →
        5 * m + 2 ≤ Fintype.card V →
        (Fintype.card V).choose 2 + m * Fintype.card V - (m + 1).choose 2 <
          #G.edgeFinset + #C.colorFinset →
        HasProperMK3 C m) := rfl

private lemma card_edgeFinset_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (e : G ≃g H) :
    #G.edgeFinset = #H.edgeFinset := by
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr e.mapEdgeSet

private lemma card_colorFinset_iso {V W K : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] [DecidableEq K]
    (C : H.EdgeLabeling K) (e : G ≃g H) :
    #(C.pullback e.toHom).colorFinset = #C.colorFinset := by
  congr 1
  ext r
  simp only [EdgeLabeling.mem_colorFinset_iff, EdgeLabeling.mem_colorSet_iff,
    EdgeLabeling.pullback_apply]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨e.toHom.mapEdgeSet x, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨e.symm.mapEdgeSet y, ?_⟩
    have hcomp : e.toHom.mapEdgeSet (e.symm.mapEdgeSet y) = y := e.mapEdgeSet.apply_symm_apply y
    exact congrArg C hcomp

/-- Equivalence between `kritschgauQueerYoungZhouConjecture` and its specialization to vertex
type `Fin n` and `ℕ`-valued colorings. -/
theorem kritschgauQueerYoungZhouConjecture_iff_fin :
    kritschgauQueerYoungZhouConjecture ↔
      ∀ {m n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
        (C : G.EdgeLabeling ℕ),
        1 ≤ m →
        5 * m + 2 ≤ n →
        n.choose 2 + m * n - (m + 1).choose 2 < #G.edgeFinset + #C.colorFinset →
        HasProperMK3 C m := by
  constructor
  · intro h m n G _ C hm hn hbound
    exact h C hm (by simpa using hn) (by simpa using hbound)
  · intro h m V _ _ G _ K _ C hm hn hbound
    let n : ℕ := Fintype.card V
    let eqv : Fin n ≃ V := (Fintype.equivFin V).symm
    let G' : SimpleGraph (Fin n) := G.comap eqv
    let e : G' ≃g G := SimpleGraph.Iso.comap eqv G
    let C' : G'.EdgeLabeling K := C.pullback e.toHom
    obtain ⟨g, -, hcard_g, _⟩ := C'.exists_compRight_nat
    have he_edge : #G'.edgeFinset = #G.edgeFinset := card_edgeFinset_iso e
    have he_col : #C'.colorFinset = #C.colorFinset := card_colorFinset_iso C e
    have hbound' : n.choose 2 + m * n - (m + 1).choose 2 <
        #G'.edgeFinset + #(C'.compRight g).colorFinset := by
      rw [he_edge, hcard_g, he_col]
      exact hbound
    have hmk3_nat : HasProperMK3 (C'.compRight g) m := h (C'.compRight g) hm hn hbound'
    obtain ⟨f, hclq, hrb, hdisj⟩ := hmk3_nat
    have hmk3_C' : HasProperMK3 C' m :=
      ⟨f, hclq, fun i e₁ e₂ heq ↦ hrb i (congrArg g heq), hdisj⟩
    exact hmk3_C'.pullback_of_injective e.injective

end Conjecture

section Witnesses

private def finSixInjColoring :
    (⊤ : SimpleGraph (Fin 6)).EdgeLabeling (⊤ : SimpleGraph (Fin 6)).edgeSet := id

/-- Positive benchmark witness: `⊤ : SimpleGraph (Fin 6)` with an injective edge labeling admits a
proper `2K₃`. -/
theorem exists_hasProperMK3_two_fin_six :
    ∃ C : (⊤ : SimpleGraph (Fin 6)).EdgeLabeling (⊤ : SimpleGraph (Fin 6)).edgeSet,
      HasProperMK3 C 2 := by
  refine ⟨finSixInjColoring, fun i ↦ if i = 0 then {0, 1, 2} else {3, 4, 5},
    fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> decide
  · exact Function.injective_id.comp
      (SimpleGraph.Hom.mapEdgeSet.injective _ Subtype.val_injective)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Negative benchmark witness: the edgeless graph `⊥` never admits a proper `1K₃`. -/
theorem not_hasProperMK3_one_bot (V K : Type*) (C : (⊥ : SimpleGraph V).EdgeLabeling K) :
    ¬ HasProperMK3 C 1 := by
  intro h
  obtain ⟨f, hclq, -, -⟩ := h
  have h1 := SimpleGraph.isNClique_bot_iff.mp (hclq 0)
  omega

end Witnesses

end Papers.arxiv_2402_18053
