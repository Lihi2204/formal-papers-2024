module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Bates, Zhanar Berikkyzy, Nick Chiem,
   Gabriel Elvin, Risa Fines, Maja Lie, Hanna Mikulás, Isaac Reiter, Kevin Zhou, "Bounds for
   Rainbow-uncommon Graphs", arXiv:2403.04055v1, https://arxiv.org/abs/2403.04055v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Rainbow-uncommon Graphs (arXiv:2403.04055)

This file formalizes the definitions and Section 1 background facts from
Bates et al., *Bounds for Rainbow-uncommon Graphs* (`arXiv:2403.04055`):

* Rainbow subgraphs (`IsRainbow`), rainbow and non-rainbow copy counts
  (`rainbowCopyCount`, `nonRainbowCopyCount`).
* Maximum rainbow copy counts over surjective `r`-colorings (`maxRainbowCopies`,
  $M_{\mathrm{rb}}(H; n, r)$) and over all `r`-colorings (`maxRainbowCopiesAll`),
  together with their equality whenever $r \le \binom{n}{2}$.
* Exact copy-count and edge-count formulas (`card_edgeFinset_top`, `card_edgeSet_top`,
  `copyCount_top_mul_natCard_aut`, `copyCount_top_completeGraph`) for copies of a finite graph $H$
  (and in particular $K_t$) inside $K_n$.
* The rainbow Ramsey multiplicity fraction `rainbowMultiplicityFrac` ($m_{\mathrm{rb}}(H; n, r)$),
  its eventual monotonicity, convergence to the rainbow Ramsey multiplicity constant
  `rainbowMultiplicityConst` ($m_{\mathrm{rb}}(H; r)$), and the uniformly random lower bound
  `expectedRainbowProp` ($\binom{r}{e} e! / r^e$).
* The predicates `IsRainbowCommon`, `IsRainbowUncommon`, `IsRainbowCommonAll`, and the
  forest characterization conjecture `rainbowCommonForestConjecture` (Section 3, Conjecture 1).
-/

namespace Papers.arxiv_2403_04055

open SimpleGraph Finset Filter Topology

public section

/-! ### Rainbow Subgraphs and Copy Counts -/

/-- A subgraph `H'` of `G` is rainbow under an edge-coloring `c : G.EdgeLabeling K` if distinct
edges of `H'` receive distinct colors. -/
def IsRainbow {V K : Type*} {G : SimpleGraph V} (c : G.EdgeLabeling K) (H' : G.Subgraph) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁.1 ∈ H'.edgeSet → e₂.1 ∈ H'.edgeSet → c e₁ = c e₂ → e₁ = e₂

lemma isRainbow_def {V K : Type*} {G : SimpleGraph V} (c : G.EdgeLabeling K) (H' : G.Subgraph) :
    IsRainbow c H' =
      (∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁.1 ∈ H'.edgeSet → e₂.1 ∈ H'.edgeSet → c e₁ = c e₂ → e₁ = e₂) := by
  unfold IsRainbow; rfl

@[simp]
lemma isRainbow_iff {V K : Type*} {G : SimpleGraph V} (c : G.EdgeLabeling K) (H' : G.Subgraph) :
    IsRainbow c H' ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁.1 ∈ H'.edgeSet → e₂.1 ∈ H'.edgeSet → c e₁ = c e₂ → e₁ = e₂ := by
  unfold IsRainbow; rfl

lemma isRainbow_iff_injOn {V K : Type*} {G : SimpleGraph V} (c : G.EdgeLabeling K)
    (H' : G.Subgraph) :
    IsRainbow c H' ↔ Set.InjOn c {e : G.edgeSet | e.1 ∈ H'.edgeSet} := by
  unfold IsRainbow
  constructor
  · intro h a ha b hb hab; exact h ha hb hab
  · intro h a b ha hb hab; exact h ha hb hab

lemma isRainbow_of_injective {V K : Type*} {G : SimpleGraph V} {c : G.EdgeLabeling K}
    (hc : Function.Injective c) (H' : G.Subgraph) : IsRainbow c H' :=
  fun _ _ _ _ h => hc h

lemma isRainbow_compRight_iff {V K K' : Type*} {G : SimpleGraph V} (c : G.EdgeLabeling K)
    {f : K → K'} (hf : Function.Injective f) (H' : G.Subgraph) :
    IsRainbow (c.compRight f) H' ↔ IsRainbow c H' := by
  constructor
  · intro h e₁ e₂ h₁ h₂ heq
    exact h h₁ h₂ (by simp [EdgeLabeling.compRight_apply, heq])
  · intro h e₁ e₂ h₁ h₂ heq
    exact h h₁ h₂ (hf (by simpa [EdgeLabeling.compRight_apply] using heq))

lemma isRainbow_pullback_iff {V₁ V₂ K : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (c : G₂.EdgeLabeling K) (f : G₁ ↪g G₂) (H' : G₁.Subgraph) :
    IsRainbow (c.pullback f.toHom) H' ↔ IsRainbow c (H'.map f.toHom) := by
  constructor
  · intro h e₁ e₂ h₁ h₂ heq
    rcases e₁ with ⟨s₁, hs₁⟩
    rcases e₂ with ⟨s₂, hs₂⟩
    rw [Subgraph.edgeSet_map] at h₁ h₂
    rcases h₁ with ⟨t₁, ht₁, rfl⟩
    rcases h₂ with ⟨t₂, ht₂, rfl⟩
    have ht₁G : t₁ ∈ G₁.edgeSet := H'.edgeSet_subset ht₁
    have ht₂G : t₂ ∈ G₁.edgeSet := H'.edgeSet_subset ht₂
    have heq' : c.pullback f.toHom ⟨t₁, ht₁G⟩ = c.pullback f.toHom ⟨t₂, ht₂G⟩ := by
      simpa [EdgeLabeling.pullback_apply, Hom.mapEdgeSet] using heq
    have hEq := h ht₁ ht₂ heq'
    exact Subtype.ext (congrArg (Sym2.map f.toHom) (congrArg Subtype.val hEq))
  · intro h e₁ e₂ h₁ h₂ heq
    have h₁' : (f.toHom.mapEdgeSet e₁).1 ∈ (H'.map f.toHom).edgeSet := by
      rw [Subgraph.edgeSet_map]; exact ⟨e₁.1, h₁, rfl⟩
    have h₂' : (f.toHom.mapEdgeSet e₂).1 ∈ (H'.map f.toHom).edgeSet := by
      rw [Subgraph.edgeSet_map]; exact ⟨e₂.1, h₂, rfl⟩
    have hEq := h h₁' h₂' (by simpa [EdgeLabeling.pullback_apply] using heq)
    exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val hEq))

/-- The number of rainbow copies of `H` in `G` under the edge-coloring `c`. -/
noncomputable def rainbowCopyCount {V W K : Type*} [Fintype V] (H : SimpleGraph W)
    {G : SimpleGraph V} (c : G.EdgeLabeling K) : ℕ := by
  classical exact #{G' : G.Subgraph | Nonempty (H ≃g G'.coe) ∧ IsRainbow c G'}

/-- The number of non-rainbow copies of `H` in `G` under the edge-coloring `c`. -/
noncomputable def nonRainbowCopyCount {V W K : Type*} [Fintype V] (H : SimpleGraph W)
    {G : SimpleGraph V} (c : G.EdgeLabeling K) : ℕ := by
  classical exact #{G' : G.Subgraph | Nonempty (H ≃g G'.coe) ∧ ¬ IsRainbow c G'}

lemma rainbowCopyCount_eq_card_filter {V W K : Type*} [Fintype V] (H : SimpleGraph W)
    {G : SimpleGraph V} (c : G.EdgeLabeling K) [Fintype G.Subgraph]
    [DecidablePred fun G' : G.Subgraph => Nonempty (H ≃g G'.coe) ∧ IsRainbow c G'] :
    rainbowCopyCount H c =
      (Finset.univ.filter
        (fun G' : G.Subgraph => Nonempty (H ≃g G'.coe) ∧ IsRainbow c G')).card := by
  classical
  unfold rainbowCopyCount
  convert rfl

lemma nonRainbowCopyCount_eq_card_filter {V W K : Type*} [Fintype V] (H : SimpleGraph W)
    {G : SimpleGraph V} (c : G.EdgeLabeling K) [Fintype G.Subgraph]
    [DecidablePred fun G' : G.Subgraph => Nonempty (H ≃g G'.coe) ∧ ¬ IsRainbow c G'] :
    nonRainbowCopyCount H c =
      (Finset.univ.filter
        (fun G' : G.Subgraph => Nonempty (H ≃g G'.coe) ∧ ¬ IsRainbow c G')).card := by
  classical
  unfold nonRainbowCopyCount
  convert rfl

lemma rainbowCopyCount_add_nonRainbowCopyCount {V W K : Type*} [Fintype V] (H : SimpleGraph W)
    {G : SimpleGraph V} (c : G.EdgeLabeling K) :
    rainbowCopyCount H c + nonRainbowCopyCount H c = G.copyCount H := by
  classical
  rw [rainbowCopyCount_eq_card_filter, nonRainbowCopyCount_eq_card_filter]
  unfold SimpleGraph.copyCount
  have hcard : ∀ (s : Finset G.Subgraph) (p : G.Subgraph → Prop) [DecidablePred p],
      (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
    intro s p _
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
      intro x _; by_cases hx : p x <;> simp [hx]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  let S : Finset G.Subgraph := Finset.univ.filter (fun G' => Nonempty (H ≃g G'.coe))
  have h1 :
      Finset.univ.filter (fun G' : G.Subgraph => Nonempty (H ≃g G'.coe) ∧ IsRainbow c G') =
        S.filter (IsRainbow c) := by
    ext x; simp [S]
  have h2 :
      Finset.univ.filter (fun G' : G.Subgraph => Nonempty (H ≃g G'.coe) ∧ ¬ IsRainbow c G') =
        S.filter (fun G' => ¬ IsRainbow c G') := by
    ext x; simp [S]
  rw [h1, h2, hcard]

lemma rainbowCopyCount_le_copyCount {V W K : Type*} [Fintype V] (H : SimpleGraph W)
    {G : SimpleGraph V} (c : G.EdgeLabeling K) :
    rainbowCopyCount H c ≤ G.copyCount H := by
  have := rainbowCopyCount_add_nonRainbowCopyCount H c
  omega

lemma rainbowCopyCount_eq_copyCount_of_injective {V W K : Type*} [Fintype V] (H : SimpleGraph W)
    {G : SimpleGraph V} {c : G.EdgeLabeling K} (hc : Function.Injective c) :
    rainbowCopyCount H c = G.copyCount H := by
  classical
  rw [rainbowCopyCount_eq_card_filter]
  unfold SimpleGraph.copyCount
  convert congrArg Finset.card (show
    Finset.univ.filter (fun G' : G.Subgraph => Nonempty (H ≃g G'.coe) ∧ IsRainbow c G') =
      Finset.univ.filter (fun G' : G.Subgraph => Nonempty (H ≃g G'.coe)) by
    ext G'
    simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
    exact fun _ => isRainbow_of_injective hc G')

lemma rainbowCopyCount_compRight_of_injective {V W K K' : Type*} [Fintype V] (H : SimpleGraph W)
    {G : SimpleGraph V} (c : G.EdgeLabeling K) {f : K → K'} (hf : Function.Injective f) :
    rainbowCopyCount H (c.compRight f) = rainbowCopyCount H c := by
  classical
  rw [rainbowCopyCount_eq_card_filter, rainbowCopyCount_eq_card_filter]
  congr 1
  ext G'
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr_right fun _ => isRainbow_compRight_iff c hf G'

private def subgraphMapIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (G' : G₁.Subgraph) : G'.coe ≃g (G'.map e.toHom).coe where
  toEquiv :=
    { toFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨e.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      have hxa : x = a.1 := e.injective hx
      have hyb : y = b.1 := e.injective hy
      simpa [hxa, hyb] using hxy
    · intro hab
      exact ⟨a.1, b.1, hab, rfl, rfl⟩

private lemma subgraph_map_symm_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (G₂' : G₂.Subgraph) :
    (G₂'.map e.symm.toHom).map e.toHom = G₂' := by
  ext v u
  · simp [Subgraph.map]
  · constructor
    · rintro ⟨x, y, ⟨a, b, hab, hax, hby⟩, hxv, hyu⟩
      have ha : a = v := by simpa [← hax] using hxv
      have hb : b = u := by simpa [← hby] using hyu
      rwa [← ha, ← hb]
    · intro huv
      exact ⟨e.symm v, e.symm u, ⟨v, u, huv, rfl, rfl⟩, e.apply_symm_apply v,
        e.apply_symm_apply u⟩

lemma rainbowCopyCount_pullback_iso {V₁ V₂ W K : Type*} [Fintype V₁] [Fintype V₂]
    (H : SimpleGraph W) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (c : G₂.EdgeLabeling K) (e : G₁ ≃g G₂) :
    rainbowCopyCount H (c.pullback e.toHom) = rainbowCopyCount H c := by
  classical
  rw [rainbowCopyCount_eq_card_filter, rainbowCopyCount_eq_card_filter]
  refine Finset.card_bij (fun G' _ => G'.map e.toHom) ?_ ?_ ?_
  · intro G' hG'
    simp only [mem_filter, mem_univ, true_and] at hG' ⊢
    rcases hG' with ⟨⟨φ⟩, hr⟩
    exact ⟨⟨φ.trans (subgraphMapIso e G')⟩, (isRainbow_pullback_iff c e.toEmbedding G').1 hr⟩
  · intro G₁' _ G₂' _ hmap
    ext v u
    · constructor
      · intro hv
        have : e v ∈ (G₂'.map e.toHom).verts := hmap ▸ ⟨v, hv, rfl⟩
        rcases this with ⟨w, hw, hwe⟩
        rwa [e.injective hwe] at hw
      · intro hv
        have : e v ∈ (G₁'.map e.toHom).verts := hmap.symm ▸ ⟨v, hv, rfl⟩
        rcases this with ⟨w, hw, hwe⟩
        rwa [e.injective hwe] at hw
    · constructor
      · intro huv
        have : (G₂'.map e.toHom).Adj (e v) (e u) := hmap ▸ ⟨v, u, huv, rfl, rfl⟩
        rcases this with ⟨x, y, hxy, hxv, hyu⟩
        rwa [e.injective hxv, e.injective hyu] at hxy
      · intro huv
        have : (G₁'.map e.toHom).Adj (e v) (e u) := hmap.symm ▸ ⟨v, u, huv, rfl, rfl⟩
        rcases this with ⟨x, y, hxy, hxv, hyu⟩
        rwa [e.injective hxv, e.injective hyu] at hxy
  · intro G₂' hG₂'
    simp only [mem_filter, mem_univ, true_and] at hG₂'
    rcases hG₂' with ⟨⟨φ⟩, hr⟩
    refine ⟨G₂'.map e.symm.toHom, ?_, subgraph_map_symm_map e G₂'⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨⟨φ.trans (subgraphMapIso e.symm G₂')⟩,
      (isRainbow_pullback_iff c e.toEmbedding _).2 (by rwa [subgraph_map_symm_map e G₂'])⟩

/-! ### Exact Copy Counts and Edge Counts in Complete Graphs -/

/-- The number of edges of the complete graph `K_n` is `n.choose 2`. -/
lemma card_edgeFinset_top (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
  simpa using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

/-- The cardinality of the edge set of `K_n` is `n.choose 2`. -/
lemma card_edgeSet_top (n : ℕ) :
    Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2 := by
  rw [← Set.toFinset_card, ← SimpleGraph.edgeFinset, card_edgeFinset_top]

/-- Every simple graph on `W` has at most `(|W|).choose 2` edges. -/
lemma card_edgeFinset_le_choose_two {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : H.edgeFinset.card ≤ (Fintype.card W).choose 2 := by
  classical
  have hle : H.edgeFinset ⊆ (⊤ : SimpleGraph W).edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono (le_top : H ≤ ⊤) he
  calc H.edgeFinset.card ≤ (⊤ : SimpleGraph W).edgeFinset.card := Finset.card_le_card hle
    _ = (Fintype.card W).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- The automorphism group of a finite graph is finite. -/
private lemma finite_iso_self {W : Type*} [Finite W] (H : SimpleGraph W) : Finite (H ≃g H) :=
  Finite.of_injective (fun φ : H ≃g H => φ.toEquiv)
    (fun _ _ h => by ext x; exact congrArg (· x) h)

/-- The automorphism group of `K_t` has cardinality `t!`. -/
lemma natCard_iso_top (t : ℕ) :
    Nat.card ((⊤ : SimpleGraph (Fin t)) ≃g (⊤ : SimpleGraph (Fin t))) = t.factorial := by
  let e : ((⊤ : SimpleGraph (Fin t)) ≃g (⊤ : SimpleGraph (Fin t))) ≃ Equiv.Perm (Fin t) :=
    { toFun := fun φ => φ.toEquiv
      invFun := fun σ => ⟨σ, by intro a b; simp [σ.injective.eq_iff]⟩
      left_inv := fun φ => by ext x; rfl
      right_inv := fun σ => by ext x; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Exact formula relating the number of unlabelled copies of `H` in `K_n` to the falling factorial
`n.descFactorial |V(H)|` and `|Aut(H)|`. -/
theorem copyCount_top_mul_natCard_aut {W : Type*} [Fintype W] (H : SimpleGraph W) (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).copyCount H * Nat.card (H ≃g H) =
      n.descFactorial (Fintype.card W) := by
  classical
  have : Finite (H ≃g H) := finite_iso_self H
  let : Fintype (H ≃g H) := Fintype.ofFinite (H ≃g H)
  have hcopyEquiv : H.Copy (⊤ : SimpleGraph (Fin n)) ≃ (W ↪ Fin n) :=
    { toFun := fun f => f.toEmbedding
      invFun := fun f =>
        ⟨⟨f, fun {u v} huv => f.injective.ne (H.ne_of_adj huv)⟩, f.injective⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun f => by ext x; rfl }
  have hcardCopy : Fintype.card (H.Copy (⊤ : SimpleGraph (Fin n))) =
      n.descFactorial (Fintype.card W) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr hcopyEquiv, Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin]
  rw [← hcardCopy, SimpleGraph.copyCount_eq_card_image_copyToSubgraph, Nat.card_eq_fintype_card]
  have hfiber : ∀ G' ∈ (Finset.univ : Finset (H.Copy (⊤ : SimpleGraph (Fin n)))).image
      SimpleGraph.Copy.toSubgraph,
      ((Finset.univ : Finset (H.Copy (⊤ : SimpleGraph (Fin n)))).filter
        (fun f => f.toSubgraph = G')).card = Fintype.card (H ≃g H) := by
    intro G' hG'
    rcases Finset.mem_image.1 hG' with ⟨f₀, _, rfl⟩
    refine (Finset.card_bij (fun (σ : H ≃g H) _ => f₀.comp σ.toCopy) ?_ ?_ ?_).symm
    · intro σ _
      simp only [mem_filter, mem_univ, true_and]
      ext v u
      · constructor
        · rintro ⟨w, _, hw⟩
          exact ⟨σ w, trivial, hw⟩
        · rintro ⟨w, _, hw⟩
          refine ⟨σ.symm w, trivial, ?_⟩
          simpa [Copy.comp_apply] using hw
      · constructor
        · rintro ⟨a, b, hab, rfl, rfl⟩
          exact ⟨σ a, σ b, σ.map_rel_iff.2 hab, rfl, rfl⟩
        · rintro ⟨a, b, hab, rfl, rfl⟩
          refine ⟨σ.symm a, σ.symm b, σ.symm.map_rel_iff.2 hab, ?_, ?_⟩ <;>
            simp [Copy.comp_apply]
    · intro σ₁ _ σ₂ _ hEq
      ext w
      have hw : f₀ (σ₁ w) = f₀ (σ₂ w) := by
        simpa [Copy.comp_apply] using congrArg (fun f : H.Copy _ => f w) hEq
      exact f₀.injective hw
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      have hverts : ∀ w : W, ∃ w' : W, f₀ w' = f w := by
        intro w
        have hw : f w ∈ f.toSubgraph.verts := ⟨w, trivial, rfl⟩
        rw [hf] at hw
        rcases hw with ⟨w', _, hw'⟩
        exact ⟨w', hw'⟩
      have hverts' : ∀ w' : W, ∃ w : W, f w = f₀ w' := by
        intro w'
        have hw' : f₀ w' ∈ f₀.toSubgraph.verts := ⟨w', trivial, rfl⟩
        rw [← hf] at hw'
        rcases hw' with ⟨w, _, hw⟩
        exact ⟨w, hw⟩
      let toF : W → W := fun w => Classical.choose (hverts w)
      have htoF : ∀ w, f₀ (toF w) = f w := fun w => Classical.choose_spec (hverts w)
      let invF : W → W := fun w' => Classical.choose (hverts' w')
      have hinvF : ∀ w', f (invF w') = f₀ w' := fun w' => Classical.choose_spec (hverts' w')
      let σ : H ≃g H :=
        { toFun := toF
          invFun := invF
          left_inv := fun w => f.injective (by
            change f (invF (toF w)) = f w
            rw [hinvF, htoF])
          right_inv := fun w' => f₀.injective (by
            change f₀ (toF (invF w')) = f₀ w'
            rw [htoF, hinvF])
          map_rel_iff' := by
            intro a b
            have hadj : f.toSubgraph.Adj (f a) (f b) ↔ f₀.toSubgraph.Adj (f a) (f b) := by
              rw [hf]
            have h1 : f.toSubgraph.Adj (f a) (f b) ↔ H.Adj a b := by
              constructor
              · rintro ⟨x, y, hxy, hxa, hyb⟩
                rwa [f.injective hxa, f.injective hyb] at hxy
              · intro hab; exact ⟨a, b, hab, rfl, rfl⟩
            have h2 : f₀.toSubgraph.Adj (f a) (f b) ↔ H.Adj (toF a) (toF b) := by
              rw [← htoF a, ← htoF b]
              constructor
              · rintro ⟨x, y, hxy, hxa, hyb⟩
                rwa [f₀.injective hxa, f₀.injective hyb] at hxy
              · intro hab; exact ⟨toF a, toF b, hab, rfl, rfl⟩
            exact (h2.symm.trans hadj.symm).trans h1 }
      refine ⟨σ, Finset.mem_univ σ, ?_⟩
      ext w
      exact congrArg Fin.val (htoF w)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (H.Copy (⊤ : SimpleGraph (Fin n)))))
    (t := (Finset.univ : Finset (H.Copy (⊤ : SimpleGraph (Fin n)))).image
      SimpleGraph.Copy.toSubgraph)
    (f := SimpleGraph.Copy.toSubgraph)
    (fun f hf => Finset.mem_image_of_mem _ hf)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- The number of copies of `K_t` in `K_n` is `n.choose t`. -/
theorem copyCount_top_completeGraph (n t : ℕ) :
    (⊤ : SimpleGraph (Fin n)).copyCount (⊤ : SimpleGraph (Fin t)) = n.choose t := by
  have h := copyCount_top_mul_natCard_aut (⊤ : SimpleGraph (Fin t)) n
  rw [natCard_iso_top, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose,
    mul_comm (t.factorial)] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos t) h

/-- Positive copy count of `H` in `K_n` whenever `|V(H)| ≤ n`. -/
lemma copyCount_top_pos {W : Type*} [Fintype W] (H : SimpleGraph W) {n : ℕ}
    (hn : Fintype.card W ≤ n) : 0 < (⊤ : SimpleGraph (Fin n)).copyCount H := by
  have h := copyCount_top_mul_natCard_aut H n
  have hpos : 0 < n.descFactorial (Fintype.card W) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos hn)
  by_contra h0
  have hzero : (⊤ : SimpleGraph (Fin n)).copyCount H = 0 := by omega
  rw [hzero, zero_mul] at h
  omega

/-- Recurrence relating `copyCount (K_{n+1}) H` and `copyCount (K_n) H`. -/
lemma copyCount_top_succ_mul {W : Type*} [Fintype W] (H : SimpleGraph W) {n : ℕ}
    (hn : Fintype.card W ≤ n) :
    (n + 1 - Fintype.card W) * (⊤ : SimpleGraph (Fin (n + 1))).copyCount H =
      (n + 1) * (⊤ : SimpleGraph (Fin n)).copyCount H := by
  have : Finite (H ≃g H) := finite_iso_self H
  have : Nonempty (H ≃g H) := ⟨SimpleGraph.Iso.refl⟩
  have haut : 0 < Nat.card (H ≃g H) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right haut
  rw [mul_assoc, copyCount_top_mul_natCard_aut, mul_assoc, copyCount_top_mul_natCard_aut]
  have hdesc : ∀ t : ℕ, t ≤ n →
      (n + 1 - t) * (n + 1).descFactorial t = (n + 1) * n.descFactorial t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      have hih := ih (by omega)
      calc (n + 1 - (t + 1)) * ((n + 1 - t) * (n + 1).descFactorial t)
          = (n + 1 - (t + 1)) * ((n + 1) * n.descFactorial t) := by rw [hih]
        _ = (n + 1) * ((n - t) * n.descFactorial t) := by
            have : n + 1 - (t + 1) = n - t := by omega
            rw [this]; ring
  exact hdesc (Fintype.card W) hn

/-! ### Maximum Rainbow Copies and Surjectivity Equivalence -/

/-- The maximum number $M_{\mathrm{rb}}(H; n, r)$ of rainbow copies of `H` over all surjective
`r`-colorings of $E(K_n)$. -/
noncomputable def maxRainbowCopies {W : Type*} (H : SimpleGraph W) (n r : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (SimpleGraph.TopEdgeLabeling (Fin n) (Fin r))).filter
    (fun c => Function.Surjective (fun e => c e))).sup (fun c => rainbowCopyCount H c)

/-- The maximum number of rainbow copies of `H` over all (not necessarily surjective)
`r`-colorings of $E(K_n)$. -/
noncomputable def maxRainbowCopiesAll {W : Type*} (H : SimpleGraph W) (n r : ℕ) : ℕ := by
  classical
  exact (Finset.univ : Finset (SimpleGraph.TopEdgeLabeling (Fin n) (Fin r))).sup
    (fun c => rainbowCopyCount H c)

lemma rainbowCopyCount_le_maxRainbowCopies {W : Type*} (H : SimpleGraph W) {n r : ℕ}
    (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r))
    (hc : Function.Surjective (fun e => c e)) :
    rainbowCopyCount H c ≤ maxRainbowCopies H n r := by
  classical
  unfold maxRainbowCopies
  have hmem : c ∈ (Finset.univ : Finset (SimpleGraph.TopEdgeLabeling (Fin n) (Fin r))).filter
      (fun c => Function.Surjective (fun e => c e)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩
  exact Finset.le_sup (f := fun c => rainbowCopyCount H c) hmem

lemma rainbowCopyCount_le_maxRainbowCopiesAll {W : Type*} (H : SimpleGraph W) {n r : ℕ}
    (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r)) :
    rainbowCopyCount H c ≤ maxRainbowCopiesAll H n r := by
  classical
  unfold maxRainbowCopiesAll
  exact Finset.le_sup (f := fun c => rainbowCopyCount H c) (Finset.mem_univ c)

lemma maxRainbowCopies_le_maxRainbowCopiesAll {W : Type*} (H : SimpleGraph W) (n r : ℕ) :
    maxRainbowCopies H n r ≤ maxRainbowCopiesAll H n r := by
  classical
  unfold maxRainbowCopies maxRainbowCopiesAll
  exact Finset.sup_mono (Finset.filter_subset _ _)

lemma maxRainbowCopiesAll_le_copyCount {W : Type*} (H : SimpleGraph W) (n r : ℕ) :
    maxRainbowCopiesAll H n r ≤ (⊤ : SimpleGraph (Fin n)).copyCount H := by
  classical
  unfold maxRainbowCopiesAll
  exact Finset.sup_le fun c _ => rainbowCopyCount_le_copyCount H c

lemma exists_rainbowCopyCount_eq_maxRainbowCopiesAll {W : Type*} (H : SimpleGraph W)
    {n r : ℕ} (hr : 1 ≤ r) :
    ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r),
      rainbowCopyCount H c = maxRainbowCopiesAll H n r := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hne : (Finset.univ : Finset (SimpleGraph.TopEdgeLabeling (Fin n) (Fin r))).Nonempty :=
    Finset.univ_nonempty
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup _ hne (fun c => rainbowCopyCount H c)
  exact ⟨c, hc.symm⟩

/-- Any edge-coloring of `K_n` with `r` colors can be modified into a surjective `r`-coloring
without decreasing the number of rainbow copies of `H`, provided `r ≤ n.choose 2`. -/
theorem exists_surjective_rainbowCopyCount_ge {W : Type*} (H : SimpleGraph W) {n r : ℕ}
    (hr : r ≤ n.choose 2) (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r)) :
    ∃ c' : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r),
      Function.Surjective (fun e => c' e) ∧
        rainbowCopyCount H c ≤ rainbowCopyCount H c' := by
  classical
  have haux : ∀ k : ℕ, ∀ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r),
      r - (Finset.univ.image (fun e => c e)).card = k →
      ∃ c' : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r),
        Function.Surjective (fun e => c' e) ∧
          rainbowCopyCount H c ≤ rainbowCopyCount H c' := by
    intro k
    induction k with
    | zero =>
      intro c hk
      refine ⟨c, ?_, le_rfl⟩
      have hcard : (Finset.univ.image (fun e => c e)).card = Fintype.card (Fin r) := by
        have hle : (Finset.univ.image (fun e => c e)).card ≤ r := by
          simpa using Finset.card_le_univ (Finset.univ.image (fun e => c e))
        rw [Fintype.card_fin]
        omega
      have huniv : Finset.univ.image (fun e => c e) = Finset.univ :=
        Finset.eq_univ_of_card _ hcard
      intro j
      have hj : j ∈ Finset.univ.image (fun e => c e) := by rw [huniv]; exact Finset.mem_univ j
      rcases Finset.mem_image.1 hj with ⟨e, _, he⟩
      exact ⟨e, he⟩
    | succ k ih =>
      intro c hk
      have hlt : (Finset.univ.image (fun e => c e)).card < r := by omega
      have hltE : (Finset.univ.image (fun e => c e)).card <
          (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet).card := by
        rw [Finset.card_univ, card_edgeSet_top]
        omega
      obtain ⟨e₁, _, e₂, _, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hltE
          (fun x _ => Finset.mem_image_of_mem (fun e => c e) (Finset.mem_univ x))
      have hne_univ : Finset.univ.image (fun e => c e) ≠ Finset.univ := by
        intro hEq
        have := congrArg Finset.card hEq
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨j, hj⟩ : ∃ j : Fin r, j ∉ Finset.univ.image (fun e => c e) := by
        by_contra h
        push Not at h
        exact hne_univ (Finset.eq_univ_iff_forall.2 h)
      let c₁ : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r) :=
        fun e => if e = e₁ then j else c e
      have hc₁_im : Finset.univ.image (fun e => c₁ e) =
          insert j (Finset.univ.image (fun e => c e)) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨e, rfl⟩
          by_cases he : e = e₁
          · left; simp [c₁, he]
          · right; exact ⟨e, by simp [c₁, he]⟩
        · rintro (rfl | ⟨e, rfl⟩)
          · exact ⟨e₁, by simp [c₁]⟩
          · by_cases he : e = e₁
            · exact ⟨e₂, by simp [c₁, hne.symm, he, heq]⟩
            · exact ⟨e, by simp [c₁, he]⟩
      have hcard₁ : (Finset.univ.image (fun e => c₁ e)).card =
          (Finset.univ.image (fun e => c e)).card + 1 := by
        rw [hc₁_im, Finset.card_insert_of_notMem hj]
      have hmono : rainbowCopyCount H c ≤ rainbowCopyCount H c₁ := by
        rw [rainbowCopyCount_eq_card_filter, rainbowCopyCount_eq_card_filter]
        refine Finset.card_le_card ?_
        intro G' hG'
        simp only [mem_filter, mem_univ, true_and] at hG' ⊢
        refine ⟨hG'.1, ?_⟩
        intro a b ha hb hab
        by_cases ha1 : a = e₁
        · by_cases hb1 : b = e₁
          · rw [ha1, hb1]
          · exfalso
            have hab' : j = c b := by simpa [c₁, ha1, hb1] using hab
            exact hj (Finset.mem_image.2 ⟨b, Finset.mem_univ b, hab'.symm⟩)
        · by_cases hb1 : b = e₁
          · exfalso
            have hab' : c a = j := by simpa [c₁, ha1, hb1] using hab
            exact hj (Finset.mem_image.2 ⟨a, Finset.mem_univ a, hab'⟩)
          · have hab' : c a = c b := by simpa [c₁, ha1, hb1] using hab
            exact hG'.2 ha hb hab'
      obtain ⟨c', hc'surj, hc'ge⟩ := ih c₁ (by omega)
      exact ⟨c', hc'surj, hmono.trans hc'ge⟩
  exact haux _ c rfl

/-- For `r ≤ n.choose 2`, maximizing rainbow copies over surjective `r`-colorings gives the same
value as maximizing over all `r`-colorings. -/
theorem maxRainbowCopies_eq_maxRainbowCopiesAll {W : Type*} (H : SimpleGraph W) {n r : ℕ}
    (hr : r ≤ n.choose 2) :
    maxRainbowCopies H n r = maxRainbowCopiesAll H n r := by
  apply le_antisymm (maxRainbowCopies_le_maxRainbowCopiesAll H n r)
  by_cases hr0 : r = 0
  · subst hr0
    classical
    unfold maxRainbowCopiesAll
    refine Finset.sup_le ?_
    intro c _
    exact rainbowCopyCount_le_maxRainbowCopies H c (fun x => Fin.elim0 x)
  · obtain ⟨c, hc⟩ := exists_rainbowCopyCount_eq_maxRainbowCopiesAll H (by omega : 1 ≤ r)
    obtain ⟨c', hc'surj, hc'ge⟩ := exists_surjective_rainbowCopyCount_ge H hr c
    rw [← hc]
    exact hc'ge.trans (rainbowCopyCount_le_maxRainbowCopies H c' hc'surj)

/-! ### Rainbow Ramsey Multiplicity Fraction, Monotonicity, and Limit -/

/-- The finite-$n$ rainbow Ramsey multiplicity fraction
$m_{\mathrm{rb}}(H; n, r) = M_{\mathrm{rb}}(H; n, r) / (\text{copies of } H \text{ in } K_n)$. -/
noncomputable def rainbowMultiplicityFrac {W : Type*} (H : SimpleGraph W) (n r : ℕ) : ℝ :=
  (maxRainbowCopies H n r : ℝ) / ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ)

lemma rainbowMultiplicityFrac_def {W : Type*} (H : SimpleGraph W) (n r : ℕ) :
    rainbowMultiplicityFrac H n r =
      (maxRainbowCopies H n r : ℝ) / ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) := by
  unfold rainbowMultiplicityFrac; rfl

lemma rainbowMultiplicityFrac_nonneg {W : Type*} (H : SimpleGraph W) (n r : ℕ) :
    0 ≤ rainbowMultiplicityFrac H n r := by
  unfold rainbowMultiplicityFrac; positivity

lemma rainbowMultiplicityFrac_le_one {W : Type*} (H : SimpleGraph W) (n r : ℕ) :
    rainbowMultiplicityFrac H n r ≤ 1 := by
  unfold rainbowMultiplicityFrac
  have hle : maxRainbowCopies H n r ≤ (⊤ : SimpleGraph (Fin n)).copyCount H :=
    (maxRainbowCopies_le_maxRainbowCopiesAll H n r).trans (maxRainbowCopiesAll_le_copyCount H n r)
  by_cases h0 : (⊤ : SimpleGraph (Fin n)).copyCount H = 0
  · simp [h0]
  · rw [div_le_one (by positivity)]
    exact_mod_cast hle

/-- Double-counting inequality for `maxRainbowCopiesAll`: removing each vertex of `K_{n+1}` in turn
yields `(n + 1 - |V(H)|) * M(n + 1) ≤ (n + 1) * M(n)`. -/
theorem mul_maxRainbowCopiesAll_succ_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    (n r : ℕ) (hr : 1 ≤ r) :
    (n + 1 - Fintype.card W) * maxRainbowCopiesAll H (n + 1) r ≤
      (n + 1) * maxRainbowCopiesAll H n r := by
  classical
  obtain ⟨c, hc⟩ := exists_rainbowCopyCount_eq_maxRainbowCopiesAll H (n := n + 1) hr
  rw [← hc]
  let R : Finset (⊤ : SimpleGraph (Fin (n + 1))).Subgraph :=
    Finset.univ.filter (fun G' => Nonempty (H ≃g G'.coe) ∧ IsRainbow c G')
  have hRcard : R.card = rainbowCopyCount H c := by
    rw [rainbowCopyCount_eq_card_filter]
  have hfiber : ∀ v : Fin (n + 1),
      (R.filter (fun G' => v ∉ G'.verts)).card =
        rainbowCopyCount H (c.pullback (Fin.succAboveEmb v)) := by
    intro v
    rw [rainbowCopyCount_eq_card_filter]
    symm
    let emb : (⊤ : SimpleGraph (Fin n)) ↪g (⊤ : SimpleGraph (Fin (n + 1))) :=
      ⟨Fin.succAboveEmb v, by intro a b; simp⟩
    refine Finset.card_bij (fun G' _ => G'.map emb.toHom) ?_ ?_ ?_
    · intro G' hG'
      simp only [mem_filter, mem_univ, true_and] at hG'
      rcases hG' with ⟨⟨φ⟩, hrG⟩
      simp only [mem_filter, R, mem_univ, true_and]
      refine ⟨⟨⟨φ.trans ?_⟩, ?_⟩, ?_⟩
      · exact
          { toEquiv :=
              { toFun := fun x => ⟨emb x.1, ⟨x.1, x.2, rfl⟩⟩
                invFun := fun y => ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
                left_inv := fun x => Subtype.ext (emb.injective
                  (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : ∃ a ∈ G'.verts, emb a = emb x.1)).2)
                right_inv := fun y => Subtype.ext (Classical.choose_spec y.2).2 }
            map_rel_iff' := by
              intro a b
              constructor
              · rintro ⟨x, y, hxy, hx, hy⟩
                rwa [emb.injective hx, emb.injective hy] at hxy
              · intro hab; exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
      · exact (isRainbow_pullback_iff c emb G').1 hrG
      · rintro ⟨a, _, ha⟩
        exact Fin.succAbove_ne v a ha
    · intro G₁' _ G₂' _ hmap
      ext x y
      · constructor
        · intro hx
          have : emb x ∈ (G₂'.map emb.toHom).verts := hmap ▸ ⟨x, hx, rfl⟩
          rcases this with ⟨z, hz, hzx⟩
          rwa [emb.injective hzx] at hz
        · intro hx
          have : emb x ∈ (G₁'.map emb.toHom).verts := hmap.symm ▸ ⟨x, hx, rfl⟩
          rcases this with ⟨z, hz, hzx⟩
          rwa [emb.injective hzx] at hz
      · constructor
        · intro hxy
          have : (G₂'.map emb.toHom).Adj (emb x) (emb y) := hmap ▸ ⟨x, y, hxy, rfl, rfl⟩
          rcases this with ⟨a, b, hab, hax, hby⟩
          rwa [emb.injective hax, emb.injective hby] at hab
        · intro hxy
          have : (G₁'.map emb.toHom).Adj (emb x) (emb y) := hmap.symm ▸ ⟨x, y, hxy, rfl, rfl⟩
          rcases this with ⟨a, b, hab, hax, hby⟩
          rwa [emb.injective hax, emb.injective hby] at hab
    · intro G' hG'
      simp only [mem_filter, R, mem_univ, true_and] at hG'
      rcases hG' with ⟨⟨⟨φ⟩, hrG⟩, hv⟩
      let G₀ : (⊤ : SimpleGraph (Fin n)).Subgraph :=
        { verts := {a : Fin n | emb a ∈ G'.verts}
          Adj := fun a b => G'.Adj (emb a) (emb b)
          adj_sub := fun hab => emb.map_rel_iff.1 (G'.adj_sub hab)
          edge_vert := fun hab => G'.edge_vert hab
          symm := ⟨fun _ _ hab => G'.symm.symm _ _ hab⟩ }
      have hmap : G₀.map emb.toHom = G' := by
        ext x y
        · constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hx
            have hxv : x ≠ v := fun h => hv (h ▸ hx)
            obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxv
            exact ⟨a, hx, rfl⟩
        · constructor
          · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
          · intro hxy
            have hxv : x ≠ v := fun h => hv (h ▸ G'.edge_vert hxy)
            have hyv : y ≠ v := fun h => hv (h ▸ G'.edge_vert hxy.symm)
            obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxv
            obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hyv
            exact ⟨a, b, hxy, rfl, rfl⟩
      refine ⟨G₀, ?_, hmap⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨φ.trans ?_⟩, (isRainbow_pullback_iff c emb G₀).2 (by rwa [hmap])⟩
      have hne_v : ∀ x : G'.verts, x.1 ≠ v := fun x h => hv (h ▸ x.2)
      let invV : G'.verts → G₀.verts := fun x =>
        ⟨Classical.choose (Fin.exists_succAbove_eq (hne_v x)), by
          have hspec := Classical.choose_spec (Fin.exists_succAbove_eq (hne_v x))
          change emb _ ∈ G'.verts
          change v.succAbove _ ∈ G'.verts
          rw [hspec]; exact x.2⟩
      have hinvV : ∀ x : G'.verts, emb (invV x).1 = x.1 := fun x =>
        Classical.choose_spec (Fin.exists_succAbove_eq (hne_v x))
      exact
        { toEquiv :=
            { toFun := invV
              invFun := fun a => ⟨emb a.1, a.2⟩
              left_inv := fun x => Subtype.ext (hinvV x)
              right_inv := fun a => Subtype.ext (emb.injective (hinvV ⟨emb a.1, a.2⟩)) }
          map_rel_iff' := by
            intro x y
            change G'.Adj (emb (invV x).1) (emb (invV y).1) ↔ G'.Adj x.1 y.1
            rw [hinvV x, hinvV y] }
  have hsum :
      ∑ v : Fin (n + 1), (R.filter (fun G' => v ∉ G'.verts)).card =
        (n + 1 - Fintype.card W) * R.card := by
    calc ∑ v : Fin (n + 1), (R.filter (fun G' => v ∉ G'.verts)).card
        = ∑ v : Fin (n + 1), ∑ G' ∈ R, if v ∉ G'.verts then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      _ = ∑ G' ∈ R, ∑ v : Fin (n + 1), if v ∉ G'.verts then 1 else 0 := Finset.sum_comm
      _ = ∑ G' ∈ R, (Finset.univ.filter (fun v : Fin (n + 1) => v ∉ G'.verts)).card := by
            refine Finset.sum_congr rfl fun G' _ => (Finset.card_filter _ _).symm
      _ = ∑ _G' ∈ R, (n + 1 - Fintype.card W) := by
            refine Finset.sum_congr rfl fun G' hG' => ?_
            simp only [R, mem_filter, mem_univ, true_and] at hG'
            rcases hG'.1 with ⟨φ⟩
            have hcardV : (Finset.univ.filter (fun v : Fin (n + 1) => v ∈ G'.verts)).card =
                Fintype.card W := by
              have hEq : (Finset.univ.filter (fun v : Fin (n + 1) => v ∈ G'.verts)) =
                  G'.verts.toFinset := by ext v; simp
              rw [hEq, Set.toFinset_card]
              exact (Fintype.card_congr φ.toEquiv).symm
            have hadd : (Finset.univ.filter (fun v : Fin (n + 1) => v ∈ G'.verts)).card +
                (Finset.univ.filter (fun v : Fin (n + 1) => v ∉ G'.verts)).card = n + 1 := by
              rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
              have h1 : ∀ v : Fin (n + 1),
                  (if v ∈ G'.verts then 1 else 0) + (if v ∉ G'.verts then 1 else 0) = 1 := by
                intro v; by_cases hv : v ∈ G'.verts <;> simp [hv]
              rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_one]
            omega
      _ = (n + 1 - Fintype.card W) * R.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hRcard, ← hsum]
  calc ∑ v : Fin (n + 1), (R.filter (fun G' => v ∉ G'.verts)).card
      = ∑ v : Fin (n + 1), rainbowCopyCount H (c.pullback (Fin.succAboveEmb v)) :=
          Finset.sum_congr rfl fun v _ => hfiber v
    _ ≤ ∑ _v : Fin (n + 1), maxRainbowCopiesAll H n r :=
          Finset.sum_le_sum fun v _ => rainbowCopyCount_le_maxRainbowCopiesAll H _
    _ = (n + 1) * maxRainbowCopiesAll H n r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- One-step monotonicity of `rainbowMultiplicityFrac H n r` once `|V(H)| ≤ n` and
`r ≤ n.choose 2`. -/
theorem rainbowMultiplicityFrac_succ_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    {n r : ℕ} (hn : Fintype.card W ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n.choose 2) :
    rainbowMultiplicityFrac H (n + 1) r ≤ rainbowMultiplicityFrac H n r := by
  unfold rainbowMultiplicityFrac
  have hrn1 : r ≤ (n + 1).choose 2 := hrn.trans (Nat.choose_le_choose 2 (Nat.le_succ n))
  rw [maxRainbowCopies_eq_maxRainbowCopiesAll H hrn1,
      maxRainbowCopies_eq_maxRainbowCopiesAll H hrn]
  have hpos1 : (0 : ℝ) < ((⊤ : SimpleGraph (Fin (n + 1))).copyCount H : ℝ) := by
    exact_mod_cast copyCount_top_pos H (by omega)
  have hpos0 : (0 : ℝ) < ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) := by
    exact_mod_cast copyCount_top_pos H hn
  rw [div_le_div_iff₀ hpos1 hpos0]
  have hposSub : (0 : ℝ) < ((n + 1 - Fintype.card W : ℕ) : ℝ) := by
    have : 0 < n + 1 - Fintype.card W := by omega
    exact_mod_cast this
  have hmul : ((n + 1 - Fintype.card W : ℕ) : ℝ) * (maxRainbowCopiesAll H (n + 1) r : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * (maxRainbowCopiesAll H n r : ℝ) := by
    exact_mod_cast mul_maxRainbowCopiesAll_succ_le H n r hr
  have hcnt : ((n + 1 - Fintype.card W : ℕ) : ℝ) *
      ((⊤ : SimpleGraph (Fin (n + 1))).copyCount H : ℝ) =
      ((n + 1 : ℕ) : ℝ) * ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) := by
    exact_mod_cast copyCount_top_succ_mul H hn
  have h1 : ((n + 1 - Fintype.card W : ℕ) : ℝ) *
      ((maxRainbowCopiesAll H (n + 1) r : ℝ) * ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ)) ≤
      ((n + 1 - Fintype.card W : ℕ) : ℝ) *
      ((maxRainbowCopiesAll H n r : ℝ) * ((⊤ : SimpleGraph (Fin (n + 1))).copyCount H : ℝ)) := by
    calc ((n + 1 - Fintype.card W : ℕ) : ℝ) *
          ((maxRainbowCopiesAll H (n + 1) r : ℝ) * ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ))
        = (((n + 1 - Fintype.card W : ℕ) : ℝ) * (maxRainbowCopiesAll H (n + 1) r : ℝ)) *
          ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) := by ring
      _ ≤ (((n + 1 : ℕ) : ℝ) * (maxRainbowCopiesAll H n r : ℝ)) *
          ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) :=
            mul_le_mul_of_nonneg_right hmul hpos0.le
      _ = (maxRainbowCopiesAll H n r : ℝ) *
          (((n + 1 : ℕ) : ℝ) * ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ)) := by ring
      _ = (maxRainbowCopiesAll H n r : ℝ) *
          (((n + 1 - Fintype.card W : ℕ) : ℝ) *
            ((⊤ : SimpleGraph (Fin (n + 1))).copyCount H : ℝ)) := by rw [← hcnt]
      _ = ((n + 1 - Fintype.card W : ℕ) : ℝ) *
          ((maxRainbowCopiesAll H n r : ℝ) *
            ((⊤ : SimpleGraph (Fin (n + 1))).copyCount H : ℝ)) := by ring
  exact le_of_mul_le_mul_left h1 hposSub

/-- Eventual antitonicity of `rainbowMultiplicityFrac H n r`. -/
theorem rainbowMultiplicityFrac_antitone {W : Type*} [Fintype W] (H : SimpleGraph W)
    {m n r : ℕ} (hm : Fintype.card W ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m.choose 2) (hmn : m ≤ n) :
    rainbowMultiplicityFrac H n r ≤ rainbowMultiplicityFrac H m r := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have h1 := rainbowMultiplicityFrac_succ_le H (hm.trans hmk) hr
      (hrm.trans (Nat.choose_le_choose 2 hmk))
    exact h1.trans ih

private lemma le_choose_two_succ (r : ℕ) (hr : 1 ≤ r) : r ≤ (r + 1).choose 2 := by
  rw [Nat.choose_two_right]
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub]
  have hmul : 2 * r ≤ (r + 1) * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- The $r$-rainbow Ramsey multiplicity constant $m_{\mathrm{rb}}(H; r) = \lim_{n \to \infty}
m_{\mathrm{rb}}(H; n, r)$ (Equation `def-rb-limit`, line 109). -/
noncomputable def rainbowMultiplicityConst {W : Type*} (H : SimpleGraph W) (r : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n => rainbowMultiplicityFrac H n r)

lemma rainbowMultiplicityConst_def {W : Type*} (H : SimpleGraph W) (r : ℕ) :
    rainbowMultiplicityConst H r =
      Filter.limUnder Filter.atTop (fun n => rainbowMultiplicityFrac H n r) := by
  unfold rainbowMultiplicityConst; rfl

/-- The sequence `m_rb(H; n, r)` converges to `m_rb(H; r)` as `n → ∞` for every finite graph `H`
and every `r ≥ 1` (Section 1, lines 113–115). -/
theorem tendsto_rainbowMultiplicityFrac {W : Type*} [Finite W] (H : SimpleGraph W)
    {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n => rainbowMultiplicityFrac H n r) atTop
      (𝓝 (rainbowMultiplicityConst H r)) := by
  let : Fintype W := Fintype.ofFinite W
  let N₀ : ℕ := max (Fintype.card W) (r + 1)
  have hN₀W : Fintype.card W ≤ N₀ := le_max_left _ _
  have hN₀r : r ≤ N₀.choose 2 :=
    (le_choose_two_succ r hr).trans (Nat.choose_le_choose 2 (le_max_right _ _))
  have hanti : Antitone (fun k : ℕ => rainbowMultiplicityFrac H (k + N₀) r) := by
    intro a b hab
    exact rainbowMultiplicityFrac_antitone H (by omega) hr
      (hN₀r.trans (Nat.choose_le_choose 2 (by omega))) (by omega)
  have hbdd : BddBelow (Set.range (fun k : ℕ => rainbowMultiplicityFrac H (k + N₀) r)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact rainbowMultiplicityFrac_nonneg H (k + N₀) r
  have htend_shift : Tendsto (fun k : ℕ => rainbowMultiplicityFrac H (k + N₀) r) atTop
      (𝓝 (⨅ k : ℕ, rainbowMultiplicityFrac H (k + N₀) r)) :=
    tendsto_atTop_ciInf hanti hbdd
  have htend : Tendsto (fun n : ℕ => rainbowMultiplicityFrac H n r) atTop
      (𝓝 (⨅ k : ℕ, rainbowMultiplicityFrac H (k + N₀) r)) :=
    (tendsto_add_atTop_iff_nat N₀).1 htend_shift
  have heq : rainbowMultiplicityConst H r = ⨅ k : ℕ, rainbowMultiplicityFrac H (k + N₀) r := by
    rw [rainbowMultiplicityConst_def]
    exact htend.limUnder_eq
  rwa [heq]

/-! ### Expected Proportion in a Uniformly Random Coloring and Rainbow Commonness -/

/-- The expected proportion $\binom{r}{e} e! / r^e$ of rainbow copies of `H` in a uniformly random
`r`-coloring of $E(K_n)$, where $e = |E(H)|$ (Section 1, lines 119–128). -/
noncomputable def expectedRainbowProp {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : ℕ) : ℝ :=
  ((r.choose H.edgeFinset.card * H.edgeFinset.card.factorial : ℕ) : ℝ) /
    (r : ℝ) ^ H.edgeFinset.card

lemma expectedRainbowProp_def {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : ℕ) :
    expectedRainbowProp H r =
      ((r.choose H.edgeFinset.card * H.edgeFinset.card.factorial : ℕ) : ℝ) /
        (r : ℝ) ^ H.edgeFinset.card := by
  unfold expectedRainbowProp; rfl

lemma expectedRainbowProp_eq_descFactorial {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : ℕ) :
    expectedRainbowProp H r =
      (r.descFactorial H.edgeFinset.card : ℝ) / (r : ℝ) ^ H.edgeFinset.card := by
  rw [expectedRainbowProp_def, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]

/-- Exact sum of rainbow copy counts of `H` over all `r`-colorings of $E(K_n)$ (uniformly random
averaging identity). -/
theorem sum_rainbowCopyCount_eq {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (n r : ℕ) :
    ∑ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r), rainbowCopyCount H c =
      (⊤ : SimpleGraph (Fin n)).copyCount H *
        (r.descFactorial H.edgeFinset.card * r ^ (n.choose 2 - H.edgeFinset.card)) := by
  classical
  let copies : Finset (⊤ : SimpleGraph (Fin n)).Subgraph :=
    Finset.univ.filter (fun G' => Nonempty (H ≃g G'.coe))
  have hcopiesCard : copies.card = (⊤ : SimpleGraph (Fin n)).copyCount H := by
    unfold SimpleGraph.copyCount
    convert rfl
  calc ∑ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r), rainbowCopyCount H c
      = ∑ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r),
          ∑ G' ∈ copies, if IsRainbow c G' then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [rainbowCopyCount_eq_card_filter, Finset.card_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun G' _ => ?_
            by_cases h1 : Nonempty (H ≃g G'.coe) <;> simp [h1]
    _ = ∑ G' ∈ copies,
          ∑ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r), if IsRainbow c G' then 1 else 0 :=
            Finset.sum_comm
    _ = ∑ G' ∈ copies,
          (Finset.univ.filter
            (fun c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r) => IsRainbow c G')).card := by
            refine Finset.sum_congr rfl fun G' _ => (Finset.card_filter _ _).symm
    _ = ∑ _G' ∈ copies,
          (r.descFactorial H.edgeFinset.card * r ^ (n.choose 2 - H.edgeFinset.card)) := by
            refine Finset.sum_congr rfl fun G' hG' => ?_
            simp only [copies, mem_filter, mem_univ, true_and] at hG'
            rcases hG' with ⟨φ⟩
            let E := (⊤ : SimpleGraph (Fin n)).edgeSet
            let S : Set E := {e : E | e.1 ∈ G'.edgeSet}
            let eSplit :
                {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r) // IsRainbow c G'} ≃
                  ((S ↪ Fin r) × (({e : E | e ∉ S} : Set E) → Fin r)) :=
              { toFun := fun ⟨c, hc⟩ =>
                  (⟨fun x => c x.1, fun a b hab => Subtype.ext (hc a.2 b.2 hab)⟩,
                   fun y => c y.1)
                invFun := fun ⟨f, g⟩ =>
                  ⟨fun e => if he : e ∈ S then f ⟨e, he⟩ else g ⟨e, he⟩, by
                    intro a b ha hb hab
                    have ha' : a ∈ S := ha
                    have hb' : b ∈ S := hb
                    simp only [ha', hb', ↓reduceDIte] at hab
                    exact congrArg Subtype.val (f.injective hab)⟩
                left_inv := fun ⟨c, _⟩ => by
                  apply Subtype.ext; funext e
                  by_cases he : e ∈ S
                  · simp only [he, ↓reduceDIte]; rfl
                  · simp [he]
                right_inv := fun ⟨f, g⟩ => by
                  apply Prod.ext
                  · ext x; simp
                  · funext x
                    have hx : x.1 ∉ S := x.2
                    simp [hx] }
            have hcardE : Fintype.card E = n.choose 2 := card_edgeSet_top n
            have hSmem : ∀ s : S, ∃ a ∈ G'.coe.edgeSet, Sym2.map Subtype.val a = s.1.1 := by
              intro s
              have hs : s.1.1 ∈ G'.edgeSet := s.2
              rw [← Subgraph.image_coe_edgeSet_coe] at hs
              exact hs
            have hToEdge : ∀ e : H.edgeSet,
                Sym2.map Subtype.val (φ.mapEdgeSet e).1 ∈ G'.edgeSet := by
              intro e
              rw [← Subgraph.image_coe_edgeSet_coe]
              exact ⟨(φ.mapEdgeSet e).1, (φ.mapEdgeSet e).2, rfl⟩
            have hEdgeEquiv : H.edgeSet ≃ S :=
              { toFun := fun e => ⟨⟨_, G'.edgeSet_subset (hToEdge e)⟩, hToEdge e⟩
                invFun := fun s =>
                  φ.symm.mapEdgeSet
                    ⟨Classical.choose (hSmem s), (Classical.choose_spec (hSmem s)).1⟩
                left_inv := fun e => by
                  apply φ.mapEdgeSet.injective
                  apply Subtype.ext
                  have hspec :=
                    Classical.choose_spec (hSmem ⟨⟨_, G'.edgeSet_subset (hToEdge e)⟩, hToEdge e⟩)
                  have hmap := Sym2.map.injective Subtype.val_injective hspec.2
                  change Sym2.map φ (Sym2.map φ.symm _) = _
                  rw [Sym2.map_map]
                  simpa using hmap
                right_inv := fun s => by
                  apply Subtype.ext; apply Subtype.ext
                  have hspec := Classical.choose_spec (hSmem s)
                  change Sym2.map Subtype.val (φ.mapEdgeSet
                    (φ.symm.mapEdgeSet ⟨Classical.choose (hSmem s), hspec.1⟩)).1 = s.1.1
                  have hcancel : φ.mapEdgeSet
                      (φ.symm.mapEdgeSet ⟨Classical.choose (hSmem s), hspec.1⟩) =
                      ⟨Classical.choose (hSmem s), hspec.1⟩ := by
                    apply Subtype.ext
                    change Sym2.map φ (Sym2.map φ.symm _) = _
                    rw [Sym2.map_map]
                    simp
                  rw [hcancel]
                  exact hspec.2 }
            have hcardS : Fintype.card S = H.edgeFinset.card := by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_congr hEdgeEquiv,
                Nat.card_eq_fintype_card, ← Set.toFinset_card]
              rfl
            have hcardSc : Fintype.card ({e : E | e ∉ S} : Set E) =
                n.choose 2 - H.edgeFinset.card := by
              have hsumS : Fintype.card S + Fintype.card ({e : E | e ∉ S} : Set E) =
                  Fintype.card E := by
                rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter,
                  Finset.card_filter, ← Finset.sum_add_distrib]
                have h1 : ∀ e : E,
                    (if e ∈ S then 1 else 0) + (if e ∈ ({x : E | x ∉ S} : Set E) then 1 else 0) =
                      1 := by
                  intro e; by_cases he : e ∈ S <;> simp [he]
                rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_const, Finset.card_univ,
                  smul_eq_mul, mul_one]
              omega
            have hfilt : (Finset.univ.filter
                (fun c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r) => IsRainbow c G')).card =
                Nat.card {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r) // IsRainbow c G'} := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            rw [hfilt, Nat.card_congr eSplit, Nat.card_prod, Nat.card_eq_fintype_card,
              Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fun,
              Fintype.card_fin, hcardS, hcardSc]
    _ = (⊤ : SimpleGraph (Fin n)).copyCount H *
          (r.descFactorial H.edgeFinset.card * r ^ (n.choose 2 - H.edgeFinset.card)) := by
            rw [Finset.sum_const, smul_eq_mul, hcopiesCard]

/-- The rainbow Ramsey multiplicity constant is always at least the uniformly random expectation
$\binom{r}{e} e! / r^e$. -/
theorem expectedRainbowProp_le_rainbowMultiplicityConst {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {r : ℕ} (hr : 1 ≤ r) :
    expectedRainbowProp H r ≤ rainbowMultiplicityConst H r := by
  have htend := tendsto_rainbowMultiplicityFrac H hr
  refine ge_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  refine ⟨max (Fintype.card W) (r + 1), fun n hn => ?_⟩
  have hnW : Fintype.card W ≤ n := le_trans (le_max_left _ _) hn
  have hnr : r ≤ n.choose 2 :=
    (le_choose_two_succ r hr).trans (Nat.choose_le_choose 2 (le_trans (le_max_right _ _) hn))
  have he_le : H.edgeFinset.card ≤ n.choose 2 :=
    (card_edgeFinset_le_choose_two H).trans (Nat.choose_le_choose 2 hnW)
  unfold rainbowMultiplicityFrac
  rw [maxRainbowCopies_eq_maxRainbowCopiesAll H hnr, expectedRainbowProp_eq_descFactorial]
  have hcopyPos : (0 : ℝ) < ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) := by
    exact_mod_cast copyCount_top_pos H hnW
  have hrPos : (0 : ℝ) < (r : ℝ) ^ H.edgeFinset.card := by positivity
  rw [div_le_div_iff₀ hrPos hcopyPos]
  have hsum := sum_rainbowCopyCount_eq H n r
  have hsum_le : ∑ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r), rainbowCopyCount H c ≤
      r ^ (n.choose 2) * maxRainbowCopiesAll H n r := by
    calc ∑ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r), rainbowCopyCount H c
        ≤ ∑ _c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin r), maxRainbowCopiesAll H n r :=
            Finset.sum_le_sum fun c _ => rainbowCopyCount_le_maxRainbowCopiesAll H c
      _ = Fintype.card (SimpleGraph.TopEdgeLabeling (Fin n) (Fin r)) *
            maxRainbowCopiesAll H n r := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = r ^ (n.choose 2) * maxRainbowCopiesAll H n r := by
            rw [SimpleGraph.card_topEdgeLabeling, Fintype.card_fin, Fintype.card_fin]
  rw [hsum] at hsum_le
  have hpow : r ^ (n.choose 2) = r ^ H.edgeFinset.card * r ^ (n.choose 2 - H.edgeFinset.card) := by
    rw [← pow_add, Nat.add_sub_of_le he_le]
  rw [hpow] at hsum_le
  have hpowPos : 0 < r ^ (n.choose 2 - H.edgeFinset.card) := Nat.pow_pos (by omega)
  have hnat : (⊤ : SimpleGraph (Fin n)).copyCount H * r.descFactorial H.edgeFinset.card ≤
      r ^ H.edgeFinset.card * maxRainbowCopiesAll H n r := by
    apply Nat.le_of_mul_le_mul_right _ hpowPos
    calc ((⊤ : SimpleGraph (Fin n)).copyCount H * r.descFactorial H.edgeFinset.card) *
          r ^ (n.choose 2 - H.edgeFinset.card)
        = (⊤ : SimpleGraph (Fin n)).copyCount H *
          (r.descFactorial H.edgeFinset.card * r ^ (n.choose 2 - H.edgeFinset.card)) := by ring
      _ ≤ (r ^ H.edgeFinset.card * r ^ (n.choose 2 - H.edgeFinset.card)) *
          maxRainbowCopiesAll H n r := hsum_le
      _ = (r ^ H.edgeFinset.card * maxRainbowCopiesAll H n r) *
          r ^ (n.choose 2 - H.edgeFinset.card) := by ring
  have hreal : ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) *
      (r.descFactorial H.edgeFinset.card : ℝ) ≤
      (r : ℝ) ^ H.edgeFinset.card * (maxRainbowCopiesAll H n r : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- A graph `H` is $r$-rainbow-common if $m_{\mathrm{rb}}(H; r) = \binom{r}{e} e! / r^e$
(Equation `eq-common`, line 127). -/
def IsRainbowCommon {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ) : Prop :=
  rainbowMultiplicityConst H r = expectedRainbowProp H r

/-- A graph `H` is $r$-rainbow-uncommon if it is not $r$-rainbow-common (Section 1, line 129). -/
def IsRainbowUncommon {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ) : Prop :=
  ¬ IsRainbowCommon H r

lemma isRainbowCommon_def {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ) :
    IsRainbowCommon H r = (rainbowMultiplicityConst H r = expectedRainbowProp H r) := by
  unfold IsRainbowCommon; rfl

@[simp]
lemma isRainbowCommon_iff {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ) :
    IsRainbowCommon H r ↔ rainbowMultiplicityConst H r = expectedRainbowProp H r := by
  unfold IsRainbowCommon; rfl

lemma isRainbowUncommon_def {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ) :
    IsRainbowUncommon H r = ¬ IsRainbowCommon H r := by
  unfold IsRainbowUncommon; rfl

@[simp]
lemma isRainbowUncommon_iff {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ) :
    IsRainbowUncommon H r ↔ rainbowMultiplicityConst H r ≠ expectedRainbowProp H r := by
  unfold IsRainbowUncommon IsRainbowCommon; rfl

/-- Strictly exceeding the uniformly random expectation implies $r$-rainbow-uncommonness. -/
theorem isRainbowUncommon_of_expectedRainbowProp_lt {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {r : ℕ}
    (hlt : expectedRainbowProp H r < rainbowMultiplicityConst H r) :
    IsRainbowUncommon H r := by
  rw [isRainbowUncommon_iff]
  exact ne_of_gt hlt

/-- A graph `H` is *rainbow-common* if it is $r$-rainbow-common for all $r \ge e$ (with $r \ge 1$;
Section 3, lines 468–469). -/
def IsRainbowCommonAll {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  ∀ r : ℕ, 1 ≤ r → H.edgeFinset.card ≤ r → IsRainbowCommon H r

lemma isRainbowCommonAll_def {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    IsRainbowCommonAll H =
      (∀ r : ℕ, 1 ≤ r → H.edgeFinset.card ≤ r → IsRainbowCommon H r) := by
  unfold IsRainbowCommonAll; rfl

/-- Conjecture 1 (Section 3, lines 465–467): A graph $H$ is rainbow-common if and only if $H$ is a
forest (i.e., acyclic). -/
def rainbowCommonForestConjecture : Prop :=
  ∀ (t : ℕ) (H : SimpleGraph (Fin t)) [DecidableRel H.Adj],
    IsRainbowCommonAll H ↔ H.IsAcyclic

end

end Papers.arxiv_2403_04055
