module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15579.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log

/-!
# General Logarithmic and Sub-Threshold $p$-Norm Zarankiewicz Bounds

This module formalizes the bipartite degree-bucketing inequality and the general and sub-threshold
$p$-norm Zarankiewicz upper bounds from Section 7 and Appendix A (`\label{PROP:Zaran-general}`,
lines 1748–1797 and 1851–1996) of
`arXiv:2411.15579` (*Phase transition of degenerate Turán problems in $p$-norms* by Jun Gao, Xizhi
Liu, Jie Ma, and Oleg Pikhurko), proved under standard Lean axioms inside
`namespace Papers.arxiv_2411_15579`.

## Main declarations

- `bipartiteLeftNorm_one`, `bipartiteRightNorm_one`, `bipartiteZarankiewiczBoth_le_add`,
  `bipartiteFamilyPNormTuran_le_bipartiteZarankiewiczBoth`: $1$-norm edge identities, two-sided
  Zarankiewicz additivity, and comparison with the unordered bipartite $p$-norm Turán number.
- `bipartite_divide_log_bound`: $r = 2$ bipartite dyadic degree-bucketing bound.
- `prop_zaran_general`: general $O((m^{1-p(1-\alpha)} n^{p\beta} + m + n^p) \log_2 n)$ bound.
- `claim_zaran_k_ast`: dyadic halving step bound.
- `prop_zaran_p_small`: sub-threshold $p$-norm Zarankiewicz bound for $1 \le p < p_*$.

## Source correspondence

- `arXiv-version.tex`:
  - Section 7 (`lines 1748–1764, 1795–1797`): `bipartiteLeftNorm_one`, `bipartiteRightNorm_one`,
    `bipartiteZarankiewiczBoth_le_add`, `bipartiteFamilyPNormTuran_le_bipartiteZarankiewiczBoth`.
  - Appendix A (`\label{PROP:Zaran-general}`, `lines 1851–1860`): `bipartite_divide_log_bound`,
    `prop_zaran_general`.
  - Appendix A (`\label{CLAIM:Zaran-k-ast}`, `lines 1929–1960`): `claim_zaran_k_ast`.
  - Appendix A (`\label{PROP:Zaran-p-small}`, `lines 1873–1996`): `prop_zaran_p_small`.

## Formalization Notes

1. Eq. `(8)` (`arXiv-version.tex`, line 1903) writes exponent $(p_* - 1)/\delta$ rather than
   $2(p_* - 1)/\delta$ in the proof of `\label{CLAIM:Zaran-k-ast}` (witnessed in
   `counterexample_zaran_k_ast_eq8_factor_two` in `ZarankiewiczCounterexamples.lean`). Both
   `claim_zaran_k_ast` (with doubled exponent $2(p_* - 1)/\delta$) and `prop_zaran_p_small`
   (direct `Tuple.sortDesc` proof of the exact $(p_* - 1)/\delta + 1$ bound) hold faithfully.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter
open scoped SimpleGraph

/-! ### 2. Bipartite Norms, Symmetry, Dyadic Bucketing, and General Log Bound -/

section BipartiteGeneralBound

/-- No two left vertices are adjacent in a `Sum.inl`/`Sum.inr`-bipartite graph. -/
lemma not_adj_inl_inl_of_isBipartiteWith {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (u₁ u₂ : V₁) :
    ¬ G.Adj (.inl u₁) (.inl u₂) := by
  intro hadj
  rcases hbip.2 hadj with ⟨_, ⟨b, hb⟩⟩ | ⟨⟨b, hb⟩, _⟩ <;> cases hb

/-- No two right vertices are adjacent in a `Sum.inl`/`Sum.inr`-bipartite graph. -/
lemma not_adj_inr_inr_of_isBipartiteWith {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (v₁ v₂ : V₂) :
    ¬ G.Adj (.inr v₁) (.inr v₂) := by
  intro hadj
  rcases hbip.2 hadj with ⟨⟨a, ha⟩, _⟩ | ⟨_, ⟨a, ha⟩⟩ <;> cases ha

/-- Degree of a left vertex equals its number of right neighbors. -/
lemma degree_inl_eq_card_filter_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (u : V₁) :
    G.degree (.inl u) = #(univ.filter fun v : V₂ ↦ G.Adj (.inl u) (.inr v)) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hEq : G.neighborFinset (.inl u) =
      (univ.filter fun v : V₂ ↦ G.Adj (.inl u) (.inr v)).image Sum.inr := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hadj
      rcases x with u' | v
      · exact False.elim (not_adj_inl_inl_of_isBipartiteWith hbip u u' hadj)
      · exact ⟨v, hadj, rfl⟩
    · rintro ⟨v, hadj, rfl⟩
      exact hadj
  rw [hEq, card_image_of_injective _ Sum.inr_injective]

/-- Degree of a right vertex equals its number of left neighbors. -/
lemma degree_inr_eq_card_filter_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (v : V₂) :
    G.degree (.inr v) = #(univ.filter fun u : V₁ ↦ G.Adj (.inl u) (.inr v)) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hEq : G.neighborFinset (.inr v) =
      (univ.filter fun u : V₁ ↦ G.Adj (.inl u) (.inr v)).image Sum.inl := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hadj
      rcases x with u | v'
      · exact ⟨u, hadj.symm, rfl⟩
      · exact False.elim (not_adj_inr_inr_of_isBipartiteWith hbip v v' hadj)
    · rintro ⟨u, hadj, rfl⟩
      exact hadj.symm
  rw [hEq, card_image_of_injective _ Sum.inl_injective]

/-- Degree of a left vertex is at most the cardinality of the right part. -/
lemma degree_inl_le_card {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (u : V₁) :
    G.degree (.inl u) ≤ Fintype.card V₂ := by
  rw [degree_inl_eq_card_filter_inr hbip u]
  exact card_le_univ _

/-- Left and right degree sums in a bipartite graph both equal `#G.edgeFinset`. -/
lemma sum_degree_inl_eq_card_edgeFinset {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (∑ u : V₁, G.degree (.inl u)) = #G.edgeFinset ∧
      (∑ v : V₂, G.degree (.inr v)) = #G.edgeFinset := by
  have hlr : (∑ u : V₁, G.degree (.inl u)) = ∑ v : V₂, G.degree (.inr v) := by
    simp_rw [degree_inl_eq_card_filter_inr hbip, degree_inr_eq_card_filter_inl hbip,
      card_eq_sum_ones, sum_filter]
    exact sum_comm
  have htot := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at htot
  omega

/-- For a bipartite graph $G$ on $V_1 \oplus V_2$, $\|G\|_{1, \mathrm{left}} = |G|$. -/
theorem bipartiteLeftNorm_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    bipartiteLeftNorm G 1 = (#G.edgeFinset : ℝ) := by
  classical
  rw [bipartiteLeftNorm_def]
  simp only [Real.rpow_one]
  exact_mod_cast (sum_degree_inl_eq_card_edgeFinset hbip).1

/-- For a bipartite graph $G$ on $V_1 \oplus V_2$, $\|G\|_{1, \mathrm{right}} = |G|$. -/
theorem bipartiteRightNorm_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    bipartiteRightNorm G 1 = (#G.edgeFinset : ℝ) := by
  classical
  rw [bipartiteRightNorm_def]
  simp only [Real.rpow_one]
  exact_mod_cast (sum_degree_inl_eq_card_edgeFinset hbip).2

/-- Two-sided $p$-norm Zarankiewicz bound: $Z_p(m, n, F) \le Z_{p, \mathrm{left}}(m, n, F) +
Z_{p, \mathrm{right}}(m, n, F)$. -/
theorem bipartiteZarankiewiczBoth_le_add {W₁ W₂ : Type*} (m n : ℕ)
    (F : SimpleGraph (W₁ ⊕ W₂)) (p : ℝ) :
    bipartiteZarankiewiczBoth m n F p ≤
      bipartiteZarankiewiczLeft m n F p + bipartiteZarankiewiczRight m n F p := by
  let S := {G : SimpleGraph (Fin m ⊕ Fin n) |
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ ¬ HasBipartiteOrderedCopy F G}
  by_cases hne : S.Nonempty
  · rw [bipartiteZarankiewiczBoth_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨G, ⟨hbip, hfree⟩, rfl⟩
    classical
    dsimp only
    rw [graphNorm_eq_degreePower, ← bipartiteLeftNorm_add_bipartiteRightNorm]
    exact add_le_add (bipartiteLeftNorm_le_bipartiteZarankiewiczLeft hbip hfree p)
      (bipartiteRightNorm_le_bipartiteZarankiewiczRight hbip hfree p)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [bipartiteZarankiewiczBoth_def, bipartiteZarankiewiczLeft_def,
      bipartiteZarankiewiczRight_def]
    change sSup ((fun G ↦ graphNorm G p) '' S) ≤
      sSup ((fun G ↦ bipartiteLeftNorm G p) '' S) +
        sSup ((fun G ↦ bipartiteRightNorm G p) '' S)
    rw [hne]
    simp

/-- Every unordered bipartite $p$-norm Turán number is bounded above by the two-sided ordered
$p$-norm Zarankiewicz number. -/
theorem bipartiteFamilyPNormTuran_le_bipartiteZarankiewiczBoth {m₁ m₂ : ℕ} (m n : ℕ)
    (F : SimpleGraph (Fin m₁ ⊕ Fin m₂)) (p : ℝ) :
    bipartiteFamilyPNormTuran m n
        {⟨m₁ + m₂, F.map finSumFinEquiv.toEmbedding⟩} p ≤
      bipartiteZarankiewiczBoth m n F p := by
  let F' : SimpleGraph (Fin (m₁ + m₂)) := F.map finSumFinEquiv.toEmbedding
  let S₁ := {G : SimpleGraph (Fin m ⊕ Fin n) |
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      ∀ H ∈ ({⟨m₁ + m₂, F'⟩} : Set (Σ k : ℕ, SimpleGraph (Fin k))), H.2.Free G}
  let S₂ := {G : SimpleGraph (Fin m ⊕ Fin n) |
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ ¬ HasBipartiteOrderedCopy F G}
  have hsub : S₁ ⊆ S₂ := by
    intro G ⟨hbip, hfree⟩
    refine ⟨hbip, fun hord ↦ ?_⟩
    have hcont : F ⊑ G := hord.isContained
    have hiso : F ≃g F' := SimpleGraph.Iso.map finSumFinEquiv F
    exact hfree ⟨m₁ + m₂, F'⟩ rfl ((SimpleGraph.isContained_congr hiso .refl).mp hcont)
  by_cases hne : S₁.Nonempty
  · rw [bipartiteFamilyPNormTuran_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨G, hG, rfl⟩
    rw [bipartiteZarankiewiczBoth_def]
    exact le_csSup ((Set.toFinite _).bddAbove) ⟨G, hsub hG, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [bipartiteFamilyPNormTuran_def]
    change sSup ((fun G ↦ graphNorm G p) '' S₁) ≤ bipartiteZarankiewiczBoth m n F p
    rw [hne, Set.image_empty, Real.sSup_empty, bipartiteZarankiewiczBoth_def]
    exact Real.sSup_nonneg (by
      rintro _ ⟨G, _, rfl⟩
      classical
      dsimp only
      rw [graphNorm_eq_degreePower]
      exact G.degreePower_nonneg p)

private def bipartitePullback {U₁ U₂ V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (g₁ : U₁ ↪ V₁) (g₂ : U₂ ↪ V₂) : SimpleGraph (U₁ ⊕ U₂) where
  Adj x y := G.Adj (Sum.map g₁ g₂ x) (Sum.map g₁ g₂ y)
  symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

private lemma isBipartiteWith_bipartitePullback {U₁ U₂ V₁ V₂ : Type*}
    {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (g₁ : U₁ ↪ V₁) (g₂ : U₂ ↪ V₂) :
    (bipartitePullback G g₁ g₂).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, fun x y hadj ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    cases hb
  · rcases x with u | v <;> rcases y with u' | v'
    · exact False.elim (not_adj_inl_inl_of_isBipartiteWith hbip (g₁ u) (g₁ u') hadj)
    · exact Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · exact False.elim (not_adj_inr_inr_of_isBipartiteWith hbip (g₂ v) (g₂ v') hadj)

private lemma not_hasBipartiteOrderedCopy_bipartitePullback {W₁ W₂ U₁ U₂ V₁ V₂ : Type*}
    {F : SimpleGraph (W₁ ⊕ W₂)} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hfree : ¬ HasBipartiteOrderedCopy F G) (g₁ : U₁ ↪ V₁) (g₂ : U₂ ↪ V₂) :
    ¬ HasBipartiteOrderedCopy F (bipartitePullback G g₁ g₂) := by
  intro hord
  rcases hasBipartiteOrderedCopy_iff.mp hord with ⟨f₁, f₂, hadj⟩
  refine hfree (hasBipartiteOrderedCopy_iff.mpr ⟨f₁.trans g₁, f₂.trans g₂, fun x y hxy ↦ ?_⟩)
  have h := hadj x y hxy
  rcases x with w₁ | w₂ <;> rcases y with w₁' | w₂' <;> exact h

/-- Swaps the left and right parts of a bipartite graph on `α ⊕ β`. -/
def swapBipartite {α β : Type*} (G : SimpleGraph (α ⊕ β)) : SimpleGraph (β ⊕ α) where
  Adj x y := G.Adj x.swap y.swap
  symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

@[simp]
lemma swapBipartite_adj {α β : Type*} {G : SimpleGraph (α ⊕ β)} {x y : β ⊕ α} :
    (swapBipartite G).Adj x y ↔ G.Adj x.swap y.swap := Iff.rfl

@[simp]
lemma swapBipartite_swapBipartite {α β : Type*} (G : SimpleGraph (α ⊕ β)) :
    swapBipartite (swapBipartite G) = G := by
  ext a b
  simp

lemma swapBipartite_ne_bot {α β : Type*} {F : SimpleGraph (α ⊕ β)} (hne : F ≠ ⊥) :
    swapBipartite F ≠ ⊥ := by
  intro heq
  apply hne
  ext x y
  constructor <;> intro h
  · have h1 : (swapBipartite F).Adj x.swap y.swap := swapBipartite_adj.mpr (by simpa using h)
    rw [heq] at h1
    exact h1
  · exact False.elim h

/-- Swapping parts preserves the `Sum.inl`/`Sum.inr` bipartition property. -/
lemma isBipartiteWith_swapBipartite {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (swapBipartite G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, fun x y hadj ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    cases hb
  · rcases x with v | u <;> rcases y with v' | u'
    · exact False.elim (not_adj_inr_inr_of_isBipartiteWith hbip v v' hadj)
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · exact Or.inr ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact False.elim (not_adj_inl_inl_of_isBipartiteWith hbip u u' hadj)

/-- Ordered bipartite containment commutes with swapping left and right parts. -/
lemma hasBipartiteOrderedCopy_swapBipartite_iff {W₁ W₂ V₁ V₂ : Type*}
    (F : SimpleGraph (W₁ ⊕ W₂)) (G : SimpleGraph (V₁ ⊕ V₂)) :
    HasBipartiteOrderedCopy (swapBipartite F) (swapBipartite G) ↔
      HasBipartiteOrderedCopy F G := by
  rw [hasBipartiteOrderedCopy_iff, hasBipartiteOrderedCopy_iff]
  constructor
  · rintro ⟨f₂, f₁, hadj⟩
    refine ⟨f₁, f₂, fun x y hxy ↦ ?_⟩
    have h := hadj x.swap y.swap (by simpa [swapBipartite] using hxy)
    rcases x with w₁ | w₂ <;> rcases y with w₁' | w₂' <;> exact h
  · rintro ⟨f₁, f₂, hadj⟩
    refine ⟨f₂, f₁, fun x y hxy ↦ ?_⟩
    have h := hadj x.swap y.swap hxy
    rcases x with w₂ | w₁ <;> rcases y with w₂' | w₁' <;> exact h

/-- Left $p$-norm of `swapBipartite G` equals the right $p$-norm of `G`. -/
lemma bipartiteLeftNorm_swapBipartite {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (p : ℝ) :
    bipartiteLeftNorm (swapBipartite G) p = bipartiteRightNorm G p := by
  classical
  rw [bipartiteLeftNorm_def, bipartiteRightNorm_def]
  refine sum_congr rfl fun v _ ↦ ?_
  congr 2
  rw [← (swapBipartite G).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine card_bij (fun x _ ↦ x.swap) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ h ↦ by simpa using congrArg Sum.swap h)
    fun y hy ↦ ⟨y.swap, ?_, Sum.swap_swap y⟩
  · exact (G.mem_neighborFinset (.inr v) x.swap).mpr
      (((swapBipartite G).mem_neighborFinset (.inl v) x).mp hx)
  · rw [(swapBipartite G).mem_neighborFinset]
    change G.Adj (Sum.inl v).swap y.swap.swap
    rw [Sum.swap_swap]
    exact (G.mem_neighborFinset (.inr v) y).mp hy

/-- Right $p$-norm Zarankiewicz number equals left $p$-norm Zarankiewicz number of
`swapBipartite F`. -/
lemma bipartiteZarankiewiczRight_eq_left_swap {W₁ W₂ : Type*} (m n : ℕ)
    (F : SimpleGraph (W₁ ⊕ W₂)) (p : ℝ) :
    bipartiteZarankiewiczRight m n F p =
      bipartiteZarankiewiczLeft n m (swapBipartite F) p := by
  rw [bipartiteZarankiewiczRight_def, bipartiteZarankiewiczLeft_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, ⟨hbip, hfree⟩, rfl⟩
    refine ⟨swapBipartite G, ⟨isBipartiteWith_swapBipartite hbip,
      fun h ↦ hfree ((hasBipartiteOrderedCopy_swapBipartite_iff F G).mp h)⟩,
      bipartiteLeftNorm_swapBipartite G p⟩
  · rintro ⟨H, ⟨hbip, hfree⟩, rfl⟩
    have hHH : swapBipartite (swapBipartite H) = H := swapBipartite_swapBipartite H
    refine ⟨swapBipartite H, ⟨isBipartiteWith_swapBipartite hbip, fun h ↦ hfree ?_⟩, ?_⟩
    · have h1 := (hasBipartiteOrderedCopy_swapBipartite_iff F (swapBipartite H)).mpr h
      rwa [hHH] at h1
    · have h1 := bipartiteLeftNorm_swapBipartite (swapBipartite H) p
      rw [hHH] at h1
      exact h1.symm

/-- Right active vertex count equals the left active vertex count of `swapBipartite F`. -/
lemma rightActiveCount_eq_leftActiveCount_swap {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (F : SimpleGraph (W₁ ⊕ W₂)) :
    rightActiveCount F = leftActiveCount (swapBipartite F) := by
  classical
  rw [rightActiveCount_def, leftActiveCount_def]
  congr 1
  ext w₂
  simp only [mem_filter, mem_univ, true_and]
  have hdeg : (swapBipartite F).degree (.inl w₂) = F.degree (.inr w₂) := by
    rw [← (swapBipartite F).card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree]
    refine card_bij (fun x _ ↦ x.swap)
      (fun x hx ↦ (F.mem_neighborFinset (.inr w₂) x.swap).mpr
        (((swapBipartite F).mem_neighborFinset (.inl w₂) x).mp hx))
      (fun x₁ _ x₂ _ h ↦ by simpa using congrArg Sum.swap h)
      fun y hy ↦ ⟨y.swap, ?_, Sum.swap_swap y⟩
    rw [(swapBipartite F).mem_neighborFinset]
    change F.Adj (Sum.inl w₂).swap y.swap.swap
    rw [Sum.swap_swap]
    exact (F.mem_neighborFinset (.inr w₂) y).mp hy
  rw [hdeg]

/-- Uniform edge upper bound $e(G) \le C_0 (m^\alpha n^\beta + n + m)$ over all
ordered-`F`-free bipartite graphs on `Fin m ⊕ Fin n`. -/
@[expose] def HasZarankiewiczUpperBound {W₁ W₂ : Type*} (F : SimpleGraph (W₁ ⊕ W₂))
    (α β C₀ : ℝ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    ∀ G : SimpleGraph (Fin m ⊕ Fin n),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
      ¬ HasBipartiteOrderedCopy F G →
      bipartiteLeftNorm G 1 ≤ C₀ * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ))

lemma hasZarankiewiczUpperBound_def {W₁ W₂ : Type*} (F : SimpleGraph (W₁ ⊕ W₂)) (α β C₀ : ℝ) :
    HasZarankiewiczUpperBound F α β C₀ =
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        ∀ G : SimpleGraph (Fin m ⊕ Fin n),
          G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
          ¬ HasBipartiteOrderedCopy F G →
          bipartiteLeftNorm G 1 ≤ C₀ * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ))) := rfl

/-- Converts a Zarankiewicz bound `bipartiteZarankiewicz m n F ≤ ...` into
`HasZarankiewiczUpperBound`. -/
lemma hasZarankiewiczUpperBound_of_zarankiewicz {W₁ W₂ : Type*}
    {F : SimpleGraph (W₁ ⊕ W₂)} {α β C₀ : ℝ}
    (hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        C₀ * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ))) :
    HasZarankiewiczUpperBound F α β C₀ := by
  intro m n hm hn G hbip hfree
  classical
  rw [bipartiteLeftNorm_one hbip]
  exact (Nat.cast_le.mpr (card_edgeFinset_le_bipartiteZarankiewicz hbip hfree)).trans
    (hZ m n hm hn)

/-- `HasZarankiewiczUpperBound` swaps exponents `(α, β)` under `swapBipartite`. -/
lemma hasZarankiewiczUpperBound_swap {W₁ W₂ : Type*} {F : SimpleGraph (W₁ ⊕ W₂)}
    {α β C₀ : ℝ} (hZ : HasZarankiewiczUpperBound F α β C₀) :
    HasZarankiewiczUpperBound (swapBipartite F) β α C₀ := by
  intro n m hn hm H hbip hfree
  classical
  have hHH : swapBipartite (swapBipartite H) = H := swapBipartite_swapBipartite H
  have hfree' : ¬ HasBipartiteOrderedCopy F (swapBipartite H) := fun h ↦ by
    have h1 := (hasBipartiteOrderedCopy_swapBipartite_iff F (swapBipartite H)).mpr h
    rw [hHH] at h1
    exact hfree h1
  have h1 := hZ m n hm hn (swapBipartite H) (isBipartiteWith_swapBipartite hbip) hfree'
  have hnorm : bipartiteLeftNorm H 1 = bipartiteLeftNorm (swapBipartite H) 1 := by
    rw [bipartiteLeftNorm_one hbip, bipartiteLeftNorm_one (isBipartiteWith_swapBipartite hbip),
      ← bipartiteRightNorm_one hbip, ← bipartiteLeftNorm_swapBipartite H 1,
      bipartiteLeftNorm_one (isBipartiteWith_swapBipartite hbip)]
  rw [hnorm]
  refine h1.trans_eq ?_
  ring

/-- Induced-subgraph degree sum bound from `HasZarankiewiczUpperBound` on a nonempty left subset
`U`. -/
lemma sum_degree_inl_le_of_upper_bound {W₁ W₂ : Type*} {F : SimpleGraph (W₁ ⊕ W₂)}
    {α β C₀ : ℝ} (hZ : HasZarankiewiczUpperBound F α β C₀)
    {m n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hfree : ¬ HasBipartiteOrderedCopy F G)
    {U : Finset (Fin m)} (hU : U.Nonempty) :
    (∑ u ∈ U, G.degree (.inl u) : ℝ) ≤
      C₀ * ((#U : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (#U : ℝ)) := by
  classical
  let eU : Fin #U ≃ ↥U := U.equivFin.symm
  let g₁ : Fin #U ↪ Fin m := ⟨fun i ↦ (eU i).1, fun i₁ i₂ h ↦ eU.injective (Subtype.ext h)⟩
  let H := bipartitePullback G g₁ (Function.Embedding.refl (Fin n))
  have hHbip := isBipartiteWith_bipartitePullback hbip g₁ (Function.Embedding.refl (Fin n))
  have hHfree := not_hasBipartiteOrderedCopy_bipartitePullback hfree g₁
    (Function.Embedding.refl (Fin n))
  have hdeg : ∀ i : Fin #U, H.degree (.inl i) = G.degree (.inl (g₁ i)) := by
    intro i
    rw [degree_inl_eq_card_filter_inr hHbip i, degree_inl_eq_card_filter_inr hbip (g₁ i)]
    congr 1
    ext v
    simp [bipartitePullback]
  have hsum : (∑ u ∈ U, G.degree (.inl u) : ℝ) = bipartiteLeftNorm H 1 := by
    rw [bipartiteLeftNorm_def]
    simp only [Real.rpow_one, hdeg]
    have hbij : ∑ i : Fin #U, (G.degree (.inl (g₁ i)) : ℝ) =
        ∑ u ∈ U, (G.degree (.inl u) : ℝ) := by
      refine sum_bij (fun i _ ↦ (eU i).1) (fun i _ ↦ (eU i).2)
        (fun i₁ _ i₂ _ h ↦ eU.injective (Subtype.ext h))
        (fun u hu ↦ ⟨eU.symm ⟨u, hu⟩, mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    exact hbij.symm
  rw [hsum]
  exact hZ #U n hU.card_pos hn H hHbip hHfree

/-- `1 ≤ log2 (n : ℝ)` whenever `2 ≤ n`. -/
lemma log2_ge_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ log2 (n : ℝ) := by
  rw [← log2_two, log2_def, log2_def, Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    (Real.log_nonneg (by norm_num))

/-- Monotonicity of `log2` on `(0, ∞)`. -/
lemma log2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  rw [log2_def, log2_def, Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

private lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [log2_def, Real.logb, Real.rpow_def_of_pos (by norm_num),
    mul_div_cancel₀ _ hlog2, Real.exp_log hx]

/-- Bipartite dyadic degree-bucketing bound (`r = 2` specialization of `PROP:divide-log-bound`):
for $m \ge 1$, $n \ge 2$, $p \ge 1$, and any bipartite graph $G$ on $\mathrm{Fin}\,m \oplus
\mathrm{Fin}\,n$, there exists a nonempty subset $U \subseteq \mathrm{Fin}\,m$ such that
$\frac{|U|^{1 - 1/p}}{4} \left(\frac{\|G\|_{p, \mathrm{left}}}{\log_2 n}\right)^{1/p} \le
\sum_{u \in U} d_G(u)$. -/
theorem bipartite_divide_log_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    ∃ U : Finset (Fin m), U.Nonempty ∧
      (#U : ℝ) ^ (1 - 1 / p) / 4 * (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) ≤
        (∑ u ∈ U, G.degree (.inl u) : ℝ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hinv_pos : 0 < 1 / p := by positivity
  have hlog_ge : 1 ≤ log2 (n : ℝ) := log2_ge_one_of_two_le hn
  have hlog_pos : 0 < log2 (n : ℝ) := zero_lt_one.trans_le hlog_ge
  have hnorm_nonneg : 0 ≤ bipartiteLeftNorm G p := by
    rw [bipartiteLeftNorm_def]
    exact sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
  rcases eq_or_lt_of_le hnorm_nonneg with hzero | hnorm_pos
  · refine ⟨univ, ⟨⟨0, hm⟩, mem_univ _⟩, ?_⟩
    rw [← hzero, zero_div, Real.zero_rpow hinv_pos.ne', mul_zero]
    positivity
  · let t : ℕ := ⌈log2 (n : ℝ)⌉₊
    have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr hlog_pos
    have ht_le_two_log : (t : ℝ) ≤ 2 * log2 (n : ℝ) := by
      have hlt : (t : ℝ) < log2 (n : ℝ) + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hlog_ge)
      linarith
    have hn_le_pow : n ≤ 2 ^ t := by
      have hr : (n : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
        calc (n : ℝ) = (2 : ℝ) ^ log2 (n : ℝ) := (two_rpow_log2 (by positivity)).symm
          _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
          _ = ((2 ^ t : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      exact_mod_cast hr
    let S_pos : Finset (Fin m) := univ.filter fun u ↦ 1 ≤ G.degree (.inl u)
    let idx : Fin m → Fin t := fun u ↦ ⟨min (Nat.log 2 (G.degree (.inl u))) (t - 1), by omega⟩
    have hS_sum : ∑ u ∈ S_pos, (G.degree (.inl u) : ℝ) ^ p = bipartiteLeftNorm G p := by
      rw [bipartiteLeftNorm_def,
        ← sum_filter_add_sum_filter_not univ (fun u ↦ 1 ≤ G.degree (.inl u))]
      have h0 : ∑ u ∈ univ.filter (fun u : Fin m ↦ ¬ 1 ≤ G.degree (.inl u)),
          (G.degree (.inl u) : ℝ) ^ p = 0 := by
        refine sum_eq_zero fun u hu ↦ ?_
        have hd0 : G.degree (.inl u) = 0 := by have := (mem_filter.mp hu).2; omega
        rw [hd0, Nat.cast_zero, Real.zero_rpow hp_pos.ne']
      rw [h0, add_zero]
    have hpart : ∑ i : Fin t,
        ∑ u ∈ S_pos.filter (fun u ↦ idx u = i), (G.degree (.inl u) : ℝ) ^ p =
        bipartiteLeftNorm G p := by
      rw [← hS_sum]
      exact sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
    have hex : ∃ i : Fin t, bipartiteLeftNorm G p / (t : ℝ) ≤
        ∑ u ∈ S_pos.filter (fun u ↦ idx u = i), (G.degree (.inl u) : ℝ) ^ p := by
      by_contra! hlt
      have hsum_lt := sum_lt_sum_of_nonempty ⟨⟨0, ht_pos⟩, mem_univ _⟩ fun i _ ↦ hlt i
      rw [hpart, sum_const, card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at hsum_lt
      exact hsum_lt.false
    rcases hex with ⟨i, hi⟩
    let U := S_pos.filter fun u ↦ idx u = i
    have hU_ne : U.Nonempty := by
      by_contra hemp
      have hpos : 0 < ∑ u ∈ U, (G.degree (.inl u) : ℝ) ^ p :=
        (div_pos hnorm_pos (by positivity)).trans_le hi
      rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hpos
      exact hpos.false
    refine ⟨U, hU_ne, ?_⟩
    have hd_bounds : ∀ u ∈ U,
        2 ^ i.val ≤ G.degree (.inl u) ∧ G.degree (.inl u) ≤ 2 ^ (i.val + 1) := by
      intro u hu
      rcases mem_filter.mp hu with ⟨huS, hui⟩
      have hd1 : 1 ≤ G.degree (.inl u) := (mem_filter.mp huS).2
      have hmin : min (Nat.log 2 (G.degree (.inl u))) (t - 1) = i.val := congrArg Fin.val hui
      have hd_le_n : G.degree (.inl u) ≤ n := by simpa using degree_inl_le_card hbip u
      refine ⟨(Nat.pow_le_pow_right (by decide) (by omega)).trans
        (Nat.pow_log_le_self 2 (by omega)), ?_⟩
      by_cases hlt_t : Nat.log 2 (G.degree (.inl u)) ≤ t - 1
      · rw [show i.val = Nat.log 2 (G.degree (.inl u)) by omega]
        exact (Nat.lt_pow_succ_log_self (by decide) _).le
      · rw [show i.val + 1 = t by omega]
        exact hd_le_n.trans hn_le_pow
    have hU_card_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
    have hdiv_U : (bipartiteLeftNorm G p / (t : ℝ)) / (#U : ℝ) ≤
        (((2 ^ (i.val + 1) : ℕ) : ℝ) ^ p) := by
      rw [div_le_iff₀ hU_card_pos, mul_comm]
      refine hi.trans ?_
      calc ∑ u ∈ U, (G.degree (.inl u) : ℝ) ^ p
          ≤ ∑ _u ∈ U, (((2 ^ (i.val + 1) : ℕ) : ℝ) ^ p) :=
            sum_le_sum fun u hu ↦ Real.rpow_le_rpow (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (hd_bounds u hu).2) hp_pos.le
        _ = (#U : ℝ) * (((2 ^ (i.val + 1) : ℕ) : ℝ) ^ p) := by rw [sum_const, nsmul_eq_mul]
    have hrpow_U : ((bipartiteLeftNorm G p / (t : ℝ)) / (#U : ℝ)) ^ (1 / p) ≤
        2 * ((2 ^ i.val : ℕ) : ℝ) := by
      calc ((bipartiteLeftNorm G p / (t : ℝ)) / (#U : ℝ)) ^ (1 / p)
          ≤ ((((2 ^ (i.val + 1) : ℕ) : ℝ) ^ p)) ^ (1 / p) :=
            Real.rpow_le_rpow (by positivity) hdiv_U hinv_pos.le
        _ = ((2 ^ (i.val + 1) : ℕ) : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ = 2 * ((2 ^ i.val : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / p) := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (1 / p) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (div_le_one_of_le₀ hp hp_pos.le)
    have hlog_step : (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) / 2 ≤
        (bipartiteLeftNorm G p / (t : ℝ)) ^ (1 / p) := by
      have hdiv2 : (1 / 2 : ℝ) * (bipartiteLeftNorm G p / log2 (n : ℝ)) ≤
          bipartiteLeftNorm G p / (t : ℝ) := by
        rw [one_div_mul_eq_div, div_div, mul_comm (log2 (n : ℝ)) 2]
        exact div_le_div_of_nonneg_left hnorm_nonneg (by positivity) ht_le_two_log
      calc (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) / 2
          = (1 / 2 : ℝ) * (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (1 / p) * (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) :=
            mul_le_mul_of_nonneg_right hhalf_pow (by positivity)
        _ = ((1 / 2 : ℝ) * (bipartiteLeftNorm G p / log2 (n : ℝ))) ^ (1 / p) := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ (bipartiteLeftNorm G p / (t : ℝ)) ^ (1 / p) :=
            Real.rpow_le_rpow (by positivity) hdiv2 hinv_pos.le
    have hsum_low : (#U : ℝ) * ((2 ^ i.val : ℕ) : ℝ) ≤ (∑ u ∈ U, G.degree (.inl u) : ℝ) := by
      calc (#U : ℝ) * ((2 ^ i.val : ℕ) : ℝ)
          = ∑ _u ∈ U, ((2 ^ i.val : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ U, (G.degree (.inl u) : ℝ) :=
            sum_le_sum fun u hu ↦ Nat.cast_le.mpr (hd_bounds u hu).1
    calc (#U : ℝ) ^ (1 - 1 / p) / 4 * (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p)
        = (#U : ℝ) ^ (1 - 1 / p) / 2 *
            ((bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) / 2) := by ring
      _ ≤ (#U : ℝ) ^ (1 - 1 / p) / 2 * (bipartiteLeftNorm G p / (t : ℝ)) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left hlog_step (by positivity)
      _ = (#U : ℝ) / 2 * (((bipartiteLeftNorm G p / (t : ℝ)) / (#U : ℝ)) ^ (1 / p)) := by
          rw [Real.div_rpow (by positivity) hU_card_pos.le,
            Real.rpow_sub hU_card_pos, Real.rpow_one]
          field_simp [hU_card_pos.ne']
      _ ≤ (#U : ℝ) / 2 * (2 * ((2 ^ i.val : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_U (by positivity)
      _ = (#U : ℝ) * ((2 ^ i.val : ℕ) : ℝ) := by ring
      _ ≤ (∑ u ∈ U, G.degree (.inl u) : ℝ) := hsum_low

private lemma add3_rpow_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 1 ≤ p) :
    (a + b + c) ^ p ≤ (3 : ℝ) ^ p * (a ^ p + b ^ p + c ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let M := max a (max b c)
  have hM0 : 0 ≤ M := ha.trans (le_max_left _ _)
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hcM : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMp : M ^ p ≤ a ^ p + b ^ p + c ^ p := by
    have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha p
    have hbp : 0 ≤ b ^ p := Real.rpow_nonneg hb p
    have hcp : 0 ≤ c ^ p := Real.rpow_nonneg hc p
    rcases max_choice a (max b c) with h1 | h1
    · rw [show M = a from h1]; linarith
    · rcases max_choice b c with h2 | h2
      · rw [show M = b from h1.trans h2]; linarith
      · rw [show M = c from h1.trans h2]; linarith
  calc (a + b + c) ^ p
      ≤ (3 * M) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le
    _ = (3 : ℝ) ^ p * M ^ p := Real.mul_rpow (by norm_num) hM0
    _ ≤ (3 : ℝ) ^ p * (a ^ p + b ^ p + c ^ p) :=
        mul_le_mul_of_nonneg_left hMp (by positivity)

/-- General logarithmic bound `PROP:Zaran-general` derived from `HasZarankiewiczUpperBound`. -/
lemma prop_zaran_general_of_upper_bound {W₁ W₂ : Type*} {F : SimpleGraph (W₁ ⊕ W₂)}
    {α β C₀ : ℝ} (hβ1 : β < 1) (hC₀ : 0 < C₀) (hZ : HasZarankiewiczUpperBound F α β C₀)
    {p : ℝ} (hp : 1 ≤ p) :
    let C_p := 2 * (12 * C₀) ^ p
    0 < C_p ∧ ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
      ∀ G : SimpleGraph (Fin m ⊕ Fin n),
        G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
        ¬ HasBipartiteOrderedCopy F G →
        bipartiteLeftNorm G p ≤
          C_p * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) * log2 (n : ℝ) +
            ((m : ℝ) + (n : ℝ) ^ p) * log2 (n : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨by positivity, fun m n hm hn G hbip hfree ↦ ?_⟩
  classical
  obtain ⟨U, hUne, hdiv_log⟩ := bipartite_divide_log_bound hm hn hp G hbip
  have hsum_Z := sum_degree_inl_le_of_upper_bound hZ (by omega) hbip hfree hUne
  let u : ℝ := (#U : ℝ)
  have hu1 : 1 ≤ u := Nat.one_le_cast.mpr hUne.card_pos
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hum : u ≤ (m : ℝ) := by simpa [u] using (Nat.cast_le.mpr (card_le_univ U) : u ≤ _)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hlog_pos : 0 < log2 (n : ℝ) := zero_lt_one.trans_le (log2_ge_one_of_two_le hn)
  have hstep1 : (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) ≤
      4 * C₀ * (u ^ (α - 1 + 1 / p) * (n : ℝ) ^ β + (n : ℝ) + u ^ (1 / p)) := by
    have hcomb := hdiv_log.trans hsum_Z
    have hupow_pos : 0 < u ^ (1 - 1 / p) := Real.rpow_pos_of_pos hu_pos _
    have hupow_ge1 : 1 ≤ u ^ (1 - 1 / p) :=
      Real.one_le_rpow hu1 (sub_nonneg.mpr (div_le_one_of_le₀ hp hp_pos.le))
    have hmul : (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) ≤
        4 * C₀ * ((u ^ α * (n : ℝ) ^ β + (n : ℝ) + u) / u ^ (1 - 1 / p)) := by
      have h1 : 4 * C₀ * ((u ^ α * (n : ℝ) ^ β + (n : ℝ) + u) / u ^ (1 - 1 / p)) =
          (4 * C₀ * (u ^ α * (n : ℝ) ^ β + (n : ℝ) + u)) / u ^ (1 - 1 / p) := by ring
      rw [h1, le_div_iff₀ hupow_pos]
      calc (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p) * u ^ (1 - 1 / p)
          = 4 * (u ^ (1 - 1 / p) / 4 * (bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p)) := by
            ring
        _ ≤ 4 * (C₀ * (u ^ α * (n : ℝ) ^ β + (n : ℝ) + u)) :=
            mul_le_mul_of_nonneg_left hcomb (by norm_num)
        _ = 4 * C₀ * (u ^ α * (n : ℝ) ^ β + (n : ℝ) + u) := by ring
    refine hmul.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [add_div, add_div, mul_div_right_comm]
    have ht1 : u ^ α / u ^ (1 - 1 / p) = u ^ (α - 1 + 1 / p) := by
      rw [← Real.rpow_sub hu_pos]; ring_nf
    have ht2 : (n : ℝ) / u ^ (1 - 1 / p) ≤ (n : ℝ) := div_le_self hn_pos.le hupow_ge1
    have ht3 : u / u ^ (1 - 1 / p) = u ^ (1 / p) := by
      calc u / u ^ (1 - 1 / p)
          = u ^ (1 : ℝ) / u ^ (1 - 1 / p) := by rw [Real.rpow_one]
        _ = u ^ (1 - (1 - 1 / p)) := (Real.rpow_sub hu_pos 1 (1 - 1 / p)).symm
        _ = u ^ (1 / p) := by ring_nf
    rw [ht1, ht3]
    linarith
  have hnorm_nonneg : 0 ≤ bipartiteLeftNorm G p := by
    rw [bipartiteLeftNorm_def]
    exact sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
  have hstep2 : bipartiteLeftNorm G p / log2 (n : ℝ) ≤
      (12 * C₀) ^ p * (u ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) + (n : ℝ) ^ p + u) := by
    have hpow := Real.rpow_le_rpow (by positivity) hstep1 hp_pos.le
    have hLHS : ((bipartiteLeftNorm G p / log2 (n : ℝ)) ^ (1 / p)) ^ p =
        bipartiteLeftNorm G p / log2 (n : ℝ) := by
      rw [← Real.rpow_mul (div_nonneg hnorm_nonneg hlog_pos.le),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hLHS, Real.mul_rpow (by positivity) (by positivity)] at hpow
    refine hpow.trans ?_
    have h3 := add3_rpow_le (a := u ^ (α - 1 + 1 / p) * (n : ℝ) ^ β) (b := (n : ℝ))
      (c := u ^ (1 / p)) (by positivity) hn_pos.le (by positivity) hp
    calc (4 * C₀) ^ p * (u ^ (α - 1 + 1 / p) * (n : ℝ) ^ β + (n : ℝ) + u ^ (1 / p)) ^ p
        ≤ (4 * C₀) ^ p * ((3 : ℝ) ^ p * ((u ^ (α - 1 + 1 / p) * (n : ℝ) ^ β) ^ p +
            (n : ℝ) ^ p + (u ^ (1 / p)) ^ p)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (12 * C₀) ^ p * (u ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) + (n : ℝ) ^ p + u) := by
          rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by norm_num),
            show 4 * C₀ * 3 = 12 * C₀ by ring,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hu_pos.le,
            one_div_mul_cancel hp_pos.ne', Real.rpow_one,
            show (α - 1 + 1 / p) * p = 1 - p * (1 - α) by field_simp [hp_pos.ne']; ring,
            show β * p = p * β by ring]
  have hub_u : u ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) + (n : ℝ) ^ p + u ≤
      2 * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) + ((m : ℝ) + (n : ℝ) ^ p)) := by
    have hm_nonneg : 0 ≤ (m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) := by positivity
    by_cases hexp : 0 ≤ 1 - p * (1 - α)
    · have hu_le_m : u ^ (1 - p * (1 - α)) ≤ (m : ℝ) ^ (1 - p * (1 - α)) :=
        Real.rpow_le_rpow hu_pos.le hum hexp
      have hmul_le := mul_le_mul_of_nonneg_right hu_le_m (Real.rpow_nonneg hn_pos.le (p * β))
      linarith [Real.rpow_nonneg hn_pos.le p]
    · push Not at hexp
      have hu_le_1 : u ^ (1 - p * (1 - α)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 hexp.le
      have hn_le : (n : ℝ) ^ (p * β) ≤ (n : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
      have hmul_le : u ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) ≤ (n : ℝ) ^ p := by
        calc u ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)
            ≤ 1 * (n : ℝ) ^ p := mul_le_mul hu_le_1 hn_le (by positivity) zero_le_one
          _ = (n : ℝ) ^ p := one_mul _
      linarith
  rw [div_le_iff₀ hlog_pos] at hstep2
  calc bipartiteLeftNorm G p
      ≤ (12 * C₀) ^ p * (u ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) + (n : ℝ) ^ p + u) *
          log2 (n : ℝ) := hstep2
    _ ≤ (12 * C₀) ^ p *
          (2 * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) + ((m : ℝ) + (n : ℝ) ^ p))) *
          log2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub_u (by positivity)) hlog_pos.le
    _ = 2 * (12 * C₀) ^ p *
          ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) * log2 (n : ℝ) +
            ((m : ℝ) + (n : ℝ) ^ p) * log2 (n : ℝ)) := by ring

/-- General logarithmic $p$-norm Zarankiewicz upper bound (`PROP:Zaran-general`): if
$Z(m, n, F) \le C_0 (m^\alpha n^\beta + n + m)$ for all $m, n \ge 1$ with $\beta < 1$, then for
every $p \ge 1$ there exists $C_p > 0$ such that for all $m \ge 1$ and $n \ge 2$,
$Z_{p, \mathrm{left}}(m, n, F) \le C_p (m^{1 - p(1 - \alpha)} n^{p\beta} \log_2 n +
(m + n^p) \log_2 n)$. -/
theorem prop_zaran_general {W₁ W₂ : Type*} {F : SimpleGraph (W₁ ⊕ W₂)}
    {α β C₀ : ℝ} (hβ1 : β < 1) (hC₀ : 0 < C₀)
    (hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        C₀ * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ)))
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
      bipartiteZarankiewiczLeft m n F p ≤
        C_p * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β) * log2 (n : ℝ) +
          ((m : ℝ) + (n : ℝ) ^ p) * log2 (n : ℝ)) := by
  have hmain := prop_zaran_general_of_upper_bound hβ1 hC₀
    (hasZarankiewiczUpperBound_of_zarankiewicz hZ) hp
  refine ⟨2 * (12 * C₀) ^ p, hmain.1, fun m n hm hn ↦ ?_⟩
  rw [bipartiteZarankiewiczLeft_def]
  have hlog_nonneg : 0 ≤ log2 (n : ℝ) := zero_le_one.trans (log2_ge_one_of_two_le hn)
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨G, ⟨hbip, hfree⟩, rfl⟩
  exact hmain.2 m n hm hn G hbip hfree

end BipartiteGeneralBound

/-! ### 3. Sub-Threshold Regime: Step Bound (`CLAIM:Zaran-k-ast`) and `PROP:Zaran-p-small` -/

section ZarankiewiczSmallP

/-- Dyadic halving step bound (`CLAIM:Zaran-k-ast`): under the sub-threshold condition
$1 < p < p_* = \frac{1}{2 - \alpha - \beta}$ with $\delta = \frac{1 - p(2 - \alpha - \beta)}{2}$,
for any $m \ge 1$, $n \ge 2$, $C_p > 0$, and any sequence $(G_i)_{0 \le i \le k}$ of bipartite
graphs on $\mathrm{Fin}\,a_i \oplus \mathrm{Fin}\,b_i$ ($a_i, b_i \ge 1$) satisfying
$|A_i| = m / 2^i$, $|B_i| = n / 2^i$, the `PROP:Zaran-general` upper bound `hGen` with constant
$C_p$, $\Phi(G_{i+1}) \ge 2^{\delta / 2} \Phi(G_i)$,
$\Phi(G_0) \ge C := \max(2^{p_* - 1}, C_p (1 + 2^{p_* - 1})) + 1$, and
$m^{1 - p(1 - \alpha)} n^{p\beta} \ge (m + n^p) (\log_2 n)^{2(p_* - 1)/\delta}$, the number of
halving steps satisfies $k \le \frac{2}{\delta} \log_2 \log_2 n$.

Note: `arXiv-version.tex`, line 1903 writes exponent $(p_* - 1)/\delta$ in eq. `(8)`, which is
too small by a factor of $2$ for the $2^{k_*(p_* - 1)}$ bound at $k_* = \frac{2}{\delta}
\log_2 \log_2 n$ in line 1939 (see `counterexample_zaran_k_ast_eq8_factor_two` in
`ZarankiewiczCounterexamples.lean`), whereas `prop_zaran_p_small` proves the exact
$(p_* - 1)/\delta + 1$ exponent of `PROP:Zaran-p-small` directly without `claim_zaran_k_ast`. -/
theorem claim_zaran_k_ast {α β C_p : ℝ} (hα1 : α < 1) (hβ1 : β < 1) (hC_p : 0 < C_p)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 1 / (2 - α - β))
    {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {a b : Fin (k + 1) → ℕ}
    (G_seq : ∀ i : Fin (k + 1), SimpleGraph (Fin (a i) ⊕ Fin (b i)))
    (hab : ∀ i, 1 ≤ a i ∧ 1 ≤ b i)
    (hbip : ∀ i, (G_seq i).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hsizes : ∀ i : Fin (k + 1),
      (a i : ℝ) = (m : ℝ) / (2 : ℝ) ^ i.val ∧ (b i : ℝ) = (n : ℝ) / (2 : ℝ) ^ i.val)
    (hGen : ∀ i : Fin (k + 1), 2 ≤ b i →
      bipartiteLeftNorm (G_seq i) p ≤
        C_p * ((a i : ℝ) ^ (1 - p * (1 - α)) * (b i : ℝ) ^ (p * β) * log2 (b i : ℝ) +
          ((a i : ℝ) + (b i : ℝ) ^ p) * log2 (b i : ℝ)))
    (hstep : ∀ i : Fin k,
      let δ := (1 - p * (2 - α - β)) / 2
      (2 : ℝ) ^ (δ / 2) *
          (bipartiteLeftNorm (G_seq i.castSucc) p /
            ((a i.castSucc : ℝ) ^ (1 - p * (1 - α)) * (b i.castSucc : ℝ) ^ (p * β))) ≤
        bipartiteLeftNorm (G_seq i.succ) p /
          ((a i.succ : ℝ) ^ (1 - p * (1 - α)) * (b i.succ : ℝ) ^ (p * β)))
    (h0 :
      let p_ast := 1 / (2 - α - β)
      let C := max ((2 : ℝ) ^ (p_ast - 1)) (C_p * (1 + (2 : ℝ) ^ (p_ast - 1))) + 1
      C * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)) ≤
        bipartiteLeftNorm (G_seq 0) p)
    (hassum :
      let p_ast := 1 / (2 - α - β)
      let δ := (1 - p * (2 - α - β)) / 2
      ((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ (2 * (p_ast - 1) / δ) ≤
        (m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)) :
    let δ := (1 - p * (2 - α - β)) / 2
    (k : ℝ) ≤ 2 / δ * log2 (log2 (n : ℝ)) := by
  intro δ
  let p_ast : ℝ := 1 / (2 - α - β)
  let C : ℝ := max ((2 : ℝ) ^ (p_ast - 1)) (C_p * (1 + (2 : ℝ) ^ (p_ast - 1))) + 1
  have h2ab_pos : 0 < 2 - α - β := by linarith
  have hp_ast_gt1 : 1 < p_ast := hp1.trans hp2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hlt : p * (2 - α - β) < 1 := (lt_div_iff₀ h2ab_pos).mp hp2
    linarith
  have hC_pos : 0 < C := by positivity
  by_contra! hgt
  let k_ast := 2 / δ * log2 (log2 (n : ℝ))
  have hlog_n_ge1 : 1 ≤ log2 (n : ℝ) := log2_ge_one_of_two_le hn
  have hlog_n_pos : 0 < log2 (n : ℝ) := zero_lt_one.trans_le hlog_n_ge1
  have hk_ast_nonneg : 0 ≤ k_ast := mul_nonneg (by positivity) (log2_nonneg hlog_n_ge1)
  let j : ℕ := ⌊k_ast⌋₊ + 1
  have hjk : j ≤ k := Nat.succ_le_of_lt ((Nat.floor_lt hk_ast_nonneg).mpr hgt)
  have hk_ast_lt_j : k_ast < (j : ℝ) := by
    dsimp only [j]; exact_mod_cast Nat.lt_floor_add_one k_ast
  have hj_le_succ : (j : ℝ) ≤ k_ast + 1 := by
    dsimp only [j]; push_cast; linarith [Nat.floor_le hk_ast_nonneg]
  let idx_j : Fin (k + 1) := ⟨j, by omega⟩
  let Φ : Fin (k + 1) → ℝ := fun i ↦
    bipartiteLeftNorm (G_seq i) p /
      ((a i : ℝ) ^ (1 - p * (1 - α)) * (b i : ℝ) ^ (p * β))
  have hΦ0 : C ≤ Φ 0 := by
    dsimp only [Φ]
    have ha0 : (a 0 : ℝ) = (m : ℝ) := by simpa using (hsizes 0).1
    have hb0 : (b 0 : ℝ) = (n : ℝ) := by simpa using (hsizes 0).2
    rw [ha0, hb0, le_div_iff₀ (by positivity)]
    exact h0
  have hΦ_ind : ∀ s : ℕ, (hs : s ≤ k) →
      (2 : ℝ) ^ ((δ / 2) * (s : ℝ)) * Φ 0 ≤ Φ ⟨s, by omega⟩ := by
    intro s
    induction s with
    | zero =>
      intro _
      simp
    | succ s ih =>
      intro hs
      have ihs := ih (by omega)
      have hst := hstep ⟨s, hs⟩
      calc (2 : ℝ) ^ ((δ / 2) * ((s + 1 : ℕ) : ℝ)) * Φ 0
          = (2 : ℝ) ^ (δ / 2) * ((2 : ℝ) ^ ((δ / 2) * (s : ℝ)) * Φ 0) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one,
              Real.rpow_add (by norm_num),
              mul_comm ((2 : ℝ) ^ (δ / 2 * (s : ℝ))) ((2 : ℝ) ^ (δ / 2)), mul_assoc]
        _ ≤ (2 : ℝ) ^ (δ / 2) * Φ ⟨s, by omega⟩ :=
            mul_le_mul_of_nonneg_left ihs (by positivity)
        _ ≤ Φ ⟨s + 1, by omega⟩ := hst
  have h2_pow_j : log2 (n : ℝ) ≤ (2 : ℝ) ^ ((δ / 2) * (j : ℝ)) := by
    calc log2 (n : ℝ)
        = (2 : ℝ) ^ log2 (log2 (n : ℝ)) := (two_rpow_log2 hlog_n_pos).symm
      _ = (2 : ℝ) ^ ((δ / 2) * k_ast) := by
          congr 1; dsimp only [k_ast]; field_simp [hδ_pos.ne']
      _ ≤ (2 : ℝ) ^ ((δ / 2) * (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hk_ast_lt_j.le (by positivity))
  have hΦ_j : C * log2 (n : ℝ) ≤ Φ idx_j := by
    calc C * log2 (n : ℝ)
        = log2 (n : ℝ) * C := mul_comm _ _
      _ ≤ (2 : ℝ) ^ ((δ / 2) * (j : ℝ)) * Φ 0 :=
          mul_le_mul h2_pow_j hΦ0 hC_pos.le (by positivity)
      _ ≤ Φ idx_j := hΦ_ind j hjk
  have haj_pos : 0 < (a idx_j : ℝ) := Nat.cast_pos.mpr (hab idx_j).1
  have hbj_pos : 0 < (b idx_j : ℝ) := Nat.cast_pos.mpr (hab idx_j).2
  let D_j := (a idx_j : ℝ) ^ (1 - p * (1 - α)) * (b idx_j : ℝ) ^ (p * β)
  have hDj_pos : 0 < D_j := by positivity
  have hnorm_lower : C * D_j * log2 (n : ℝ) ≤ bipartiteLeftNorm (G_seq idx_j) p := by
    have h1 := (le_div_iff₀ hDj_pos).mp hΦ_j
    linarith
  have hexp_le_past : 1 - p * (1 - α) + p * β ≤ p_ast := by
    have h2ab_lt1 : 2 - α - β < 1 := (one_lt_div h2ab_pos).mp hp_ast_gt1
    have hp_id : 1 + p_ast * (α + β - 1) = p_ast := by
      dsimp only [p_ast]
      field_simp [h2ab_pos.ne']
      ring
    calc 1 - p * (1 - α) + p * β
        = 1 + p * (α + β - 1) := by ring
      _ ≤ 1 + p_ast * (α + β - 1) := by nlinarith
      _ = p_ast := hp_id
  have hDj_ge_sum : (a idx_j : ℝ) + (b idx_j : ℝ) ^ p ≤
      (2 : ℝ) ^ (p_ast - 1) * D_j := by
    have hm_pos : 0 < (m : ℝ) := by positivity
    have hn_pos : 0 < (n : ℝ) := by positivity
    have haj_eq : (a idx_j : ℝ) = (m : ℝ) / (2 : ℝ) ^ (j : ℝ) := by
      rw [Real.rpow_natCast]; exact (hsizes idx_j).1
    have hbj_eq : (b idx_j : ℝ) = (n : ℝ) / (2 : ℝ) ^ (j : ℝ) := by
      rw [Real.rpow_natCast]; exact (hsizes idx_j).2
    have hDj_eq : D_j = ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)) /
        (2 : ℝ) ^ ((j : ℝ) * (1 - p * (1 - α) + p * β)) := by
      dsimp only [D_j]
      rw [haj_eq, hbj_eq, Real.div_rpow hm_pos.le (by positivity),
        Real.div_rpow hn_pos.le (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        div_mul_div_comm, ← Real.rpow_add (by norm_num), ← mul_add]
    have hlog_pow : (log2 (n : ℝ)) ^ (2 * (p_ast - 1) / δ) =
        (2 : ℝ) ^ (k_ast * (p_ast - 1)) := by
      conv_lhs => rw [← two_rpow_log2 hlog_n_pos]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      dsimp only [k_ast]
      field_simp [hδ_pos.ne']
    have h2_le : (2 : ℝ) ^ ((j : ℝ) * (1 - p * (1 - α) + p * β)) ≤
        (2 : ℝ) ^ ((j : ℝ) * p_ast) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hexp_le_past (Nat.cast_nonneg j))
    have hDj_step : ((m : ℝ) + (n : ℝ) ^ p) *
        (2 : ℝ) ^ (k_ast * (p_ast - 1) - (j : ℝ) * p_ast) ≤ D_j := by
      rw [hDj_eq]
      calc ((m : ℝ) + (n : ℝ) ^ p) * (2 : ℝ) ^ (k_ast * (p_ast - 1) - (j : ℝ) * p_ast)
          = (((m : ℝ) + (n : ℝ) ^ p) * (2 : ℝ) ^ (k_ast * (p_ast - 1))) /
              (2 : ℝ) ^ ((j : ℝ) * p_ast) := by
            rw [Real.rpow_sub (by norm_num), mul_div_assoc]
        _ = (((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ (2 * (p_ast - 1) / δ)) /
              (2 : ℝ) ^ ((j : ℝ) * p_ast) := by rw [hlog_pow]
        _ ≤ ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)) /
              (2 : ℝ) ^ ((j : ℝ) * p_ast) :=
            div_le_div_of_nonneg_right hassum (by positivity)
        _ ≤ ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (p * β)) /
              (2 : ℝ) ^ ((j : ℝ) * (1 - p * (1 - α) + p * β)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2_le
    have hexp_diff : -(p_ast - 1) - (j : ℝ) ≤ k_ast * (p_ast - 1) - (j : ℝ) * p_ast := by
      have : (j : ℝ) - k_ast ≤ 1 := by linarith
      have hp_sub_pos : 0 < p_ast - 1 := by linarith
      nlinarith
    have hbjp : (b idx_j : ℝ) ^ p ≤ (n : ℝ) ^ p / (2 : ℝ) ^ (j : ℝ) := by
      rw [hbj_eq, Real.div_rpow hn_pos.le (by positivity), ← Real.rpow_mul (by norm_num)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (le_mul_of_one_le_right (Nat.cast_nonneg j) hp1.le))
    have hsum_div : (a idx_j : ℝ) + (b idx_j : ℝ) ^ p ≤
        ((m : ℝ) + (n : ℝ) ^ p) / (2 : ℝ) ^ (j : ℝ) := by
      rw [haj_eq, add_div]
      linarith
    calc (a idx_j : ℝ) + (b idx_j : ℝ) ^ p
        ≤ ((m : ℝ) + (n : ℝ) ^ p) / (2 : ℝ) ^ (j : ℝ) := hsum_div
      _ = (2 : ℝ) ^ (p_ast - 1) *
            (((m : ℝ) + (n : ℝ) ^ p) * (2 : ℝ) ^ (-(p_ast - 1) - (j : ℝ))) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
            mul_left_comm ((2 : ℝ) ^ (p_ast - 1)), ← Real.rpow_add (by norm_num)]
          congr 2; ring
      _ ≤ (2 : ℝ) ^ (p_ast - 1) *
            (((m : ℝ) + (n : ℝ) ^ p) * (2 : ℝ) ^ (k_ast * (p_ast - 1) - (j : ℝ) * p_ast)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_diff) (by positivity))
            (by positivity)
      _ ≤ (2 : ℝ) ^ (p_ast - 1) * D_j :=
          mul_le_mul_of_nonneg_left hDj_step (by positivity)
  by_cases hbj1 : b idx_j = 1
  · classical
    have hnorm_le_a : bipartiteLeftNorm (G_seq idx_j) p ≤ (a idx_j : ℝ) := by
      rw [bipartiteLeftNorm_def]
      calc ∑ u : Fin (a idx_j), ((G_seq idx_j).degree (.inl u) : ℝ) ^ p
          ≤ ∑ _u : Fin (a idx_j), (1 : ℝ) := by
            refine sum_le_sum fun u _ ↦ ?_
            have hd_le : (G_seq idx_j).degree (.inl u) ≤ 1 := by
              have h1 := degree_inl_le_card (hbip idx_j) u
              simpa [hbj1] using h1
            exact Real.rpow_le_one (Nat.cast_nonneg _) (by exact_mod_cast hd_le) (by positivity)
        _ = (a idx_j : ℝ) := by simp
    have hnorm_le_Dj : bipartiteLeftNorm (G_seq idx_j) p ≤ (2 : ℝ) ^ (p_ast - 1) * D_j := by
      have : (0 : ℝ) ≤ (b idx_j : ℝ) ^ p := by positivity
      linarith
    have hlow1 : C * D_j ≤ C * D_j * log2 (n : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlog_n_ge1
    have hC_gt : (2 : ℝ) ^ (p_ast - 1) < C := by
      dsimp only [C]
      linarith [le_max_left ((2 : ℝ) ^ (p_ast - 1)) (C_p * (1 + (2 : ℝ) ^ (p_ast - 1)))]
    have hlt := mul_lt_mul_of_pos_right hC_gt hDj_pos
    linarith
  · have hbj2 : 2 ≤ b idx_j := by have := (hab idx_j).2; omega
    have hupper := hGen idx_j hbj2
    have hlog_b_le : log2 (b idx_j : ℝ) ≤ log2 (n : ℝ) := by
      refine log2_mono hbj_pos ?_
      rw [(hsizes idx_j).2]
      exact div_le_self (Nat.cast_nonneg n) (one_le_pow₀ (by norm_num))
    have hlog_b_nonneg : 0 ≤ log2 (b idx_j : ℝ) :=
      zero_le_one.trans (log2_ge_one_of_two_le hbj2)
    have hupper2 : bipartiteLeftNorm (G_seq idx_j) p ≤
        C_p * (1 + (2 : ℝ) ^ (p_ast - 1)) * D_j * log2 (n : ℝ) := by
      calc bipartiteLeftNorm (G_seq idx_j) p
          ≤ C_p * (D_j + ((a idx_j : ℝ) + (b idx_j : ℝ) ^ p)) * log2 (b idx_j : ℝ) := by
            refine hupper.trans_eq ?_; dsimp only [D_j]; ring
        _ ≤ C_p * (D_j + (2 : ℝ) ^ (p_ast - 1) * D_j) * log2 (n : ℝ) := by
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (by linarith) hC_p.le)
              hlog_b_le hlog_b_nonneg (by positivity)
        _ = C_p * (1 + (2 : ℝ) ^ (p_ast - 1)) * D_j * log2 (n : ℝ) := by ring
    have hC_gt : C_p * (1 + (2 : ℝ) ^ (p_ast - 1)) < C := by
      dsimp only [C]
      linarith [le_max_right ((2 : ℝ) ^ (p_ast - 1)) (C_p * (1 + (2 : ℝ) ^ (p_ast - 1)))]
    have hpos_prod : 0 < D_j * log2 (n : ℝ) := mul_pos hDj_pos hlog_n_pos
    have hlt := mul_lt_mul_of_pos_right hC_gt hpos_prod
    linarith

private lemma rpow_succ_neg_le_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-q) ≤
      (if q < 1 then (((m + 1 : ℕ) : ℝ) ^ (1 - q) - (m : ℝ) ^ (1 - q)) / (1 - q)
        else ((m : ℝ) ^ (1 - q) - ((m + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let a : ℝ := (m : ℝ)
  have ha1 : (((m + 1 : ℕ) : ℝ)) = a + 1 := by push_cast; rfl
  let c₀ : ℝ := if q < 1 then 1 - q else q - 1
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    split_ifs with hq
    · linarith
    · exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hq) hq1.symm)
  let f : ℝ → ℝ := fun x ↦ if q < 1 then x ^ (1 - q) else -(x ^ (1 - q))
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (c₀ * x ^ (-q)) x := fun x hx ↦ by
    have hd := Real.hasDerivAt_rpow_const (p := 1 - q) (x := x) (Or.inl hx.ne')
    dsimp only [f, c₀]
    split_ifs
    · simpa [show 1 - q - 1 = -q by ring] using hd
    · convert hd.neg using 1; rw [show 1 - q - 1 = -q by ring]; ring
  obtain ⟨c, ⟨hca, hca1⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ c₀ * x ^ (-q))
    (by linarith : a < a + 1)
    (fun x hx ↦ (hderiv x (hm_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
    fun x hx ↦ hderiv x (hm_pos.trans hx.1)
  have hc_pos : 0 < c := hm_pos.trans hca
  have hrpow_le : (a + 1) ^ (-q) ≤ c ^ (-q) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos q) (Real.rpow_le_rpow hc_pos.le hca1.le hq0.le)
  have hstep : (a + 1) ^ (-q) ≤ (f (a + 1) - f a) / c₀ := by
    rw [le_div_iff₀ hc₀_pos, mul_comm]
    calc c₀ * (a + 1) ^ (-q) ≤ c₀ * c ^ (-q) := mul_le_mul_of_nonneg_left hrpow_le hc₀_pos.le
      _ = (f (a + 1) - f a) / ((a + 1) - a) := hc_eq
      _ = f (a + 1) - f a := by ring
  rw [ha1]
  dsimp only [f, c₀] at hstep
  split_ifs with hq <;> simpa [hq, a, sub_eq_add_neg, add_comm] using hstep

private lemma sum_range_rpow_neg_le_of_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (m : ℕ) :
    ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ) ^ (-γ) ≤ (m : ℝ) ^ (1 - γ) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  induction m with
  | zero => simp [Real.zero_rpow h1γ.ne']
  | succ m ih =>
    rw [sum_range_succ]
    rcases m with _ | m
    · simp only [range_zero, sum_empty, zero_add, Nat.cast_one, Real.one_rpow]
      rw [le_div_iff₀ h1γ]; linarith
    · have hs := rpow_succ_neg_le_sub hγ0 hγ1.ne (Nat.succ_pos m)
      simp only [hγ1, ↓reduceIte, Nat.succ_eq_add_one] at hs
      calc (∑ i ∈ range (m + 1), ((i + 1 : ℕ) : ℝ) ^ (-γ)) + ((m + 1 + 1 : ℕ) : ℝ) ^ (-γ)
          ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - γ) / (1 - γ) +
              (((m + 1 + 1 : ℕ) : ℝ) ^ (1 - γ) - ((m + 1 : ℕ) : ℝ) ^ (1 - γ)) / (1 - γ) :=
            add_le_add ih hs
        _ = ((m + 1 + 1 : ℕ) : ℝ) ^ (1 - γ) / (1 - γ) := by ring

private lemma sum_range_rpow_neg_le_of_one_lt {p : ℝ} (hp : 1 < p) (m : ℕ) :
    ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ) ^ (-p) ≤ p / (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  suffices h : ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ) ^ (-p) ≤
      if m = 0 then 0 else (p - (m : ℝ) ^ (1 - p)) / (p - 1) by
    refine h.trans ?_
    split_ifs
    · positivity
    · exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (Nat.cast_nonneg m) (1 - p)]) hp1.le
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    rcases m with _ | m
    · simp [div_self hp1.ne']
    · simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
      have hs := rpow_succ_neg_le_sub (zero_lt_one.trans hp) hp.ne' (Nat.succ_pos m)
      simp only [not_lt.mpr hp.le, ↓reduceIte, Nat.succ_eq_add_one] at hs
      calc (∑ i ∈ range (m + 1), ((i + 1 : ℕ) : ℝ) ^ (-p)) + ((m + 1 + 1 : ℕ) : ℝ) ^ (-p)
          ≤ (p - ((m + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) +
              (((m + 1 : ℕ) : ℝ) ^ (1 - p) - ((m + 1 + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) :=
            add_le_add ih hs
        _ = (p - ((m + 1 + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by ring

/-- Sub-threshold Zarankiewicz bound `PROP:Zaran-p-small` derived from
`HasZarankiewiczUpperBound`. -/
lemma prop_zaran_p_small_of_upper_bound {W₁ W₂ : Type*} {F : SimpleGraph (W₁ ⊕ W₂)}
    {α β C₀ : ℝ} (hα1 : α < 1) (hβ1 : β < 1) (hC₀ : 0 < C₀)
    (hZ : HasZarankiewiczUpperBound F α β C₀)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 1 / (2 - α - β)) :
    let p_ast := 1 / (2 - α - β)
    let δ := (1 - p * (2 - α - β)) / 2
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
      bipartiteZarankiewiczLeft m n F p ≤
        C_F * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (β * p) +
          ((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1)) := by
  intro p_ast δ
  have h2ab_pos : 0 < 2 - α - β := by linarith
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hlt : p * (2 - α - β) < 1 := (lt_div_iff₀ h2ab_pos).mp hp2
    linarith
  have hp_ast_gt1 : 1 < p_ast := hp1.trans_lt hp2
  have hexp_log_nonneg : 0 ≤ (p_ast - 1) / δ + 1 := by
    have : 0 ≤ p_ast - 1 := by linarith
    positivity
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
  · refine ⟨C₀, hC₀, fun m n hm hn ↦ ?_⟩
    have hlog1 : 1 ≤ (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1) :=
      Real.one_le_rpow (log2_ge_one_of_two_le hn) hexp_log_nonneg
    rw [bipartiteZarankiewiczLeft_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨G, ⟨hbip, hfree⟩, rfl⟩
    have h1 := hZ m n hm (by omega) G hbip hfree
    have hsimp : (m : ℝ) ^ (1 - 1 * (1 - α)) * (n : ℝ) ^ (β * 1) =
        (m : ℝ) ^ α * (n : ℝ) ^ β := by
      congr 1 <;> [congr 1; skip] <;> ring_nf
    rw [hsimp, Real.rpow_one]
    have hmn_le : (m : ℝ) + (n : ℝ) ≤
        ((m : ℝ) + (n : ℝ)) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1) :=
      le_mul_of_one_le_right (by positivity) hlog1
    nlinarith
  · let γ := p * (1 - α)
    have hγ0 : 0 < γ := mul_pos (zero_lt_one.trans hp_gt1) (by linarith)
    have hγ1 : γ < 1 := by
      have h1a_lt : 1 - α < 2 - α - β := by linarith
      have hp_lt : p * (2 - α - β) < 1 := (lt_div_iff₀ h2ab_pos).mp hp2
      calc γ = p * (1 - α) := rfl
        _ < p * (2 - α - β) := mul_lt_mul_of_pos_left h1a_lt (zero_lt_one.trans hp_gt1)
        _ < 1 := hp_lt
    let C_F := (3 * C₀) ^ p * max (1 / (1 - γ)) (max (p / (p - 1)) 1)
    have hCF_pos : 0 < C_F := by
      have : 0 < 1 - γ := by linarith
      have : 0 < p - 1 := by linarith
      positivity
    refine ⟨C_F, hCF_pos, fun m n hm hn ↦ ?_⟩
    have hlog1 : 1 ≤ (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1) :=
      Real.one_le_rpow (log2_ge_one_of_two_le hn) hexp_log_nonneg
    rw [bipartiteZarankiewiczLeft_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨G, ⟨hbip, hfree⟩, rfl⟩
    classical
    let d : Fin m → ℕ := fun u ↦ G.degree (.inl u)
    let σ : Equiv.Perm (Fin m) := Tuple.sortDesc d
    have hanti : Antitone (d ∘ σ) := Tuple.antitone_sortDesc d
    have hdeg_k : ∀ k : Fin m,
        (d (σ k) : ℝ) ^ p ≤ (3 * C₀) ^ p *
          ((((k.val + 1 : ℕ) : ℝ) ^ (-γ)) * (n : ℝ) ^ (β * p) +
            (((k.val + 1 : ℕ) : ℝ) ^ (-p)) * (n : ℝ) ^ p + 1) := by
      intro k
      let I_k : Finset (Fin m) := univ.filter (· ≤ k)
      let U_k : Finset (Fin m) := I_k.image σ
      have hIk_card : #I_k = k.val + 1 := by
        refine (card_bij (fun i hi ↦ (⟨i.val, Nat.lt_succ_of_le (mem_filter.mp hi).2⟩ :
            Fin (k.val + 1))) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun j _ ↦ ?_).trans (card_fin _)
        exact ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.mk_le_mk.mpr (by omega)⟩, rfl⟩
      have hUk_card : #U_k = k.val + 1 := by
        rw [card_image_of_injective _ σ.injective, hIk_card]
      have hUk_ne : U_k.Nonempty := card_pos.mp (by omega)
      have hmul_le : (k.val + 1) * d (σ k) ≤ ∑ u ∈ U_k, d u := by
        calc (k.val + 1) * d (σ k)
            = ∑ _i ∈ I_k, d (σ k) := by rw [sum_const, hIk_card, smul_eq_mul]
          _ ≤ ∑ i ∈ I_k, d (σ i) := sum_le_sum fun i hi ↦ hanti (mem_filter.mp hi).2
          _ = ∑ u ∈ U_k, d u := (sum_image fun _ _ _ _ h ↦ σ.injective h).symm
      have hZ_Uk := sum_degree_inl_le_of_upper_bound hZ (by omega) hbip hfree hUk_ne
      rw [hUk_card] at hZ_Uk
      let j : ℝ := ((k.val + 1 : ℕ) : ℝ)
      have hj_pos : 0 < j := by dsimp only [j]; positivity
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hd_bound : (d (σ k) : ℝ) ≤
          C₀ * (j ^ (α - 1) * (n : ℝ) ^ β + j ^ (-1 : ℝ) * (n : ℝ) + 1) := by
        have h1 : (d (σ k) : ℝ) * j ≤ C₀ * (j ^ α * (n : ℝ) ^ β + (n : ℝ) + j) := by
          dsimp only [j]
          have hmul_r : ((k.val + 1 : ℕ) : ℝ) * (d (σ k) : ℝ) ≤ (∑ u ∈ U_k, d u : ℝ) := by
            exact_mod_cast hmul_le
          exact (mul_comm (d (σ k) : ℝ) _).le.trans (hmul_r.trans hZ_Uk)
        rw [← le_div_iff₀ hj_pos] at h1
        refine h1.trans_eq ?_
        rw [mul_div_assoc, add_div, add_div, mul_div_right_comm,
          ← Real.rpow_sub_one hj_pos.ne', div_self hj_pos.ne',
          div_eq_inv_mul (n : ℝ) j, ← Real.rpow_neg_one j]
      have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hd_bound hp_pos.le
      rw [Real.mul_rpow hC₀.le (by positivity)] at hpow
      refine hpow.trans ?_
      have h3 := add3_rpow_le (a := j ^ (α - 1) * (n : ℝ) ^ β)
        (b := j ^ (-1 : ℝ) * (n : ℝ)) (c := 1) (by positivity) (by positivity) zero_le_one hp1
      calc C₀ ^ p * (j ^ (α - 1) * (n : ℝ) ^ β + j ^ (-1 : ℝ) * (n : ℝ) + 1) ^ p
          ≤ C₀ ^ p * ((3 : ℝ) ^ p * ((j ^ (α - 1) * (n : ℝ) ^ β) ^ p +
              (j ^ (-1 : ℝ) * (n : ℝ)) ^ p + (1 : ℝ) ^ p)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (3 * C₀) ^ p * (j ^ (-γ) * (n : ℝ) ^ (β * p) + j ^ (-p) * (n : ℝ) ^ p + 1) := by
            rw [← mul_assoc, mul_comm (C₀ ^ p) ((3 : ℝ) ^ p),
              ← Real.mul_rpow (by norm_num) hC₀.le,
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hn_pos.le, Real.one_rpow,
              ← Real.rpow_mul hj_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hj_pos.le,
              show (α - 1) * p = -γ by dsimp only [γ]; ring,
              show (-1 : ℝ) * p = -p by ring]
    have hnorm_eq : bipartiteLeftNorm G p = ∑ k : Fin m, (d (σ k) : ℝ) ^ p := by
      rw [bipartiteLeftNorm_def]
      exact (Equiv.sum_comp (σ : Fin m ≃ Fin m) (fun u ↦ (d u : ℝ) ^ p)).symm
    have hsum_range : ∑ k : Fin m, (d (σ k) : ℝ) ^ p ≤
        (3 * C₀) ^ p * (((m : ℝ) ^ (1 - γ) / (1 - γ)) * (n : ℝ) ^ (β * p) +
          (p / (p - 1)) * (n : ℝ) ^ p + (m : ℝ)) := by
      calc ∑ k : Fin m, (d (σ k) : ℝ) ^ p
          ≤ ∑ k : Fin m, (3 * C₀) ^ p *
              ((((k.val + 1 : ℕ) : ℝ) ^ (-γ)) * (n : ℝ) ^ (β * p) +
                (((k.val + 1 : ℕ) : ℝ) ^ (-p)) * (n : ℝ) ^ p + 1) :=
            sum_le_sum fun k _ ↦ hdeg_k k
        _ = (3 * C₀) ^ p *
              ((∑ i ∈ range m, ((i + 1 : ℕ) : ℝ) ^ (-γ)) * (n : ℝ) ^ (β * p) +
                (∑ i ∈ range m, ((i + 1 : ℕ) : ℝ) ^ (-p)) * (n : ℝ) ^ p + (m : ℝ)) := by
            rw [← mul_sum, Fin.sum_univ_eq_sum_range
              (fun i ↦ (((i + 1 : ℕ) : ℝ) ^ (-γ)) * (n : ℝ) ^ (β * p) +
                (((i + 1 : ℕ) : ℝ) ^ (-p)) * (n : ℝ) ^ p + 1)]
            simp only [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul, mul_one]
        _ ≤ (3 * C₀) ^ p * (((m : ℝ) ^ (1 - γ) / (1 - γ)) * (n : ℝ) ^ (β * p) +
              (p / (p - 1)) * (n : ℝ) ^ p + (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (by positivity)
            · exact mul_le_mul_of_nonneg_right
                (sum_range_rpow_neg_le_of_lt_one hγ0 hγ1 m) (by positivity)
            · exact mul_le_mul_of_nonneg_right
                (sum_range_rpow_neg_le_of_one_lt hp_gt1 m) (by positivity)
    dsimp only
    rw [hnorm_eq]
    refine hsum_range.trans ?_
    let M := max (1 / (1 - γ)) (max (p / (p - 1)) 1)
    have hM1 : 1 / (1 - γ) ≤ M := le_max_left _ _
    have hM2 : p / (p - 1) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM3 : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have ht1 : ((m : ℝ) ^ (1 - γ) / (1 - γ)) * (n : ℝ) ^ (β * p) ≤
        M * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (β * p)) := by
      dsimp only [γ]
      rw [div_eq_mul_inv, mul_comm ((m : ℝ) ^ _), ← one_div, mul_assoc]
      exact mul_le_mul_of_nonneg_right hM1 (by positivity)
    have ht23 : (p / (p - 1)) * (n : ℝ) ^ p + (m : ℝ) ≤
        M * (((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1)) := by
      have hmn_nonneg : 0 ≤ (m : ℝ) + (n : ℝ) ^ p := by positivity
      calc (p / (p - 1)) * (n : ℝ) ^ p + (m : ℝ)
          ≤ M * (n : ℝ) ^ p + M * (m : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right hM2 (by positivity))
              (le_mul_of_one_le_left (Nat.cast_nonneg m) hM3)
        _ = M * ((m : ℝ) + (n : ℝ) ^ p) := by ring
        _ ≤ M * (((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hmn_nonneg hlog1)
              (zero_le_one.trans hM3)
    calc (3 * C₀) ^ p * (((m : ℝ) ^ (1 - γ) / (1 - γ)) * (n : ℝ) ^ (β * p) +
          (p / (p - 1)) * (n : ℝ) ^ p + (m : ℝ))
        ≤ (3 * C₀) ^ p * (M * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (β * p)) +
            M * (((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C_F * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (β * p) +
            ((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1)) := by
          dsimp only [C_F, M]; ring

/-- Sub-threshold $p$-norm Zarankiewicz upper bound (`PROP:Zaran-p-small` and the
$p \in [1, \frac{1}{2 - \alpha - \beta})$ branch of `THM:Zaran-threshold`): for $\alpha < 1$,
$\beta < 1$, and $1 \le p < p_* = \frac{1}{2 - \alpha - \beta}$ with
$\delta = \frac{1 - p(2 - \alpha - \beta)}{2}$, there exists $C_F > 0$ such that for all $m \ge 1$
and $n \ge 2$,
$Z_{p, \mathrm{left}}(m, n, F) \le C_F (m^{1 - p(1 - \alpha)} n^{\beta p} +
(m + n^p) (\log_2 n)^{\frac{p_* - 1}{\delta} + 1})$. -/
theorem prop_zaran_p_small {W₁ W₂ : Type*} {F : SimpleGraph (W₁ ⊕ W₂)}
    {α β C₀ : ℝ} (hα1 : α < 1) (hβ1 : β < 1) (hC₀ : 0 < C₀)
    (hZ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (bipartiteZarankiewicz m n F : ℝ) ≤
        C₀ * ((m : ℝ) ^ α * (n : ℝ) ^ β + (n : ℝ) + (m : ℝ)))
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 1 / (2 - α - β)) :
    let p_ast := 1 / (2 - α - β)
    let δ := (1 - p * (2 - α - β)) / 2
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
      bipartiteZarankiewiczLeft m n F p ≤
        C_F * ((m : ℝ) ^ (1 - p * (1 - α)) * (n : ℝ) ^ (β * p) +
          ((m : ℝ) + (n : ℝ) ^ p) * (log2 (n : ℝ)) ^ ((p_ast - 1) / δ + 1)) :=
  prop_zaran_p_small_of_upper_bound hα1 hβ1 hC₀ (hasZarankiewiczUpperBound_of_zarankiewicz hZ)
    hp1 hp2

end ZarankiewiczSmallP

end Papers.arxiv_2411_15579
