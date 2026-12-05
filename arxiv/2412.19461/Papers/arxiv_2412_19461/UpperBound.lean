module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, "On Tight Tree‐Complete
   Hypergraph Ramsey Numbers", arXiv:2412.19461, https://arxiv.org/abs/2412.19461, DOI:
   https://doi.org/10.1002/jgt.70054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_19461.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-!
# Tight Tree–Complete Hypergraph Ramsey Numbers: Turán and Alteration Upper Bounds

This module formalizes Section 2 (*Upper bounds*) of Jiaxi Nie, *On tight tree-complete hypergraph
Ramsey numbers* (`arXiv:2412.19461`), proving the folklore tight-tree Turán bound via `(r - 1)`-
shadow codegree peeling and greedy tight-tree embedding, together with the probabilistic alteration
upper bounds on `ramseyNumber T n` (`R(T, n)`) under standard Lean axioms:

1. **Minimum-codegree tight-tree embedding and Turán upper bound**:
   `containsCopy_of_codegree_shadow_ge`, `card_edges_le_of_isFreeOf_isTightTree`,
   `card_edges_le_of_isFreeOf_isTightTree_fin`, `singleTuranNumber_activeCore_le_of_isTightTree`,
   `singleTuranNumber_le_of_isTightTree_of_activeVertices_eq_univ`,
   `singleTuranNumber_le_of_isTightTree`, `singleTuranDensity_eq_zero_of_isTightTree`, and
   `ramseyNumber_eq_self_of_isTightTree_of_card_edges_eq_one` (`R(T, n) = n` when `#T.edges = 1`).
2. **Explicit upper-bound formula and probabilistic alteration Ramsey bounds**:
   `upperBoundFormula r k n = 2 * (k - 1) * (2 * e * n / (r - 1)) ^ (r - 1)`,
   `ramseyNumber_le_upperBoundFormula_of_sub_one_le` (`2 ≤ #T.edges` and `r - 1 ≤ n`),
   `ramseyNumber_le_upperBoundFormula_of_le_seven` (`2 ≤ r ≤ 7`, `2 ≤ #T.edges`, and `1 ≤ n`),
   `ramseyNumber_le_upperBoundFormula_of_isNontrivial_of_le_seven`, and
   `ramseyNumber_le_upperBoundFormula_add_self` (unconditional `+ n` bound for all `r ≥ 2`).
3. **Polynomial $O(n^{r-1})$ upper bounds and boundary counterexamples**:
   `exists_ramseyNumber_upper_bound_of_le_seven`, `exists_ramseyNumber_upper_bound_three`,
   `exists_ramseyNumber_upper_bound_four`, `exists_ramseyNumber_upper_bound`,
   `counterexample_prop22_single_edge`, `counterexample_prop22_nontrivial_small_n`, and
   `sharpness_le_seven_prop22`.

## Main declarations

- `Papers.arxiv_2412_19461.containsCopy_of_codegree_shadow_ge`,
  `card_edges_le_of_isFreeOf_isTightTree`, `card_edges_le_of_isFreeOf_isTightTree_fin`
- `Papers.arxiv_2412_19461.singleTuranNumber_activeCore_le_of_isTightTree`,
  `singleTuranNumber_le_of_isTightTree`, `singleTuranDensity_eq_zero_of_isTightTree`,
  `ramseyNumber_eq_self_of_isTightTree_of_card_edges_eq_one`
- `Papers.arxiv_2412_19461.upperBoundFormula`, `ramseyNumber_le_upperBoundFormula_of_sub_one_le`,
  `ramseyNumber_le_upperBoundFormula_of_le_seven`, `ramseyNumber_le_upperBoundFormula_add_self`
- `Papers.arxiv_2412_19461.exists_ramseyNumber_upper_bound_of_le_seven`,
  `exists_ramseyNumber_upper_bound_three`, `exists_ramseyNumber_upper_bound_four`,
  `exists_ramseyNumber_upper_bound`
- `Papers.arxiv_2412_19461.counterexample_prop22_single_edge`,
  `counterexample_prop22_nontrivial_small_n`, `sharpness_le_seven_prop22`

## Source correspondence

All references below refer to `main.tex`:

- Section 1, Theorem 1.1 (`\label{thm:main}`, lines 93–98) & lines 110–113:
  `exists_ramseyNumber_upper_bound_three`, `exists_ramseyNumber_upper_bound_four`,
  `exists_ramseyNumber_upper_bound`.
- Section 2, Proposition 2.1 (`\label{prop:Turan}`, lines 127–129):
  `card_edges_le_of_isFreeOf_isTightTree`, `card_edges_le_of_isFreeOf_isTightTree_fin`,
  `singleTuranNumber_activeCore_le_of_isTightTree`, `singleTuranNumber_le_of_isTightTree`.
- Section 2, Proposition 2.2 (lines 132–147): `upperBoundFormula`,
  `ramseyNumber_le_upperBoundFormula_of_sub_one_le`,
  `ramseyNumber_le_upperBoundFormula_of_le_seven`, `ramseyNumber_le_upperBoundFormula_add_self`.

## Formalization Notes

In Section 2, Proposition 2.2 (`main.tex`, lines 132–137, in
`arXiv:2412.19461v1`), the bound `R(T, n) ≤ 2(k - 1)(2en / (r - 1))^{r - 1}` is stated without the
conditions `k ≥ 2` or `n ≥ r - 1` (or `r ≤ 7` with `k ≥ 2` and `n ≥ 1`):

1. When `k = 1`, a single-edge `r`-graph `T` satisfies Definition 1 (`IsTightTree`) with `1` edge,
   giving `R(T, n) = n` while the right-hand side vanishes (`counterexample_prop22_single_edge`:
   `r = 3`, `T = tightPath 3 3`, `n = 4`).
2. Even for non-trivial tight `r`-trees (`k ≥ r + 1 ≥ 3`) with no isolated vertices, when `r ≥ 8`
   and `1 ≤ n < r - 1` is small, `R(T, n) = n` whereas `(2en / (r - 1))^{r - 1}` decays
   exponentially (`counterexample_prop22_nontrivial_small_n`: `r = 20`, `T = tightPath 20 40`,
   `k = 21`, `n = 2`, where `40 * (4e / 19)^{19} < 2 = R(T, 2)`; and `sharpness_le_seven_prop22`
   at `r = 8`, `k = 2`, `n = 1`). In the paper's proof (lines 140–143), `N` is treated as an
   integer without rounding and `p ≤ 1` requires `N` large enough for `(k - 1)\binom{N}{r - 1}` to
   exceed `N / 2`.

This module establishes the literal formula for all `k ≥ 2` and `n ≥ r - 1`
(`ramseyNumber_le_upperBoundFormula_of_sub_one_le`), the literal formula for all `2 ≤ r ≤ 7`,
`k ≥ 2`, and `n ≥ 1` (`ramseyNumber_le_upperBoundFormula_of_le_seven`, covering `r = 3, 4` in
Theorem 1.1 unconditionally in `n ≥ 1`), and the unconditional bound adding `+ n` for all `r ≥ 2`,
all tight `r`-trees `T`, and all `n : ℕ` (`ramseyNumber_le_upperBoundFormula_add_self`).
-/

public section

open Finset

namespace Papers.arxiv_2412_19461

/-! ### 1. Shadow codegree peeling and the tight-tree Turán bound -/

section TuranBound

/-- Iteratively deleting `(r - 1)`-shadow elements of codegree `< k` yields a subhypergraph `G₀`
in which every shadow element has codegree at least `k`, losing at most `(k - 1)` edges per deleted
shadow element. -/
private lemma exists_subhypergraph_min_codegree {r : ℕ} {V : Type*} [DecidableEq V]
    (hr : 1 ≤ r) (G : TauCeti.UniformHypergraph r V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ G₀ : TauCeti.UniformHypergraph r V,
      G₀.edges ⊆ G.edges ∧
      #G.edges ≤ #G₀.edges + (k - 1) * (#G.shadow - #G₀.shadow) ∧
      ∀ A ∈ G₀.shadow, k ≤ G₀.codegree A := by
  suffices h : ∀ s : ℕ, ∀ G : TauCeti.UniformHypergraph r V, #G.shadow = s →
      ∃ G₀ : TauCeti.UniformHypergraph r V, G₀.edges ⊆ G.edges ∧
        #G.edges ≤ #G₀.edges + (k - 1) * (#G.shadow - #G₀.shadow) ∧
        ∀ A ∈ G₀.shadow, k ≤ G₀.codegree A from h #G.shadow G rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro G hs
    by_cases hall : ∀ A ∈ G.shadow, k ≤ G.codegree A
    · exact ⟨G, Subset.rfl, by simp, hall⟩
    · push Not at hall
      rcases hall with ⟨A, hA_sh, hA_lt⟩
      let G' : TauCeti.UniformHypergraph r V :=
        { edges := G.edges.filter (¬ A ⊆ ·)
          edge_card := fun e he ↦ G.edge_card e (mem_filter.mp he).1 }
      have hG'_sub : G'.edges ⊆ G.edges := filter_subset _ G.edges
      have hsh_sub : G'.shadow ⊆ G.shadow := TauCeti.UniformHypergraph.shadow_mono hG'_sub
      have hA_not : A ∉ G'.shadow := fun hA' ↦ by
        rcases (TauCeti.UniformHypergraph.mem_shadow_iff hr).mp hA' with ⟨_, e, he, hAe⟩
        exact (mem_filter.mp he).2 hAe
      have hsh_ssub : G'.shadow ⊂ G.shadow :=
        ssubset_iff_subset_not_subset.mpr ⟨hsh_sub, fun h ↦ hA_not (h hA_sh)⟩
      have hcard_split : #G.edges = #G'.edges + G.codegree A := by
        have hdisj : Disjoint G'.edges (G.edges.filter (A ⊆ ·)) :=
          disjoint_left.mpr fun e he1 he2 ↦ (mem_filter.mp he1).2 (mem_filter.mp he2).2
        have hunion : G'.edges ∪ G.edges.filter (A ⊆ ·) = G.edges := by
          ext e; simp only [G', mem_union, mem_filter]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun he ↦ if hAe : A ⊆ e then Or.inr ⟨he, hAe⟩ else Or.inl ⟨he, hAe⟩⟩
        rw [G.codegree_def A, ← card_union_of_disjoint hdisj, hunion]
      obtain ⟨G₀, hG₀_sub, hG'_le, hG₀_cod⟩ := ih #G'.shadow (hs ▸ card_lt_card hsh_ssub) G' rfl
      have hG₀_sh_le : #G₀.shadow ≤ #G'.shadow :=
        card_le_card (TauCeti.UniformHypergraph.shadow_mono hG₀_sub)
      have hG'_sh_lt : #G'.shadow < #G.shadow := card_lt_card hsh_ssub
      refine ⟨G₀, hG₀_sub.trans hG'_sub, ?_, hG₀_cod⟩
      calc #G.edges = #G'.edges + G.codegree A := hcard_split
        _ ≤ (#G₀.edges + (k - 1) * (#G'.shadow - #G₀.shadow)) + (k - 1) :=
            Nat.add_le_add hG'_le (by omega)
        _ = #G₀.edges + (k - 1) * ((#G'.shadow - #G₀.shadow) + 1) := by ring
        _ ≤ #G₀.edges + (k - 1) * (#G.shadow - #G₀.shadow) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left (k - 1) (by omega)) _

/-- **Greedy minimum-codegree tight-tree embedding**: if `1 ≤ r`, `T` is a tight `r`-tree, `H` has
at least one hyperedge, and every `(r - 1)`-set in `H.shadow` has codegree at least `#T.edges` in
`H`, then `H` contains a copy of `T`. -/
theorem containsCopy_of_codegree_shadow_ge {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (hr : 1 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree)
    {H : TauCeti.UniformHypergraph r V} (hne : H.edges.Nonempty)
    (hcod : ∀ A ∈ H.shadow, #T.edges ≤ H.codegree A) :
    ContainsCopy T H := by
  have hT₀ : T.activeCore.IsTightTree := isTightTree_activeCore_iff.mpr hT
  rcases TauCeti.UniformHypergraph.isTightTree_iff.mp hT₀ with ⟨k, e, hord⟩
  have hk_eq : k = #T.edges := by
    rw [← hord.card_edges_eq, TauCeti.UniformHypergraph.card_edges_activeCore]
  rcases TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mp hord with ⟨hk1, himg_edges, hstep⟩
  let S : ℕ → Finset ↥T.activeVertices :=
    fun m ↦ ((univ : Finset (Fin k)).filter (·.1 < m)).biUnion e
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ f : ↥T.activeVertices → V, Set.InjOn f (S m) ∧ #(S m) = m + r - 1 ∧
        ∀ j : Fin k, j.1 < m → (e j).image f ∈ H.edges := by
    intro m hm1 hmk
    induction m, hm1 using Nat.le_induction with
    | base =>
      rcases hne with ⟨g₀, hg₀⟩
      have hg₀_card : #g₀ = r := H.edge_card g₀ hg₀
      have he₀_card : #(e ⟨0, hk1⟩) = r := T.activeCore.edge_card _ (hord.mem_edges ⟨0, hk1⟩)
      obtain ⟨v₀, _⟩ := card_pos.mp (show 0 < #g₀ by omega)
      let φ : ↥(e ⟨0, hk1⟩) ≃ ↥g₀ := Fintype.equivOfCardEq (by simp [he₀_card, hg₀_card])
      let f : ↥T.activeVertices → V :=
        fun x ↦ if hx : x ∈ e ⟨0, hk1⟩ then (φ ⟨x, hx⟩).1 else v₀
      have hfilt1 : (univ : Finset (Fin k)).filter (·.1 < 1) = {⟨0, hk1⟩} := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      have hS1 : S 1 = e ⟨0, hk1⟩ := by dsimp [S]; rw [hfilt1, singleton_biUnion]
      refine ⟨f, ?_, by rw [hS1, he₀_card]; omega, ?_⟩
      · intro x hx y hy hxy
        rw [mem_coe, hS1] at hx hy; simp only [f, hx, hy, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))
      · intro j hj1
        rw [show j = ⟨0, hk1⟩ from Fin.ext (by dsimp; omega)]
        suffices himg0 : (e ⟨0, hk1⟩).image f = g₀ by rwa [himg0]
        ext v; simp only [mem_image]
        refine ⟨?_, fun hv ↦ ⟨(φ.symm ⟨v, hv⟩).1, (φ.symm ⟨v, hv⟩).2, ?_⟩⟩
        · rintro ⟨x, hx, rfl⟩; simp only [f, hx, ↓reduceDIte]; exact (φ ⟨x, hx⟩).2
        · simp only [f, (φ.symm ⟨v, hv⟩).2, ↓reduceDIte, Subtype.eta]
          exact congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)
    | @succ m hm ih =>
      obtain ⟨f, hinj, hcardS, hedges⟩ := ih (Nat.le_of_succ_le hmk)
      let i : Fin k := ⟨m, hmk⟩
      obtain ⟨z, p, hpi, hzi, hfresh, hsub⟩ := hstep i (by dsimp [i]; omega)
      have hep_sub : e p ⊆ S m := subset_biUnion_of_mem e (mem_filter.mpr ⟨mem_univ p, hpi⟩)
      let Au : Finset ↥T.activeVertices := (e i).erase z
      have hAu_sub : Au ⊆ S m := hsub.trans hep_sub
      have hz_not_Sm : z ∉ S m := by
        rw [mem_biUnion]; rintro ⟨h, hh, hzh⟩; exact hfresh h (mem_filter.mp hh).2 hzh
      have hfilt_succ : (univ : Finset (Fin k)).filter (·.1 < m + 1) =
          insert i ((univ : Finset (Fin k)).filter (·.1 < m)) := by
        ext j; simp only [i, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hS_succ : S (m + 1) = insert z (S m) := by
        dsimp [S]; rw [hfilt_succ, biUnion_insert]; ext u; simp only [mem_union, mem_insert]
        refine ⟨fun h ↦ h.elim (fun hui ↦ ?_) Or.inr,
          fun h ↦ h.elim (fun huz ↦ Or.inl (huz ▸ hzi)) Or.inr⟩
        exact if huz : u = z then Or.inl huz else Or.inr (hAu_sub (mem_erase.mpr ⟨huz, hui⟩))
      have hAu_card : #Au = r - 1 := by
        dsimp [Au]; rw [card_erase_of_mem hzi, T.activeCore.edge_card _ (hord.mem_edges i)]
      let Av : Finset V := Au.image f
      have hAv_card : #Av = r - 1 := by
        dsimp [Av]; rw [card_image_of_injOn (hinj.mono hAu_sub), hAu_card]
      have hAv_sh : Av ∈ H.shadow :=
        (TauCeti.UniformHypergraph.mem_shadow_iff hr).mpr
          ⟨hAv_card, (e p).image f, hedges p hpi, image_subset_image hsub⟩
      have hcod_Av : k ≤ #(H.edges.filter (Av ⊆ ·)) := by
        rw [← H.codegree_def, hk_eq]; exact hcod Av hAv_sh
      have hex_w : ∃ w : V, w ∉ (S m).image f ∧ insert w Av ∈ H.edges := by
        by_contra hno
        have hE_sub : H.edges.filter (Av ⊆ ·) ⊆
            (((S m).image f) \ Av).image (fun w ↦ insert w Av) := by
          intro g hg
          rcases mem_filter.mp hg with ⟨hgH, hAvg⟩
          have hg_card : #g = r := H.edge_card g hgH
          obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #(g \ Av) by
            rw [card_sdiff_of_subset hAvg, hg_card, hAv_card]; omega)
          rcases mem_sdiff.mp hw with ⟨hwg, hwAv⟩
          have hins_eq : insert w Av = g := eq_of_subset_of_card_le (insert_subset hwg hAvg)
            (by rw [card_insert_of_notMem hwAv, hAv_card, hg_card]; omega)
          have hins_mem : insert w Av ∈ H.edges := by rwa [hins_eq]
          have hw_mem : w ∈ (S m).image f := by by_contra hnot; exact hno ⟨w, hnot, hins_mem⟩
          exact mem_image.mpr ⟨w, mem_sdiff.mpr ⟨hw_mem, hwAv⟩, hins_eq⟩
        have hcard_le : #(H.edges.filter (Av ⊆ ·)) ≤ m := by
          calc #(H.edges.filter (Av ⊆ ·))
              ≤ #((((S m).image f) \ Av).image (fun w ↦ insert w Av)) := card_le_card hE_sub
            _ ≤ #(((S m).image f) \ Av) := card_image_le
            _ = #((S m).image f) - #Av := card_sdiff_of_subset (image_subset_image hAu_sub)
            _ = m := by rw [card_image_of_injOn hinj, hcardS, hAv_card]; omega
        omega
      rcases hex_w with ⟨w, hw_not, hins_mem⟩
      let f' : ↥T.activeVertices → V := fun u ↦ if u = z then w else f u
      have hf'_Sm : ∀ u ∈ S m, f' u = f u := fun u hu ↦ by
        simp [f', show u ≠ z from fun hEq ↦ hz_not_Sm (hEq ▸ hu)]
      refine ⟨f', ?_, by rw [hS_succ, card_insert_of_notMem hz_not_Sm, hcardS]; omega, ?_⟩
      · intro u₁ hu₁ u₂ hu₂ hEq
        rw [mem_coe, hS_succ, mem_insert] at hu₁ hu₂
        rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
        · rfl
        · rw [hf'_Sm u₂ hu₂] at hEq; simp only [f', ↓reduceIte] at hEq
          exact absurd (hEq ▸ mem_image_of_mem f hu₂) hw_not
        · rw [hf'_Sm u₁ hu₁] at hEq; simp only [f', ↓reduceIte] at hEq
          exact absurd (hEq.symm ▸ mem_image_of_mem f hu₁) hw_not
        · rw [hf'_Sm u₁ hu₁, hf'_Sm u₂ hu₂] at hEq; exact hinj hu₁ hu₂ hEq
      · intro j hj_lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hj_m | hj_eq
        · have hej_sub : e j ⊆ S m :=
            subset_biUnion_of_mem e (mem_filter.mpr ⟨mem_univ j, hj_m⟩)
          rw [image_congr fun u hu ↦ hf'_Sm u (hej_sub hu)]
          exact hedges j hj_m
        · rw [show j = i from Fin.ext hj_eq, ← insert_erase hzi, image_insert]
          change insert (f' z) (Au.image f') ∈ H.edges
          rw [show f' z = w by simp [f'], image_congr fun u hu ↦ hf'_Sm u (hAu_sub hu)]
          exact hins_mem
  obtain ⟨f, hinj, _, hedges⟩ := hind k hk1 le_rfl
  have hmem_Sk : ∀ x : ↥T.activeVertices, x ∈ S k := fun x ↦ by
    rcases TauCeti.UniformHypergraph.mem_activeVertices_iff.mp x.2 with ⟨g, hg, hxg⟩
    have hg₀ : g.subtype (· ∈ T.activeVertices) ∈ T.activeCore.edges := by
      rw [TauCeti.UniformHypergraph.edges_activeCore]; exact mem_image_of_mem _ hg
    rw [← himg_edges] at hg₀
    rcases mem_image.mp hg₀ with ⟨j, _, hj⟩
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, j.2⟩, hj ▸ mem_subtype.mpr hxg⟩
  refine containsCopy_iff.mpr <| TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨fun x y hxy ↦ hinj (hmem_Sk x) (hmem_Sk y) hxy,
        TauCeti.UniformHypergraph.isHom_iff.mpr fun g hg ↦ ?_⟩⟩
  rw [← himg_edges] at hg
  rcases mem_image.mp hg with ⟨j, _, rfl⟩
  exact hedges j j.2

/-- **Folklore tight-tree Turán upper bound**: for `2 ≤ r` and any tight `r`-tree `T`, every
`$T$-free` `r`-uniform hypergraph `H` on a finite vertex type `V` has at most
`(#T.edges - 1) * (Fintype.card V).choose (r - 1)` hyperedges. -/
theorem card_edges_le_of_isFreeOf_isTightTree {r : ℕ} {U V : Type*} [DecidableEq U] [Fintype V]
    [DecidableEq V] (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree)
    {H : TauCeti.UniformHypergraph r V} (hfree : IsFreeOf T H) :
    #H.edges ≤ (#T.edges - 1) * (Fintype.card V).choose (r - 1) := by
  have hr1 : 1 ≤ r := Nat.one_le_of_lt hr
  obtain ⟨G₀, hG₀_sub, hH_le, hG₀_cod⟩ :=
    exists_subhypergraph_min_codegree hr1 H hT.one_le_card_edges
  have hG₀_empty : G₀.edges = ∅ := by
    by_contra hne
    exact isFreeOf_iff.mp (hfree.mono_edges hG₀_sub)
      (containsCopy_of_codegree_shadow_ge hr1 hT (nonempty_iff_ne_empty.mpr hne) hG₀_cod)
  calc #H.edges
      ≤ #G₀.edges + (#T.edges - 1) * (#H.shadow - #G₀.shadow) := hH_le
    _ = (#T.edges - 1) * (#H.shadow - #G₀.shadow) := by rw [hG₀_empty, card_empty, zero_add]
    _ ≤ (#T.edges - 1) * #H.shadow := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (#T.edges - 1) * (Fintype.card V).choose (r - 1) :=
        Nat.mul_le_mul_left _ H.card_shadow_le

/-- `Fin n` specialization of `card_edges_le_of_isFreeOf_isTightTree`. -/
theorem card_edges_le_of_isFreeOf_isTightTree_fin {r n : ℕ} {U : Type*} [DecidableEq U]
    (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree)
    {H : TauCeti.UniformHypergraph r (Fin n)} (hfree : IsFreeOf T H) :
    #H.edges ≤ (#T.edges - 1) * n.choose (r - 1) := by
  simpa using card_edges_le_of_isFreeOf_isTightTree hr hT hfree

/-- The folklore tight-tree Turán bound lies within a factor of `r` of Kalai's conjectured bound
`((#T.edges - 1) / r) * (Fintype.card V).choose (r - 1)`. -/
theorem card_edges_le_kalai_mul_rank {r : ℕ} {U V : Type*} [DecidableEq U] [Fintype V]
    [DecidableEq V] (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree)
    {H : TauCeti.UniformHypergraph r V} (hfree : IsFreeOf T H) :
    (#H.edges : ℝ) ≤
      (r : ℝ) * (((#T.edges - 1 : ℕ) : ℝ) / (r : ℝ) * ((Fintype.card V).choose (r - 1) : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hreal : (#H.edges : ℝ) ≤ ((#T.edges - 1 : ℕ) : ℝ) * ((Fintype.card V).choose (r - 1) : ℝ) :=
    by exact_mod_cast card_edges_le_of_isFreeOf_isTightTree hr hT hfree
  exact hreal.trans_eq (by field_simp [hr0])

/-- For every `2 ≤ r`, tight `r`-tree `T`, and `n : ℕ`, the single-hypergraph Turán number of
`T.activeCore` satisfies `T.activeCore.singleTuranNumber n ≤ (#T.edges - 1) * n.choose (r - 1)`. -/
theorem singleTuranNumber_activeCore_le_of_isTightTree {r : ℕ} {U : Type*} [DecidableEq U]
    (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree) (n : ℕ) :
    T.activeCore.singleTuranNumber n ≤ (#T.edges - 1) * n.choose (r - 1) := by
  have hnot_empty : ¬ T.activeCore.Embeds (TauCeti.UniformHypergraph.empty r (Fin n)) :=
    fun hemb ↦ by
      rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
      rcases (isTightTree_activeCore_iff.mpr hT).edges_nonempty with ⟨e₀, he₀⟩
      have himg := (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).2.image_mem he₀
      rw [TauCeti.UniformHypergraph.edges_empty] at himg; exact notMem_empty _ himg
  obtain ⟨H, hH_not, hH_card⟩ :=
    TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty
  rw [← hH_card]
  exact card_edges_le_of_isFreeOf_isTightTree_fin hr hT
    (isFreeOf_iff.mpr (mt containsCopy_iff.mp hH_not))

/-- For a tight `r`-tree `T` (`2 ≤ r`) with no isolated vertices (`T.activeVertices = univ`),
`T.singleTuranNumber n ≤ (#T.edges - 1) * n.choose (r - 1)` for every `n : ℕ`. -/
theorem singleTuranNumber_le_of_isTightTree_of_activeVertices_eq_univ {r : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U}
    (hT : T.IsTightTree) (hact : T.activeVertices = univ) (n : ℕ) :
    T.singleTuranNumber n ≤ (#T.edges - 1) * n.choose (r - 1) := by
  have hnot_empty : ¬ T.Embeds (TauCeti.UniformHypergraph.empty r (Fin n)) := fun hemb ↦ by
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    rcases hT.edges_nonempty with ⟨e₀, he₀⟩
    have himg := (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).2.image_mem he₀
    rw [TauCeti.UniformHypergraph.edges_empty] at himg; exact notMem_empty _ himg
  obtain ⟨H, hH_not, hH_card⟩ :=
    TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty
  have hfree : IsFreeOf T H := by
    rw [isFreeOf_iff, containsCopy_iff_embeds_of_activeVertices_eq_univ hact]; exact hH_not
  rw [← hH_card]; exact card_edges_le_of_isFreeOf_isTightTree_fin hr hT hfree

/-- For a tight `r`-tree `T` (`2 ≤ r`) on `U` and `Fintype.card U ≤ n`,
`T.singleTuranNumber n ≤ (#T.edges - 1) * n.choose (r - 1)`. -/
theorem singleTuranNumber_le_of_isTightTree {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree) {n : ℕ}
    (hn : Fintype.card U ≤ n) :
    T.singleTuranNumber n ≤ (#T.edges - 1) * n.choose (r - 1) := by
  rw [← T.singleTuranNumber_activeCore_eq_of_le hn]
  exact singleTuranNumber_activeCore_le_of_isTightTree hr hT n

/-- Every tight `r`-tree `T` (`2 ≤ r`) is degenerate of Turán density `0`. -/
theorem singleTuranDensity_eq_zero_of_isTightTree {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree) :
    T.singleTuranDensity = 0 := by
  rw [← T.singleTuranDensity_activeCore_eq]
  refine le_antisymm ?_ T.activeCore.singleTuranDensity_nonneg
  by_contra! hpos
  let C : ℝ := ((#T.edges - 1 : ℕ) : ℝ) * (r : ℝ)
  obtain ⟨d, hd⟩ := exists_nat_gt (C / T.activeCore.singleTuranDensity)
  have hd1 : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : (d : ℝ) = 0 := by simp [show d = 0 by omega]
    have hnonneg : 0 ≤ C / T.activeCore.singleTuranDensity := by positivity
    linarith
  let n : ℕ := (r - 1) + d
  have hrn : r ≤ n := by omega
  have hchoose_eq : n.choose r * r = n.choose (r - 1) * d := by
    have hfac1 := Nat.choose_mul_factorial_mul_factorial hrn
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ n by omega)
    have hr_fac : r.factorial = r * (r - 1).factorial := by
      rcases r with _ | m; · omega
      · simp [Nat.factorial_succ]
    have hn_sub : (n - (r - 1)).factorial = d * (n - r).factorial := by
      rw [show n - (r - 1) = d by omega, show n - r = d - 1 by omega]
      rcases d with _ | d'; · omega
      · simp [Nat.factorial_succ]
    refine Nat.eq_of_mul_eq_mul_right
      (show 0 < (r - 1).factorial * (n - r).factorial by positivity) ?_
    calc n.choose r * r * ((r - 1).factorial * (n - r).factorial)
        = n.choose r * r.factorial * (n - r).factorial := by rw [hr_fac]; ring
      _ = n.choose (r - 1) * (r - 1).factorial * (n - (r - 1)).factorial := hfac1.trans hfac2.symm
      _ = n.choose (r - 1) * d * ((r - 1).factorial * (n - r).factorial) := by rw [hn_sub]; ring
  have hc_pos : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hd_pos : 0 < (d : ℝ) := by positivity
  have hchoose_div : (n.choose (r - 1) : ℝ) / (n.choose r : ℝ) = (r : ℝ) / (d : ℝ) := by
    rw [div_eq_div_iff hc_pos.ne' hd_pos.ne']
    have hreal_eq : (n.choose r : ℝ) * (r : ℝ) = (n.choose (r - 1) : ℝ) * (d : ℝ) := by
      exact_mod_cast hchoose_eq
    linarith
  have hturan_le := singleTuranNumber_activeCore_le_of_isTightTree hr hT n
  have hupper : T.activeCore.singleTuranDensity ≤ C / (d : ℝ) := by
    calc T.activeCore.singleTuranDensity
        ≤ (T.activeCore.singleTuranNumber n : ℝ) / (n.choose r : ℝ) :=
            T.activeCore.singleTuranDensity_le_singleTuranNumber_div_choose hrn
      _ ≤ (((#T.edges - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ)) / (n.choose r : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hturan_le) hc_pos.le
      _ = C / (d : ℝ) := by
            rw [mul_div_assoc, hchoose_div]; dsimp [C]; ring
  have hmul1 : T.activeCore.singleTuranDensity * (d : ℝ) ≤ C := (le_div_iff₀ hd_pos).mp hupper
  have hmul2 : C < T.activeCore.singleTuranDensity * (d : ℝ) := by
    have := (div_lt_iff₀ hpos).mp hd; linarith
  linarith

/-- If `T` (`1 ≤ r`) is a single-edge tight `r`-tree (`#T.edges = 1`), then every `$T$-free`
`r`-uniform hypergraph `H` has no hyperedges (`H.edges = ∅`). -/
theorem edges_eq_empty_of_isFreeOf_isTightTree_of_card_edges_eq_one {r : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] (hr : 1 ≤ r) {T : TauCeti.UniformHypergraph r U}
    (hT : T.IsTightTree) (hk : #T.edges = 1) {H : TauCeti.UniformHypergraph r V}
    (hfree : IsFreeOf T H) : H.edges = ∅ := by
  by_contra hne
  refine isFreeOf_iff.mp hfree
    (containsCopy_of_codegree_shadow_ge hr hT (nonempty_iff_ne_empty.mpr hne) fun A hA ↦ ?_)
  rw [hk, H.codegree_def]
  rcases (TauCeti.UniformHypergraph.mem_shadow_iff hr).mp hA with ⟨_, e, he, hAe⟩
  exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hAe⟩⟩

/-- For any single-edge tight `r`-tree `T` (`1 ≤ r`, `#T.edges = 1`) and every `n : ℕ`,
`ramseyNumber T n = n`. -/
theorem ramseyNumber_eq_self_of_isTightTree_of_card_edges_eq_one {r : ℕ} {U : Type*}
    [DecidableEq U] (hr : 1 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree)
    (hk : #T.edges = 1) (n : ℕ) :
    ramseyNumber T n = n := by
  refine le_antisymm ?_ (le_ramseyNumber_of_edges_nonempty hr hT.edges_nonempty)
  refine ramseyNumber_le_of_forall_isFreeOf_le_indepNumber hr fun H hfree ↦ ?_
  have hempty_edges := edges_eq_empty_of_isFreeOf_isTightTree_of_card_edges_eq_one hr hT hk hfree
  have hH_eq : H = TauCeti.UniformHypergraph.empty r (Fin n) :=
    TauCeti.UniformHypergraph.ext (hempty_edges.trans TauCeti.UniformHypergraph.edges_empty.symm)
  rw [hH_eq, indepNumber_empty hr, Fintype.card_fin]

end TuranBound

/-! ### 2. Explicit upper-bound formula and binomial-exponential estimates -/

section UpperBoundFormula

/-- The explicit tight-tree Ramsey upper-bound expression
`2 * (k - 1) * (2 * e * n / (r - 1)) ^ (r - 1)` for uniformity `r`, edge count `k`, and target `n`.
-/
noncomputable def upperBoundFormula (r k n : ℕ) : ℝ :=
  2 * ((k - 1 : ℕ) : ℝ) * (2 * Real.exp 1 * (n : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (r - 1)

/-- Definitional unfolding of `upperBoundFormula r k n`. -/
lemma upperBoundFormula_def (r k n : ℕ) :
    upperBoundFormula r k n =
      2 * ((k - 1 : ℕ) : ℝ) * (2 * Real.exp 1 * (n : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (r - 1) := by rfl

/-- `upperBoundFormula r k n` is always nonnegative. -/
theorem upperBoundFormula_nonneg (r k n : ℕ) : 0 ≤ upperBoundFormula r k n := by
  rw [upperBoundFormula_def]; positivity

/-- For `2 ≤ r`, `2 ≤ k`, and `1 ≤ n`, `upperBoundFormula r k n` is strictly positive. -/
theorem upperBoundFormula_pos {r k n : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    0 < upperBoundFormula r k n := by
  rw [upperBoundFormula_def]
  have hk1 : 0 < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hr1 : 0 < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
  have hn1 : 0 < (n : ℝ) := by positivity
  positivity

/-- When `k ≤ 1`, `upperBoundFormula r k n = 0`. -/
@[simp, grind =] theorem upperBoundFormula_eq_zero_of_le_one {r k n : ℕ} (hk : k ≤ 1) :
    upperBoundFormula r k n = 0 := by
  rw [upperBoundFormula_def, show k - 1 = 0 by omega]; simp

/-- When `2 ≤ r`, `upperBoundFormula r k 0 = 0`. -/
theorem upperBoundFormula_zero_right {r k : ℕ} (hr : 2 ≤ r) : upperBoundFormula r k 0 = 0 := by
  rw [upperBoundFormula_def, Nat.cast_zero, mul_zero, zero_div, zero_pow (by omega), mul_zero]

/-- Monotonicity of `upperBoundFormula r k n` in the edge count `k`. -/
theorem upperBoundFormula_mono_edges {r k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) :
    upperBoundFormula r k₁ n ≤ upperBoundFormula r k₂ n := by
  rw [upperBoundFormula_def, upperBoundFormula_def]
  have hk_sub : ((k₁ - 1 : ℕ) : ℝ) ≤ ((k₂ - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hk 1
  gcongr

/-- Monotonicity of `upperBoundFormula r k n` in the target size `n`. -/
theorem upperBoundFormula_mono_target {r k n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    upperBoundFormula r k n₁ ≤ upperBoundFormula r k n₂ := by
  rw [upperBoundFormula_def, upperBoundFormula_def]
  have hn_cast : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn
  gcongr

/-- Separation of `upperBoundFormula r k n` into a constant factor times `(n : ℝ) ^ (r - 1)`. -/
theorem upperBoundFormula_eq_const_mul_pow (r k n : ℕ) :
    upperBoundFormula r k n =
      (2 * ((k - 1 : ℕ) : ℝ) * (2 * Real.exp 1 / ((r - 1 : ℕ) : ℝ)) ^ (r - 1)) *
        (n : ℝ) ^ (r - 1) := by
  have hpow : (2 * Real.exp 1 * (n : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (r - 1) =
      (2 * Real.exp 1 / ((r - 1 : ℕ) : ℝ)) ^ (r - 1) * (n : ℝ) ^ (r - 1) := by
    rw [← mul_pow]; congr 1; ring
  rw [upperBoundFormula_def, hpow]; ring

private lemma nat_choose_mul_factorial_le_pow (N m : ℕ) : N.choose m * m.factorial ≤ N ^ m := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le N m) ih

private lemma pow_div_factorial_le_exp_pow (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
  have hterm := single_le_sum (f := fun i : ℕ ↦ (m : ℝ) ^ i / (i.factorial : ℝ))
    (fun i _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self m))
  exact hterm.trans ((Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)).trans_eq
    (by rw [← Real.exp_nat_mul, mul_one]))

private lemma choose_le_exp_mul_div_pow {N m : ℕ} (hm : 1 ≤ m) :
    (N.choose m : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hfac_pos : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hm_pow_ne : (m : ℝ) ^ m ≠ 0 := by positivity
  calc (N.choose m : ℝ)
      ≤ (N : ℝ) ^ m / (m.factorial : ℝ) :=
          (le_div_iff₀ hfac_pos).mpr (by exact_mod_cast nat_choose_mul_factorial_le_pow N m)
    _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) * ((N : ℝ) / (m : ℝ)) ^ m := by
          rw [div_pow]; field_simp [hm_pow_ne, hfac_pos.ne']
    _ ≤ (Real.exp 1) ^ m * ((N : ℝ) / (m : ℝ)) ^ m := by
          gcongr; exact pow_div_factorial_le_exp_pow m
    _ = (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by rw [← mul_pow, mul_div_assoc]

private lemma two_mul_le_upperBoundFormula {r k n : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hn : r - 1 ≤ n) : 2 * (n : ℝ) ≤ upperBoundFormula r k n := by
  let m : ℕ := r - 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_exp : (m : ℝ) ≤ (2 * Real.exp 1) ^ m := by
    calc (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      _ ≤ Real.exp (m : ℝ) := Real.add_one_le_exp (m : ℝ)
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (2 * Real.exp 1) ^ m :=
          pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_pos 1]) m
  have hdiv_pow : (n : ℝ) / (m : ℝ) ≤ ((n : ℝ) / (m : ℝ)) ^ m :=
    le_self_pow₀ ((one_le_div hm_pos).mpr (by exact_mod_cast hn)) (by omega)
  have hn_le_pow : (n : ℝ) ≤ (2 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
    calc (n : ℝ) = (m : ℝ) * ((n : ℝ) / (m : ℝ)) := by field_simp [hm_pos.ne']
      _ ≤ (2 * Real.exp 1) ^ m * ((n : ℝ) / (m : ℝ)) ^ m :=
          mul_le_mul hm_exp hdiv_pow (by positivity) (by positivity)
      _ = (2 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by rw [← mul_pow, mul_div_assoc]
  have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
  rw [upperBoundFormula_def]
  change 2 * (n : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) * (2 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m
  have hpow_nonneg : 0 ≤ (2 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by positivity
  nlinarith

end UpperBoundFormula

/-! ### 3. Tight-tree Ramsey upper bounds via probabilistic alteration -/

section RamseyUpperBound

/-- **Tight-tree Ramsey upper bound for `r - 1 ≤ n` and `2 ≤ #T.edges`**: for every `2 ≤ r`,
tight `r`-tree `T` with `2 ≤ #T.edges`, and integer `n ≥ r - 1`,
`(ramseyNumber T n : ℝ) ≤ 2 * (#T.edges - 1) * (2 * e * n / (r - 1)) ^ (r - 1)`. -/
theorem ramseyNumber_le_upperBoundFormula_of_sub_one_le {r : ℕ} {U : Type*} [DecidableEq U]
    (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree)
    (hk : 2 ≤ #T.edges) {n : ℕ} (hn : r - 1 ≤ n) :
    (ramseyNumber T n : ℝ) ≤ upperBoundFormula r #T.edges n := by
  have h2n_le : 2 * (n : ℝ) ≤ upperBoundFormula r #T.edges n :=
    two_mul_le_upperBoundFormula hr hk hn
  by_cases hrn : n < r
  · rw [ramseyNumber_eq_self_of_lt_rank hT.edges_nonempty hrn]; linarith
  · push Not at hrn
    let m : ℕ := r - 1; let k : ℕ := #T.edges
    let B : ℝ := upperBoundFormula r k n; let N : ℕ := ⌊B⌋₊
    have hm1 : 1 ≤ m := by omega
    have hm_add : m + 1 = r := by omega
    have hn2 : 2 ≤ n := by omega
    have hB_pos : 0 < B := upperBoundFormula_pos hr hk (by omega)
    have hN_le_B : (N : ℝ) ≤ B := Nat.floor_le hB_pos.le
    have hB_lt_N : B < (N : ℝ) + 1 := Nat.lt_floor_add_one B
    have h2n_le_N : 2 * n ≤ N := by
      have hlt_real : ((2 * n : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.mp hlt_real; omega
    have hm_le_N : m ≤ N := by omega
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : 0 < (m : ℝ) := by positivity
    suffices hRN : ramseyNumber T n ≤ N from (Nat.cast_le.mpr hRN).trans hN_le_B
    refine ramseyNumber_le_of_forall_isFreeOf_le_indepNumber (by omega) fun H hfree ↦ ?_
    rw [le_indepNumber_iff (by omega)]
    let M : ℝ := ((k - 1 : ℕ) : ℝ) * (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m
    have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hdiv_N_pow : (N : ℝ) / (m : ℝ) ≤ ((N : ℝ) / (m : ℝ)) ^ m :=
      le_self_pow₀ ((one_le_div hm_pos).mpr (by exact_mod_cast hm_le_N)) (by omega)
    have hm_lt_exp : (m : ℝ) < (Real.exp 1) ^ m := by
      calc (m : ℝ) < (m : ℝ) + 1 := by linarith
        _ ≤ Real.exp (m : ℝ) := Real.add_one_le_exp (m : ℝ)
        _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
    have hN_lt_M : (N : ℝ) < M := by
      calc (N : ℝ) = (m : ℝ) * ((N : ℝ) / (m : ℝ)) := by field_simp [hm_pos.ne']
        _ < (Real.exp 1) ^ m * ((N : ℝ) / (m : ℝ)) :=
            mul_lt_mul_of_pos_right hm_lt_exp (by positivity)
        _ ≤ (Real.exp 1) ^ m * ((N : ℝ) / (m : ℝ)) ^ m :=
            mul_le_mul_of_nonneg_left hdiv_N_pow (by positivity)
        _ = 1 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by rw [← mul_pow, mul_div_assoc, one_mul]
        _ ≤ M := by dsimp [M]; gcongr
    have hM_pos : 0 < M := hN_pos.trans hN_lt_M
    have h2M_pos : 0 < 2 * M := by positivity
    let u : ℝ := (N : ℝ) / (2 * M)
    have hu_pos : 0 < u := div_pos hN_pos h2M_pos
    have hu_lt_one : u < 1 := (div_lt_one h2M_pos).mpr (by linarith)
    let q : ℝ := u ^ ((1 : ℝ) / (m : ℝ))
    have hq0 : 0 ≤ q := Real.rpow_nonneg hu_pos.le _
    have hq1 : q ≤ 1 := Real.rpow_le_one hu_pos.le hu_lt_one.le (by positivity)
    have hqm : q ^ m = u := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hm_pos.ne',
        Real.rpow_one]
    have hqr : q ^ r = u * q := by rw [← hm_add, pow_succ, hqm]
    have hedges_le_M : (#H.edges : ℝ) ≤ M := by
      have hcast : (#H.edges : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (N.choose m : ℝ) := by
        exact_mod_cast card_edges_le_of_isFreeOf_isTightTree_fin hr hT hfree
      refine hcast.trans ?_; dsimp [M]; gcongr; exact choose_le_exp_mul_div_pow hm1
    obtain ⟨I, hI_indep, hI_ge⟩ := H.exists_isStrongIndep_card_ge (by omega) hq0 hq1
    rw [Fintype.card_fin] at hI_ge
    have hqr_mul : q ^ r * (#H.edges : ℝ) ≤ q * (N : ℝ) / 2 := by
      calc q ^ r * (#H.edges : ℝ)
          ≤ q ^ r * M := mul_le_mul_of_nonneg_left hedges_le_M (by positivity)
        _ = (u * q) * M := by rw [hqr]
        _ = q * (N : ℝ) / 2 := by dsimp [u]; field_simp [hM_pos.ne']
    have hqN_half_le : q * (N : ℝ) / 2 ≤ (#I : ℝ) := by linarith
    have hBM_ident : B * ((N : ℝ) / 2) ^ m = (2 * M) * (n : ℝ) ^ m := by
      have hB_unfold : B = 2 * ((k - 1 : ℕ) : ℝ) * (2 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m :=
        upperBoundFormula_def r k n
      have hp1 : (2 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m * ((N : ℝ) / 2) ^ m =
          (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m * (n : ℝ) ^ m := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
      rw [hB_unfold]; dsimp [M]
      calc 2 * ((k - 1 : ℕ) : ℝ) * (2 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m * ((N : ℝ) / 2) ^ m
          = 2 * ((k - 1 : ℕ) : ℝ) *
              ((2 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m * ((N : ℝ) / 2) ^ m) := by ring
        _ = 2 * ((k - 1 : ℕ) : ℝ) *
              ((Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m * (n : ℝ) ^ m) := by rw [hp1]
        _ = 2 * (((k - 1 : ℕ) : ℝ) * (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m) * (n : ℝ) ^ m := by
              ring
    have hpow_I : ((N : ℝ) / B) * (n : ℝ) ^ m ≤ (#I : ℝ) ^ m := by
      have hpow_le := pow_le_pow_left₀ (by positivity : 0 ≤ q * (N : ℝ) / 2) hqN_half_le m
      have hlhs : (q * (N : ℝ) / 2) ^ m = ((N : ℝ) / B) * (n : ℝ) ^ m := by
        rw [mul_div_assoc, mul_pow, hqm]; dsimp [u]; rw [div_mul_eq_mul_div, div_eq_iff h2M_pos.ne']
        calc (N : ℝ) * ((N : ℝ) / 2) ^ m
            = ((N : ℝ) / B) * (B * ((N : ℝ) / 2) ^ m) := by field_simp [hB_pos.ne']
          _ = ((N : ℝ) / B) * ((2 * M) * (n : ℝ) ^ m) := by rw [hBM_ident]
          _ = (N : ℝ) / B * (n : ℝ) ^ m * (2 * M) := by ring
      rwa [hlhs] at hpow_le
    have hn_pos : 0 < (n : ℝ) := by positivity
    have hratio_lt : 1 - 1 / (n : ℝ) < (N : ℝ) / B := by
      rw [lt_div_iff₀ hB_pos]
      have h1 : (1 - 1 / (n : ℝ)) * B = B - B / (n : ℝ) := by ring
      have h2 : 2 ≤ B / (n : ℝ) := (le_div_iff₀ hn_pos).mpr h2n_le
      linarith
    have hsub_nonneg : 0 ≤ 1 - 1 / (n : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n by omega))
        (Nat.cast_nonneg n))
    have hpow_sub_le : (1 - 1 / (n : ℝ)) ^ m ≤ 1 - 1 / (n : ℝ) :=
      pow_le_of_le_one hsub_nonneg (sub_le_self 1 (by positivity)) (by omega)
    have hn1_pow_lt : (((n - 1 : ℕ) : ℝ)) ^ m < (#I : ℝ) ^ m := by
      have hn1_eq : ((n - 1 : ℕ) : ℝ) = (1 - 1 / (n : ℝ)) * (n : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hn_pos.ne']
      calc (((n - 1 : ℕ) : ℝ)) ^ m = (1 - 1 / (n : ℝ)) ^ m * (n : ℝ) ^ m := by rw [hn1_eq, mul_pow]
        _ ≤ (1 - 1 / (n : ℝ)) * (n : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hpow_sub_le (by positivity)
        _ < ((N : ℝ) / B) * (n : ℝ) ^ m := mul_lt_mul_of_pos_right hratio_lt (by positivity)
        _ ≤ (#I : ℝ) ^ m := hpow_I
    have hn1_lt_nat : n - 1 < #I :=
      Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ m (Nat.cast_nonneg #I) hn1_pow_lt)
    exact ⟨I, hI_indep, by omega⟩

/-- **Tight-tree Ramsey upper bound for `2 ≤ r ≤ 7` and all `1 ≤ n`**: for every uniformity
`2 ≤ r ≤ 7` (in particular for `r = 3` and `r = 4`), every tight `r`-tree `T` with `2 ≤ #T.edges`,
and every positive integer `1 ≤ n`,
`(ramseyNumber T n : ℝ) ≤ 2 * (#T.edges - 1) * (2 * e * n / (r - 1)) ^ (r - 1)`. -/
theorem ramseyNumber_le_upperBoundFormula_of_le_seven {r : ℕ} {U : Type*} [DecidableEq U]
    (hr2 : 2 ≤ r) (hr7 : r ≤ 7) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree)
    (hk : 2 ≤ #T.edges) {n : ℕ} (hn : 1 ≤ n) :
    (ramseyNumber T n : ℝ) ≤ upperBoundFormula r #T.edges n := by
  by_cases hle : r - 1 ≤ n
  · exact ramseyNumber_le_upperBoundFormula_of_sub_one_le hr2 hT hk hle
  · push Not at hle
    rw [ramseyNumber_eq_self_of_lt_rank hT.edges_nonempty (by omega)]
    refine le_trans ?_ (upperBoundFormula_mono_edges (r := r) (n := n) hk)
    rw [upperBoundFormula_def]
    have hexp : (2.71 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hrat_le :
        2 * (2 * (2.71 : ℝ) * (n : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (r - 1) ≤
          2 * ((2 - 1 : ℕ) : ℝ) * (2 * Real.exp 1 * (n : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (r - 1) := by
      rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one]; gcongr
    refine le_trans ?_ hrat_le
    interval_cases r <;> interval_cases n <;> norm_num

/-- **Non-trivial tight-tree Ramsey upper bound for `2 ≤ r ≤ 7` and all `1 ≤ n`**: when `T` is
non-trivial, `3 ≤ #T.edges` holds automatically, so the literal bound holds for every `1 ≤ n`. -/
theorem ramseyNumber_le_upperBoundFormula_of_isNontrivial_of_le_seven {r : ℕ} {U : Type*}
    [DecidableEq U] (hr2 : 2 ≤ r) (hr7 : r ≤ 7) {T : TauCeti.UniformHypergraph r U}
    (hT : T.IsTightTree) (hnt : IsNontrivial T) {n : ℕ} (hn : 1 ≤ n) :
    (ramseyNumber T n : ℝ) ≤ upperBoundFormula r #T.edges n := by
  have hk3 := three_le_card_edges_of_isTightTree_of_isNontrivial hr2 hT hnt
  exact ramseyNumber_le_upperBoundFormula_of_le_seven hr2 hr7 hT (by omega) hn

/-- **Unconditional tight-tree Ramsey upper bound**: for every `2 ≤ r`, every tight `r`-tree `T`
(including single-edge tight trees), and every `n : ℕ` (including `0 ≤ n < r - 1`),
`(ramseyNumber T n : ℝ) ≤ upperBoundFormula r #T.edges n + (n : ℝ)`. -/
theorem ramseyNumber_le_upperBoundFormula_add_self {r : ℕ} {U : Type*} [DecidableEq U]
    (hr : 2 ≤ r) {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree) (n : ℕ) :
    (ramseyNumber T n : ℝ) ≤ upperBoundFormula r #T.edges n + (n : ℝ) := by
  have hnonneg := upperBoundFormula_nonneg r #T.edges n
  rcases eq_or_lt_of_le hT.one_le_card_edges with hk_eq | hk2
  · rw [ramseyNumber_eq_self_of_isTightTree_of_card_edges_eq_one (by omega) hT hk_eq.symm n]
    linarith
  · by_cases hle : r - 1 ≤ n
    · have hmain := ramseyNumber_le_upperBoundFormula_of_sub_one_le hr hT hk2 hle
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · rw [ramseyNumber_eq_self_of_lt_rank hT.edges_nonempty (by omega)]; linarith

end RamseyUpperBound

/-! ### 4. Polynomial `O(n ^ (r - 1))` upper-bound corollaries -/

section PolynomialUpperBounds

/-- For `2 ≤ r ≤ 7` and any non-trivial tight `r`-tree `T`, there exists `c₂ > 0` such that
`(ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1)` for every positive integer `n ≥ 1`. -/
theorem exists_ramseyNumber_upper_bound_of_le_seven {r : ℕ} {U : Type*} [DecidableEq U]
    (hr2 : 2 ≤ r) (hr7 : r ≤ 7) {T : TauCeti.UniformHypergraph r U}
    (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n → (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1) := by
  have hk3 := three_le_card_edges_of_isTightTree_of_isNontrivial hr2 hT hnt
  let c₂ : ℝ := 2 * ((#T.edges - 1 : ℕ) : ℝ) * (2 * Real.exp 1 / ((r - 1 : ℕ) : ℝ)) ^ (r - 1)
  have hc₂_pos : 0 < c₂ := by
    have h := upperBoundFormula_pos hr2 (k := #T.edges) (n := 1) (by omega) le_rfl
    rwa [upperBoundFormula_eq_const_mul_pow, Nat.cast_one, one_pow, mul_one] at h
  refine ⟨c₂, hc₂_pos, fun n hn ↦ ?_⟩
  have hle := ramseyNumber_le_upperBoundFormula_of_isNontrivial_of_le_seven hr2 hr7 hT hnt hn
  rwa [upperBoundFormula_eq_const_mul_pow] at hle

/-- Quadratic Ramsey upper bound `R(T, n) ≤ c₂ * n ^ 2` for every non-trivial `3`-uniform tight
tree `T` and `1 ≤ n`. -/
theorem exists_ramseyNumber_upper_bound_three {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 3 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n → (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ 2 := by
  simpa using exists_ramseyNumber_upper_bound_of_le_seven (by decide) (by decide) hT hnt

/-- Cubic Ramsey upper bound `R(T, n) ≤ c₂ * n ^ 3` for every non-trivial `4`-uniform tight tree
`T` and `1 ≤ n`. -/
theorem exists_ramseyNumber_upper_bound_four {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 4 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n → (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ 3 := by
  simpa using exists_ramseyNumber_upper_bound_of_le_seven (by decide) (by decide) hT hnt

/-- General polynomial upper bound: for **every** `r ≥ 2` and **every** tight `r`-tree `T`, there
exists `c₂ > 0` such that `(ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1)` for all `1 ≤ n`. -/
theorem exists_ramseyNumber_upper_bound {r : ℕ} {U : Type*} [DecidableEq U] (hr : 2 ≤ r)
    {T : TauCeti.UniformHypergraph r U} (hT : T.IsTightTree) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n → (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1) := by
  let c₀ : ℝ := 2 * ((#T.edges - 1 : ℕ) : ℝ) * (2 * Real.exp 1 / ((r - 1 : ℕ) : ℝ)) ^ (r - 1)
  have hc₀_nonneg : 0 ≤ c₀ := by dsimp [c₀]; positivity
  refine ⟨c₀ + 1, by linarith, fun n hn ↦ ?_⟩
  have h1 := (ramseyNumber_le_upperBoundFormula_add_self hr hT n).trans_eq
    (congrArg (· + (n : ℝ)) (upperBoundFormula_eq_const_mul_pow r #T.edges n))
  have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (r - 1) := le_self_pow₀ (by exact_mod_cast hn) (by omega)
  linarith [show c₀ * (n : ℝ) ^ (r - 1) + (n : ℝ) ^ (r - 1) = (c₀ + 1) * (n : ℝ) ^ (r - 1) by ring]

end PolynomialUpperBounds

/-! ### 5. Boundary counterexamples and non-vacuity witnesses -/

section CounterexamplesAndWitnesses

/-- **Single-edge tight-tree counterexample** to the unguarded literal upper-bound formula:
`T = tightPath 3 3` is a `3`-uniform tight tree with `1` edge and no isolated vertices, and at
`n = 4` (`r < n`), `upperBoundFormula 3 #T.edges 4 = 0 < 4 = ramseyNumber T 4`. -/
theorem counterexample_prop22_single_edge :
    (TauCeti.UniformHypergraph.tightPath 3 3).IsTightTree ∧
      (TauCeti.UniformHypergraph.tightPath 3 3).activeVertices = univ ∧
      #(TauCeti.UniformHypergraph.tightPath 3 3).edges = 1 ∧
      ramseyNumber (TauCeti.UniformHypergraph.tightPath 3 3) 4 = 4 ∧
      upperBoundFormula 3 #(TauCeti.UniformHypergraph.tightPath 3 3).edges 4 <
        (ramseyNumber (TauCeti.UniformHypergraph.tightPath 3 3) 4 : ℝ) := by
  let T := TauCeti.UniformHypergraph.tightPath 3 3
  have hT : T.IsTightTree := TauCeti.UniformHypergraph.tightPath_isTightTree (by decide) le_rfl
  have hact : T.activeVertices = univ := by
    rw [T.activeVertices_def]
    exact TauCeti.UniformHypergraph.biUnion_tightPath_eq_univ (by decide) le_rfl
  have hk : #T.edges = 1 :=
    TauCeti.UniformHypergraph.card_edges_tightPath (by decide) le_rfl
  have hR : ramseyNumber T 4 = 4 :=
    ramseyNumber_eq_self_of_isTightTree_of_card_edges_eq_one (by decide) hT hk 4
  refine ⟨hT, hact, hk, hR, ?_⟩
  rw [hk, hR, upperBoundFormula_eq_zero_of_le_one le_rfl]; norm_num

/-- **Non-trivial tight-tree small-`n` counterexample** to the unguarded literal upper-bound
formula: `T = tightPath 20 40` is a non-trivial `20`-uniform tight tree with `21` edges and no
isolated vertices, yet at `n = 2`, `upperBoundFormula 20 #T.edges 2 < 2 = ramseyNumber T 2`. -/
theorem counterexample_prop22_nontrivial_small_n :
    (TauCeti.UniformHypergraph.tightPath 20 40).IsTightTree ∧
      IsNontrivial (TauCeti.UniformHypergraph.tightPath 20 40) ∧
      (TauCeti.UniformHypergraph.tightPath 20 40).activeVertices = univ ∧
      #(TauCeti.UniformHypergraph.tightPath 20 40).edges = 21 ∧
      ramseyNumber (TauCeti.UniformHypergraph.tightPath 20 40) 2 = 2 ∧
      upperBoundFormula 20 #(TauCeti.UniformHypergraph.tightPath 20 40).edges 2 <
        (ramseyNumber (TauCeti.UniformHypergraph.tightPath 20 40) 2 : ℝ) := by
  rcases isTightTree_and_isNontrivial_tightPath_two_mul (r := 20) (by decide) with ⟨hT, hnt, hk⟩
  let T := TauCeti.UniformHypergraph.tightPath 20 40
  have hact : T.activeVertices = univ := by
    rw [T.activeVertices_def]
    exact TauCeti.UniformHypergraph.biUnion_tightPath_eq_univ (by decide) (by decide)
  have hR : ramseyNumber T 2 = 2 := ramseyNumber_eq_self_of_lt_rank hT.edges_nonempty (by decide)
  refine ⟨hT, hnt, hact, hk, hR, ?_⟩
  change upperBoundFormula 20 #T.edges 2 < (ramseyNumber T 2 : ℝ)
  rw [hk, hR, upperBoundFormula_def]
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hpow : (2 * Real.exp 1 * ((2 : ℕ) : ℝ) / ((20 - 1 : ℕ) : ℝ)) ^ (20 - 1) <
      ((12 : ℝ) / 19) ^ 19 :=
    pow_lt_pow_left₀ (by norm_num; linarith) (by positivity) (by decide)
  calc 2 * ((21 - 1 : ℕ) : ℝ) * (2 * Real.exp 1 * ((2 : ℕ) : ℝ) / ((20 - 1 : ℕ) : ℝ)) ^ (20 - 1)
      < 40 * ((12 : ℝ) / 19) ^ 19 := by
          rw [show (2 : ℝ) * ((21 - 1 : ℕ) : ℝ) = 40 by norm_num]; linarith
    _ < ((2 : ℕ) : ℝ) := by norm_num

/-- **Sharpness of `r ≤ 7` in `ramseyNumber_le_upperBoundFormula_of_le_seven`**: at `r = 8`,
`T = tightPath 8 9` is a `2`-edge tight `8`-tree with no isolated vertices, and at `n = 1`,
`upperBoundFormula 8 #T.edges 1 < 1 = ramseyNumber T 1`. -/
theorem sharpness_le_seven_prop22 :
    (TauCeti.UniformHypergraph.tightPath 8 9).IsTightTree ∧
      (TauCeti.UniformHypergraph.tightPath 8 9).activeVertices = univ ∧
      #(TauCeti.UniformHypergraph.tightPath 8 9).edges = 2 ∧
      ramseyNumber (TauCeti.UniformHypergraph.tightPath 8 9) 1 = 1 ∧
      upperBoundFormula 8 #(TauCeti.UniformHypergraph.tightPath 8 9).edges 1 <
        (ramseyNumber (TauCeti.UniformHypergraph.tightPath 8 9) 1 : ℝ) := by
  let T := TauCeti.UniformHypergraph.tightPath 8 9
  have hT : T.IsTightTree := TauCeti.UniformHypergraph.tightPath_isTightTree (by decide) (by decide)
  have hact : T.activeVertices = univ := by
    rw [T.activeVertices_def]
    exact TauCeti.UniformHypergraph.biUnion_tightPath_eq_univ (by decide) (by decide)
  have hk : #T.edges = 2 :=
    TauCeti.UniformHypergraph.card_edges_tightPath (by decide) (by decide)
  have hR : ramseyNumber T 1 = 1 := ramseyNumber_eq_self_of_lt_rank hT.edges_nonempty (by decide)
  refine ⟨hT, hact, hk, hR, ?_⟩
  rw [hk, hR, upperBoundFormula_def]
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hpow : (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / ((8 - 1 : ℕ) : ℝ)) ^ (8 - 1) <
      ((6 : ℝ) / 7) ^ 7 :=
    pow_lt_pow_left₀ (by norm_num; linarith) (by positivity) (by decide)
  calc 2 * ((2 - 1 : ℕ) : ℝ) * (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / ((8 - 1 : ℕ) : ℝ)) ^ (8 - 1)
      < 2 * ((6 : ℝ) / 7) ^ 7 := by
          rw [show (2 : ℝ) * ((2 - 1 : ℕ) : ℝ) = 2 by norm_num]; linarith
    _ < ((1 : ℕ) : ℝ) := by norm_num

/-- Non-vacuity witness on non-trivial `3`-uniform hypergraphs confirming joint satisfiability of
`card_edges_le_of_isFreeOf_isTightTree` and `ramseyNumber_le_upperBoundFormula_of_sub_one_le` on
`T = tightPath 3 6` (`#T.edges = 4`, `IsNontrivial T`) and `H = complete 3 (Fin 5)` (`10` edges). -/
theorem nontrivial_three_uniform_upper_bound_witness :
    let T := TauCeti.UniformHypergraph.tightPath 3 6
    let H := TauCeti.UniformHypergraph.complete 3 (Fin 5)
    T.IsTightTree ∧ IsNontrivial T ∧ #T.edges = 4 ∧
      IsFreeOf T H ∧ #H.edges = 10 ∧
      #H.edges ≤ (#T.edges - 1) * (Fintype.card (Fin 5)).choose (3 - 1) ∧
      (ramseyNumber T 5 : ℝ) ≤ upperBoundFormula 3 #T.edges 5 := by
  dsimp only
  rcases isTightTree_and_isNontrivial_tightPath_two_mul (r := 3) (by decide) with ⟨hT, hnt, hk⟩
  let T := TauCeti.UniformHypergraph.tightPath 3 6
  let H := TauCeti.UniformHypergraph.complete 3 (Fin 5)
  have hfree : IsFreeOf T H := by
    rw [isFreeOf_iff, containsCopy_iff, TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    have hle := Fintype.card_le_of_injective f (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).1
    have hact_card : Fintype.card ↥T.activeVertices = 6 := by
      rw [Fintype.card_coe, T.activeVertices_def,
        TauCeti.UniformHypergraph.biUnion_tightPath_eq_univ (by decide) (by decide)]
      simp
    rw [hact_card, Fintype.card_fin] at hle; omega
  have hH_edges : #H.edges = 10 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]; decide
  exact ⟨hT, hnt, hk, hfree, hH_edges,
    card_edges_le_of_isFreeOf_isTightTree (by decide) hT hfree,
    ramseyNumber_le_upperBoundFormula_of_sub_one_le (by decide) hT (by omega) (by decide)⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2412_19461
