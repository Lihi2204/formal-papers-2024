module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nicholas Day, J. Robert Johnson,
   "Equilibria in a Hypercube Spatial Voting Model", arXiv:2406.18466,
   https://arxiv.org/abs/2406.18466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18466.VoronoiGame

import PaperLib.Combinatorics.Hall.BipartiteMatching
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Monotone Distributions, Product Measures, and Subcube Restrictions

This module formalizes the first half of Section 5 of A. Nicholas Day and J. Robert Johnson,
*Equilibria in a Hypercube Spatial Voting Model* (`arXiv:2406.18466v1`):

- **Layer matchings, monotone/antitone distributions, and product measures**:
  `exists_layer_subset_bij`, `isCubeEquilibrium_zero_of_antitone`,
  `isCubeEquilibrium_one_of_monotone`, `productCubeDist`, `homProductDist`,
  `isProbDist_productCubeDist`, `marginalZeroWeight_productCubeDist`,
  `isProbDist_homProductDist`, `marginalZeroWeight_homProductDist`,
  `isCubeEquilibrium_productCubeDist`, `isCubeEquilibrium_homProductDist_zero`,
  `isCubeEquilibrium_homProductDist_one`.
- **Subcube restriction**:
  `diffCoords`, `subcubeRestriction`, `isProbDist_subcubeRestriction`,
  `diffCoordsZeroEquiv`, `subcubeRestriction_zero_eq`, `subcubeTupleEquiv`,
  `hammingNorm_eq_card_subcubeTupleEquiv`, `cubePayoff₁_eq_subcubeRestriction`,
  `cubePayoff₁_zero_eq_subcubeRestriction`, `cubePayoff₁_eq_zero_subcubeRestriction`,
  `subcubeRestriction_productCubeDist`, `subcubeRestriction_homProductDist_zero`.

## Source correspondence

- **Section 5 (monotone & product distributions, lines 370–376)**:
  `exists_layer_subset_bij` through `isCubeEquilibrium_homProductDist_one`.
- **Section 5, Proposition 7 (`\label{subcube-prop}`, lines 404–422)**:
  `diffCoords` through `subcubeRestriction_homProductDist_zero`.

## Formalization Notes

- Minor display slips in `arXiv:2406.18466v1` Section 5: line 374 writes $x_i = 1$ in both product
  factors (formalized with $x_i = 1$ and $x_i = 0$ in `productCubeDist`), and line 419 writes
  $|Y| < |Y|/2$ and $|Y| = |Y|/2$ inside the set comprehension
  instead of $|V| < |Y|/2$ and $|V| = |Y|/2$ (`cubePayoff₁_zero_eq_subcubeRestriction`).
-/
@[expose] public section

namespace Papers.arxiv_2406_18466

open scoped BigOperators

section MonotoneAndProductDistributions

private lemma finTwo_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega
private lemma finTwo_eq_zero_of_ne_one (a : Fin 2) (h : a ≠ 1) : a = 0 := by omega
private lemma finTwo_ne_zero_iff_eq_one (a : Fin 2) : a ≠ 0 ↔ a = 1 := by omega
private lemma hammingNorm_le_dim {d : ℕ} (X : Fin d → Fin 2) : hammingNorm X ≤ d := by
  simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)

/-- Bipartite layer matching between $t$-element subsets and $(|S| - t)$-element subsets of
`S : Finset (Fin d)` when `2 * t < S.card`. -/
theorem exists_layer_subset_bij {d : ℕ} (S : Finset (Fin d)) {t : ℕ} (ht : 2 * t < S.card) :
    ∃ f : Finset (Fin d) → Finset (Fin d),
      Set.BijOn f (S.powersetCard t : Set (Finset (Fin d)))
        (S.powersetCard (S.card - t) : Set (Finset (Fin d))) ∧
        ∀ A ∈ S.powersetCard t, A ⊆ f A := by
  classical
  let U := S.powersetCard t; let W := S.powersetCard (S.card - t)
  have hUW : Disjoint U W := Finset.disjoint_left.mpr fun A h1 h2 ↦ by
    have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
  let G : SimpleGraph (Finset (Fin d)) :=
    { Adj := fun A B ↦ (A ∈ U ∧ B ∈ W ∧ A ⊆ B) ∨ (B ∈ U ∧ A ∈ W ∧ B ⊆ A)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun A h ↦ h.elim (fun ⟨hU, hW, _⟩ ↦ Finset.disjoint_left.mp hUW hU hW)
        (fun ⟨hU, hW, _⟩ ↦ Finset.disjoint_left.mp hUW hU hW)⟩ }
  have hbip : G.IsBipartiteWith (U : Set (Finset (Fin d))) (W : Set (Finset (Fin d))) :=
    ⟨Finset.disjoint_coe.mpr hUW, fun {u v} huv ↦ huv.elim
      (fun ⟨hu, hv, _⟩ ↦ Or.inl ⟨hu, hv⟩) (fun ⟨hv, hu, _⟩ ↦ Or.inr ⟨hu, hv⟩)⟩
  let p := (S.card - t).choose t; have hp : 1 ≤ p := Nat.choose_pos (by omega)
  have hU_deg : ∀ A ∈ U, p ≤ G.degree A := fun A hAU ↦ by
    obtain ⟨hAS, hAcard⟩ := Finset.mem_powersetCard.mp hAU
    have hnf : G.neighborFinset A = W.filter (fun B ↦ A ⊆ B) := by
      ext B; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, G]
      exact ⟨fun h ↦ h.elim (fun ⟨_, hBW, hAB⟩ ↦ ⟨hBW, hAB⟩)
          (fun ⟨_, hAW, _⟩ ↦ (Finset.disjoint_left.mp hUW hAU hAW).elim),
        fun ⟨hBW, hAB⟩ ↦ Or.inl ⟨hAU, hBW, hAB⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
    have hbij : (W.filter (fun B ↦ A ⊆ B)).card = ((S \ A).powersetCard (S.card - 2 * t)).card :=
      Finset.card_bij (fun B _ ↦ B \ A)
        (fun B hB ↦ by
          obtain ⟨hBW, hAB⟩ := Finset.mem_filter.mp hB
          obtain ⟨hBS, hBcard⟩ := Finset.mem_powersetCard.mp hBW
          exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hBS Finset.Subset.rfl,
            by rw [Finset.card_sdiff_of_subset hAB, hBcard, hAcard]; omega⟩)
        (fun B₁ hB₁ B₂ hB₂ hEq ↦ by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hB₁).2,
            ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hB₂).2, hEq])
        (fun C hC ↦ by
          obtain ⟨hCSA, hCcard⟩ := Finset.mem_powersetCard.mp hC
          have hdisj := Finset.disjoint_left.mpr fun x hxA hxC ↦
            (Finset.mem_sdiff.mp (hCSA hxC)).2 hxA
          exact ⟨A ∪ C, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.union_subset hAS (hCSA.trans Finset.sdiff_subset), by
              rw [Finset.card_union_of_disjoint hdisj, hAcard, hCcard]; omega⟩,
            Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hAS, hAcard]
    have hsymm := (Nat.choose_symm (by omega : t ≤ S.card - t)).symm
    rw [show S.card - t - t = S.card - 2 * t by omega] at hsymm; exact hsymm.symm.ge
  have hW_deg : ∀ B ∈ W, G.degree B ≤ p := fun B hBW ↦ by
    obtain ⟨hBS, hBcard⟩ := Finset.mem_powersetCard.mp hBW
    have hnf : G.neighborFinset B = B.powersetCard t := by
      ext A; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_powersetCard, G]
      exact ⟨fun h ↦ h.elim (fun ⟨hBU, _⟩ ↦ (Finset.disjoint_right.mp hUW hBW hBU).elim)
          (fun ⟨hAU, _, hAB⟩ ↦ ⟨hAB, (Finset.mem_powersetCard.mp hAU).2⟩),
        fun ⟨hAB, hAcard⟩ ↦ Or.inr ⟨Finset.mem_powersetCard.mpr ⟨hAB.trans hBS, hAcard⟩, hBW, hAB⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_powersetCard, hBcard]
  obtain ⟨m, hm⟩ := hbip.exists_isMatching_iff_exists_isOneToRMasterMap_one.mp
    (hbip.exists_isMatching_of_degree_le hp hU_deg hW_deg)
  obtain ⟨hmap, hinj⟩ := (SimpleGraph.isOneToRMasterMap_one_iff G U W m).mp hm
  have hcardUW : U.card = W.card := by
    simp only [U, W, Finset.card_powersetCard]; exact (Nat.choose_symm (by omega : t ≤ S.card)).symm
  have hsurj : Set.SurjOn m (U : Set (Finset (Fin d))) (W : Set (Finset (Fin d))) := by
    have heq : U.image m = W := Finset.eq_of_subset_of_card_le
      (fun B hB ↦ let ⟨A, hA, hEq⟩ := Finset.mem_image.mp hB; hEq ▸ (hmap A hA).1)
      (by rw [Finset.card_image_of_injOn hinj, hcardUW])
    intro B hBW; obtain ⟨A, hAU, rfl⟩ := Finset.mem_image.mp (heq ▸ hBW); exact ⟨A, hAU, rfl⟩
  exact ⟨m, ⟨fun A hA ↦ (hmap A hA).1, hinj, hsurj⟩, fun A hAU ↦ (hmap A hAU).2.elim
    (fun ⟨_, _, hsub⟩ ↦ hsub) (fun ⟨_, hAW, _⟩ ↦ (Finset.disjoint_left.mp hUW hAU hAW).elim)⟩

private lemma hammingDist_zero_and_B_split {d : ℕ} (B V : Fin d → Fin 2) :
    let S := Finset.univ.filter fun i ↦ B i = 1
    let r := ((Finset.univ.filter fun i ↦ B i = 0).filter fun i ↦ V i ≠ 0).card
    let k := (S.filter fun i ↦ V i = 1).card
    hammingDist V 0 = k + r ∧ hammingDist V B = (S.card - k) + r ∧ k ≤ S.card := by
  intro S r k; let Sc := Finset.univ.filter fun i : Fin d ↦ B i = 0
  have hdisjS : Disjoint S Sc := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsplit : ∀ P : Fin d → Prop, [DecidablePred P] →
      (Finset.univ.filter P).card = (S.filter P).card + (Sc.filter P).card := fun P _ ↦ by
    have hu : Finset.univ.filter P = S.filter P ∪ Sc.filter P := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S, Sc]
      rcases finTwo_cases (B i) with h | h <;> simp [h]
    rw [hu, Finset.card_union_of_disjoint
      (hdisjS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hS1 : S.filter (fun i ↦ V i ≠ 0) = S.filter (fun i ↦ V i = 1) :=
    Finset.filter_congr fun i _ ↦ finTwo_ne_zero_iff_eq_one (V i)
  have hSc0 : Sc.filter (fun i ↦ V i ≠ B i) = Sc.filter (fun i ↦ V i ≠ 0) :=
    Finset.filter_congr fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  have hSB : S.filter (fun i ↦ V i ≠ B i) = S \ S.filter (fun i ↦ V i = 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨hiS, hVB⟩ ↦ ⟨hiS, fun ⟨_, hV1⟩ ↦ hVB (hV1.trans (Finset.mem_filter.mp hiS).2.symm)⟩,
      fun ⟨hiS, hnot⟩ ↦ ⟨hiS, fun hVB ↦ hnot ⟨hiS, hVB.trans (Finset.mem_filter.mp hiS).2⟩⟩⟩
  refine ⟨?_, ?_, Finset.card_le_card (Finset.filter_subset _ _)⟩
  · rw [hammingDist_zero_right, hammingNorm, hsplit (fun i ↦ V i ≠ 0), hS1]
  · rw [hammingDist, hsplit (fun i ↦ V i ≠ B i), hSB, hSc0,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]

private lemma mem_cubeVoronoiCell_zero_iff_card {d : ℕ} (B V : Fin d → Fin 2) :
    V ∈ cubeVoronoiCell (0 : Fin d → Fin 2) B ↔
      2 * ((Finset.univ.filter fun i ↦ B i = 1).filter fun i ↦ V i = 1).card <
        (Finset.univ.filter fun i ↦ B i = 1).card := by
  obtain ⟨h0, hB, _⟩ := hammingDist_zero_and_B_split B V; rw [mem_cubeVoronoiCell, h0, hB]; omega

private lemma mem_cubeVoronoiCell_swap_zero_iff_card {d : ℕ} (B V : Fin d → Fin 2) :
    V ∈ cubeVoronoiCell B (0 : Fin d → Fin 2) ↔
      (Finset.univ.filter fun i ↦ B i = 1).card <
        2 * ((Finset.univ.filter fun i ↦ B i = 1).filter fun i ↦ V i = 1).card := by
  obtain ⟨h0, hB, _⟩ := hammingDist_zero_and_B_split B V; rw [mem_cubeVoronoiCell, h0, hB]; omega

/-- If `μ` is an antitone probability distribution on $Q_d$, then `(0, 0)` is an equilibrium. -/
theorem isCubeEquilibrium_zero_of_antitone {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hanti : Antitone μ) : IsCubeEquilibrium μ 0 0 := by
  classical
  rw [isCubeEquilibrium_iff_forall_le]
  suffices h : ∀ B : Fin d → Fin 2, cubePayoff₁ μ B 0 ≤ cubePayoff₁ μ 0 0 from ⟨h, h⟩
  intro B
  have hsum : cubePayoff₁ μ B 0 + cubePayoff₁ μ 0 B = 1 := by
    have := cubePayoff₁_add_cubePayoff₂ hμ B 0; rwa [cubePayoff₂_eq_swap] at this
  suffices hle : cubePayoff₁ μ B 0 ≤ cubePayoff₁ μ 0 B by rw [cubePayoff₁_self hμ 0]; linarith
  rw [cubePayoff₁_def, cubePayoff₁_def, cubeVoronoiTie_comm]; refine add_le_add ?_ le_rfl
  let S := Finset.univ.filter fun i : Fin d ↦ B i = 1
  let layer (V : Fin d → Fin 2) := S.filter fun i ↦ V i = 1
  have hlayer_build : ∀ (A : Finset (Fin d)) (W : Fin d → Fin 2), A ⊆ S →
      layer (fun i ↦ if i ∈ S then (if i ∈ A then 1 else 0) else W i) = A := fun A W hAS ↦ by
    ext i; simp only [layer, Finset.mem_filter]
    refine ⟨fun ⟨hiS, hi⟩ ↦ ?_, fun hiA ↦ by simp [hAS hiA, hiA]⟩
    simp only [hiS, ↓reduceIte] at hi; split_ifs at hi with hmem
    · exact hmem
    · exact absurd hi (by decide)
  let f (t : ℕ) (ht : 2 * t < S.card) := (exists_layer_subset_bij S ht).choose
  have hf_bij : ∀ t (ht : 2 * t < S.card), Set.BijOn (f t ht)
      (S.powersetCard t : Set (Finset (Fin d)))
      (S.powersetCard (S.card - t) : Set (Finset (Fin d))) :=
    fun t ht ↦ (exists_layer_subset_bij S ht).choose_spec.1
  have hf_sub : ∀ t (ht : 2 * t < S.card), ∀ A ∈ S.powersetCard t, A ⊆ f t ht A :=
    fun t ht ↦ (exists_layer_subset_bij S ht).choose_spec.2
  let step (V : Fin d → Fin 2) (ht : 2 * (layer V).card < S.card) : Fin d → Fin 2 :=
    fun i ↦ if i ∈ S then (if i ∈ f (layer V).card ht (layer V) then 1 else 0) else V i
  have hlayer_step : ∀ V ht, layer (step V ht) = f (layer V).card ht (layer V) := fun V ht ↦
    hlayer_build _ V (Finset.mem_powersetCard.mp ((hf_bij _ ht).mapsTo
      (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩))).1
  have hmem : ∀ V (hV : V ∈ cubeVoronoiCell 0 B),
      step V ((mem_cubeVoronoiCell_zero_iff_card B V).mp hV) ∈ cubeVoronoiCell B 0 := fun V hV ↦ by
    have ht : 2 * (layer V).card < S.card := (mem_cubeVoronoiCell_zero_iff_card B V).mp hV
    have hc := (Finset.mem_powersetCard.mp ((hf_bij _ ht).mapsTo
      (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩))).2
    rw [mem_cubeVoronoiCell_swap_zero_iff_card]; change S.card < 2 * (layer (step V ht)).card
    rw [hlayer_step V ht, hc]; omega
  have hle_V : ∀ V (hV : V ∈ cubeVoronoiCell 0 B),
      V ≤ step V ((mem_cubeVoronoiCell_zero_iff_card B V).mp hV) := fun V hV i ↦ by
    have ht : 2 * (layer V).card < S.card := (mem_cubeVoronoiCell_zero_iff_card B V).mp hV
    dsimp only [step]; by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]; rcases finTwo_cases (V i) with hV0 | hV1
      · rw [hV0]; exact Fin.zero_le _
      · have hs := hf_sub _ ht _ (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs (Finset.mem_filter.mpr ⟨hiS, hV1⟩)) h, hV1]
    · simp [hiS]
  have hinj : ∀ V₁ (hV₁ : V₁ ∈ cubeVoronoiCell 0 B) V₂ (hV₂ : V₂ ∈ cubeVoronoiCell 0 B),
      step V₁ ((mem_cubeVoronoiCell_zero_iff_card B V₁).mp hV₁) =
        step V₂ ((mem_cubeVoronoiCell_zero_iff_card B V₂).mp hV₂) → V₁ = V₂ := by
    intro V₁ hV₁ V₂ hV₂ hEq
    have ht₁ : 2 * (layer V₁).card < S.card := (mem_cubeVoronoiCell_zero_iff_card B V₁).mp hV₁
    have ht₂ : 2 * (layer V₂).card < S.card := (mem_cubeVoronoiCell_zero_iff_card B V₂).mp hV₂
    have hfEq : f (layer V₁).card ht₁ (layer V₁) = f (layer V₂).card ht₂ (layer V₂) := by
      rw [← hlayer_step V₁ ht₁, ← hlayer_step V₂ ht₂, hEq]
    have hc₁ := (Finset.mem_powersetCard.mp ((hf_bij _ ht₁).mapsTo
      (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩))).2
    have hc₂ := (Finset.mem_powersetCard.mp ((hf_bij _ ht₂).mapsTo
      (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩))).2
    have hcard_eq : (layer V₁).card = (layer V₂).card := by
      have : S.card - (layer V₁).card = S.card - (layer V₂).card := by rw [← hc₁, ← hc₂, hfEq]
      omega
    have hfEq' : f (layer V₁).card ht₁ (layer V₁) = f (layer V₁).card ht₁ (layer V₂) := by
      clear hc₁ hc₂; revert ht₂ hfEq; rw [← hcard_eq]; intro ht₂ hfEq; exact hfEq
    have hl_eq : layer V₁ = layer V₂ := (hf_bij _ ht₁).injOn
      (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩)
      (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hcard_eq.symm⟩) hfEq'
    refine funext fun i ↦ ?_; by_cases hiS : i ∈ S
    · have h1 : V₁ i = 1 ↔ V₂ i = 1 := by simpa [layer, hiS] using Finset.ext_iff.mp hl_eq i
      rcases finTwo_cases (V₁ i) with a | a <;> rcases finTwo_cases (V₂ i) with b | b <;> simp_all
    · simpa [step, hiS] using congrFun hEq i
  have hsurj : ∀ V' ∈ cubeVoronoiCell B 0, ∃ V, ∃ (hV : V ∈ cubeVoronoiCell 0 B),
      step V ((mem_cubeVoronoiCell_zero_iff_card B V).mp hV) = V' := by
    intro V' hV'
    have hlt : S.card < 2 * (layer V').card := (mem_cubeVoronoiCell_swap_zero_iff_card B V').mp hV'
    have hsubS : layer V' ⊆ S := Finset.filter_subset _ _
    have hcle : (layer V').card ≤ S.card := Finset.card_le_card hsubS
    let t := S.card - (layer V').card; have ht : 2 * t < S.card := by omega
    obtain ⟨A, hAU, hfA⟩ := (hf_bij t ht).surjOn (Finset.mem_powersetCard.mpr ⟨hsubS, by omega⟩)
    obtain ⟨hAS, hAcard⟩ := Finset.mem_powersetCard.mp hAU
    let V : Fin d → Fin 2 := fun i ↦ if i ∈ S then (if i ∈ A then 1 else 0) else V' i
    have hlayerV : layer V = A := hlayer_build A V' hAS
    have hV_ht : 2 * (layer V).card < S.card := by rw [hlayerV, hAcard]; exact ht
    refine ⟨V, (mem_cubeVoronoiCell_zero_iff_card B V).mpr hV_ht, funext fun i ↦ ?_⟩
    dsimp only [step]; by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte]
      have hfV : ∀ {h' : 2 * (layer V).card < S.card},
          f (layer V).card h' (layer V) = layer V' := by
        intro h'; revert h'; rw [hlayerV, hAcard]; intro _; exact hfA
      simp only [hfV]; by_cases hil : i ∈ layer V'
      · simp [(Finset.mem_filter.mp hil).2, hil]
      · have hne1 : V' i ≠ 1 := fun h ↦ hil (Finset.mem_filter.mpr ⟨hiS, h⟩)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hil, (finTwo_eq_zero_of_ne_one (V' i) hne1).symm]
    · simp [V, hiS]
  calc ∑ V' ∈ cubeVoronoiCell B 0, μ V'
      = ∑ V ∈ cubeVoronoiCell 0 B, μ (if hV : V ∈ cubeVoronoiCell 0 B then
          step V ((mem_cubeVoronoiCell_zero_iff_card B V).mp hV) else 0) :=
        (Finset.sum_bij (fun V hV ↦ step V ((mem_cubeVoronoiCell_zero_iff_card B V).mp hV))
          hmem hinj hsurj fun V hV ↦ by simp [hV]).symm
    _ ≤ ∑ V ∈ cubeVoronoiCell 0 B, μ V :=
        Finset.sum_le_sum fun V hV ↦ by simp only [hV, ↓reduceDIte]; exact hanti (hle_V V hV)

/-- If `μ` is a monotone probability distribution on $Q_d$, then `(cubeOne d, cubeOne d)` is an
equilibrium. -/
theorem isCubeEquilibrium_one_of_monotone {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hmono : Monotone μ) :
    IsCubeEquilibrium μ (cubeOne d) (cubeOne d) := by
  have hanti : Antitone (μ ∘ cubeFlip Finset.univ) := fun X Y hXY ↦ by
    rw [Function.comp_apply, Function.comp_apply, cubeFlip_univ, cubeFlip_univ]
    refine hmono fun i ↦ ?_; simp only [cubeCompl_apply]; have hi := hXY i
    rcases finTwo_cases (X i) with hX | hX <;> rcases finTwo_cases (Y i) with hY | hY <;>
      simp [hX, hY] at hi ⊢
  have heq := isCubeEquilibrium_zero_of_antitone (isProbDist_comp_cubeFlip hμ Finset.univ) hanti
  rwa [isCubeEquilibrium_comp_cubeFlip_iff, cubeFlip_univ, cubeCompl_zero] at heq

/-- Heterogeneous product distribution on $Q_d$ with coordinate probabilities `p : Fin d → ℝ`. -/
noncomputable def productCubeDist {d : ℕ} (p : Fin d → ℝ) (X : Fin d → Fin 2) : ℝ :=
  ∏ i : Fin d, if X i = 1 then p i else 1 - p i

/-- Definitional expansion of `productCubeDist`. -/
theorem productCubeDist_def {d : ℕ} (p : Fin d → ℝ) :
    productCubeDist p = fun X ↦ ∏ i : Fin d, if X i = 1 then p i else 1 - p i := rfl

/-- Evaluation of `productCubeDist`. -/
@[simp, grind =] theorem productCubeDist_apply {d : ℕ} (p : Fin d → ℝ) (X : Fin d → Fin 2) :
    productCubeDist p X = ∏ i : Fin d, if X i = 1 then p i else 1 - p i := rfl

/-- Nonnegativity of `productCubeDist p` when `∀ i, p i ∈ Set.Icc 0 1`. -/
theorem productCubeDist_nonneg {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (X : Fin d → Fin 2) : 0 ≤ productCubeDist p X :=
  Finset.prod_nonneg fun i _ ↦ by split_ifs; exacts [(hp i).1, sub_nonneg.mpr (hp i).2]

/-- The total weight of `productCubeDist p` over $Q_d$ equals `1`. -/
theorem sum_productCubeDist {d : ℕ} (p : Fin d → ℝ) :
    ∑ X : Fin d → Fin 2, productCubeDist p X = 1 := by
  simp only [productCubeDist_apply]
  rw [← Fintype.prod_sum (fun i (a : Fin 2) ↦ if a = 1 then p i else 1 - p i)]
  exact Finset.prod_eq_one fun i _ ↦ by rw [Fin.sum_univ_two]; norm_num

/-- `productCubeDist p` is a probability distribution on $Q_d$ when `∀ i, p i ∈ Set.Icc 0 1`. -/
theorem isProbDist_productCubeDist {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsProbDist (productCubeDist p) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨productCubeDist_nonneg hp, sum_productCubeDist p⟩

/-- The $i$-th marginal zero weight of `productCubeDist p` is `1 - p i`. -/
theorem marginalZeroWeight_productCubeDist {d : ℕ} (p : Fin d → ℝ) (i : Fin d) :
    marginalZeroWeight (productCubeDist p) i = 1 - p i := by
  rw [marginalZeroWeight_def]
  let e : ({j : Fin d // j ≠ i} → Fin 2) ≃
      {X : Fin d → Fin 2 // X ∈ Finset.univ.filter fun X : Fin d → Fin 2 ↦ X i = 0} :=
    { toFun := fun Y ↦ ⟨(Equiv.piSplitAt i (fun _ ↦ Fin 2)).symm (0, Y), by simp⟩
      invFun := fun X j ↦ X.1 j.1
      left_inv := fun Y ↦ by ext ⟨j, hj⟩; simp [hj]
      right_inv := fun X ↦ by
        ext j; by_cases hj : j = i
        · subst hj; simp [(Finset.mem_filter.mp X.2).2]
        · simp [hj] }
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e]
  have hprod : ∀ Y : {j : Fin d // j ≠ i} → Fin 2, productCubeDist p (e Y).1 =
      (1 - p i) * ∏ j : {j : Fin d // j ≠ i}, if Y j = 1 then p j.1 else 1 - p j.1 := fun Y ↦ by
    rw [productCubeDist_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have he0 : (e Y).1 i = 0 := by simp [e]
    rw [he0, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; congr 1
    rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [e, j.2]
  simp_rw [hprod, ← Finset.mul_sum]
  have hrest : (∑ Y : {j : Fin d // j ≠ i} → Fin 2,
      ∏ j : {j : Fin d // j ≠ i}, if Y j = 1 then p j.1 else 1 - p j.1) = 1 := by
    rw [← Fintype.prod_sum (fun (j : {j : Fin d // j ≠ i}) (a : Fin 2) ↦
      if a = 1 then p j.1 else 1 - p j.1)]
    exact Finset.prod_eq_one fun j _ ↦ by rw [Fin.sum_univ_two]; norm_num
  rw [hrest, mul_one]

/-- Flipping coordinates in `S` replaces `p i` with `1 - p i` on `i ∈ S`. -/
theorem productCubeDist_comp_cubeFlip {d : ℕ} (p : Fin d → ℝ) (S : Finset (Fin d)) :
    productCubeDist p ∘ cubeFlip S = productCubeDist (fun i ↦ if i ∈ S then 1 - p i else p i) := by
  ext X; simp only [Function.comp_apply, productCubeDist_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; by_cases hi : i ∈ S
  · simp only [cubeFlip_apply, hi, ↓reduceIte]; rcases finTwo_cases (X i) with h | h <;> simp [h]
  · simp [cubeFlip_apply, hi]

/-- Homogeneous product distribution on $Q_d$ with parameter `p`. -/
noncomputable def homProductDist (d : ℕ) (p : ℝ) (X : Fin d → Fin 2) : ℝ :=
  p ^ hammingNorm X * (1 - p) ^ (d - hammingNorm X)

/-- Definitional expansion of `homProductDist`. -/
theorem homProductDist_def (d : ℕ) (p : ℝ) :
    homProductDist d p = fun X ↦ p ^ hammingNorm X * (1 - p) ^ (d - hammingNorm X) := rfl

/-- Evaluation of `homProductDist`. -/
@[simp, grind =] theorem homProductDist_apply (d : ℕ) (p : ℝ) (X : Fin d → Fin 2) :
    homProductDist d p X = p ^ hammingNorm X * (1 - p) ^ (d - hammingNorm X) := rfl

/-- Constant-parameter `productCubeDist` equals `homProductDist`. -/
theorem productCubeDist_const (d : ℕ) (p : ℝ) :
    productCubeDist (fun _ : Fin d ↦ p) = homProductDist d p := by
  ext X; rw [productCubeDist_apply, homProductDist_apply]
  have hite : (∏ i : Fin d, if X i = 1 then p else 1 - p) =
      ∏ i : Fin d, if X i = 0 then 1 - p else p :=
    Finset.prod_congr rfl fun i _ ↦ by rcases finTwo_cases (X i) with h | h <;> simp [h]
  rw [hite, TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm]; simp [Fintype.card_fin, mul_comm]

/-- Nonnegativity of `homProductDist d p` when `p ∈ Set.Icc 0 1`. -/
theorem homProductDist_nonneg {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (X : Fin d → Fin 2) :
    0 ≤ homProductDist d p X := by
  rw [← productCubeDist_const]; exact productCubeDist_nonneg (fun _ ↦ hp) X

/-- The total weight of `homProductDist d p` over $Q_d$ equals `1`. -/
theorem sum_homProductDist (d : ℕ) (p : ℝ) : ∑ X : Fin d → Fin 2, homProductDist d p X = 1 := by
  rw [← productCubeDist_const]; exact sum_productCubeDist (fun _ ↦ p)

/-- `homProductDist d p` is a probability distribution on $Q_d$ when `p ∈ Set.Icc 0 1`. -/
theorem isProbDist_homProductDist (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsProbDist (homProductDist d p) := by
  rw [← productCubeDist_const]; exact isProbDist_productCubeDist fun _ ↦ hp

/-- Every marginal zero weight of `homProductDist d p` equals `1 - p`. -/
theorem marginalZeroWeight_homProductDist {d : ℕ} (p : ℝ) (i : Fin d) :
    marginalZeroWeight (homProductDist d p) i = 1 - p := by
  rw [← productCubeDist_const]; exact marginalZeroWeight_productCubeDist (fun _ ↦ p) i

/-- Complementing coordinates in `homProductDist d p` replaces `p` with `1 - p`. -/
theorem homProductDist_comp_cubeCompl (d : ℕ) (p : ℝ) :
    homProductDist d p ∘ cubeCompl = homProductDist d (1 - p) := by
  ext X; simp only [Function.comp_apply, homProductDist_apply, hammingNorm_cubeCompl]
  have hle := hammingNorm_le_dim X
  rw [show d - (d - hammingNorm X) = hammingNorm X by omega, sub_sub_cancel, mul_comm]

/-- A heterogeneous product distribution with `∀ i, p i ∈ Set.Icc 0 1` is antitone when
`∀ i, p i ≤ 1 / 2`. -/
theorem antitone_productCubeDist {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hle : ∀ i, p i ≤ 1 / 2) : Antitone (productCubeDist p) := fun X Y hXY ↦ by
  simp only [productCubeDist_apply]; gcongr with i hi
  · intro i _; split_ifs; exacts [(hp i).1, sub_nonneg.mpr (hp i).2]
  · have hXi := hXY i
    rcases finTwo_cases (X i) with hX | hX <;> rcases finTwo_cases (Y i) with hY | hY
    · simp [hX, hY]
    · simp only [hX, hY, zero_ne_one, ↓reduceIte]; linarith [hle i]
    · exfalso; rw [hX, hY] at hXi; simp at hXi
    · simp [hX, hY]

/-- Any heterogeneous product distribution `productCubeDist p` with `∀ i, p i ∈ Set.Icc 0 1` has
a pure Nash equilibrium `(M, M)` at `M i = if p i ≤ 1 / 2 then 0 else 1`. -/
theorem isCubeEquilibrium_productCubeDist {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    let M : Fin d → Fin 2 := fun i ↦ if p i ≤ 1 / 2 then 0 else 1
    IsCubeEquilibrium (productCubeDist p) M M := by
  intro M; let S := Finset.univ.filter fun i : Fin d ↦ 1 / 2 < p i
  let p' : Fin d → ℝ := fun i ↦ if i ∈ S then 1 - p i else p i
  have hp' : ∀ i, p' i ∈ Set.Icc 0 1 := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [p', hi, ↓reduceIte]; exact ⟨sub_nonneg.mpr (hp i).2, sub_le_self 1 (hp i).1⟩
    · simpa [p', hi] using hp i
  have hp'_le : ∀ i, p' i ≤ 1 / 2 := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [p', hi, ↓reduceIte]; linarith [(Finset.mem_filter.mp hi).2]
    · simp only [p', hi, ↓reduceIte]
      exact not_lt.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have heq := isCubeEquilibrium_zero_of_antitone
    (isProbDist_comp_cubeFlip (isProbDist_productCubeDist hp) S)
    (by rw [productCubeDist_comp_cubeFlip]; exact antitone_productCubeDist hp' hp'_le)
  rw [isCubeEquilibrium_comp_cubeFlip_iff] at heq
  have hM : cubeFlip S 0 = M := funext fun i ↦ by
    by_cases hi : p i ≤ 1 / 2
    · have hnot : i ∉ S := fun h ↦ (not_le_of_gt (Finset.mem_filter.mp h).2) hi
      simp only [cubeFlip_apply, hnot, ↓reduceIte, Pi.zero_apply, M]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hi⟩
      simp only [cubeFlip_apply, hmem, ↓reduceIte, Pi.zero_apply, M]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]; decide
  rwa [hM] at heq

/-- `homProductDist d p` with `p ∈ Set.Icc 0 1` and `p ≤ 1 / 2` has equilibrium `(0, 0)`. -/
theorem isCubeEquilibrium_homProductDist_zero (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hle : p ≤ 1 / 2) : IsCubeEquilibrium (homProductDist d p) 0 0 := by
  rw [← productCubeDist_const]
  have h := isCubeEquilibrium_productCubeDist (fun _ : Fin d ↦ hp)
  have hM : (fun _ : Fin d ↦ if p ≤ 1 / 2 then (0 : Fin 2) else 1) = 0 :=
    funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h
  rwa [hM] at h

/-- `homProductDist d p` with `p ∈ Set.Icc 0 1` and `1 / 2 ≤ p` has equilibrium
`(cubeOne d, cubeOne d)`. -/
theorem isCubeEquilibrium_homProductDist_one (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hle : 1 / 2 ≤ p) : IsCubeEquilibrium (homProductDist d p) (cubeOne d) (cubeOne d) := by
  have hcompl : homProductDist d p ∘ cubeFlip Finset.univ = homProductDist d (1 - p) := by
    rw [funext fun X ↦ cubeFlip_univ X]; exact homProductDist_comp_cubeCompl d p
  have heq := isCubeEquilibrium_homProductDist_zero d
    ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩ (by linarith)
  rwa [← hcompl, isCubeEquilibrium_comp_cubeFlip_iff, cubeFlip_univ, cubeCompl_zero] at heq

end MonotoneAndProductDistributions

section SubcubeRestriction

/-- The set of coordinates where `X` and `Y` differ (`X △ Y`). -/
def diffCoords {d : ℕ} (X Y : Fin d → Fin 2) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ X i ≠ Y i

/-- Definitional expansion of `diffCoords`. -/
theorem diffCoords_def {d : ℕ} (X Y : Fin d → Fin 2) :
    diffCoords X Y = Finset.univ.filter fun i ↦ X i ≠ Y i := rfl

/-- Membership characterization for `diffCoords`. -/
@[simp, grind =] theorem mem_diffCoords {d : ℕ} {X Y : Fin d → Fin 2} {i : Fin d} :
    i ∈ diffCoords X Y ↔ X i ≠ Y i := by simp [diffCoords]

/-- Symmetry of `diffCoords`. -/
theorem diffCoords_comm {d : ℕ} (X Y : Fin d → Fin 2) : diffCoords X Y = diffCoords Y X := by
  ext i; simp [ne_comm]

/-- The cardinality of `diffCoords X Y` equals `hammingDist X Y`. -/
theorem card_diffCoords {d : ℕ} (X Y : Fin d → Fin 2) :
    (diffCoords X Y).card = hammingDist X Y := rfl

/-- `diffCoords 0 Y` consists of all nonzero coordinates of `Y`. -/
theorem diffCoords_zero_left {d : ℕ} (Y : Fin d → Fin 2) :
    diffCoords 0 Y = Finset.univ.filter fun i ↦ Y i ≠ 0 := by ext i; simp [ne_comm]

/-- The cardinality of `diffCoords 0 Y` equals `hammingNorm Y`. -/
theorem card_diffCoords_zero_left {d : ℕ} (Y : Fin d → Fin 2) :
    (diffCoords 0 Y).card = hammingNorm Y := by rw [card_diffCoords, hammingDist_zero_left]

/-- Restriction $\mu_{X, Y}$ of a distribution `μ` on $Q_d$ to the subcube on `diffCoords X Y`. -/
def subcubeRestriction {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (X Y : Fin d → Fin 2)
    (U : diffCoords X Y → Fin 2) : ℝ :=
  ∑ V ∈ Finset.univ.filter (fun V : Fin d → Fin 2 ↦ ∀ i : diffCoords X Y, V i.1 = U i), μ V

/-- Definitional expansion of `subcubeRestriction`. -/
theorem subcubeRestriction_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (X Y : Fin d → Fin 2) :
    subcubeRestriction μ X Y = fun U ↦
      ∑ V ∈ Finset.univ.filter (fun V : Fin d → Fin 2 ↦ ∀ i : diffCoords X Y, V i.1 = U i),
        μ V := rfl

/-- Evaluation of `subcubeRestriction`. -/
@[simp, grind =] theorem subcubeRestriction_apply {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (X Y : Fin d → Fin 2) (U : diffCoords X Y → Fin 2) : subcubeRestriction μ X Y U =
      ∑ V ∈ Finset.univ.filter (fun V : Fin d → Fin 2 ↦ ∀ i : diffCoords X Y, V i.1 = U i),
        μ V := rfl

private lemma sum_filter_comp_restrict_eq_sum_subcubeRestriction {d : ℕ}
    (μ : (Fin d → Fin 2) → ℝ) (X Y : Fin d → Fin 2)
    (P : (diffCoords X Y → Fin 2) → Prop) [DecidablePred P] :
    (∑ V ∈ Finset.univ.filter (fun V : Fin d → Fin 2 ↦ P (fun i : diffCoords X Y ↦ V i.1)),
        μ V) = ∑ U ∈ Finset.univ.filter P, subcubeRestriction μ X Y U := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun V : Fin d → Fin 2 ↦ fun i : diffCoords X Y ↦ V i.1)
    (s := Finset.univ.filter (fun V : Fin d → Fin 2 ↦ P (fun i : diffCoords X Y ↦ V i.1)))
    (t := Finset.univ.filter P)
    (fun V hV ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hV).2⟩)]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [subcubeRestriction_apply]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext V; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hVU⟩ i ↦ congrFun hVU i,
    fun hVU ↦ ⟨(funext hVU) ▸ (Finset.mem_filter.mp hU).2, funext hVU⟩⟩

/-- `subcubeRestriction μ X Y` is a probability distribution on `diffCoords X Y → Fin 2`. -/
theorem isProbDist_subcubeRestriction {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (X Y : Fin d → Fin 2) :
    ProbabilityTheory.IsProbDist (subcubeRestriction μ X Y) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun U ↦ Finset.sum_nonneg fun V _ ↦ hμ.nonneg V, ?_⟩
  have h := sum_filter_comp_restrict_eq_sum_subcubeRestriction μ X Y (fun _ ↦ True)
  simp only [Finset.filter_true] at h; rw [← h, hμ.sum_eq_one]

/-- Canonical order-preserving equivalence between `Fin (hammingNorm Y)` and `diffCoords 0 Y`. -/
def diffCoordsZeroEquiv {d : ℕ} (Y : Fin d → Fin 2) : Fin (hammingNorm Y) ≃ diffCoords 0 Y :=
  (Finset.orderIsoOfFin (diffCoords 0 Y) (card_diffCoords_zero_left Y)).toEquiv

/-- Definitional expansion of `diffCoordsZeroEquiv`. -/
theorem diffCoordsZeroEquiv_def {d : ℕ} (Y : Fin d → Fin 2) : diffCoordsZeroEquiv Y =
    (Finset.orderIsoOfFin (diffCoords 0 Y) (card_diffCoords_zero_left Y)).toEquiv := rfl

/-- Application of `diffCoordsZeroEquiv`. -/
@[simp, grind =] theorem diffCoordsZeroEquiv_apply {d : ℕ} (Y : Fin d → Fin 2)
    (i : Fin (hammingNorm Y)) : diffCoordsZeroEquiv Y i =
    Finset.orderIsoOfFin (diffCoords 0 Y) (card_diffCoords_zero_left Y) i := rfl

/-- Expressing `subcubeRestriction μ 0 Y` on `Fin (hammingNorm Y) → Fin 2`. -/
theorem subcubeRestriction_zero_eq {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (Y : Fin d → Fin 2)
    (U : Fin (hammingNorm Y) → Fin 2) :
    subcubeRestriction μ 0 Y (U ∘ (diffCoordsZeroEquiv Y).symm) =
      ∑ V ∈ Finset.univ.filter
          (fun V : Fin d → Fin 2 ↦ ∀ i : Fin (hammingNorm Y), V (diffCoordsZeroEquiv Y i).1 = U i),
        μ V := by
  rw [subcubeRestriction_apply]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext V; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  refine ⟨fun h i ↦ by have hi := h (diffCoordsZeroEquiv Y i); rwa [Equiv.symm_apply_apply] at hi,
    fun h j ↦ by have hj := h ((diffCoordsZeroEquiv Y).symm j); rwa [Equiv.apply_symm_apply] at hj⟩

/-- Equivalence between `I → Fin 2` and subcube tuples
`Q_I = {X : Fin d → Option (Fin 2) // ∀ i, X i = none ↔ i ∉ I}` over `{0, 1, *}^d`. -/
def subcubeTupleEquiv {d : ℕ} (I : Finset (Fin d)) :
    (I → Fin 2) ≃ {X : Fin d → Option (Fin 2) // ∀ i, X i = none ↔ i ∉ I} where
  toFun U := ⟨fun i ↦ if hi : i ∈ I then some (U ⟨i, hi⟩) else none, fun i ↦ by
    by_cases hi : i ∈ I <;> simp [hi]⟩
  invFun X i := (X.1 i.1).get (Option.isSome_iff_ne_none.mpr fun h ↦ ((X.2 i.1).mp h) i.2)
  left_inv U := by ext ⟨i, hi⟩; simp [hi]
  right_inv X := by
    ext i; by_cases hi : i ∈ I
    · cases hX : X.1 i with
      | none => exact (((X.2 i).mp hX) hi).elim
      | some a => simp [hi, hX]
    · simp [hi, (X.2 i).mpr hi]

/-- Definitional expansion of `subcubeTupleEquiv`. -/
theorem subcubeTupleEquiv_def {d : ℕ} (I : Finset (Fin d)) (U : I → Fin 2) :
    (subcubeTupleEquiv I U).1 = fun i ↦ if hi : i ∈ I then some (U ⟨i, hi⟩) else none := rfl

/-- Evaluation of `subcubeTupleEquiv` at coordinate `i`. -/
@[simp, grind =] theorem subcubeTupleEquiv_apply {d : ℕ} (I : Finset (Fin d)) (U : I → Fin 2)
    (i : Fin d) :
    (subcubeTupleEquiv I U).1 i = if hi : i ∈ I then some (U ⟨i, hi⟩) else none := rfl

/-- Evaluation of `(subcubeTupleEquiv I).symm`. -/
@[simp, grind =] theorem subcubeTupleEquiv_symm_apply {d : ℕ} (I : Finset (Fin d))
    (X : {X : Fin d → Option (Fin 2) // ∀ i, X i = none ↔ i ∉ I}) (i : I) :
    (subcubeTupleEquiv I).symm X i =
      (X.1 i.1).get (Option.isSome_iff_ne_none.mpr fun h ↦ ((X.2 i.1).mp h) i.2) := rfl

/-- Hamming weight of `U : I → Fin 2` equals the number of `some 1` entries in
`subcubeTupleEquiv I U`. -/
theorem hammingNorm_eq_card_subcubeTupleEquiv {d : ℕ} (I : Finset (Fin d)) (U : I → Fin 2) :
    hammingNorm U =
      (Finset.univ.filter fun i : Fin d ↦ (subcubeTupleEquiv I U).1 i = some 1).card := by
  rw [hammingNorm, show Finset.univ.filter (fun i : I ↦ U i ≠ 0) =
      Finset.univ.filter (fun i : I ↦ U i = 1) from
    Finset.filter_congr fun i _ ↦ finTwo_ne_zero_iff_eq_one (U i)]
  refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_)
  have hEq := (Finset.mem_filter.mp hi).2; by_cases hiI : i ∈ I
  · simp only [subcubeTupleEquiv_apply, hiI, ↓reduceDIte, Option.some.injEq] at hEq
    exact ⟨⟨i, hiI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩, rfl⟩
  · simp [hiI] at hEq

private lemma hammingDist_eq_diffCoords_sum {d : ℕ} (X Y V : Fin d → Fin 2) :
    hammingDist V X + (diffCoords X Y).card =
      hammingDist V Y + 2 * hammingDist (fun i : diffCoords X Y ↦ V i.1) (fun i ↦ X i.1) := by
  let S := diffCoords X Y
  have hsplit : ∀ Z : Fin d → Fin 2, hammingDist V Z =
      (S.filter fun i ↦ V i ≠ Z i).card + ((Finset.univ \ S).filter fun i ↦ V i ≠ Z i).card :=
    fun Z ↦ by
      have hu : Finset.univ.filter (fun i : Fin d ↦ V i ≠ Z i) =
          (S.filter fun i ↦ V i ≠ Z i) ∪ ((Finset.univ \ S).filter fun i ↦ V i ≠ Z i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff]; tauto
      have hd : Disjoint (S.filter fun i ↦ V i ≠ Z i)
          ((Finset.univ \ S).filter fun i ↦ V i ≠ Z i) := Finset.disjoint_left.mpr fun i h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [hammingDist, hu, Finset.card_union_of_disjoint hd]
  have hoff : (Finset.univ \ S).filter (fun i ↦ V i ≠ Y i) =
      (Finset.univ \ S).filter (fun i ↦ V i ≠ X i) := Finset.filter_congr fun i hi ↦ by
    have hXY : X i = Y i := by simpa [S] using (Finset.mem_sdiff.mp hi).2
    rw [hXY]
  have hab : (S.filter fun i ↦ V i ≠ X i).card + (S.filter fun i ↦ V i ≠ Y i).card = S.card := by
    have hu : S.filter (fun i ↦ V i ≠ X i) ∪ S.filter (fun i ↦ V i ≠ Y i) = S := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, S, mem_diffCoords]
      refine ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1), fun hXY ↦ ?_⟩
      by_cases hVX : V i = X i
      · exact Or.inr ⟨hXY, fun h ↦ hXY (hVX.symm.trans h)⟩
      · exact Or.inl ⟨hXY, hVX⟩
    have hd : Disjoint (S.filter fun i ↦ V i ≠ X i) (S.filter fun i ↦ V i ≠ Y i) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have hXY : X i ≠ Y i := mem_diffCoords.mp (Finset.mem_filter.mp h1).1
        have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp h2).2
        rcases finTwo_cases (V i) with hV | hV <;> rcases finTwo_cases (X i) with hX | hX <;>
          rcases finTwo_cases (Y i) with hY | hY <;> simp_all
    rw [← Finset.card_union_of_disjoint hd, hu]
  have ha_eq : (S.filter fun i ↦ V i ≠ X i).card =
      hammingDist (fun i : diffCoords X Y ↦ V i.1) (fun i ↦ X i.1) :=
    Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩)
      (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  have hVX := hsplit X; have hVY := hsplit Y; rw [hoff] at hVY
  change hammingDist V X + S.card = hammingDist V Y + 2 * hammingDist _ _; omega

/-- General subcube reduction for `cubePayoff₁ μ X Y` onto `diffCoords X Y → Fin 2`. -/
theorem cubePayoff₁_eq_subcubeRestriction {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (X Y : Fin d → Fin 2) :
    cubePayoff₁ μ X Y =
      (∑ U ∈ Finset.univ.filter (fun U : diffCoords X Y → Fin 2 ↦
          2 * hammingDist U (fun i ↦ X i.1) < hammingDist X Y), subcubeRestriction μ X Y U) +
      (1 / 2 : ℝ) * (∑ U ∈ Finset.univ.filter (fun U : diffCoords X Y → Fin 2 ↦
          2 * hammingDist U (fun i ↦ X i.1) = hammingDist X Y),
        subcubeRestriction μ X Y U) := by
  let R (V : Fin d → Fin 2) : diffCoords X Y → Fin 2 := fun i ↦ V i.1
  have hcell : cubeVoronoiCell X Y = Finset.univ.filter (fun V : Fin d → Fin 2 ↦
      2 * hammingDist (R V) (fun i ↦ X i.1) < hammingDist X Y) := by
    ext V; have h := hammingDist_eq_diffCoords_sum X Y V; rw [card_diffCoords] at h
    simp only [mem_cubeVoronoiCell, Finset.mem_filter, Finset.mem_univ, true_and, R]; omega
  have htie : cubeVoronoiTie X Y = Finset.univ.filter (fun V : Fin d → Fin 2 ↦
      2 * hammingDist (R V) (fun i ↦ X i.1) = hammingDist X Y) := by
    ext V; have h := hammingDist_eq_diffCoords_sum X Y V; rw [card_diffCoords] at h
    simp only [mem_cubeVoronoiTie, Finset.mem_filter, Finset.mem_univ, true_and, R]; omega
  rw [cubePayoff₁_def, hcell, htie,
    sum_filter_comp_restrict_eq_sum_subcubeRestriction μ X Y
      (fun U ↦ 2 * hammingDist U (fun i ↦ X i.1) < hammingDist X Y),
    sum_filter_comp_restrict_eq_sum_subcubeRestriction μ X Y
      (fun U ↦ 2 * hammingDist U (fun i ↦ X i.1) = hammingDist X Y)]

/-- Subcube restriction formula for `cubePayoff₁ μ 0 Y`. -/
theorem cubePayoff₁_zero_eq_subcubeRestriction {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (Y : Fin d → Fin 2) : cubePayoff₁ μ 0 Y =
      (∑ U ∈ Finset.univ.filter (fun U : diffCoords 0 Y → Fin 2 ↦
          2 * hammingNorm U < hammingNorm Y), subcubeRestriction μ 0 Y U) +
        (1 / 2 : ℝ) * (∑ U ∈ Finset.univ.filter (fun U : diffCoords 0 Y → Fin 2 ↦
          2 * hammingNorm U = hammingNorm Y), subcubeRestriction μ 0 Y U) := by
  have hz : ∀ U : diffCoords 0 Y → Fin 2,
      hammingDist U (fun i ↦ (0 : Fin d → Fin 2) i.1) = hammingNorm U :=
    fun U ↦ hammingDist_zero_right U
  simpa only [hz, hammingDist_zero_left] using cubePayoff₁_eq_subcubeRestriction μ 0 Y

/-- Subcube restriction formula for `cubePayoff₁ μ X 0` in terms of `subcubeRestriction μ 0 X`. -/
theorem cubePayoff₁_eq_zero_subcubeRestriction {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (X : Fin d → Fin 2) : cubePayoff₁ μ X 0 =
      (∑ U ∈ Finset.univ.filter (fun U : diffCoords 0 X → Fin 2 ↦
          hammingNorm X < 2 * hammingNorm U), subcubeRestriction μ 0 X U) +
        (1 / 2 : ℝ) * (∑ U ∈ Finset.univ.filter (fun U : diffCoords 0 X → Fin 2 ↦
          2 * hammingNorm U = hammingNorm X), subcubeRestriction μ 0 X U) := by
  let R (V : Fin d → Fin 2) : diffCoords 0 X → Fin 2 := fun i ↦ V i.1
  have hdist : ∀ V : Fin d → Fin 2,
      hammingDist V 0 + hammingNorm X = hammingDist V X + 2 * hammingNorm (R V) := fun V ↦ by
    have h := hammingDist_eq_diffCoords_sum 0 X V; rw [card_diffCoords_zero_left] at h
    have hr : hammingDist (R V) (fun i : diffCoords 0 X ↦ (0 : Fin d → Fin 2) i.1) =
        hammingNorm (R V) := hammingDist_zero_right (R V)
    rwa [hammingDist_zero_right, hr] at h
  have hcell : cubeVoronoiCell X 0 = Finset.univ.filter (fun V : Fin d → Fin 2 ↦
      hammingNorm X < 2 * hammingNorm (R V)) := by
    ext V; have h := hdist V; simp only [mem_cubeVoronoiCell, Finset.mem_filter,
      Finset.mem_univ, true_and]; omega
  have htie : cubeVoronoiTie X 0 = Finset.univ.filter (fun V : Fin d → Fin 2 ↦
      2 * hammingNorm (R V) = hammingNorm X) := by
    ext V; have h := hdist V; simp only [mem_cubeVoronoiTie, Finset.mem_filter,
      Finset.mem_univ, true_and]; omega
  rw [cubePayoff₁_def, hcell, htie,
    sum_filter_comp_restrict_eq_sum_subcubeRestriction μ 0 X
      (fun U ↦ hammingNorm X < 2 * hammingNorm U),
    sum_filter_comp_restrict_eq_sum_subcubeRestriction μ 0 X
      (fun U ↦ 2 * hammingNorm U = hammingNorm X)]

/-- Subcube restriction of `productCubeDist p` is the product measure on `diffCoords X Y`. -/
theorem subcubeRestriction_productCubeDist {d : ℕ} (p : Fin d → ℝ) (X Y : Fin d → Fin 2)
    (U : diffCoords X Y → Fin 2) : subcubeRestriction (productCubeDist p) X Y U =
      ∏ i : diffCoords X Y, if U i = 1 then p i.1 else 1 - p i.1 := by
  rw [subcubeRestriction_apply]; let S := diffCoords X Y
  let e : ({j : Fin d // j ∉ S} → Fin 2) ≃
      {V : Fin d → Fin 2 //
        V ∈ Finset.univ.filter (fun V : Fin d → Fin 2 ↦ ∀ i : diffCoords X Y, V i.1 = U i)} :=
    { toFun := fun W ↦ ⟨fun j ↦ if hj : j ∈ S then U ⟨j, hj⟩ else W ⟨j, hj⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro i; simp⟩
      invFun := fun V j ↦ V.1 j.1
      left_inv := fun W ↦ by ext ⟨j, hj⟩; simp [hj]
      right_inv := fun V ↦ by
        ext j; by_cases hj : j ∈ S
        · simp [hj, (Finset.mem_filter.mp V.2).2 ⟨j, hj⟩]
        · simp [hj] }
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e]
  have hprod : ∀ W : {j : Fin d // j ∉ S} → Fin 2, productCubeDist p (e W).1 =
      (∏ i : S, if U i = 1 then p i.1 else 1 - p i.1) *
        (∏ j : {j : Fin d // j ∉ S}, if W j = 1 then p j.1 else 1 - p j.1) := fun W ↦ by
    rw [productCubeDist_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    congr 1
    · rw [Finset.prod_subtype (Finset.univ.filter (· ∈ S)) (p := fun j ↦ j ∈ S) (by simp)]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [e, i.2]
    · rw [Finset.prod_subtype (Finset.univ.filter (· ∉ S)) (p := fun j ↦ j ∉ S) (by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [e, j.2]
  simp_rw [hprod, ← Finset.mul_sum]
  have hrest : (∑ W : {j : Fin d // j ∉ S} → Fin 2,
      ∏ j : {j : Fin d // j ∉ S}, if W j = 1 then p j.1 else 1 - p j.1) = 1 := by
    rw [← Fintype.prod_sum (fun (j : {j : Fin d // j ∉ S}) (a : Fin 2) ↦
      if a = 1 then p j.1 else 1 - p j.1)]
    exact Finset.prod_eq_one fun j _ ↦ by rw [Fin.sum_univ_two]; norm_num
  rw [hrest, mul_one]

/-- Under `diffCoordsZeroEquiv X`, the subcube restriction of `homProductDist d p` equals
`homProductDist (hammingNorm X) p`. -/
theorem subcubeRestriction_homProductDist_zero {d : ℕ} (p : ℝ) (X : Fin d → Fin 2)
    (U : Fin (hammingNorm X) → Fin 2) :
    subcubeRestriction (homProductDist d p) 0 X (U ∘ (diffCoordsZeroEquiv X).symm) =
      homProductDist (hammingNorm X) p U := by
  rw [← productCubeDist_const, subcubeRestriction_productCubeDist,
    ← Equiv.prod_comp (diffCoordsZeroEquiv X)
      (fun j : diffCoords 0 X ↦ if (U ∘ (diffCoordsZeroEquiv X).symm) j = 1 then p else 1 - p)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [← productCubeDist_const (hammingNorm X) p, productCubeDist_apply]

end SubcubeRestriction

end Papers.arxiv_2406_18466
