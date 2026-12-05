module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Grzesik, Vojtěch Rödl, and Jan Volec, "Subgraphs with a positive minimum semidegree in
digraphs with large outdegree", arXiv:2408.06015v2, https://arxiv.org/abs/2408.06015v2 (DOI:
10.5802/igt.14). Original paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.06015/README.md. -/

public import PaperLib.Combinatorics.Digraph.CycleSupersaturation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Minimum Semidegree and Large Cycle Blowups

Formalization of normalized minimum semidegree bounds and large polylogarithmic directed cycle
blowup subdigraphs from Andrzej Grzesik, Vojtěch Rödl, and Jan Volec,
*Subgraphs with a positive minimum semidegree in digraphs with large outdegree*
(`ordeg.tex`):

1. **Normalized minimum semidegree `maxRelativeSemidegree`** (`\mu(G)`):
   maximum of `H.minSemidegree / H.vertCard` over all nonempty subdigraphs `H : G.Subgraph`, with
   `[0, 1]` bounds, strict `< 1` bound for loopless digraphs, finite-attainment characterization,
   and isomorphism invariance.
2. **Exact value for directed cycle blowups `C_\ell[b]`**:
   `maxRelativeSemidegree_directedCycleBlowup` proves `\mu(C_\ell[b]) = 1 / \ell` for all
   `\ell, b ≥ 1`, and `maxRelativeSemidegree_directedCycleBlowup_ceil_le` deduces
   `\mu(C_{\lceil 1 / \alpha \rceil}[b]) ≤ \alpha`.
3. **Unconditional and conditional lower bounds**:
   - `half_lt_maxRelativeSemidegree_of_minOutDegree` proves `\alpha / 2 < \mu(G)` for
     every finite nonempty loopless digraph with `\delta^+(G) ≥ \alpha |V|` (`0 < \alpha`) via
     the Chvátal–Szemerédi short cycle theorem.
   - `one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvist` and
     `one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvistConjecture` prove
     `1 / \lceil 1 / \alpha \rceil ≤ \mu(G)` conditionally on the canonical open predicate
     `Digraph.CaccettaHaggkvistConjectureAt` / `Digraph.CaccettaHaggkvistConjecture`.
4. **Large polylogarithmic blowup subdigraphs**:
   `exists_large_directedCycleBlowup_subgraph_of_minOutDegree` extracts a subdigraph
   `H' : G.Subgraph` isomorphic to `directedCycleBlowup \ell b`
   (`2 ≤ \ell < 2 / (\alpha - \varepsilon)`, `b ≥ \max 1 (c (\log |V|)^{1 / (\ell - 1)})`) with
   `(\alpha - \varepsilon) / 2 < \delta^\pm(H') / |V(H')|`.
5. **Non-vacuity and sharpness witnesses**: `normalizedSemidegree_witness` evaluates
   `\mu` on `directedCycleBlowup 3 2`, `cycTournamentFinThree`, and `(⊥ : Digraph (Fin 3))`.

## Main declarations

- `maxRelativeSemidegree`, `maxRelativeSemidegree_def`,
  `maxRelativeSemidegree_nonneg`, `maxRelativeSemidegree_le_one`,
  `maxRelativeSemidegree_lt_one_of_isLoopless`, `le_maxRelativeSemidegree`,
  `exists_subgraph_eq_maxRelativeSemidegree`, `maxRelativeSemidegree_le_iff`,
  `Iso.maxRelativeSemidegree_eq`
- `maxRelativeSemidegree_directedCycleBlowup`,
  `maxRelativeSemidegree_directedCycleBlowup_ceil_le`
- `exists_subgraph_of_indexedCycle`,
  `exists_subgraph_minSemidegree_div_vertCard_gt_half`,
  `half_lt_maxRelativeSemidegree_of_minOutDegree`
- `exists_subgraph_minSemidegree_div_vertCard_ge_of_caccettaHaggkvist`,
  `one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvist`,
  `one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvistConjecture`
- `exists_large_directedCycleBlowup_subgraph_of_minOutDegree`
- `normalizedSemidegree_witness`

## Source correspondence

- `ordeg.tex` (Section 4.3, `\label{sec:denserelative}`,
  lines 440–470):
  - Line 446: `maxRelativeSemidegree`.
  - Lines 450–454: `maxRelativeSemidegree_directedCycleBlowup`,
    `maxRelativeSemidegree_directedCycleBlowup_ceil_le`.
  - Lines 456–460: `exists_subgraph_minSemidegree_div_vertCard_gt_half`,
    `half_lt_maxRelativeSemidegree_of_minOutDegree`,
    `one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvist`,
    `one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvistConjecture`.
  - Lines 463–469: `exists_large_directedCycleBlowup_subgraph_of_minOutDegree`
    (alongside `Digraph.exists_card_indexedCycle_ge_mul_pow_of_minOutDegree` from
    `PaperLib.Combinatorics.Digraph.CycleSupersaturation`).

-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2408_06015

open Digraph

/-! ### Section 1: Relative Minimum Semidegree `μ(G)` -/

section MaxRelativeSemidegree

/-- Maximum vertex-normalized subgraph minimum semidegree
`μ(G) = sup {δ^±(H) / |V(H)| : ∅ ≠ H ⊆ G, V(H) finite}` over nonempty finite subdigraphs
`H : G.Subgraph`. -/
noncomputable def maxRelativeSemidegree {V : Type*} (G : Digraph V) : ℝ :=
  sSup ((fun H : G.Subgraph ↦ (H.minSemidegree : ℝ) / (H.vertCard : ℝ)) ''
    {H : G.Subgraph | H.verts.Nonempty ∧ H.verts.Finite})

/-- Definitional unfolding of `maxRelativeSemidegree`. -/
lemma maxRelativeSemidegree_def {V : Type*} (G : Digraph V) :
    maxRelativeSemidegree G =
      sSup ((fun H : G.Subgraph ↦ (H.minSemidegree : ℝ) / (H.vertCard : ℝ)) ''
        {H : G.Subgraph | H.verts.Nonempty ∧ H.verts.Finite}) := rfl

private lemma relative_ratio_mem_range_box {V : Type*} [Finite V] {G : Digraph V}
    (H : G.Subgraph) :
    (H.minSemidegree : ℝ) / (H.vertCard : ℝ) ∈
      ((((Finset.Iic (Nat.card V) ×ˢ Finset.Iic (Nat.card V)) : Finset (ℕ × ℕ)).image
        fun p : ℕ × ℕ ↦ (p.1 : ℝ) / (p.2 : ℝ)) : Set ℝ) := by
  have hsemi : H.minSemidegree ≤ Nat.card V :=
    (H.minSemidegree_le_vertCard (Set.toFinite _)).trans <| by
      rw [Subgraph.vertCard_def, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hcard : H.vertCard ≤ Nat.card V := by
    rw [Subgraph.vertCard_def, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_Iic]
  exact ⟨(H.minSemidegree, H.vertCard), ⟨hsemi, hcard⟩, rfl⟩

private lemma relative_ratio_le_one {V : Type*} {G : Digraph V} {H : G.Subgraph}
    (hfin : H.verts.Finite) : (H.minSemidegree : ℝ) / (H.vertCard : ℝ) ≤ 1 := by
  have hle : H.minSemidegree ≤ H.vertCard := H.minSemidegree_le_vertCard hfin
  rcases Nat.eq_zero_or_pos H.vertCard with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast hle

private lemma bddAbove_relative_ratios {V : Type*} (G : Digraph V) :
    BddAbove ((fun H : G.Subgraph ↦ (H.minSemidegree : ℝ) / (H.vertCard : ℝ)) ''
      {H : G.Subgraph | H.verts.Nonempty ∧ H.verts.Finite}) :=
  ⟨1, by rintro _ ⟨H, ⟨-, hfin⟩, rfl⟩; exact relative_ratio_le_one hfin⟩

private lemma finite_relative_ratios {V : Type*} [Finite V] (G : Digraph V) :
    ((fun H : G.Subgraph ↦ (H.minSemidegree : ℝ) / (H.vertCard : ℝ)) ''
      {H : G.Subgraph | H.verts.Nonempty ∧ H.verts.Finite}).Finite := by
  let S : Finset ℝ :=
    ((Finset.Iic (Nat.card V) ×ˢ Finset.Iic (Nat.card V)) : Finset (ℕ × ℕ)).image
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) / (p.2 : ℝ)
  exact (S.finite_toSet).subset fun _ ⟨H, _, hH⟩ ↦ hH ▸ relative_ratio_mem_range_box H

/-- Every digraph satisfies `0 ≤ maxRelativeSemidegree G`. -/
theorem maxRelativeSemidegree_nonneg {V : Type*} (G : Digraph V) :
    0 ≤ maxRelativeSemidegree G := by
  rw [maxRelativeSemidegree_def]
  by_cases hne : ((fun H : G.Subgraph ↦ (H.minSemidegree : ℝ) / (H.vertCard : ℝ)) ''
      {H : G.Subgraph | H.verts.Nonempty ∧ H.verts.Finite}).Nonempty
  · obtain ⟨r, hr⟩ := hne
    refine le_csSup_of_le (bddAbove_relative_ratios G) hr ?_
    obtain ⟨H, -, rfl⟩ := hr
    positivity
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Every digraph satisfies `maxRelativeSemidegree G ≤ 1`. -/
theorem maxRelativeSemidegree_le_one {V : Type*} (G : Digraph V) :
    maxRelativeSemidegree G ≤ 1 := by
  rw [maxRelativeSemidegree_def]
  by_cases hne : ((fun H : G.Subgraph ↦ (H.minSemidegree : ℝ) / (H.vertCard : ℝ)) ''
      {H : G.Subgraph | H.verts.Nonempty ∧ H.verts.Finite}).Nonempty
  · exact csSup_le hne (by rintro _ ⟨H, ⟨-, hfin⟩, rfl⟩; exact relative_ratio_le_one hfin)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

/-- Every nonempty subdigraph `H : G.Subgraph` of a finite digraph satisfies
`H.minSemidegree / H.vertCard ≤ maxRelativeSemidegree G`. -/
theorem le_maxRelativeSemidegree {V : Type*} [Finite V] (G : Digraph V) {H : G.Subgraph}
    (hne : H.verts.Nonempty) :
    (H.minSemidegree : ℝ) / (H.vertCard : ℝ) ≤ maxRelativeSemidegree G := by
  rw [maxRelativeSemidegree_def]
  exact le_csSup (bddAbove_relative_ratios G) ⟨H, ⟨hne, Set.toFinite _⟩, rfl⟩

/-- Every nonempty finite digraph attains `maxRelativeSemidegree G` at some nonempty subdigraph
`H : G.Subgraph`. -/
theorem exists_subgraph_eq_maxRelativeSemidegree {V : Type*} [Finite V] [Nonempty V]
    (G : Digraph V) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (H.minSemidegree : ℝ) / (H.vertCard : ℝ) = maxRelativeSemidegree G := by
  have hne : ((fun H : G.Subgraph ↦ (H.minSemidegree : ℝ) / (H.vertCard : ℝ)) ''
      {H : G.Subgraph | H.verts.Nonempty ∧ H.verts.Finite}).Nonempty :=
    ⟨_, ⊤, ⟨Set.univ_nonempty, Set.toFinite _⟩, rfl⟩
  obtain ⟨H, hH_mem, hH_eq⟩ := hne.csSup_mem (finite_relative_ratios G)
  exact ⟨H, hH_mem.1, hH_eq⟩

/-- Every finite loopless digraph satisfies `maxRelativeSemidegree G < 1`. -/
theorem maxRelativeSemidegree_lt_one_of_isLoopless {V : Type*} [Finite V] {G : Digraph V}
    (hG : G.IsLoopless) : maxRelativeSemidegree G < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hemp : {H : G.Subgraph | H.verts.Nonempty ∧ H.verts.Finite} = ∅ := by
      ext H; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨v, -⟩, -⟩; exact hV.false v
    rw [maxRelativeSemidegree_def, hemp, Set.image_empty, Real.sSup_empty]
    norm_num
  · obtain ⟨H, hHne, hHeq⟩ := exists_subgraph_eq_maxRelativeSemidegree G
    rw [← hHeq]
    have hpos : (0 : ℝ) < (H.vertCard : ℝ) :=
      Nat.cast_pos.mpr ((H.vertCard_pos_iff (Set.toFinite _)).mpr hHne)
    rw [div_lt_one hpos]
    exact_mod_cast H.minSemidegree_lt_vertCard_of_amb_isLoopless hHne (Set.toFinite _) hG

/-- Upper-bound characterization of `maxRelativeSemidegree G` on nonempty finite digraphs. -/
theorem maxRelativeSemidegree_le_iff {V : Type*} [Finite V] [Nonempty V]
    {G : Digraph V} {r : ℝ} :
    maxRelativeSemidegree G ≤ r ↔
      ∀ H : G.Subgraph, H.verts.Nonempty → (H.minSemidegree : ℝ) / (H.vertCard : ℝ) ≤ r := by
  refine ⟨fun h H hne ↦ (le_maxRelativeSemidegree G hne).trans h, fun h ↦ ?_⟩
  obtain ⟨H, hne, hHeq⟩ := exists_subgraph_eq_maxRelativeSemidegree G
  exact hHeq ▸ h H hne

private def Subgraph.comapIso {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) : D₁.Subgraph where
  verts := φ ⁻¹' H.verts
  Adj u v := H.Adj (φ u) (φ v)
  adj_sub h := φ.map_rel_iff.mp (H.adj_sub h)
  head_vert h := H.head_vert h
  tail_vert h := H.tail_vert h

private lemma Subgraph.comapIso_verts_nonempty {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) {H : D₂.Subgraph} :
    (Subgraph.comapIso φ H).verts.Nonempty ↔ H.verts.Nonempty :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨φ u, hu⟩, fun ⟨v, hv⟩ ↦ ⟨φ.symm v, by simpa [Subgraph.comapIso] using hv⟩⟩

private lemma Subgraph.comapIso_verts_finite {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) {H : D₂.Subgraph} :
    (Subgraph.comapIso φ H).verts.Finite ↔ H.verts.Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage φ.injective.injOn⟩
  have himg : H.verts = φ '' (Subgraph.comapIso φ H).verts := by
    ext v
    exact ⟨fun hv ↦ ⟨φ.symm v, by simpa [Subgraph.comapIso] using hv, φ.apply_symm_apply v⟩,
      fun ⟨u, hu, heq⟩ ↦ heq ▸ hu⟩
  rw [himg]
  exact h.image φ

private lemma Subgraph.comapIso_vertCard {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) : (Subgraph.comapIso φ H).vertCard = H.vertCard := by
  rw [Subgraph.vertCard_def, Subgraph.vertCard_def,
    ← Set.ncard_image_of_injective (Subgraph.comapIso φ H).verts φ.injective]
  congr 1; ext v
  exact ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ hu, fun hv ↦ ⟨φ.symm v, by simpa [Subgraph.comapIso] using hv,
    φ.apply_symm_apply v⟩⟩

private lemma Subgraph.comapIso_minOutDegree {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) :
    (Subgraph.comapIso φ H).minOutDegree = H.minOutDegree := by
  have hout : ∀ u : U, (Subgraph.comapIso φ H).outDegree u = H.outDegree (φ u) := fun u ↦ by
    rw [Subgraph.outDegree_def, Subgraph.outDegree_def,
      ← Set.ncard_image_of_injective _ φ.injective]
    congr 1; ext w
    exact ⟨fun ⟨v, hv, hEq⟩ ↦ hEq ▸ hv, fun hw ↦ ⟨φ.symm w, by simpa [Subgraph.comapIso] using hw,
      φ.apply_symm_apply w⟩⟩
  rw [Subgraph.minOutDegree_def, Subgraph.minOutDegree_def]
  congr 1; ext n; simp only [Set.mem_image]
  exact ⟨fun ⟨u, hu, hn⟩ ↦ ⟨φ u, hu, (hout u).symm.trans hn⟩,
    fun ⟨v, hv, hn⟩ ↦ ⟨φ.symm v, by simpa [Subgraph.comapIso] using hv,
      (hout (φ.symm v)).trans (by simpa using hn)⟩⟩

private lemma Subgraph.comapIso_minSemidegree {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) :
    (Subgraph.comapIso φ H).minSemidegree = H.minSemidegree := by
  have hin : (Subgraph.comapIso φ H).minInDegree = H.minInDegree := by
    rw [← Subgraph.minOutDegree_reverse, ← H.minOutDegree_reverse]
    exact Subgraph.comapIso_minOutDegree φ.reverse H.reverse
  rw [Subgraph.minSemidegree_def, Subgraph.minSemidegree_def,
    Subgraph.comapIso_minOutDegree φ H, hin]

/-- Digraph isomorphisms preserve `maxRelativeSemidegree`. -/
theorem Iso.maxRelativeSemidegree_eq {U V : Type*} {G : Digraph U} {D : Digraph V}
    (φ : G.Iso D) : maxRelativeSemidegree D = maxRelativeSemidegree G := by
  rw [maxRelativeSemidegree_def, maxRelativeSemidegree_def]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨H, ⟨hne, hfin⟩, hr⟩ ↦ ?_, fun ⟨H, ⟨hne, hfin⟩, hr⟩ ↦ ?_⟩
  · exact ⟨Subgraph.comapIso φ H, ⟨(Subgraph.comapIso_verts_nonempty φ).mpr hne,
      (Subgraph.comapIso_verts_finite φ).mpr hfin⟩,
      by rw [Subgraph.comapIso_minSemidegree, Subgraph.comapIso_vertCard]; exact hr⟩
  · exact ⟨Subgraph.comapIso φ.symm H, ⟨(Subgraph.comapIso_verts_nonempty φ.symm).mpr hne,
      (Subgraph.comapIso_verts_finite φ.symm).mpr hfin⟩,
      by rw [Subgraph.comapIso_minSemidegree, Subgraph.comapIso_vertCard]; exact hr⟩

end MaxRelativeSemidegree

/-! ### Section 2: Exact Relative Semidegree of Directed Cycle Blowups `C_ℓ[b]` -/

section DirectedCycleBlowupRelative

/-- Exact relative minimum semidegree of a directed cycle blowup: for every `ℓ ≥ 1` and `b ≥ 1`,
`maxRelativeSemidegree (directedCycleBlowup ℓ b) = 1 / ℓ`. -/
theorem maxRelativeSemidegree_directedCycleBlowup {ℓ b : ℕ} (hℓ : 1 ≤ ℓ) (hb : 1 ≤ b) :
    maxRelativeSemidegree (directedCycleBlowup ℓ b) = 1 / (ℓ : ℝ) := by
  have : Nonempty (Fin ℓ × Fin b) := ⟨(⟨0, hℓ⟩, ⟨0, hb⟩)⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · rw [maxRelativeSemidegree_le_iff]
    intro H hHne
    let _ : Fintype H.verts := Set.Finite.fintype (Set.toFinite _)
    let _ : Nonempty H.verts := hHne.to_subtype
    have hmul : ℓ * H.coe.minSemidegree ≤ Fintype.card H.verts :=
      H.toCopy.minSemidegree_mul_le_card_directedCycleBlowup hℓ
    have hcard_eq : Fintype.card H.verts = H.vertCard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Subgraph.vertCard_def]
    rw [H.coe_minSemidegree, hcard_eq] at hmul
    have hcard_pos : (0 : ℝ) < (H.vertCard : ℝ) :=
      Nat.cast_pos.mpr ((H.vertCard_pos_iff (Set.toFinite _)).mpr hHne)
    rw [div_le_div_iff₀ hcard_pos hℓ_pos, one_mul, mul_comm]
    exact_mod_cast hmul
  · have htop := le_maxRelativeSemidegree (directedCycleBlowup ℓ b)
      (H := ⊤) Set.univ_nonempty
    have hcard_top : (⊤ : (directedCycleBlowup ℓ b).Subgraph).vertCard = ℓ * b := by
      rw [Subgraph.vertCard_top, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [Subgraph.top_minSemidegree, minSemidegree_directedCycleBlowup hℓ, hcard_top] at htop
    have heq : (b : ℝ) / ((ℓ * b : ℕ) : ℝ) = 1 / (ℓ : ℝ) := by
      push_cast
      field_simp
    rwa [heq] at htop

/-- For `α > 0`, `b ≥ 1`, and `ℓ = ⌈1 / α⌉`,
`maxRelativeSemidegree (directedCycleBlowup ℓ b) = 1 / ℓ ≤ α` (and `directedCycleBlowup ℓ b`
is loopless whenever `α < 1`). -/
theorem maxRelativeSemidegree_directedCycleBlowup_ceil_le {α : ℝ} (hα : 0 < α)
    {b : ℕ} (hb : 1 ≤ b) :
    let ℓ := Nat.ceil (1 / α)
    maxRelativeSemidegree (directedCycleBlowup ℓ b) = 1 / (ℓ : ℝ) ∧
      maxRelativeSemidegree (directedCycleBlowup ℓ b) ≤ α ∧
      (α < 1 → (directedCycleBlowup ℓ b).IsLoopless) := by
  intro ℓ
  have hℓ1 : 1 ≤ ℓ := Nat.ceil_pos.mpr (one_div_pos.mpr hα)
  have hμ := maxRelativeSemidegree_directedCycleBlowup hℓ1 hb
  have hceil : 1 / α ≤ (ℓ : ℝ) := Nat.le_ceil (1 / α)
  have hle_α : 1 / (ℓ : ℝ) ≤ α := by
    have h := one_div_le_one_div_of_le (one_div_pos.mpr hα) hceil
    simpa [one_div_one_div] using h
  refine ⟨hμ, hμ ▸ hle_α, fun hα1 ↦ isLoopless_directedCycleBlowup ?_⟩
  have h1_lt : (1 : ℝ) < 1 / α := (one_lt_div hα).mpr hα1
  have hlt_ceil : (1 : ℝ) < (ℓ : ℝ) := h1_lt.trans_le hceil
  exact_mod_cast hlt_ceil

end DirectedCycleBlowupRelative

/-! ### Section 3: Unconditional `α / 2 < μ(G)` and Conditional Caccetta–Häggkvist Bound -/

section RelativeLowerBounds

private def directedCycleBlowupOneIso (t : ℕ) :
    (directedCycle t).Iso (directedCycleBlowup t 1) where
  toFun i := (i, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  map_rel_iff' := by
    intro i j
    rw [directedCycle_adj, directedCycleBlowup_adj]
    rfl

/-- Every indexed directed `t`-cycle (`1 ≤ t`) in `D` yields a nonempty subdigraph `H : D.Subgraph`
whose intrinsic digraph is isomorphic to `directedCycle t` and `directedCycleBlowup t 1`, with
`H.vertCard = t` and `H.minSemidegree = 1`. -/
theorem exists_subgraph_of_indexedCycle {V : Type*} {D : Digraph V} {t : ℕ} (ht : 1 ≤ t)
    (C : D.IndexedCycle t) :
    ∃ H : D.Subgraph,
      H.verts.Nonempty ∧
      Nonempty ((directedCycle t).Iso H.coe) ∧
      Nonempty ((directedCycleBlowup t 1).Iso H.coe) ∧
      H.vertCard = t ∧
      H.minSemidegree = 1 := by
  let f : (directedCycleBlowup t 1).Copy D :=
    { toHom :=
        ⟨fun p ↦ C.vertex p.1, fun {p q} hpq ↦ by
          rw [directedCycleBlowup_adj] at hpq
          have hq : q.1 = ⟨(p.1.val + 1) % t, Nat.mod_lt _ ht⟩ := Fin.ext hpq.symm
          rw [hq]
          exact C.adj_step p.1⟩
      injective' := fun p q h ↦ Prod.ext (C.injective h) (Subsingleton.elim p.2 q.2) }
  let H : D.Subgraph := f.toSubgraph
  have hne : H.verts.Nonempty := ⟨f (⟨0, ht⟩, 0), Set.mem_range_self _⟩
  have hiso_blowup : (directedCycleBlowup t 1).Iso H.coe := f.isoToSubgraphCoe
  have hiso_cyc : (directedCycle t).Iso H.coe :=
    (directedCycleBlowupOneIso t).trans hiso_blowup
  have : Fintype H.verts := Fintype.ofEquiv (Fin t × Fin 1) hiso_blowup.toEquiv
  have hcard : H.vertCard = t := by
    rw [Subgraph.vertCard_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ← Fintype.card_congr hiso_blowup.toEquiv, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_one]
  have hsemi : H.minSemidegree = 1 := by
    rw [← H.coe_minSemidegree, hiso_blowup.minSemidegree_eq, minSemidegree_directedCycleBlowup ht]
  exact ⟨H, hne, ⟨hiso_cyc⟩, ⟨hiso_blowup⟩, hcard, hsemi⟩

/-- Every finite nonempty loopless digraph `G` with `α * |V| ≤ G.minOutDegree` (`0 < α`) contains
a nonempty subdigraph `H : G.Subgraph` (a directed cycle) satisfying
`α / 2 < H.minSemidegree / H.vertCard`. -/
theorem exists_subgraph_minSemidegree_div_vertCard_gt_half {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : G.IsLoopless) {α : ℝ} (hα : 0 < α)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      α / 2 < (H.minSemidegree : ℝ) / (H.vertCard : ℝ) := by
  obtain ⟨t, ht2, ht_lt, ⟨C⟩⟩ :=
    G.exists_indexedCycle_lt_two_div_of_real_le_minOutDegree hG hα hdeg
  obtain ⟨H, hne, -, -, hcard, hsemi⟩ := exists_subgraph_of_indexedCycle (by omega : 1 ≤ t) C
  refine ⟨H, hne, ?_⟩
  rw [hcard, hsemi, Nat.cast_one]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_mul : (t : ℝ) * α < 2 := (lt_div_iff₀ hα).mp ht_lt
  rw [lt_div_iff₀ ht_pos]
  linarith

/-- Every finite nonempty loopless digraph `G` with `α * |V| ≤ G.minOutDegree` (`0 < α`) satisfies
`α / 2 < maxRelativeSemidegree G`. -/
theorem half_lt_maxRelativeSemidegree_of_minOutDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : G.IsLoopless) {α : ℝ} (hα : 0 < α)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) :
    α / 2 < maxRelativeSemidegree G := by
  obtain ⟨H, hne, hlt⟩ := exists_subgraph_minSemidegree_div_vertCard_gt_half G hG hα hdeg
  exact hlt.trans_le (le_maxRelativeSemidegree G hne)

/-- Assuming `Digraph.CaccettaHaggkvistConjectureAt |V| ⌈1 / α⌉`, every finite nonempty loopless
digraph `G` with `α * |V| ≤ G.minOutDegree` (`0 < α`) contains a nonempty subdigraph
`H : G.Subgraph` with `1 / ⌈1 / α⌉ ≤ H.minSemidegree / H.vertCard`. -/
theorem exists_subgraph_minSemidegree_div_vertCard_ge_of_caccettaHaggkvist {V : Type*} [Fintype V]
    [Nonempty V] (G : Digraph V) (hG : G.IsLoopless) {α : ℝ} (hα : 0 < α)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (hCH : CaccettaHaggkvistConjectureAt (Fintype.card V) (Nat.ceil (1 / α))) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      1 / (Nat.ceil (1 / α) : ℝ) ≤ (H.minSemidegree : ℝ) / (H.vertCard : ℝ) := by
  let ℓ : ℕ := Nat.ceil (1 / α)
  have hℓ1 : 1 ≤ ℓ := Nat.ceil_pos.mpr (one_div_pos.mpr hα)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
  have hratio : G.HasMinOutDegreeRatio ℓ := by
    intro v
    have hceil : 1 / α ≤ (ℓ : ℝ) := Nat.le_ceil (1 / α)
    have hmul1 : 1 ≤ (ℓ : ℝ) * α := (div_le_iff₀ hα).mp hceil
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hreal : (Fintype.card V : ℝ) ≤ ((ℓ * G.outDegree v : ℕ) : ℝ) := calc
      (Fintype.card V : ℝ) = 1 * (Fintype.card V : ℝ) := (one_mul _).symm
      _ ≤ ((ℓ : ℝ) * α) * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hmul1 hn_nonneg
      _ = (ℓ : ℝ) * (α * (Fintype.card V : ℝ)) := by ring
      _ ≤ (ℓ : ℝ) * (G.minOutDegree : ℝ) := mul_le_mul_of_nonneg_left hdeg hℓ_pos.le
      _ ≤ (ℓ : ℝ) * (G.outDegree v : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.minOutDegree_le v)) hℓ_pos.le
      _ = ((ℓ * G.outDegree v : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hreal
  obtain ⟨t, ht1, ht_le, ⟨C⟩⟩ :=
    (caccettaHaggkvistConjectureAt_iff_fintype.mp hCH) Fintype.card_pos hℓ1 V rfl G hG hratio
  obtain ⟨H, hne, -, -, hcard, hsemi⟩ := exists_subgraph_of_indexedCycle ht1 C
  refine ⟨H, hne, ?_⟩
  rw [hcard, hsemi, Nat.cast_one]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr ht1) (Nat.cast_le.mpr ht_le)

/-- Conditional Caccetta–Häggkvist lower bound `1 / ⌈1 / α⌉ ≤ maxRelativeSemidegree G`. -/
theorem one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvist {V : Type*} [Fintype V]
    [Nonempty V] (G : Digraph V) (hG : G.IsLoopless) {α : ℝ} (hα : 0 < α)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (hCH : CaccettaHaggkvistConjectureAt (Fintype.card V) (Nat.ceil (1 / α))) :
    1 / (Nat.ceil (1 / α) : ℝ) ≤ maxRelativeSemidegree G := by
  obtain ⟨H, hne, hge⟩ :=
    exists_subgraph_minSemidegree_div_vertCard_ge_of_caccettaHaggkvist G hG hα hdeg hCH
  exact hge.trans (le_maxRelativeSemidegree G hne)

/-- Global conditional Caccetta–Häggkvist corollary assuming `Digraph.CaccettaHaggkvistConjecture`.
-/
theorem one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvistConjecture {V : Type*} [Fintype V]
    [Nonempty V] (G : Digraph V) (hG : G.IsLoopless) {α : ℝ} (hα : 0 < α)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (hCH : CaccettaHaggkvistConjecture) :
    1 / (Nat.ceil (1 / α) : ℝ) ≤ maxRelativeSemidegree G :=
  one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvist G hG hα hdeg (hCH _ _)

end RelativeLowerBounds

/-! ### Section 4: Large Polylogarithmic Cycle-Blowup Subgraphs -/

section LargeRelativeSubgraph

/-- For `0 < α < 1` and `0 < ε < α`, there exist `c > 0` and `N₀ ≥ 2` such that every finite
loopless digraph `G` on `n ≥ N₀` vertices with `α * n ≤ G.minOutDegree` contains a nonempty
subdigraph `H' : G.Subgraph` isomorphic to `directedCycleBlowup ℓ b` (`2 ≤ ℓ < 2 / (α - ε)`,
`b ≥ 1`) with `H'.vertCard = ℓ * b`, `H'.minSemidegree = b`,
`c * (Real.log n) ^ (1 / (ℓ - 1)) ≤ b` (hence `c * (Real.log n) ^ (1 / (ℓ - 1)) ≤ H'.vertCard`),
and `(α - ε) / 2 < H'.minSemidegree / H'.vertCard`. -/
theorem exists_large_directedCycleBlowup_subgraph_of_minOutDegree.{u}
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hεα : ε < α) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] (G : Digraph V),
        G.IsLoopless → N₀ ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ) →
        ∃ (ℓ b : ℕ) (H' : G.Subgraph),
          2 ≤ ℓ ∧ (ℓ : ℝ) < 2 / (α - ε) ∧ 1 ≤ b ∧
          H'.verts.Nonempty ∧
          Nonempty ((directedCycleBlowup ℓ b).Iso H'.coe) ∧
          H'.vertCard = ℓ * b ∧
          H'.minSemidegree = b ∧
          c * (Real.log (Fintype.card V : ℝ)) ^ (1 / ((ℓ : ℝ) - 1)) ≤ (b : ℝ) ∧
          c * (Real.log (Fintype.card V : ℝ)) ^ (1 / ((ℓ : ℝ) - 1)) ≤ (H'.vertCard : ℝ) ∧
          (α - ε) / 2 < (H'.minSemidegree : ℝ) / (H'.vertCard : ℝ) := by
  obtain ⟨c, hc0, N₀, hN₀2, hmain⟩ :=
    exists_copy_directedCycleBlowup_polylog_of_minOutDegree.{u} hα0 hα1 hε0 hεα
  refine ⟨c, hc0, N₀, hN₀2, fun {V} _ G hG hV hdeg ↦ ?_⟩
  obtain ⟨ℓ, b, hℓ2, hℓ_lt, hb1, hblog, ⟨f⟩⟩ := hmain G hG hV hdeg
  let H' : G.Subgraph := f.toSubgraph
  have hH'ne : H'.verts.Nonempty := ⟨f (⟨0, by omega⟩, ⟨0, hb1⟩), Set.mem_range_self _⟩
  have hiso : (directedCycleBlowup ℓ b).Iso H'.coe := f.isoToSubgraphCoe
  have : Fintype H'.verts := Fintype.ofEquiv (Fin ℓ × Fin b) hiso.toEquiv
  have hcard : H'.vertCard = ℓ * b := by
    rw [Subgraph.vertCard_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ← Fintype.card_congr hiso.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hsemi : H'.minSemidegree = b := by
    rw [← H'.coe_minSemidegree, hiso.minSemidegree_eq,
      minSemidegree_directedCycleBlowup (by omega : 1 ≤ ℓ)]
  have hcard_ge_b : (b : ℝ) ≤ (H'.vertCard : ℝ) := by
    rw [hcard]
    exact_mod_cast Nat.le_mul_of_pos_left b (by omega : 0 < ℓ)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hratio : (α - ε) / 2 < (H'.minSemidegree : ℝ) / (H'.vertCard : ℝ) := by
    rw [hsemi, hcard, Nat.cast_mul, mul_comm (ℓ : ℝ) (b : ℝ), ← div_div, div_self hb_pos.ne']
    have hmul : (ℓ : ℝ) * (α - ε) < 2 := (lt_div_iff₀ (sub_pos.mpr hεα)).mp hℓ_lt
    rw [lt_div_iff₀ hℓ_pos]
    linarith
  exact ⟨ℓ, b, H', hℓ2, hℓ_lt, hb1, hH'ne, ⟨hiso⟩, hcard, hsemi, hblog,
    hblog.trans hcard_ge_b, hratio⟩

end LargeRelativeSubgraph

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma maxRelativeSemidegree_cycTournamentFinThree :
    maxRelativeSemidegree cycTournamentFinThree = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · rw [maxRelativeSemidegree_le_iff]
    intro H hHne
    have hlt := H.minSemidegree_lt_vertCard_of_amb_isLoopless hHne (Set.toFinite _)
      isTournament_cycTournamentFinThree.isOriented.isLoopless
    have hcard_le : H.vertCard ≤ 3 := by
      have h1 : H.vertCard ≤ (Set.univ : Set (Fin 3)).ncard := by
        rw [Subgraph.vertCard_def]
        exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    have hcard_pos : 0 < H.vertCard := (H.vertCard_pos_iff (Set.toFinite _)).mpr hHne
    by_cases h3 : H.vertCard = 3
    · have hsemi_le1 : H.minSemidegree ≤ 1 := by
        obtain ⟨v, hv⟩ := hHne
        have hout_amb : cycTournamentFinThree.outDegree v = 1 := by
          rw [cycTournamentFinThree.outDegree_eq_card_filter v]
          fin_cases v <;> decide
        exact (H.minSemidegree_le_outDegree hv).trans ((H.outDegree_le_amb v).trans_eq hout_amb)
      rw [h3]
      have : (H.minSemidegree : ℝ) ≤ 1 := by exact_mod_cast hsemi_le1
      linarith
    · have hcard_le2 : H.vertCard ≤ 2 := by omega
      have hsemi0 : H.minSemidegree = 0 := by
        by_contra hne0
        have hpos : 1 ≤ H.minSemidegree := Nat.pos_of_ne_zero hne0
        have hcard2 : H.vertCard = 2 := by omega
        let _ : Fintype H.verts := Set.Finite.fintype (Set.toFinite _)
        let _ : Nonempty H.verts := hHne.to_subtype
        have hcard_eq : Fintype.card H.verts = 2 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Subgraph.vertCard_def]
          exact hcard2
        obtain ⟨u⟩ := hHne.to_subtype
        have h2 : H.coe.IsOriented := H.isOriented isTournament_cycTournamentFinThree.isOriented
        have hout_pos : 1 ≤ H.coe.outDegree u := by
          rw [H.coe_outDegree]; exact hpos.trans (H.minSemidegree_le_outDegree u.2)
        have hin_pos : 1 ≤ H.coe.inDegree u := by
          rw [H.coe_inDegree]; exact hpos.trans (H.minSemidegree_le_inDegree u.2)
        obtain ⟨w₁, hw₁⟩ := (Set.ncard_pos (Set.toFinite (H.coe.outNeighborSet u))).mp
          (by rw [← H.coe.outDegree_def u]; omega)
        obtain ⟨w₂, hw₂⟩ := (Set.ncard_pos (Set.toFinite (H.coe.inNeighborSet u))).mp
          (by rw [← H.coe.inDegree_def u]; omega)
        have hw₁_adj : H.coe.Adj u w₁ := hw₁
        have hw₂_adj : H.coe.Adj w₂ u := hw₂
        have h1ne : w₁ ≠ u := (h2.isLoopless.ne_of_adj hw₁_adj).symm
        have h2ne : w₂ ≠ u := h2.isLoopless.ne_of_adj hw₂_adj
        have hw₁₂ : w₁ = w₂ := by
          by_contra hne12
          have hinj : Function.Injective (fun x : Fin 3 ↦ ![u, w₁, w₂] x) := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
          have hle := Fintype.card_le_of_injective _ hinj
          rw [Fintype.card_fin, hcard_eq] at hle
          omega
        exact h2 hw₁_adj (hw₁₂ ▸ hw₂_adj)
      rw [hsemi0]; simp
  · have htop := le_maxRelativeSemidegree cycTournamentFinThree (H := ⊤) Set.univ_nonempty
    have hout : ∀ v : Fin 3, cycTournamentFinThree.outDegree v = 1 := fun v ↦ by
      rw [cycTournamentFinThree.outDegree_eq_card_filter v]; fin_cases v <;> decide
    have hin : ∀ v : Fin 3, cycTournamentFinThree.inDegree v = 1 := fun v ↦ by
      rw [cycTournamentFinThree.inDegree_eq_card_filter v]; fin_cases v <;> decide
    have hsemi_top : cycTournamentFinThree.minSemidegree = 1 := by
      have hmo : cycTournamentFinThree.minOutDegree = 1 :=
        le_antisymm ((cycTournamentFinThree.minOutDegree_le 0).trans_eq (hout 0))
          (le_minOutDegree_iff.mpr fun v ↦ (hout v).ge)
      have hmi : cycTournamentFinThree.minInDegree = 1 :=
        le_antisymm ((cycTournamentFinThree.minInDegree_le 0).trans_eq (hin 0))
          (le_minInDegree_iff.mpr fun v ↦ (hin v).ge)
      rw [minSemidegree_def, hmo, hmi, min_self]
    rw [Subgraph.top_minSemidegree, hsemi_top, Subgraph.vertCard_top, Fintype.card_fin] at htop
    simpa using htop

/-- Non-vacuity and sharpness witnesses for `maxRelativeSemidegree`:
1. `directedCycleBlowup 3 2` (`Fin 3 × Fin 2`, `6` vertices, `α = 1 / 3`) is loopless and oriented
   with `(1 / 3) * |V| ≤ minOutDegree`, `maxRelativeSemidegree = 1 / 3`, and
   `1 / 6 < maxRelativeSemidegree`.
2. `cycTournamentFinThree` (`Fin 3`) is loopless and oriented with `(1 / 3) * 3 ≤ minOutDegree` and
   `maxRelativeSemidegree = 1 / 3`.
3. `(⊥ : Digraph (Fin 3))` is loopless with `minOutDegree = 0` and `maxRelativeSemidegree = 0`,
   showing positivity of `minOutDegree` (`α > 0`) is essential. -/
theorem normalizedSemidegree_witness :
    (let G6 := directedCycleBlowup 3 2;
      G6.IsLoopless ∧ G6.IsOriented ∧ G6.minOutDegree = 2 ∧
      (1 / 3 : ℝ) * (Fintype.card (Fin 3 × Fin 2) : ℝ) ≤ (G6.minOutDegree : ℝ) ∧
      maxRelativeSemidegree G6 = 1 / 3 ∧
      (1 / 3 : ℝ) / 2 < maxRelativeSemidegree G6) ∧
    (cycTournamentFinThree.IsLoopless ∧ cycTournamentFinThree.IsOriented ∧
      cycTournamentFinThree.minOutDegree = 1 ∧
      (1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ) ≤ (cycTournamentFinThree.minOutDegree : ℝ) ∧
      maxRelativeSemidegree cycTournamentFinThree = 1 / 3) ∧
    ((⊥ : Digraph (Fin 3)).IsLoopless ∧ (⊥ : Digraph (Fin 3)).minOutDegree = 0 ∧
      ¬ ((1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ) ≤ ((⊥ : Digraph (Fin 3)).minOutDegree : ℝ)) ∧
      maxRelativeSemidegree (⊥ : Digraph (Fin 3)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hmin : (directedCycleBlowup 3 2).minOutDegree = 2 :=
      minOutDegree_directedCycleBlowup (by decide)
    have hdeg : (1 / 3 : ℝ) * (Fintype.card (Fin 3 × Fin 2) : ℝ) ≤
        ((directedCycleBlowup 3 2).minOutDegree : ℝ) := by
      rw [hmin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num
    have hμ : maxRelativeSemidegree (directedCycleBlowup 3 2) = 1 / 3 := by
      simpa using
        maxRelativeSemidegree_directedCycleBlowup (ℓ := 3) (b := 2) (by decide) (by decide)
    exact ⟨isLoopless_directedCycleBlowup (by decide),
      isOriented_directedCycleBlowup (by decide), hmin, hdeg, hμ, by rw [hμ]; norm_num⟩
  · have hout : ∀ v : Fin 3, cycTournamentFinThree.outDegree v = 1 := fun v ↦ by
      rw [cycTournamentFinThree.outDegree_eq_card_filter v]; fin_cases v <;> decide
    have hmin : cycTournamentFinThree.minOutDegree = 1 :=
      le_antisymm ((cycTournamentFinThree.minOutDegree_le 0).trans_eq (hout 0))
        (le_minOutDegree_iff.mpr fun v ↦ (hout v).ge)
    have hdeg : (1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ) ≤
        (cycTournamentFinThree.minOutDegree : ℝ) := by
      rw [hmin, Fintype.card_fin]; norm_num
    exact ⟨isTournament_cycTournamentFinThree.isOriented.isLoopless,
      isTournament_cycTournamentFinThree.isOriented, hmin, hdeg,
      maxRelativeSemidegree_cycTournamentFinThree⟩
  · have hμ0 : maxRelativeSemidegree (⊥ : Digraph (Fin 3)) = 0 := by
      refine le_antisymm ?_ (maxRelativeSemidegree_nonneg (⊥ : Digraph (Fin 3)))
      rw [maxRelativeSemidegree_le_iff]
      intro H hHne
      obtain ⟨v, hv⟩ := hHne
      have hout0 : H.outDegree v = 0 := by
        rw [Subgraph.outDegree_def, Set.ncard_eq_zero (Set.toFinite _),
          Set.eq_empty_iff_forall_notMem]
        intro w hw
        exact H.adj_sub hw
      have hsemi0 : H.minSemidegree = 0 :=
        Nat.eq_zero_of_le_zero ((H.minSemidegree_le_outDegree hv).trans_eq hout0)
      rw [hsemi0]; simp
    refine ⟨isLoopless_bot, minOutDegree_bot, ?_, hμ0⟩
    rw [minOutDegree_bot, Fintype.card_fin]; norm_num

end Witnesses

end Papers.arxiv_2408_06015
