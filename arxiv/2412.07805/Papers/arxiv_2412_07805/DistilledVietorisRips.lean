module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

public import Papers.arxiv_2412_07805.ApparentPairMatching

/-!
# Section 3 (Part II): The Distilled Vietoris-Rips Complex and Persistent Homology Isomorphism

This module formalizes Definitions 3.5–3.6, Lemmas 3.7–3.8, and Theorem 3.9
(`arxiv_copy.tex` lines 798–898):
- Definition 3.5 (`distilledSeedSet`, `distilledVietorisRipsComplex`),
- Definition 3.6 (`distilledVietorisRipsFiltration`),
- Lemma 3.7 (`reducedMatching_mem_distilled`, `reducedMatching_respectsDistilledFiltration`),
- Lemma 3.8 (`critHomology_distilled_eq_reduced`),
- Theorem 3.9 (`distilled_reduced_persistentHomology_iso`,
  and `distilled_standard_persistentHomology_iso`).
-/

public section

namespace Papers.arxiv_2412_07805

open Finset

/-- **Definition 3.5 seed set `A`** (`\label{deg-q-distilled-vietoris-rips-complex-at-scale-r}`,
`arxiv_copy.tex` lines 800–803):
`A := ⋃_{σ ∈ R_{q+1}(μ_q)} reach(σ)` inside `ℛ_∞^q(X)`. -/
noncomputable def distilledSeedSet {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) : Finset (Simplex X (q + 1)) :=
  (criticalSimplicesQ (reducedVRTop q L) (reducedMatching ψ q L hL) (q + 1)).biUnion fun σ =>
    morseReach (reducedVRTop q L) (reducedMatching ψ q L hL) (q + 1) σ

@[simp]
theorem mem_distilledSeedSet_iff {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) {ν : Simplex X (q + 1)} :
    ν ∈ distilledSeedSet ψ q L hL ↔
      ∃ σ ∈ criticalSimplicesQ (reducedVRTop q L) (reducedMatching ψ q L hL) (q + 1),
        ν ∈ morseReach (reducedVRTop q L) (reducedMatching ψ q L hL) (q + 1) σ :=
  Finset.mem_biUnion

/-- **Definition 3.5** (`Degree-q distilled Vietoris-Rips complex at scale r`, `arxiv_copy.tex`
lines 798–810):
Consists of all `(q + 1)`-simplices `ν ∈ A` with `diam(ν) ≤ r` together with all nonempty faces
`η ⊆ ν` (`ν ∈ A`) satisfying `diam(η) ≤ r`. -/
@[expose] def distilledVietorisRipsComplex {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) (r : ℝ) :
    PreAbstractSimplicialComplex X where
  faces :=
    {η : Finset X |
      η.Nonempty ∧ simplexDiam η ≤ r ∧ ∃ ν ∈ distilledSeedSet ψ q L hL, η ⊆ ν.1}
  isRelLowerSet_faces := fun {_} ⟨hne, hdiam, ν, hνA, hsub⟩ =>
    ⟨hne, fun _ h₁ h₂ => ⟨h₂, le_trans (simplexDiam_mono h₁) hdiam, ν, hνA, Subset.trans h₁ hsub⟩⟩

/-- Shorthand `𝒟_r^q(X)` using the canonical lune function `luneFunction ψ q`. -/
@[expose] noncomputable def canonicalDistilledVRComplex (X : Type*) [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (r : ℝ) :
    PreAbstractSimplicialComplex X :=
  distilledVietorisRipsComplex ψ q (luneFunction ψ q) (luneFunction_isLuneFunction ψ q) r

/-- Global (top-scale) Distilled Vietoris-Rips complex `𝒟_∞^q(X)`. -/
@[expose] noncomputable def distilledTop {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) : PreAbstractSimplicialComplex X :=
  distilledVietorisRipsComplex ψ q L hL (simplexDiam (Finset.univ : Finset X))

theorem distilledVietorisRipsComplex_le_reducedVR {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (r : ℝ) :
    distilledVietorisRipsComplex ψ q L hL r ≤ reducedVietorisRipsComplex q L r := by
  rintro η ⟨hne, hdiam, ν, hνA, hsub⟩
  obtain ⟨_, _, hν_reach⟩ := (mem_distilledSeedSet_iff ψ q L hL).mp hνA
  have hν_top : ν.1 ∈ reducedVRTop q L := (mem_morseReach_iff.mp hν_reach).1
  rcases eq_or_ne η ν.1 with rfl | hne_ην
  · rcases hν_top.2.2 with hle | ⟨σ, _, x, hxL, hν_eq⟩
    · exact ⟨hne, hdiam, Or.inl hle⟩
    · have hσ_le : simplexDiam σ.1 ≤ r :=
        le_trans (simplexDiam_mono (hν_eq ▸ Finset.subset_insert x σ.1)) hdiam
      exact ⟨hne, hdiam, Or.inr ⟨σ, hσ_le, x, hxL, hν_eq⟩⟩
  · have hlt : η.card < ν.1.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_ην⟩)
    rw [ν.2] at hlt
    exact ⟨hne, hdiam, Or.inl (by omega)⟩

theorem distilledVietorisRipsComplex_mono {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    distilledVietorisRipsComplex ψ q L hL r₁ ≤ distilledVietorisRipsComplex ψ q L hL r₂ :=
  fun _ ⟨hne, hdiam, hA⟩ => ⟨hne, le_trans hdiam hr, hA⟩

/-- **Definition 3.6** (`Distilled Vietoris-Rips filtration`, `arxiv_copy.tex` lines 815–817):
The scale-indexed filtration `𝒟_•^q(X)`. -/
abbrev distilledVietorisRipsFiltration {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X)
    (hL : IsLuneFunction ψ q L) :
    ℝ → PreAbstractSimplicialComplex X :=
  distilledVietorisRipsComplex ψ q L hL

theorem distilledVietorisRipsFiltration_isFiltration {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) :
    IsFiltration (distilledVietorisRipsFiltration ψ q L hL) :=
  fun _ _ hr => distilledVietorisRipsComplex_mono ψ q L hL hr

/-- **Lemma 3.7** (`\label{matching-is-in-simplicial-complex}`, `arxiv_copy.tex` lines 821–828):
For `q ≥ 1` and any scale `r`, if `α ∈ 𝒟_r^q(X)` is a `q`-simplex such that `μ_q(α)` is defined,
then `μ_q(α) ∈ 𝒟_r^q(X)`. -/
theorem reducedMatching_mem_distilled {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) {r : ℝ}
    {α : Finset X} (hα_D : α ∈ distilledVietorisRipsComplex ψ q L hL r)
    (hα_card : α.card = q + 1) (hα_m : α ∈ (reducedMatching ψ q L hL).matched) :
    (reducedMatching ψ q L hL).pair α ∈ distilledVietorisRipsComplex ψ q L hL r := by
  let μ := reducedMatching ψ q L hL
  obtain ⟨_, hα_diam, ν, hνA, hα_sub_ν⟩ := hα_D
  obtain ⟨σ₀, hσ₀_crit, hν_reach⟩ := (mem_distilledSeedSet_iff ψ q L hL).mp hνA
  obtain ⟨hν_top, hpath⟩ := mem_morseReach_iff.mp hν_reach
  have hcov_up : SimplicialCovers α (μ.pair α) := by
    rcases μ.pair_covers hα_m with hdown | hup
    · exact hdown
    · exfalso
      have hup_mem : α ∈ mUp μ := mem_mUp_iff.mpr ⟨hα_m, hup⟩
      obtain ⟨σ, hne, hα_eq⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup_mem
      have hx_not : earliestPoint ψ (L σ) hne ∉ σ.1 :=
        notMem_of_mem_lune ψ (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))
      rw [hα_eq, Finset.card_insert_of_notMem hx_not, σ.2] at hα_card
      omega
  let β : Simplex X (q + 1) := ⟨μ.pair α, by rw [hcov_up.2, hα_card]⟩
  have hβ_in_A : β ∈ distilledSeedSet ψ q L hL := by
    rw [mem_distilledSeedSet_iff]
    refine ⟨σ₀, hσ₀_crit, ?_⟩
    by_cases hνβ : ν = β
    · rwa [← hνβ]
    · have hedge : MorseEdge (reducedVRTop q L) μ (q + 1) ν β := by
        refine ⟨hν_top, μ.matched_mem (μ.pair_mem hα_m), μ.pair_mem hα_m, hνβ, ?_⟩
        change SimplicialCovers (μ.pair (μ.pair α)) ν.1
        rw [μ.pair_involutive hα_m]
        exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hα_sub_ν, fun heq => by
          have hc := congrArg Finset.card heq
          rw [hα_card, ν.2] at hc
          omega⟩, by rw [ν.2, hα_card]⟩
      exact mem_morseReach_iff.mpr
        ⟨μ.matched_mem (μ.pair_mem hα_m), hpath.tail hedge⟩
  have hdiam_p : simplexDiam (μ.pair α) ≤ r := by
    rw [reducedMatching_diam_eq ψ hq L hL hα_m]
    exact hα_diam
  exact ⟨β.nonempty, hdiam_p, β, hβ_in_A, Subset.rfl⟩

/-- Consequence of **Lemma 3.7**: `reducedMatching` respects `distilledVietorisRipsFiltration` in
all dimensions for `q ≥ 1`. -/
theorem reducedMatching_respectsDistilledFiltration {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) :
    RespectsFiltration (distilledVietorisRipsFiltration ψ q L hL) (reducedMatching ψ q L hL) := by
  let μ := reducedMatching ψ q L hL
  refine ⟨fun r => le_trans (distilledVietorisRipsComplex_le_reducedVR ψ q L hL r)
      (reducedVR_le_reducedVRTop q L r), fun r τ hm => ?_⟩
  have hcheck :
      ∀ {s : Finset X}, s ∈ μ.matched → s ∈ distilledVietorisRipsComplex ψ q L hL r →
        μ.pair s ∈ distilledVietorisRipsComplex ψ q L hL r := by
    intro s hms hsD
    rcases μ.pair_covers hms with hdown | hup
    · have hup_p : μ.pair s ∈ mUp μ := by
        rw [mem_mUp_iff]
        refine ⟨μ.pair_mem hms, ?_⟩
        rw [μ.pair_involutive hms]
        exact hdown
      obtain ⟨σ, hne, hp_eq⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup_p
      have hx_not : earliestPoint ψ (L σ) hne ∉ σ.1 :=
        notMem_of_mem_lune ψ (hL.subset_lune σ (earliestPoint_mem ψ (L σ) hne))
      have hs_card : s.card = q + 1 := by
        have hc := hdown.2
        rw [hp_eq, Finset.card_insert_of_notMem hx_not, σ.2] at hc
        omega
      exact reducedMatching_mem_distilled ψ hq L hL hsD hs_card hms
    · exact ((distilledVietorisRipsComplex ψ q L hL r).isRelLowerSet_faces hsD).2 hup.1.subset
        ((reducedVRTop q L).isRelLowerSet_faces (μ.matched_mem (μ.pair_mem hms))).1
  exact ⟨hcheck hm, fun hp => by
    have h2 := hcheck (μ.pair_mem hm) hp
    rwa [μ.pair_involutive hm] at h2⟩

/-- Equality of `Crit_{q+1}` between `𝒟_r^q(X)` and `ℛ_r^q(X)` (`arxiv_copy.tex` line 844). -/
theorem filteredCritChain_succ_distilled_eq {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (r : ℝ) :
    filteredCritChain (distilledVietorisRipsFiltration ψ q L hL)
        (reducedMatching ψ q L hL) (reducedMatching_isAcyclic ψ q L hL)
        (reducedMatching_respectsDistilledFiltration ψ hq L hL) r (q + 1) =
      filteredCritChain (reducedVietorisRipsFiltration q L)
        (reducedMatching ψ q L hL) (reducedMatching_isAcyclic ψ q L hL)
        (reducedMatching_respectsFiltration ψ hq L hL) r (q + 1) := by
  let μ := reducedMatching ψ q L hL
  let hμ := reducedMatching_isAcyclic ψ q L hL
  let hrespD := reducedMatching_respectsDistilledFiltration ψ hq L hL
  let hrespR := reducedMatching_respectsFiltration ψ hq L hL
  have hcrit_eq :
      criticalSimplicesQ (distilledVietorisRipsFiltration ψ q L hL r)
          (restrictMatching μ hrespD r) (q + 1) =
        criticalSimplicesQ (reducedVietorisRipsFiltration q L r)
          (restrictMatching μ hrespR r) (q + 1) := by
    ext σ
    simp only [mem_criticalSimplicesQ_iff, mem_restrictMatching_matched_iff]
    constructor
    · rintro ⟨hD, hnmD⟩
      refine ⟨distilledVietorisRipsComplex_le_reducedVR ψ q L hL r hD, fun ⟨hm, _⟩ => ?_⟩
      exact hnmD ⟨hm, hD⟩
    · rintro ⟨hR, hnmR⟩
      have hnm_top : σ.1 ∉ μ.matched := fun hm => hnmR ⟨hm, hR⟩
      have hσ_crit_top : σ ∈ criticalSimplicesQ (reducedVRTop q L) μ (q + 1) :=
        mem_criticalSimplicesQ_iff.mpr ⟨reducedVR_le_reducedVRTop q L r hR, hnm_top⟩
      have hσ_in_A : σ ∈ distilledSeedSet ψ q L hL :=
        (mem_distilledSeedSet_iff ψ q L hL).mpr
          ⟨σ, hσ_crit_top, self_mem_morseReach μ (reducedVR_le_reducedVRTop q L r hR)⟩
      have hσ_D : σ.1 ∈ distilledVietorisRipsComplex ψ q L hL r :=
        ⟨σ.nonempty, hR.2.1, σ, hσ_in_A, Subset.rfl⟩
      exact ⟨hσ_D, fun ⟨hm, _⟩ => hnm_top hm⟩
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσD, rfl⟩
    have hσR : σ ∈ criticalSimplicesQ (reducedVietorisRipsFiltration q L r)
        (restrictMatching μ hrespR r) (q + 1) := hcrit_eq ▸ hσD
    have hmemD := (mem_criticalSimplicesQ_iff.mp hσD).1
    have hmemR := (mem_criticalSimplicesQ_iff.mp hσR).1
    rw [closureMap_restrict_eq hμ hrespD r hmemD,
      ← closureMap_restrict_eq hμ hrespR r hmemR]
    exact Submodule.subset_span ⟨σ, hσR, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσR, rfl⟩
    have hσD : σ ∈ criticalSimplicesQ (distilledVietorisRipsFiltration ψ q L hL r)
        (restrictMatching μ hrespD r) (q + 1) := hcrit_eq.symm ▸ hσR
    have hmemD := (mem_criticalSimplicesQ_iff.mp hσD).1
    have hmemR := (mem_criticalSimplicesQ_iff.mp hσR).1
    rw [closureMap_restrict_eq hμ hrespR r hmemR,
      ← closureMap_restrict_eq hμ hrespD r hmemD]
    exact Submodule.subset_span ⟨σ, hσD, rfl⟩

/-- Equality of `B_q(Crit_*)` between `𝒟_r^q(X)` and `ℛ_r^q(X)` (`arxiv_copy.tex` line 844). -/
theorem critBoundaries_distilled_eq_reduced {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (r : ℝ) :
    critBoundaries (distilledVietorisRipsFiltration ψ q L hL r)
        (restrictMatching (reducedMatching ψ q L hL)
          (reducedMatching_respectsDistilledFiltration ψ hq L hL) r)
        (restrictMatching_isAcyclic (reducedMatching_isAcyclic ψ q L hL)
          (reducedMatching_respectsDistilledFiltration ψ hq L hL) r) q =
      critBoundaries (reducedVietorisRipsFiltration q L r)
        (restrictMatching (reducedMatching ψ q L hL)
          (reducedMatching_respectsFiltration ψ hq L hL) r)
        (restrictMatching_isAcyclic (reducedMatching_isAcyclic ψ q L hL)
          (reducedMatching_respectsFiltration ψ hq L hL) r) q := by
  rw [critBoundaries_def, critBoundaries_def]
  change (filteredCritChain (distilledVietorisRipsFiltration ψ q L hL)
        (reducedMatching ψ q L hL) (reducedMatching_isAcyclic ψ q L hL)
        (reducedMatching_respectsDistilledFiltration ψ hq L hL) r (q + 1)).map
      (boundarySucc X q) =
    (filteredCritChain (reducedVietorisRipsFiltration q L)
        (reducedMatching ψ q L hL) (reducedMatching_isAcyclic ψ q L hL)
        (reducedMatching_respectsFiltration ψ hq L hL) r (q + 1)).map
      (boundarySucc X q)
  rw [filteredCritChain_succ_distilled_eq ψ hq L hL r]

/-- In degree `q`, `M_q^↑(μ_q) = ∅`, so `φ_q(γ) = ⟨γ⟩` on `ℛ_∞^q(X)`. -/
theorem closureMap_reducedMatching_q_eq_self {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (γ : Simplex X q) :
    closureMap (reducedVRTop q L) (reducedMatching ψ q L hL)
        (reducedMatching_isAcyclic ψ q L hL) q γ = simplexChain γ := by
  ext τ
  have hnot_up : τ ∉ mUpQ (reducedVRTop q L) (reducedMatching ψ q L hL) q := by
    rw [reducedMatching_mUpQ_eq_empty_of_ne ψ q L hL (Nat.ne_of_lt (Nat.lt_succ_self q))]
    exact Finset.notMem_empty τ
  rw [closureMap_apply_of_notMem_mUpQ _ γ τ hnot_up, simplexChain_def, Finsupp.single_apply]

/-- Equality of `Z_q(Crit_*)` between `𝒟_r^q(X)` and `ℛ_r^q(X)` (`arxiv_copy.tex` line 844). -/
theorem critCycles_distilled_eq_reduced {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (r : ℝ) :
    critCycles (distilledVietorisRipsFiltration ψ q L hL r)
        (restrictMatching (reducedMatching ψ q L hL)
          (reducedMatching_respectsDistilledFiltration ψ hq L hL) r)
        (restrictMatching_isAcyclic (reducedMatching_isAcyclic ψ q L hL)
          (reducedMatching_respectsDistilledFiltration ψ hq L hL) r) q =
      critCycles (reducedVietorisRipsFiltration q L r)
        (restrictMatching (reducedMatching ψ q L hL)
          (reducedMatching_respectsFiltration ψ hq L hL) r)
        (restrictMatching_isAcyclic (reducedMatching_isAcyclic ψ q L hL)
          (reducedMatching_respectsFiltration ψ hq L hL) r) q := by
  let μ := reducedMatching ψ q L hL
  let hμ := reducedMatching_isAcyclic ψ q L hL
  let hrespD := reducedMatching_respectsDistilledFiltration ψ hq L hL
  let hrespR := reducedMatching_respectsFiltration ψ hq L hL
  apply le_antisymm
  · refine inf_le_inf_right _ (Submodule.span_le.mpr ?_)
    rintro _ ⟨γ, hγD, rfl⟩
    obtain ⟨hmemD, hnmD⟩ := mem_criticalSimplicesQ_iff.mp hγD
    have hmemR : γ.1 ∈ reducedVietorisRipsFiltration q L r :=
      distilledVietorisRipsComplex_le_reducedVR ψ q L hL r hmemD
    have hγR : γ ∈ criticalSimplicesQ (reducedVietorisRipsFiltration q L r)
        (restrictMatching μ hrespR r) q := by
      rw [mem_criticalSimplicesQ_iff]
      refine ⟨hmemR, fun hmR => hnmD ?_⟩
      exact (mem_restrictMatching_matched_iff μ hrespD r).mpr
        ⟨((mem_restrictMatching_matched_iff μ hrespR r).mp hmR).1, hmemD⟩
    rw [closureMap_restrict_eq hμ hrespD r hmemD,
      ← closureMap_restrict_eq hμ hrespR r hmemR]
    exact Submodule.subset_span ⟨γ, hγR, rfl⟩
  · rintro γ ⟨hγ_critR, hγ_ker⟩
    let t : ℝ := max (simplexDiam (Finset.univ : Finset X)) r
    have hrt : r ≤ t := le_max_right _ _
    have htop_t : vietorisRipsComplex X t = ⊤ :=
      vietorisRipsComplex_eq_top_of_diam_univ_le (le_max_left _ _)
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hγ_cyc_Rt : γ ∈ cycles (reducedVietorisRipsComplex (n + 1) L t) (n + 1) := by
      have hγ_chain_Rr : γ ∈ chainGroup (reducedVietorisRipsFiltration (n + 1) L r) (n + 1) :=
        critChain_le_chainGroup _ (n + 1) hγ_critR
      exact ⟨chainGroup_mono (reducedVietorisRipsComplex_mono (n + 1) L hrt) (n + 1) hγ_chain_Rr,
        hγ_ker⟩
    have hγ_bd_Rt : γ ∈ boundaries (reducedVietorisRipsComplex (n + 1) L t) (n + 1) := by
      rw [boundaries_reducedVR_eq hq hL t, htop_t, ← cycles_top_eq_boundaries_top n,
        ← htop_t, ← cycles_reducedVR_eq (n + 1) L t]
      exact hγ_cyc_Rt
    have hγ_crit_Rt :
        γ ∈ critChain (reducedVietorisRipsFiltration (n + 1) L t)
          (restrictMatching μ hrespR t) (restrictMatching_isAcyclic hμ hrespR t) (n + 1) :=
      filteredCritChain_mono (reducedVietorisRipsFiltration_isFiltration (n + 1) L)
        hμ hrespR hrt (n + 1) hγ_critR
    have hγ_critCyc :
        γ ∈ critCycles (reducedVietorisRipsFiltration (n + 1) L t)
          (restrictMatching μ hrespR t) (restrictMatching_isAcyclic hμ hrespR t) (n + 1) :=
      ⟨hγ_crit_Rt, hγ_ker⟩
    let hiso := critHomologyIsoHomology (reducedVietorisRipsFiltration (n + 1) L t)
      (restrictMatching μ hrespR t) (restrictMatching_isAcyclic hμ hrespR t) (n + 1)
    have hmk_zero :
        hiso (Submodule.Quotient.mk ⟨γ, hγ_critCyc⟩) = 0 := by
      have happ :
          hiso (Submodule.Quotient.mk ⟨γ, hγ_critCyc⟩) =
            homologyMk γ ⟨critChain_le_chainGroup _ _ hγ_crit_Rt, hγ_ker⟩ := rfl
      rw [happ]
      exact (homologyMk_eq_zero_iff γ _).mpr hγ_bd_Rt
    have hquot_zero :
        (Submodule.Quotient.mk ⟨γ, hγ_critCyc⟩ :
          critHomology (reducedVietorisRipsFiltration (n + 1) L t)
            (restrictMatching μ hrespR t) (restrictMatching_isAcyclic hμ hrespR t) (n + 1)) = 0 :=
      hiso.injective (hmk_zero.trans (map_zero hiso).symm)
    have hγ_critBd_Rt :
        γ ∈ critBoundaries (reducedVietorisRipsFiltration (n + 1) L t)
          (restrictMatching μ hrespR t) (restrictMatching_isAcyclic hμ hrespR t) (n + 1) := by
      rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hquot_zero
    rw [← critBoundaries_distilled_eq_reduced ψ hq L hL t] at hγ_critBd_Rt
    have hγ_chain_Dt :
        γ ∈ chainGroup (distilledVietorisRipsFiltration ψ (n + 1) L hL t) (n + 1) := by
      obtain ⟨d, hd, rfl⟩ := hγ_critBd_Rt
      exact boundarySucc_mem_chainGroup (critChain_le_chainGroup _ _ hd)
    refine ⟨?_, hγ_ker⟩
    obtain ⟨f, hf_sum⟩ :=
      exists_finset_linear_comb_of_mem_span_image
        (criticalSimplicesQ (reducedVietorisRipsFiltration (n + 1) L r)
          (restrictMatching μ hrespR r) (n + 1))
        (closureMap (reducedVietorisRipsFiltration (n + 1) L r)
          (restrictMatching μ hrespR r) (restrictMatching_isAcyclic hμ hrespR r) (n + 1))
        hγ_critR
    have hγ_sum :
        γ = ∑ s ∈ criticalSimplicesQ (reducedVietorisRipsFiltration (n + 1) L r)
              (restrictMatching μ hrespR r) (n + 1), f s • simplexChain s := by
      rw [← hf_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [closureMap_restrict_eq hμ hrespR r (mem_criticalSimplicesQ_iff.mp hs).1,
        closureMap_reducedMatching_q_eq_self ψ (n + 1) L hL s]
    rw [hγ_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rcases zmod2_eq_zero_or_one (f s) with hf0 | hf1
    · rw [hf0, zero_smul]
      exact Submodule.zero_mem _
    · rw [hf1, one_smul]
      have hs_in_supp : s ∈ γ.support := by
        rw [Finsupp.mem_support_iff, hγ_sum, finset_sum_finsupp_apply, Finset.sum_eq_single s]
        · rw [hf1]
          simp [simplexChain_def]
        · intro b _ hbs
          simp [simplexChain_def, Ne.symm hbs]
        · intro habs
          exact False.elim (habs hs)
      have hs_Dt : s.1 ∈ distilledVietorisRipsFiltration ψ (n + 1) L hL t :=
        hγ_chain_Dt s hs_in_supp
      have hs_Rr : s.1 ∈ reducedVietorisRipsFiltration (n + 1) L r :=
        (mem_criticalSimplicesQ_iff.mp hs).1
      have hs_Dr : s.1 ∈ distilledVietorisRipsFiltration ψ (n + 1) L hL r :=
        ⟨hs_Dt.1, hs_Rr.2.1, hs_Dt.2.2⟩
      have hs_crit_Dr :
          s ∈ criticalSimplicesQ (distilledVietorisRipsFiltration ψ (n + 1) L hL r)
            (restrictMatching μ hrespD r) (n + 1) := by
        rw [mem_criticalSimplicesQ_iff]
        refine ⟨hs_Dr, fun hmD => (mem_criticalSimplicesQ_iff.mp hs).2 ?_⟩
        exact (mem_restrictMatching_matched_iff μ hrespR r).mpr
          ⟨((mem_restrictMatching_matched_iff μ hrespD r).mp hmD).1, hs_Rr⟩
      have hcl_eq :
          closureMap (distilledVietorisRipsFiltration ψ (n + 1) L hL r)
              (restrictMatching μ hrespD r)
              (restrictMatching_isAcyclic hμ hrespD r) (n + 1) s = simplexChain s := by
        rw [closureMap_restrict_eq hμ hrespD r hs_Dr,
          closureMap_reducedMatching_q_eq_self ψ (n + 1) L hL s]
      rw [← hcl_eq]
      exact Submodule.subset_span ⟨s, hs_crit_Dr, rfl⟩

/-- **Lemma 3.8** (`\label{lemma-same-homology-red-dist}`, `arxiv_copy.tex` lines 832–845):
For any finite pseudo-metric space `X` and `q > 0`,
`H_q(Crit_*(𝒟_r^q(X), μ_q)) = H_q(Crit_*(ℛ_r^q(X), μ_q))` as a genuine `=` equality of types. -/
theorem critHomology_distilled_eq_reduced {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 0 < q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (r : ℝ) :
    critHomology (distilledVietorisRipsFiltration ψ q L hL r)
        (restrictMatching (reducedMatching ψ q L hL)
          (reducedMatching_respectsDistilledFiltration ψ hq L hL) r)
        (restrictMatching_isAcyclic (reducedMatching_isAcyclic ψ q L hL)
          (reducedMatching_respectsDistilledFiltration ψ hq L hL) r) q =
      critHomology (reducedVietorisRipsFiltration q L r)
        (restrictMatching (reducedMatching ψ q L hL)
          (reducedMatching_respectsFiltration ψ hq L hL) r)
        (restrictMatching_isAcyclic (reducedMatching_isAcyclic ψ q L hL)
          (reducedMatching_respectsFiltration ψ hq L hL) r) q := by
  change homologySubquotient _ _ = homologySubquotient _ _
  rw [critCycles_distilled_eq_reduced ψ hq L hL r,
    critBoundaries_distilled_eq_reduced ψ hq L hL r]

theorem subquotientMap_comp_equivOfEq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {Z₁ B₁ Z₂ B₂ Z₁' B₁' Z₂' B₂' : Submodule (ZMod 2) M}
    (hZ₁ : Z₁ ≤ Z₂) (hB₁ : B₁ ≤ B₂) (hZ₁' : Z₁' ≤ Z₂') (hB₁' : B₁' ≤ B₂')
    (heqZ₁ : Z₁ = Z₁') (heqB₁ : B₁ = B₁') (heqZ₂ : Z₂ = Z₂') (heqB₂ : B₂ = B₂') :
    (subquotientMap hZ₁' hB₁').comp (subquotientLinearEquivOfEq heqZ₁ heqB₁).toLinearMap =
      (subquotientLinearEquivOfEq heqZ₂ heqB₂).toLinearMap.comp (subquotientMap hZ₁ hB₁) := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z fun ⟨c, hc⟩ => ?_
  rfl

/-- **Theorem 3.9** (`\label{main-theorem-of-paper}`, `arxiv_copy.tex` lines 850–897):
For any finite pseudo-metric space `X`, degree `q > 0`, and degree-`q` lune function `L`, there
exists a family of `ZMod 2`-linear isomorphisms `ψ_r^q : H_q(ℛ_r^q(X)) ≃ₗ[ZMod 2] H_q(𝒟_r^q(X))`
commuting with all filtration inclusion maps `r₁ ≤ r₂`. -/
theorem distilled_reduced_persistentHomology_iso {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 0 < q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) :
    ∃ ψIso : ∀ r : ℝ,
        homology (reducedVietorisRipsComplex q L r) q ≃ₗ[ZMod 2]
          homology (distilledVietorisRipsComplex ψ q L hL r) q,
      ∀ ⦃r₁ r₂ : ℝ⦄ (hr : r₁ ≤ r₂),
        (inducedHomologyMap (distilledVietorisRipsComplex_mono ψ q L hL hr) q).comp
            (ψIso r₁).toLinearMap =
          (ψIso r₂).toLinearMap.comp
            (inducedHomologyMap (reducedVietorisRipsComplex_mono q L hr) q) := by
  let μ := reducedMatching ψ q L hL
  let hμ := reducedMatching_isAcyclic ψ q L hL
  let hrespD := reducedMatching_respectsDistilledFiltration ψ hq L hL
  let hrespR := reducedMatching_respectsFiltration ψ hq L hL
  have hKR :
      ∀ ⦃a b : ℝ⦄, a ≤ b →
        reducedVietorisRipsFiltration q L a ≤ reducedVietorisRipsFiltration q L b :=
    fun _ _ hab => reducedVietorisRipsComplex_mono q L hab
  have hKD :
      ∀ ⦃a b : ℝ⦄, a ≤ b →
        distilledVietorisRipsFiltration ψ q L hL a ≤ distilledVietorisRipsFiltration ψ q L hL b :=
    fun _ _ hab => distilledVietorisRipsComplex_mono ψ q L hL hab
  obtain ⟨θR, hθR⟩ := morse_crit_persistentHomology_iso hKR hμ hrespR q
  obtain ⟨αD, hαD⟩ := morse_crit_persistentHomology_iso hKD hμ hrespD q
  let eqIso : ∀ r : ℝ,
      critHomology (reducedVietorisRipsFiltration q L r)
        (restrictMatching μ hrespR r) (restrictMatching_isAcyclic hμ hrespR r) q ≃ₗ[ZMod 2]
        critHomology (distilledVietorisRipsFiltration ψ q L hL r)
        (restrictMatching μ hrespD r) (restrictMatching_isAcyclic hμ hrespD r) q :=
    fun r => subquotientLinearEquivOfEq
      (critCycles_distilled_eq_reduced ψ hq L hL r).symm
      (critBoundaries_distilled_eq_reduced ψ hq L hL r).symm
  refine ⟨fun r => ((θR r).symm.trans (eqIso r)).trans (αD r), ?_⟩
  intro r₁ r₂ hr
  have hcommEq :
      (inducedCritHomologyMap hKD hμ hrespD hr q).comp (eqIso r₁).toLinearMap =
        (eqIso r₂).toLinearMap.comp (inducedCritHomologyMap hKR hμ hrespR hr q) :=
    subquotientMap_comp_equivOfEq _ _ _ _ _ _ _ _
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (θR r₁).surjective x
  have h1 : (((θR r₁).symm.trans (eqIso r₁)).trans (αD r₁)) (θR r₁ y) = αD r₁ (eqIso r₁ y) := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have h2 := LinearMap.congr_fun (hθR hr) y
  have h3 := LinearMap.congr_fun (hαD hr) (eqIso r₁ y)
  have h4 := LinearMap.congr_fun hcommEq y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2 h3 h4 ⊢
  rw [h1, h3, h4, h2]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- **End-to-End Persistent Homology Isomorphism (`Abstract` & `Section 3`, line 848)**:
Combining Theorem 2.42 (`𝒱_•(X) ≅ ℛ_•^q(X)`) and Theorem 3.9 (`ℛ_•^q(X) ≅ 𝒟_•^q(X)`), the
degree-`q` persistent homology (`q > 0`) of the Distilled Vietoris-Rips filtration is naturally
isomorphic to that of the standard Vietoris-Rips filtration. -/
theorem distilled_standard_persistentHomology_iso {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 0 < q)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) :
    ∃ Φ : ∀ r : ℝ,
        homology (vietorisRipsComplex X r) q ≃ₗ[ZMod 2]
          homology (distilledVietorisRipsComplex ψ q L hL r) q,
      ∀ ⦃r₁ r₂ : ℝ⦄ (hr : r₁ ≤ r₂),
        (inducedHomologyMap (distilledVietorisRipsComplex_mono ψ q L hL hr) q).comp
            (Φ r₁).toLinearMap =
          (Φ r₂).toLinearMap.comp (inducedHomologyMap (vietorisRipsComplex_mono hr) q) := by
  obtain ⟨θ, hθ⟩ := reducedVietorisRips_persistentHomology_iso ψ hq hL
  obtain ⟨ψIso, hψ⟩ := distilled_reduced_persistentHomology_iso ψ hq L hL
  refine ⟨fun r => (θ r).symm.trans (ψIso r), ?_⟩
  intro r₁ r₂ hr
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (θ r₁).surjective x
  have h1 := LinearMap.congr_fun (hθ hr) y
  have h2 := LinearMap.congr_fun (hψ hr) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [h2, h1]
  simp

end Papers.arxiv_2412_07805
