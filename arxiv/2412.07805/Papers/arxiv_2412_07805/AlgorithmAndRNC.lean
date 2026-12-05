module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Papers.arxiv_2412_07805.DistilledVietorisRips

/-!
# Sections 4 & 5: Parallelizable Degree-1 Algorithm, Complexity, and RNC/CRNC

This module formalizes Sections 4 and 5 (`arxiv_copy.tex` lines 899–1034):
- Section 4 (`Algorithm 1`, lines 904–925):
  `luneComponentCount`, `algorithmEdgeSeeds`, `algorithmSeedTwoSimplices`,
  `algorithmDistilledFiltration`, exact soundness `algorithmDistilledFiltration_eq`, and `PH_1`
  isomorphism `algorithm_computes_persistentHomology_deg1`.
- Subsection 4.1 (`Complexity Analysis`, lines 927–946):
  `multiComponentEdgeCount` (`b(X)`), exact critical `2`-simplex count identity
  `card_critical_two_simplices_eq_sum`, `serialComplexityBound`, `parallelComplexityBound`, and
  `parallelComplexityBound_le_serial`.
- Subsection 4.2 (`Memory Usage` & Conjecture 4.1, lines 948–955):
  `distilled_allSimplices_card_le_reducedVR`, `distilled_allSimplices_card_le_vietorisRips`, and
  `ManifoldSampleDistilledLinearBound` (`manifoldSampleDistilledLinearBound_realLine`).
- Section 5 (`Relative Neighborhood Complexes`, lines 956–996):
  Definition 5.1 (`relativeNeighborhoodComplex`, `relativeNeighborhoodGraph`), Remark 5.2
  (`rnc_one_eq_rng`), `criticalSimplicesQ_reducedMatching_eq_rnc`, Definition 5.3
  (`clippedRelativeNeighborhoodGraph`), Definition 5.4 (`clippedRelativeNeighborhoodComplex`),
  Remark 5.5 (`crnc_one_eq_crng`), and `crnc_subset_rnc`.

Concrete finite metric space witnesses (`Square4`, `TailedSquare5`, `Tri235`, `GradientCycle3`)
instantiating these theorems and predicates are provided in `ConcreteWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2412_07805

open Finset

/-! ## Section 4: Algorithm 1 and Complexity Bounds -/

/-- Number `n_σ` of connected components of `luneGraph ψ σ` (`arxiv_copy.tex` line 911). -/
@[expose] noncomputable def luneComponentCount {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (s : Finset X) : ℕ :=
  Fintype.card (luneGraph ψ s).ConnectedComponent

theorem luneComponentCount_def {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (s : Finset X) :
    luneComponentCount ψ s = Fintype.card (luneGraph ψ s).ConnectedComponent :=
  rfl

theorem card_luneFunction_eq_luneComponentCount {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (σ : Simplex X q) :
    (luneFunction ψ q σ).card = luneComponentCount ψ σ.1 := by
  rw [luneFunction_def, luneComponentCount_def, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro C₁ C₂ hval
    have hsub : componentEarliestPoint ψ σ.1 C₁ = componentEarliestPoint ψ σ.1 C₂ :=
      Subtype.ext hval
    rw [← componentEarliestPoint_mk ψ σ.1 C₁, ← componentEarliestPoint_mk ψ σ.1 C₂, hsub]

/-- Exact characterization of critical `(q + 1)`-simplices `R_{q+1}(μ_q)` inside `ℛ_∞^q(X)`:
`τ ∈ R_{q+1}(μ_q)` iff `τ = ⟨x σ⟩` for some `σ : Simplex X q` with `(L σ).Nonempty` and some
non-earliest representative `x ∈ L σ \ {earliestPoint ψ (L σ) _}`. -/
theorem mem_critical_succ_reducedMatching_iff {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) {τ : Simplex X (q + 1)} :
    τ ∈ criticalSimplicesQ (reducedVRTop q L) (reducedMatching ψ q L hL) (q + 1) ↔
      ∃ (σ : Simplex X q) (hne : (L σ).Nonempty) (x : X),
        x ∈ (L σ).erase (earliestPoint ψ (L σ) hne) ∧ τ.1 = insert x σ.1 := by
  let μ := reducedMatching ψ q L hL
  rw [mem_criticalSimplicesQ_iff]
  constructor
  · rintro ⟨hR, hnm⟩
    rcases hR.2.2 with hle | ⟨σ, _, x, hxL, hτ_eq⟩
    · have hc := τ.2
      omega
    · have hne : (L σ).Nonempty := ⟨x, hxL⟩
      have hx_ne : x ≠ earliestPoint ψ (L σ) hne := by
        intro heq
        apply hnm
        have hup : τ.1 ∈ mUp μ :=
          (reducedMatching_mem_mUp_iff ψ q L hL).mpr ⟨σ, hne, heq ▸ hτ_eq⟩
        exact (mem_mUp_iff.mp hup).1
      exact ⟨σ, hne, x, Finset.mem_erase.mpr ⟨hx_ne, hxL⟩, hτ_eq⟩
  · rintro ⟨σ, hne, x, hx_er, hτ_eq⟩
    obtain ⟨hx_ne, hxL⟩ := Finset.mem_erase.mp hx_er
    have hx_lune : x ∈ lune ψ σ.1 := hL.subset_lune σ hxL
    have hx_not : x ∉ σ.1 := notMem_of_mem_lune ψ hx_lune
    have hτ_top : τ.1 ∈ reducedVRTop q L :=
      ⟨τ.nonempty, simplexDiam_mono (Finset.subset_univ τ.1),
        Or.inr ⟨σ, simplexDiam_mono (Finset.subset_univ σ.1), x, hxL, hτ_eq⟩⟩
    refine ⟨hτ_top, fun hm => ?_⟩
    rcases μ.pair_covers hm with hdown | hup
    · have hup_p : μ.pair τ.1 ∈ mUp μ := by
        rw [mem_mUp_iff]
        refine ⟨μ.pair_mem hm, ?_⟩
        rw [μ.pair_involutive hm]
        exact hdown
      obtain ⟨σ', hne', hp_eq⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup_p
      have hx'_not : earliestPoint ψ (L σ') hne' ∉ σ'.1 :=
        notMem_of_mem_lune ψ (hL.subset_lune σ' (earliestPoint_mem ψ (L σ') hne'))
      have hc1 := hdown.2
      have hc2 := τ.2
      rw [hp_eq, Finset.card_insert_of_notMem hx'_not, σ'.2, hc2] at hc1
      omega
    · have hup_τ : τ.1 ∈ mUp μ := mem_mUp_iff.mpr ⟨hm, hup⟩
      obtain ⟨σ', hne', hτ_eq'⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup_τ
      have hx'_lune : earliestPoint ψ (L σ') hne' ∈ lune ψ σ'.1 :=
        hL.subset_lune σ' (earliestPoint_mem ψ (L σ') hne')
      have hx'_not : earliestPoint ψ (L σ') hne' ∉ σ'.1 := notMem_of_mem_lune ψ hx'_lune
      have hmax₁ : maxQFacet ψ τ = σ := by
        have hsub :
            τ = ⟨insert x σ.1, by rw [Finset.card_insert_of_notMem hx_not, σ.2]⟩ :=
          Subtype.ext hτ_eq
        rw [hsub]
        exact maxQFacet_insert_eq_of_mem_lune ψ σ hx_lune
      have hmax₂ : maxQFacet ψ τ = σ' := by
        have hsub :
            τ = ⟨insert (earliestPoint ψ (L σ') hne') σ'.1,
              by rw [Finset.card_insert_of_notMem hx'_not, σ'.2]⟩ :=
          Subtype.ext hτ_eq'
        rw [hsub]
        exact maxQFacet_insert_eq_of_mem_lune ψ σ' hx'_lune
      have hσ_eq : σ = σ' := hmax₁.symm.trans hmax₂
      subst hσ_eq
      have hins_eq : insert x σ.1 = insert (earliestPoint ψ (L σ) hne') σ.1 :=
        hτ_eq.symm.trans hτ_eq'
      have hx_in : x ∈ insert (earliestPoint ψ (L σ) hne') σ.1 :=
        hins_eq ▸ Finset.mem_insert_self x σ.1
      rcases Finset.mem_insert.mp hx_in with h_eq | hxσ
      · exact hx_ne h_eq
      · exact hx_not hxσ

/-- Inner loop of **Algorithm 1** (`arxiv_copy.tex` lines 912–918) for a `1`-simplex `e`:
if `n_e > 1`, iterate over `x_i ∈ L^1(e) \ {x_1}` (`i = 2, ..., n_e`) and collect
`reach(⟨x_i e⟩)` in `G_2(μ_1)`. -/
noncomputable def algorithmEdgeSeeds {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (e : Simplex X 1) : Finset (Simplex X 2) :=
  if hgt : 1 < luneComponentCount ψ e.1 then
    have hne : (luneFunction ψ 1 e).Nonempty := by
      rw [← Finset.card_pos, card_luneFunction_eq_luneComponentCount]
      omega
    let rem := (luneFunction ψ 1 e).erase (earliestPoint ψ (luneFunction ψ 1 e) hne)
    rem.attach.biUnion fun x =>
      have hx_lune : x.1 ∈ lune ψ e.1 :=
        (luneFunction_isLuneFunction ψ 1).subset_lune e (Finset.mem_of_mem_erase x.2)
      have hx_card : (insert x.1 e.1).card = 3 := by
        rw [Finset.card_insert_of_notMem (notMem_of_mem_lune ψ hx_lune), e.2]
      morseReach (reducedVRTop 1 (luneFunction ψ 1))
        (reducedMatching ψ 1 (luneFunction ψ 1) (luneFunction_isLuneFunction ψ 1)) 2
        ⟨insert x.1 e.1, hx_card⟩
  else ∅

/-- Outer loop of **Algorithm 1** (`arxiv_copy.tex` lines 910–919): union of `algorithmEdgeSeeds`
across all `1`-simplices `e ∈ 𝒱_∞^1(X)`. -/
noncomputable def algorithmSeedTwoSimplices {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) : Finset (Simplex X 2) :=
  Finset.univ.biUnion (algorithmEdgeSeeds ψ)

/-- **Algorithm 1** (`\label{main-algorithm}`, `arxiv_copy.tex` lines 904–925):
Filtered complex assembled by Algorithm 1 from `algorithmSeedTwoSimplices` and all nonempty faces
entering at their diameter scale `≤ r`. -/
def algorithmDistilledFiltration {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (r : ℝ) : PreAbstractSimplicialComplex X where
  faces :=
    {η : Finset X |
      η.Nonempty ∧ simplexDiam η ≤ r ∧ ∃ ν ∈ algorithmSeedTwoSimplices ψ, η ⊆ ν.1}
  isRelLowerSet_faces := fun {_} ⟨hne, hdiam, ν, hν, hsub⟩ =>
    ⟨hne, fun _ h₁ h₂ => ⟨h₂, le_trans (simplexDiam_mono h₁) hdiam, ν, hν, Subset.trans h₁ hsub⟩⟩

/-- **Soundness of Algorithm 1 (Seed Set Equality, `arxiv_copy.tex` line 921)**:
Algorithm 1 collects the exact seed set `distilledSeedSet` of `𝒟_•^1(X)`. -/
theorem algorithmSeedTwoSimplices_eq_distilledSeedSet {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) :
    algorithmSeedTwoSimplices ψ =
      distilledSeedSet ψ 1 (luneFunction ψ 1) (luneFunction_isLuneFunction ψ 1) := by
  let L := luneFunction ψ 1
  let hL := luneFunction_isLuneFunction ψ 1
  ext ν
  simp only [algorithmSeedTwoSimplices, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_distilledSeedSet_iff]
  constructor
  · rintro ⟨e, hν_e⟩
    unfold algorithmEdgeSeeds at hν_e
    split_ifs at hν_e with hgt
    · obtain ⟨⟨x, hx_er⟩, _, hreach⟩ := Finset.mem_biUnion.mp hν_e
      have hne : (L e).Nonempty := ⟨x, Finset.mem_of_mem_erase hx_er⟩
      have hx_lune : x ∈ lune ψ e.1 := hL.subset_lune e (Finset.mem_of_mem_erase hx_er)
      have hx_card : (insert x e.1).card = 3 := by
        rw [Finset.card_insert_of_notMem (notMem_of_mem_lune ψ hx_lune), e.2]
      let σ₀ : Simplex X 2 := ⟨insert x e.1, hx_card⟩
      have hσ₀_crit : σ₀ ∈ criticalSimplicesQ (reducedVRTop 1 L) (reducedMatching ψ 1 L hL) 2 :=
        (mem_critical_succ_reducedMatching_iff ψ 1 L hL).mpr ⟨e, hne, x, hx_er, rfl⟩
      exact ⟨σ₀, hσ₀_crit, hreach⟩
    · exact False.elim (Finset.notMem_empty ν hν_e)
  · rintro ⟨σ₀, hσ₀_crit, hreach⟩
    obtain ⟨e, hne, x, hx_er, hσ₀_eq⟩ :=
      (mem_critical_succ_reducedMatching_iff ψ 1 L hL).mp hσ₀_crit
    obtain ⟨hx_ne, hxL⟩ := Finset.mem_erase.mp hx_er
    have hgt : 1 < luneComponentCount ψ e.1 := by
      rw [← card_luneFunction_eq_luneComponentCount ψ 1 e]
      exact Finset.one_lt_card.mpr
        ⟨x, hxL, earliestPoint ψ (L e) hne, earliestPoint_mem ψ (L e) hne, hx_ne⟩
    refine ⟨e, ?_⟩
    unfold algorithmEdgeSeeds
    simp only [hgt, ↓reduceDIte]
    refine Finset.mem_biUnion.mpr ⟨⟨x, hx_er⟩, Finset.mem_attach _ _, ?_⟩
    have hx_lune : x ∈ lune ψ e.1 := hL.subset_lune e hxL
    have hx_card : (insert x e.1).card = 3 := by
      rw [Finset.card_insert_of_notMem (notMem_of_mem_lune ψ hx_lune), e.2]
    have hsub : (⟨insert x e.1, hx_card⟩ : Simplex X 2) = σ₀ := Subtype.ext hσ₀_eq.symm
    rwa [hsub]

/-- **Soundness of Algorithm 1 (`\label{main-algorithm}`, `arxiv_copy.tex` line 921)**:
For every filtration scale `r : ℝ`, Algorithm 1 produces the exact Distilled Vietoris-Rips complex
`𝒟_r^1(X)`. -/
theorem algorithmDistilledFiltration_eq {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (r : ℝ) :
    algorithmDistilledFiltration ψ r = canonicalDistilledVRComplex X ψ 1 r := by
  ext η
  change (η.Nonempty ∧ simplexDiam η ≤ r ∧ ∃ ν ∈ algorithmSeedTwoSimplices ψ, η ⊆ ν.1) ↔
    (η.Nonempty ∧ simplexDiam η ≤ r ∧
      ∃ ν ∈ distilledSeedSet ψ 1 (luneFunction ψ 1) (luneFunction_isLuneFunction ψ 1), η ⊆ ν.1)
  rw [algorithmSeedTwoSimplices_eq_distilledSeedSet ψ]

/-- **Algorithm 1 Persistent Homology Correctness (`arxiv_copy.tex` lines 908, 923)**:
Computing `PH_1` on `algorithmDistilledFiltration ψ` yields a persistence module naturally
isomorphic to `PH_1(𝒱_•(X))`. -/
theorem algorithm_computes_persistentHomology_deg1 {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) :
    ∃ (hmono : ∀ ⦃r₁ r₂ : ℝ⦄, r₁ ≤ r₂ →
        algorithmDistilledFiltration ψ r₁ ≤ algorithmDistilledFiltration ψ r₂)
      (Φ : ∀ r : ℝ,
        homology (vietorisRipsComplex X r) 1 ≃ₗ[ZMod 2]
          homology (algorithmDistilledFiltration ψ r) 1),
      ∀ ⦃r₁ r₂ : ℝ⦄ (hr : r₁ ≤ r₂),
        (inducedHomologyMap (hmono hr) 1).comp (Φ r₁).toLinearMap =
          (Φ r₂).toLinearMap.comp (inducedHomologyMap (vietorisRipsComplex_mono hr) 1) := by
  have hmono :
      ∀ ⦃r₁ r₂ : ℝ⦄, r₁ ≤ r₂ →
        algorithmDistilledFiltration ψ r₁ ≤ algorithmDistilledFiltration ψ r₂ :=
    fun _ _ hr _ ⟨hne, hd, hA⟩ => ⟨hne, le_trans hd hr, hA⟩
  obtain ⟨Φ₀, hΦ₀⟩ :=
    distilled_standard_persistentHomology_iso ψ Nat.one_pos
      (luneFunction ψ 1) (luneFunction_isLuneFunction ψ 1)
  have heq :
      ∀ r : ℝ,
        distilledVietorisRipsComplex ψ 1 (luneFunction ψ 1) (luneFunction_isLuneFunction ψ 1) r =
          algorithmDistilledFiltration ψ r :=
    fun r => (algorithmDistilledFiltration_eq ψ r).symm
  let castIso : ∀ r : ℝ,
      homology
          (distilledVietorisRipsComplex ψ 1 (luneFunction ψ 1)
            (luneFunction_isLuneFunction ψ 1) r) 1 ≃ₗ[ZMod 2]
        homology (algorithmDistilledFiltration ψ r) 1 :=
    fun r => subquotientLinearEquivOfEq
      (congrArg (fun K => cycles K 1) (heq r))
      (congrArg (fun K => boundaries K 1) (heq r))
  refine ⟨hmono, fun r => (Φ₀ r).trans (castIso r), ?_⟩
  intro r₁ r₂ hr
  apply LinearMap.ext
  intro x
  have hcomm := LinearMap.congr_fun (hΦ₀ hr) x
  have hcast :
      ∀ (a b : ℝ) (hab : a ≤ b)
        (z : homology
          (distilledVietorisRipsComplex ψ 1 (luneFunction ψ 1)
            (luneFunction_isLuneFunction ψ 1) a) 1),
        inducedHomologyMap (hmono hab) 1 (castIso a z) =
          castIso b
            (inducedHomologyMap
              (distilledVietorisRipsComplex_mono ψ 1 (luneFunction ψ 1)
                (luneFunction_isLuneFunction ψ 1) hab) 1 z) := by
    intro a b hab z
    refine Submodule.Quotient.induction_on _ z fun ⟨c, hc⟩ => ?_
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcomm ⊢
  simp only [LinearEquiv.trans_apply]
  rw [hcast r₁ r₂ hr (Φ₀ r₁ x), hcomm]

/-! ### Subsection 4.1: Complexity Analysis (`arxiv_copy.tex` lines 927–946) -/

/-- Set of `1`-simplices `e` whose lune has strictly more than `1` connected component. -/
@[expose] noncomputable def multiComponentEdges {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) : Finset (Simplex X 1) :=
  Finset.univ.filter fun e => 1 < luneComponentCount ψ e.1

theorem multiComponentEdges_def {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) :
    multiComponentEdges ψ = Finset.univ.filter fun e => 1 < luneComponentCount ψ e.1 :=
  rfl

/-- Quantity `b(X)` (`arxiv_copy.tex` line 932): number of `1`-simplices with `n_e > 1`. -/
@[expose] noncomputable def multiComponentEdgeCount {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) : ℕ :=
  (multiComponentEdges ψ).card

theorem multiComponentEdgeCount_le_card_edges {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) :
    multiComponentEdgeCount ψ ≤ Fintype.card (Simplex X 1) :=
  Finset.card_filter_le _ _

/-- Exact count of critical `2`-simplices `|R_2(μ_1)| = ∑_{e : n_e > 1} (n_e - 1)` seeded by the
inner loop of Algorithm 1. -/
theorem card_critical_two_simplices_eq_sum {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) :
    (criticalSimplicesQ (reducedVRTop 1 (luneFunction ψ 1))
        (reducedMatching ψ 1 (luneFunction ψ 1) (luneFunction_isLuneFunction ψ 1)) 2).card =
      ∑ e ∈ multiComponentEdges ψ, (luneComponentCount ψ e.1 - 1) := by
  let L := luneFunction ψ 1
  let hL := luneFunction_isLuneFunction ψ 1
  let critSet := criticalSimplicesQ (reducedVRTop 1 L) (reducedMatching ψ 1 L hL) 2
  let fiber : Simplex X 1 → Finset (Simplex X 2) := fun e =>
    critSet.filter fun τ => maxQFacet ψ τ = e
  have hpart : critSet = (multiComponentEdges ψ).biUnion fiber := by
    ext τ
    simp only [Finset.mem_biUnion, fiber, Finset.mem_filter, multiComponentEdges, Finset.mem_univ,
      true_and]
    constructor
    · intro hτ
      obtain ⟨e, hne, x, hx_er, hτ_eq⟩ :=
        (mem_critical_succ_reducedMatching_iff ψ 1 L hL).mp hτ
      obtain ⟨hx_ne, hxL⟩ := Finset.mem_erase.mp hx_er
      have hx_lune : x ∈ lune ψ e.1 := hL.subset_lune e hxL
      have hmax : maxQFacet ψ τ = e := by
        have hsub :
            τ = ⟨insert x e.1,
              by rw [Finset.card_insert_of_notMem (notMem_of_mem_lune ψ hx_lune), e.2]⟩ :=
          Subtype.ext hτ_eq
        rw [hsub]
        exact maxQFacet_insert_eq_of_mem_lune ψ e hx_lune
      have hgt : 1 < luneComponentCount ψ e.1 := by
        rw [← card_luneFunction_eq_luneComponentCount ψ 1 e]
        exact Finset.one_lt_card.mpr
          ⟨x, hxL, earliestPoint ψ (L e) hne, earliestPoint_mem ψ (L e) hne, hx_ne⟩
      exact ⟨e, hgt, hτ, hmax⟩
    · rintro ⟨_, _, hτ, _⟩
      exact hτ
  have hdisj : Set.PairwiseDisjoint (multiComponentEdges ψ : Set (Simplex X 1)) fiber := by
    intro e₁ _ e₂ _ hne_e
    rw [Function.onFun, Finset.disjoint_left]
    intro τ h₁ h₂
    exact hne_e ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  change critSet.card = _
  rw [hpart, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro e he
  have hgt : 1 < luneComponentCount ψ e.1 := (Finset.mem_filter.mp he).2
  have hne : (L e).Nonempty := by
    rw [← Finset.card_pos, card_luneFunction_eq_luneComponentCount]
    omega
  let rem := (L e).erase (earliestPoint ψ (L e) hne)
  have hcard_rem : rem.card = luneComponentCount ψ e.1 - 1 := by
    rw [Finset.card_erase_of_mem (earliestPoint_mem ψ (L e) hne),
      card_luneFunction_eq_luneComponentCount]
  rw [← hcard_rem]
  symm
  refine Finset.card_bij
    (fun (x : X) (hx : x ∈ rem) =>
      (⟨insert x e.1, by
        have hx_lune := hL.subset_lune e (Finset.mem_of_mem_erase hx)
        rw [Finset.card_insert_of_notMem (notMem_of_mem_lune ψ hx_lune), e.2]⟩ : Simplex X 2))
    ?_ ?_ ?_
  · intro x hx
    have hx_lune := hL.subset_lune e (Finset.mem_of_mem_erase hx)
    refine Finset.mem_filter.mpr
      ⟨(mem_critical_succ_reducedMatching_iff ψ 1 L hL).mpr ⟨e, hne, x, hx, rfl⟩,
        maxQFacet_insert_eq_of_mem_lune ψ e hx_lune⟩
  · intro x₁ hx₁ x₂ _ heq
    have hx₁_not : x₁ ∉ e.1 :=
      notMem_of_mem_lune ψ (hL.subset_lune e (Finset.mem_of_mem_erase hx₁))
    have hins : insert x₁ e.1 = insert x₂ e.1 := congrArg Subtype.val heq
    have hx₁_mem : x₁ ∈ insert x₂ e.1 := hins ▸ Finset.mem_insert_self x₁ e.1
    rcases Finset.mem_insert.mp hx₁_mem with h_eq | h_in
    · exact h_eq
    · exact False.elim (hx₁_not h_in)
  · intro τ hτ
    obtain ⟨hτ_crit, hmax⟩ := Finset.mem_filter.mp hτ
    obtain ⟨e', _, x, hx_er, hτ_eq⟩ :=
      (mem_critical_succ_reducedMatching_iff ψ 1 L hL).mp hτ_crit
    have hx_lune := hL.subset_lune e' (Finset.mem_of_mem_erase hx_er)
    have hmax' : maxQFacet ψ τ = e' := by
      have hsub :
          τ = ⟨insert x e'.1,
            by rw [Finset.card_insert_of_notMem (notMem_of_mem_lune ψ hx_lune), e'.2]⟩ :=
        Subtype.ext hτ_eq
      rw [hsub]
      exact maxQFacet_insert_eq_of_mem_lune ψ e' hx_lune
    have he_eq : e' = e := hmax'.symm.trans hmax
    subst he_eq
    exact ⟨x, hx_er, Subtype.ext hτ_eq.symm⟩

/-- Serial cost expression `(n^2 - b) n + b n^4 log n` (`arxiv_copy.tex` line 935). -/
noncomputable def serialComplexityBound (n b : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 - (b : ℝ)) * (n : ℝ) + (b : ℝ) * (n : ℝ) ^ 4 * Real.log (n : ℝ)

/-- Parallel cost expression `(1/m)(n^2 - b) n + b n^4 log n` over `m` machines
(`arxiv_copy.tex` line 943). -/
noncomputable def parallelComplexityBound (m n b : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 - (b : ℝ)) * (n : ℝ) / (m : ℝ) + (b : ℝ) * (n : ℝ) ^ 4 * Real.log (n : ℝ)

@[simp]
theorem parallelComplexityBound_one (n b : ℕ) :
    parallelComplexityBound 1 n b = serialComplexityBound n b := by
  unfold parallelComplexityBound serialComplexityBound
  simp

theorem parallelComplexityBound_le_serial {m n b : ℕ} (hm : 1 ≤ m) (hb : b ≤ n ^ 2) :
    parallelComplexityBound m n b ≤ serialComplexityBound n b := by
  unfold parallelComplexityBound serialComplexityBound
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb_real : (b : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hb
  have hnum_nonneg : 0 ≤ ((n : ℝ) ^ 2 - (b : ℝ)) * (n : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hb_real) (Nat.cast_nonneg n)
  have hdiv : ((n : ℝ) ^ 2 - (b : ℝ)) * (n : ℝ) / (m : ℝ) ≤ ((n : ℝ) ^ 2 - (b : ℝ)) * (n : ℝ) :=
    div_le_self hnum_nonneg hm_real
  linarith

/-! ### Subsection 4.2: Memory Usage and Conjecture 4.1 (`arxiv_copy.tex` lines 948–955) -/

theorem distilled_allSimplices_card_le_reducedVR {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (r : ℝ) :
    (allSimplices (distilledVietorisRipsComplex ψ q L hL r)).card ≤
      (allSimplices (reducedVietorisRipsComplex q L r)).card := by
  apply Finset.card_le_card
  intro η hη
  rw [mem_allSimplices_iff] at hη ⊢
  exact distilledVietorisRipsComplex_le_reducedVR ψ q L hL r hη

theorem distilled_allSimplices_card_le_vietorisRips {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) (r : ℝ) :
    (allSimplices (distilledVietorisRipsComplex ψ q L hL r)).card ≤
      (allSimplices (vietorisRipsComplex X r)).card := by
  refine le_trans (distilled_allSimplices_card_le_reducedVR ψ q L hL r) ?_
  apply Finset.card_le_card
  intro η hη
  rw [mem_allSimplices_iff] at hη ⊢
  exact reducedVietorisRipsComplex_le_vietorisRips q L r hη

/-- **Conjecture 4.1** (`arxiv_copy.tex` lines 951–953):
For a `k`-dimensional manifold `M` (`k ≥ 1`, witnessed by
`Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin k)) M)`) embedded in Euclidean space via
`ι : M → EuclideanSpace ℝ (Fin D)` (`Topology.IsEmbedding ι`), every finite sample
`X ⊆ Set.range ι` (equipped with the induced Euclidean metric on `↥X`) has `O(k · |X|)` simplices
in `𝒟_∞^1(X)`. -/
@[expose] def ManifoldSampleDistilledLinearBound {D k : ℕ} {M : Type*} [TopologicalSpace M]
    (ι : M → EuclideanSpace ℝ (Fin D)) : Prop :=
  1 ≤ k ∧
  Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin k)) M) ∧
  Topology.IsEmbedding ι ∧
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Finset (EuclideanSpace ℝ (Fin D))) [DecidableEq ↥X],
      (X : Set (EuclideanSpace ℝ (Fin D))) ⊆ Set.range ι →
      ∀ (ψ : ↥X ≃ Fin (Fintype.card ↥X)),
        ((allSimplices
            (distilledTop ψ 1 (luneFunction ψ 1)
              (luneFunction_isLuneFunction ψ 1))).card : ℝ) ≤
          C * (k : ℝ) * (X.card : ℝ)

private theorem dist_euclideanFinOne (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

private theorem eq_of_coord_eq_euclideanFinOne {x y : EuclideanSpace ℝ (Fin 1)}
    (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

private theorem real_between_of_abs_le {a b z : ℝ} (hza : z ≠ a) (hzb : z ≠ b)
    (h1 : |z - b| ≤ |a - b|) (h2 : |z - a| ≤ |a - b|) :
    min a b < z ∧ z < max a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hab_abs : |a - b| = b - a := by rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    rw [hab_abs] at h1' h2'
    exact ⟨lt_of_le_of_ne (by linarith) hza.symm, lt_of_le_of_ne (by linarith) hzb⟩
  · rw [min_eq_right hba, max_eq_left hba]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hba_abs : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr hba)
    rw [hba_abs] at h1' h2'
    exact ⟨lt_of_le_of_ne (by linarith) hzb.symm, lt_of_le_of_ne (by linarith) hza⟩

private theorem abs_sub_lt_of_between {a b p q : ℝ}
    (hp : min a b < p ∧ p < max a b) (hq : min a b < q ∧ q < max a b) :
    |p - q| < |a - b| := by
  have hab : max a b - min a b = |a - b| := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [← hab, abs_lt]
  constructor <;> linarith

private theorem lune_between_realLine {X : Finset (EuclideanSpace ℝ (Fin 1))} [DecidableEq ↥X]
    (ψ : ↥X ≃ Fin (Fintype.card ↥X)) {a b z : ↥X} (hab : a ≠ b)
    (hz : z ∈ lune ψ ({a, b} : Finset ↥X)) :
    min (a.1 0) (b.1 0) < z.1 0 ∧ z.1 0 < max (a.1 0) (b.1 0) := by
  have hz_not : z ∉ ({a, b} : Finset ↥X) := notMem_of_mem_lune ψ hz
  have hza : z.1 0 ≠ a.1 0 := fun h => by
    have hEq : z = a := Subtype.ext (eq_of_coord_eq_euclideanFinOne h)
    subst hEq
    exact hz_not (Finset.mem_insert_self z {b})
  have hzb : z.1 0 ≠ b.1 0 := fun h => by
    have hEq : z = b := Subtype.ext (eq_of_coord_eq_euclideanFinOne h)
    subst hEq
    exact hz_not (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  have h1_lt : simplexLT ψ (insert z (({a, b} : Finset ↥X).erase a)) {a, b} :=
    (mem_lune_iff ψ).mp hz a (Finset.mem_insert_self a {b})
  have h2_lt : simplexLT ψ (insert z (({a, b} : Finset ↥X).erase b)) {a, b} :=
    (mem_lune_iff ψ).mp hz b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have her_a : ({a, b} : Finset ↥X).erase a = {b} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr hab)
  have her_b : ({a, b} : Finset ↥X).erase b = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)
  rw [her_a] at h1_lt
  rw [her_b] at h2_lt
  have h1 : |z.1 0 - b.1 0| ≤ |a.1 0 - b.1 0| := by
    have hd := simplexDiam_le_of_simplexLT ψ h1_lt
    rwa [simplexDiam_pair, simplexDiam_pair, Subtype.dist_eq, Subtype.dist_eq,
      dist_euclideanFinOne, dist_euclideanFinOne] at hd
  have h2 : |z.1 0 - a.1 0| ≤ |a.1 0 - b.1 0| := by
    have hd := simplexDiam_le_of_simplexLT ψ h2_lt
    rwa [simplexDiam_pair, simplexDiam_pair, Subtype.dist_eq, Subtype.dist_eq,
      dist_euclideanFinOne, dist_euclideanFinOne] at hd
  exact real_between_of_abs_le hza hzb h1 h2

private theorem luneGraph_adj_realLine {X : Finset (EuclideanSpace ℝ (Fin 1))} [DecidableEq ↥X]
    (ψ : ↥X ≃ Fin (Fintype.card ↥X)) (e : Simplex ↥X 1)
    {p q : ↥(lune ψ e.1)} (hpq : p ≠ q) :
    (luneGraph ψ e.1).Adj p q := by
  obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.2
  have hp_mem : p.1 ∈ lune ψ ({a, b} : Finset ↥X) := by rw [← he_eq]; exact p.2
  have hq_mem : q.1 ∈ lune ψ ({a, b} : Finset ↥X) := by rw [← he_eq]; exact q.2
  have hp_bet := lune_between_realLine ψ hab hp_mem
  have hq_bet := lune_between_realLine ψ hab hq_mem
  refine ⟨hpq, fun y₁ hy₁ y₂ hy₂ hy_ne => ?_⟩
  have her_empty : (e.1.erase y₁).erase y₂ = ∅ := by
    apply Finset.card_eq_zero.mp
    have hy₂_mem : y₂ ∈ e.1.erase y₁ := Finset.mem_erase.mpr ⟨hy_ne.symm, hy₂⟩
    rw [Finset.card_erase_of_mem hy₂_mem, Finset.card_erase_of_mem hy₁, e.2]
  rw [her_empty]
  left
  have hde : simplexDiam e.1 = |a.1 0 - b.1 0| := by
    rw [he_eq, simplexDiam_pair, Subtype.dist_eq, dist_euclideanFinOne]
  have hdpq : simplexDiam (insert p.1 (insert q.1 (∅ : Finset ↥X))) = |p.1.1 0 - q.1.1 0| := by
    rw [show insert p.1 (insert q.1 (∅ : Finset ↥X)) = {p.1, q.1} from rfl,
      simplexDiam_pair, Subtype.dist_eq, dist_euclideanFinOne]
  rw [hde, hdpq]
  exact abs_sub_lt_of_between hp_bet hq_bet

private theorem luneComponentCount_realLine_le_one {X : Finset (EuclideanSpace ℝ (Fin 1))}
    [DecidableEq ↥X] (ψ : ↥X ≃ Fin (Fintype.card ↥X)) (e : Simplex ↥X 1) :
    luneComponentCount ψ e.1 ≤ 1 := by
  rw [luneComponentCount_def]
  refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun c₁ c₂ => ?_⟩
  refine SimpleGraph.ConnectedComponent.ind (fun p => ?_) c₁
  refine SimpleGraph.ConnectedComponent.ind (fun q => ?_) c₂
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  · exact SimpleGraph.ConnectedComponent.sound (luneGraph_adj_realLine ψ e hpq).reachable

private theorem allSimplices_distilledTop_realLine_eq_empty
    {X : Finset (EuclideanSpace ℝ (Fin 1))} [DecidableEq ↥X]
    (ψ : ↥X ≃ Fin (Fintype.card ↥X)) :
    allSimplices (distilledTop ψ 1 (luneFunction ψ 1) (luneFunction_isLuneFunction ψ 1)) = ∅ := by
  let L := luneFunction ψ 1
  let hL := luneFunction_isLuneFunction ψ 1
  have hmulti : multiComponentEdges ψ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have hgt : 1 < luneComponentCount ψ e.1 := (Finset.mem_filter.mp he).2
    have hle := luneComponentCount_realLine_le_one ψ e
    omega
  have hcrit : criticalSimplicesQ (reducedVRTop 1 L) (reducedMatching ψ 1 L hL) 2 = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [card_critical_two_simplices_eq_sum ψ, hmulti, Finset.sum_empty]
  have hseed : distilledSeedSet ψ 1 L hL = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    obtain ⟨σ, hσ, _⟩ := (mem_distilledSeedSet_iff ψ 1 L hL).mp hν
    rw [hcrit] at hσ
    exact Finset.notMem_empty σ hσ
  rw [Finset.eq_empty_iff_forall_notMem]
  intro η hη
  obtain ⟨_, _, ν, hν, _⟩ := mem_allSimplices_iff.mp hη
  rw [hseed] at hν
  exact Finset.notMem_empty ν hν

/-- Concrete non-degenerate unconditional witness showing `ManifoldSampleDistilledLinearBound`
holds on the `1`-dimensional manifold `EuclideanSpace ℝ (Fin 1)` (embedded via `id`) for
every finite sample `X ⊆ ℝ¹` of arbitrary cardinality `n` and every vertex ordering `ψ`: every
edge lune in `ℝ¹` is a clique, so `luneComponentCount ≤ 1` and `𝒟_∞^1(X) = ∅`. -/
theorem manifoldSampleDistilledLinearBound_realLine :
    ManifoldSampleDistilledLinearBound (k := 1)
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) := by
  refine ⟨le_rfl, ⟨inferInstance⟩, Topology.IsEmbedding.id, 1, zero_lt_one, ?_⟩
  intro X _ _ ψ
  rw [allSimplices_distilledTop_realLine_eq_empty ψ, Finset.card_empty]
  simp only [Nat.cast_zero, Nat.cast_one, one_mul]
  exact Nat.cast_nonneg X.card

/-! ## Section 5: Relative Neighborhood and Clipped Relative Neighborhood Complexes -/

/-- **Definition 5.1** (`Degree-q Relative Neighborhood Complex`, `arxiv_copy.tex` lines 963–965):
`RNC_q(X) ⊆ 𝒱_∞^q(X)` is the set of `q`-simplices `σ` with `lune(σ) = ∅`. -/
@[expose] noncomputable def relativeNeighborhoodComplex {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) : Finset (Simplex X q) :=
  Finset.univ.filter fun σ => lune ψ σ.1 = ∅

@[simp]
theorem mem_relativeNeighborhoodComplex_iff {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] {ψ : X ≃ Fin (Fintype.card X)} {q : ℕ} {σ : Simplex X q} :
    σ ∈ relativeNeighborhoodComplex ψ q ↔ lune ψ σ.1 = ∅ := by
  unfold relativeNeighborhoodComplex
  simp

/-- Relative Neighborhood Graph `RNG(X)` (`arxiv_copy.tex` line 961): `1`-simplices with empty
lune. -/
@[expose] noncomputable def relativeNeighborhoodGraph {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) : Finset (Simplex X 1) :=
  Finset.univ.filter fun e => lune ψ e.1 = ∅

/-- **Remark 5.2** (`arxiv_copy.tex` lines 967–969): `RNC_1(X) = RNG(X)`. -/
theorem rnc_one_eq_rng {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) :
    relativeNeighborhoodComplex ψ 1 = relativeNeighborhoodGraph ψ :=
  rfl

/-- Exact equality `R_q(μ_q) = RNC_q(X)` connecting Discrete Morse critical `q`-simplices of
`ℛ_∞^q(X)` with the degree-`q` Relative Neighborhood Complex. -/
theorem criticalSimplicesQ_reducedMatching_eq_rnc {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ)
    (L : Simplex X q → Finset X) (hL : IsLuneFunction ψ q L) :
    criticalSimplicesQ (reducedVRTop q L) (reducedMatching ψ q L hL) q =
      relativeNeighborhoodComplex ψ q := by
  let μ := reducedMatching ψ q L hL
  ext σ
  simp only [mem_criticalSimplicesQ_iff, relativeNeighborhoodComplex, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hσ_top : σ.1 ∈ reducedVRTop q L :=
    ⟨σ.nonempty, simplexDiam_mono (Finset.subset_univ σ.1), Or.inl (le_of_eq σ.2)⟩
  constructor
  · rintro ⟨_, hnm⟩
    by_contra hne_lune
    obtain ⟨z, hz_lune⟩ := Finset.nonempty_iff_ne_empty.mpr hne_lune
    let C := (luneGraph ψ σ.1).connectedComponentMk ⟨z, hz_lune⟩
    have hxL : (componentEarliestPoint ψ σ.1 C).1 ∈ L σ :=
      (hL.mem_iff_component_earliest σ _).mpr ⟨C, rfl⟩
    apply hnm
    change σ.1 ∈ reducedDownSet q L ∪ reducedUpSet ψ q L
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr
        ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ⟨_, hxL⟩⟩, rfl⟩)
  · intro hlune_empty
    refine ⟨hσ_top, fun hm => ?_⟩
    rcases μ.pair_covers hm with hdown | hup
    · have hup_p : μ.pair σ.1 ∈ mUp μ := by
        rw [mem_mUp_iff]
        refine ⟨μ.pair_mem hm, ?_⟩
        rw [μ.pair_involutive hm]
        exact hdown
      obtain ⟨σ', hne', hp_eq⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup_p
      have hx'_lune : earliestPoint ψ (L σ') hne' ∈ lune ψ σ'.1 :=
        hL.subset_lune σ' (earliestPoint_mem ψ (L σ') hne')
      have hσ_eq : σ.1 = σ'.1 := by
        have hp2 := congrArg μ.pair hp_eq
        rw [μ.pair_involutive hm] at hp2
        exact hp2.trans (reducedPairFn_insert ψ q L hL σ' hne')
      have hσ_sub : σ' = σ := Subtype.ext hσ_eq.symm
      subst hσ_sub
      rw [hlune_empty] at hx'_lune
      exact Finset.notMem_empty _ hx'_lune
    · have hup_σ : σ.1 ∈ mUp μ := mem_mUp_iff.mpr ⟨hm, hup⟩
      obtain ⟨σ', hne', hσ_eq⟩ := (reducedMatching_mem_mUp_iff ψ q L hL).mp hup_σ
      have hx'_not :=
        notMem_of_mem_lune ψ (hL.subset_lune σ' (earliestPoint_mem ψ (L σ') hne'))
      have hc := σ.2
      rw [hσ_eq, Finset.card_insert_of_notMem hx'_not, σ'.2] at hc
      omega

/-- **Definition 5.4** (`Clipped Relative Neighborhood Complexes`, `arxiv_copy.tex`
lines 985–991):
`CRNC_q(X) := R_q(μ_q) ∩ 𝒟_∞^q(X)`. -/
@[expose] noncomputable def clippedRelativeNeighborhoodComplex {X : Type*} [Fintype X]
    [DecidableEq X] [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) :
    Finset (Simplex X q) :=
  let L := luneFunction ψ q
  let hL := luneFunction_isLuneFunction ψ q
  criticalSimplicesQ (reducedVRTop q L) (reducedMatching ψ q L hL) q ∩
    qSimplices (distilledTop ψ q L hL) q

/-- **Definition 5.3** (`Clipped Relative Neighborhood Graph`, `arxiv_copy.tex`
lines 974–981):
`CRNG(X) := R_1(μ_1) ∩ 𝒟_∞^1(X)`. -/
@[expose] noncomputable def clippedRelativeNeighborhoodGraph {X : Type*} [Fintype X]
    [DecidableEq X] [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) :
    Finset (Simplex X 1) :=
  let L := luneFunction ψ 1
  let hL := luneFunction_isLuneFunction ψ 1
  criticalSimplicesQ (reducedVRTop 1 L) (reducedMatching ψ 1 L hL) 1 ∩
    qSimplices (distilledTop ψ 1 L hL) 1

/-- **Remark 5.5** (`arxiv_copy.tex` lines 993–995): `CRNC_1(X) = CRNG(X)`. -/
theorem crnc_one_eq_crng {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) :
    clippedRelativeNeighborhoodComplex ψ 1 = clippedRelativeNeighborhoodGraph ψ :=
  rfl

theorem crnc_subset_rnc {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) :
    clippedRelativeNeighborhoodComplex ψ q ⊆ relativeNeighborhoodComplex ψ q := by
  intro σ hσ
  rw [← criticalSimplicesQ_reducedMatching_eq_rnc ψ q
    (luneFunction ψ q) (luneFunction_isLuneFunction ψ q)]
  exact (Finset.mem_inter.mp hσ).1

end Papers.arxiv_2412_07805
