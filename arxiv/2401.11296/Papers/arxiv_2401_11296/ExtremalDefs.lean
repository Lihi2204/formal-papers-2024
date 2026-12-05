module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.AlmostRegular
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic

/-!
# Finite Chromatic Number and Host Induced-Pair Extremal Numbers

Finite chromatic number, host and induced-pair Turán numbers, ratio almost-regularity,
probabilistic deletion exponents, and `d`-uniform hypergraph cliques for *"Induced Turán problem
in bipartite graphs"* by Maria Axenovich and Jakob Zimmermann (`arXiv:2401.11296`, Sections 1--2).

## Main declarations

* **Finite chromatic number**: `finChromaticNumber`, `natCast_finChromaticNumber`,
  `colorable_finChromaticNumber`, `le_finChromaticNumber_iff`, `finChromaticNumber_le_iff`,
  `finChromaticNumber_le_card`, `two_le_finChromaticNumber_iff`,
  `finChromaticNumber_le_two_iff_isBipartite`, `finChromaticNumber_le_of_isContained`,
  `finChromaticNumber_eq_of_iso`, `finChromaticNumber_bot`, `finChromaticNumber_top`.
* **Host and induced-pair extremal numbers**: `hostExtremalNumber`, `hostInducedExtremalNumber`,
  `inducedExtremalNumber`, `bipartiteInducedExtremalNumber`, with attainment, `≤`/`<`
  characterizations, monotonicity, and isomorphism congruence.
* **Ratio almost-regularity, deletion exponent, and uniform hypergraph cliques**:
  `IsRatioAlmostRegular`, `IsAlmostRegular.isRatioAlmostRegular`, `deletionGamma`,
  `deletionGamma_eq_of_iso`, `cliqueFinsets`, `mem_cliqueFinsets`, `cliqueFinsets_mono`,
  `card_cliqueFinsets_le`.

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 1 and Section 2:
* Extremal numbers (lines 95--100): `hostExtremalNumber`, `hostInducedExtremalNumber`,
  `inducedExtremalNumber`, `bipartiteInducedExtremalNumber`.
* Ratio almost-regularity, hypergraph $q$-cliques, and deletion exponent (lines 178--180, 238):
  `IsRatioAlmostRegular`, `cliqueFinsets`, `deletionGamma`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Finite chromatic number -/

section FinChromaticNumber
variable {V W : Type*}

/-- The `ℕ`-valued chromatic number of a finite simple graph `G`. -/
noncomputable def finChromaticNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  @Nat.find G.Colorable (fun k ↦ Classical.propDecidable (G.Colorable k))
    ⟨Fintype.card V, G.colorable_of_fintype⟩

theorem finChromaticNumber_def [Fintype V] (G : SimpleGraph V) :
    finChromaticNumber G =
      @Nat.find G.Colorable (fun k ↦ Classical.propDecidable (G.Colorable k))
        ⟨Fintype.card V, G.colorable_of_fintype⟩ := rfl

/-- `finChromaticNumber G` coincides with `sInf {k : ℕ | G.Colorable k}`. -/
theorem finChromaticNumber_eq_sInf [Fintype V] (G : SimpleGraph V) :
    finChromaticNumber G = sInf {k : ℕ | G.Colorable k} := by
  classical
  rw [Nat.sInf_def ⟨Fintype.card V, G.colorable_of_fintype⟩, finChromaticNumber_def]

@[simp, grind =]
theorem natCast_finChromaticNumber [Fintype V] (G : SimpleGraph V) :
    (finChromaticNumber G : ℕ∞) = G.chromaticNumber := by
  rw [finChromaticNumber_eq_sInf]
  exact G.colorable_of_fintype.chromaticNumber_eq_sInf.symm

/-- Every finite simple graph is colorable in `finChromaticNumber G` colors. -/
theorem colorable_finChromaticNumber [Fintype V] (G : SimpleGraph V) :
    G.Colorable (finChromaticNumber G) :=
  @Nat.find_spec G.Colorable (fun k ↦ Classical.propDecidable (G.Colorable k))
    ⟨Fintype.card V, G.colorable_of_fintype⟩

/-- Lower-bound characterization of `finChromaticNumber`. -/
theorem le_finChromaticNumber_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ finChromaticNumber G ↔ ∀ m, G.Colorable m → k ≤ m := by
  rw [← ENat.natCast_le_natCast, natCast_finChromaticNumber, le_chromaticNumber_iff_colorable]

/-- Upper-bound characterization of `finChromaticNumber`. -/
theorem finChromaticNumber_le_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    finChromaticNumber G ≤ k ↔ G.Colorable k := by
  rw [← ENat.natCast_le_natCast, natCast_finChromaticNumber, chromaticNumber_le_iff_colorable]

/-- The finite chromatic number of `G` is at most `Fintype.card V`. -/
theorem finChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    finChromaticNumber G ≤ Fintype.card V :=
  finChromaticNumber_le_iff.mpr G.colorable_of_fintype

/-- A finite simple graph has chromatic number at least `2` iff `G ≠ ⊥`. -/
theorem two_le_finChromaticNumber_iff [Fintype V] {G : SimpleGraph V} :
    2 ≤ finChromaticNumber G ↔ G ≠ ⊥ := by
  rw [show (2 ≤ finChromaticNumber G) ↔ ¬ finChromaticNumber G ≤ 1 by omega,
    finChromaticNumber_le_iff, colorable_one_iff]

/-- A finite simple graph has chromatic number at most `2` iff it is bipartite. -/
theorem finChromaticNumber_le_two_iff_isBipartite [Fintype V] {G : SimpleGraph V} :
    finChromaticNumber G ≤ 2 ↔ G.IsBipartite := finChromaticNumber_le_iff

/-- Subgraph containment preserves upper bounds on `finChromaticNumber`. -/
theorem finChromaticNumber_le_of_isContained [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H ⊑ G) : finChromaticNumber H ≤ finChromaticNumber G :=
  let ⟨f⟩ := h
  finChromaticNumber_le_iff.mpr ((colorable_finChromaticNumber G).of_hom f.toHom)

/-- Isomorphic finite simple graphs have equal `finChromaticNumber`. -/
theorem finChromaticNumber_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : finChromaticNumber G = finChromaticNumber H :=
  le_antisymm (finChromaticNumber_le_of_isContained e.isContained)
    (finChromaticNumber_le_of_isContained e.symm.isContained)

@[simp, grind =]
theorem finChromaticNumber_bot [Fintype V] [Nonempty V] :
    finChromaticNumber (⊥ : SimpleGraph V) = 1 := by
  rw [← ENat.natCast_inj, natCast_finChromaticNumber, chromaticNumber_bot, Nat.cast_one]

@[simp, grind =]
theorem finChromaticNumber_top [Fintype V] :
    finChromaticNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  rw [← ENat.natCast_inj, natCast_finChromaticNumber, chromaticNumber_top]

end FinChromaticNumber

/-! ### 2. Host and induced-pair extremal numbers -/

section ExtremalNumbers

private lemma not_isIndContained_bot {V W : Type*} {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ¬ (H ⊴ (⊥ : SimpleGraph V)) := by
  rintro ⟨f⟩
  exact hH (eq_bot_iff_forall_not_adj.mpr fun u w hadj ↦ (bot_adj _ _).mp (f.map_rel_iff.mpr hadj))

private lemma isIndContained_congr {V₁ V₂ W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) : (H₁ ⊴ G₁) ↔ (H₂ ⊴ G₂) :=
  ⟨fun ⟨f⟩ ↦ ⟨eG.toEmbedding.comp (f.comp eH.symm.toEmbedding)⟩,
   fun ⟨f⟩ ↦ ⟨eG.symm.toEmbedding.comp (f.comp eH.toEmbedding)⟩⟩

private lemma map_iso_le_iff {V₁ V₂ : Type*} {G G₀ : SimpleGraph V₁} {G₀' : SimpleGraph V₂}
    (e : G₀ ≃g G₀') (hG : G ≤ G₀) : G.map e.toEquiv.toEmbedding ≤ G₀' := by
  intro x y hadj; rw [map_adj] at hadj; obtain ⟨a, b, hab, rfl, rfl⟩ := hadj
  exact e.map_rel_iff.mpr (hG hab)

/-- The host extremal number `ex(G₀, H)`: the maximum number of edges in an `H`-free spanning
subgraph `G ≤ G₀` on a finite vertex type `V`. -/
noncomputable def hostExtremalNumber {V W : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ G₀ ∧ H.Free G).sup fun G ↦ #G.edgeFinset

theorem hostExtremalNumber_def {V W : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (H : SimpleGraph W) :
    hostExtremalNumber G₀ H = (let _ := Classical.propDecidable
      (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ G₀ ∧ H.Free G).sup fun G ↦ #G.edgeFinset) :=
  rfl

/-- Every `H`-free subgraph `G ≤ G₀` has at most `hostExtremalNumber G₀ H` edges. -/
theorem card_edgeFinset_le_hostExtremalNumber {V W : Type*} [Fintype V]
    {G₀ G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    (hle : G ≤ G₀) (hfree : H.Free G) : #G.edgeFinset ≤ hostExtremalNumber G₀ H := by
  let _ := Classical.propDecidable
  have hmem : G ∈ Finset.univ.filter (fun G' : SimpleGraph V ↦ G' ≤ G₀ ∧ H.Free G') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, hle, hfree⟩
  convert Finset.le_sup (f := fun G' : SimpleGraph V ↦ #G'.edgeFinset) hmem
  rfl

/-- When `H ≠ ⊥`, there exists an `H`-free subgraph `G ≤ G₀` attaining `hostExtremalNumber G₀ H`. -/
theorem exists_isExtremal_hostExtremalNumber {V W : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      G ≤ G₀ ∧ H.Free G ∧ #G.edgeFinset = hostExtremalNumber G₀ H := by
  let _ := Classical.propDecidable
  let S := Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ G₀ ∧ H.Free G
  obtain ⟨G, hGS, hsup⟩ := Finset.exists_mem_eq_sup S
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, free_bot hH⟩⟩ (fun G' ↦ #G'.edgeFinset)
  obtain ⟨_, hle, hfree⟩ := Finset.mem_filter.mp hGS
  exact ⟨G, inferInstance, hle, hfree, hsup.symm⟩

/-- For `H ≠ ⊥`, `hostExtremalNumber G₀ H ≤ m` iff every `H`-free `G ≤ G₀` has at most `m` edges. -/
theorem hostExtremalNumber_le_iff {V W : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {H : SimpleGraph W} {m : ℕ} (hH : H ≠ ⊥) :
    hostExtremalNumber G₀ H ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj], G ≤ G₀ → H.Free G → #G.edgeFinset ≤ m := by
  refine ⟨fun h G _ hle hfree ↦ (card_edgeFinset_le_hostExtremalNumber hle hfree).trans h,
    fun h ↦ ?_⟩
  obtain ⟨G, _, hle, hfree, hcard⟩ := exists_isExtremal_hostExtremalNumber (G₀ := G₀) hH
  exact hcard ▸ h hle hfree

/-- On `K_n`, `hostExtremalNumber` coincides with Mathlib's `extremalNumber`. -/
@[simp, grind =]
theorem hostExtremalNumber_top_eq_extremalNumber (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    hostExtremalNumber (⊤ : SimpleGraph (Fin n)) H = extremalNumber n H := by
  refine le_antisymm ?_ ?_
  · let _ := Classical.propDecidable
    exact Finset.sup_le fun G hG ↦ by
      simpa only [Fintype.card_fin] using
        card_edgeFinset_le_extremalNumber (Finset.mem_filter.mp hG).2.2
  · conv_lhs => rw [← Fintype.card_fin n]
    exact (extremalNumber_le_iff H _).mpr fun G _ hfree ↦
      card_edgeFinset_le_hostExtremalNumber le_top hfree

private lemma hostExtremalNumber_le_of_iso {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) : hostExtremalNumber G₁ H₁ ≤ hostExtremalNumber G₂ H₂ := by
  let _ := Classical.propDecidable
  refine Finset.sup_le fun G hG ↦ ?_
  obtain ⟨_, hle, hfree⟩ := Finset.mem_filter.mp hG
  have hcard : #(G.map eG.toEquiv.toEmbedding).edgeFinset = #G.edgeFinset := by
    convert (Iso.map eG.toEquiv G).card_edgeFinset_eq.symm
  exact hcard ▸ card_edgeFinset_le_hostExtremalNumber (map_iso_le_iff eG hle)
    ((free_congr eH (Iso.map eG.toEquiv G)).mp hfree)

/-- Isomorphism invariance of `hostExtremalNumber` in `G₀` and `H`. -/
@[congr]
theorem hostExtremalNumber_congr {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) : hostExtremalNumber G₁ H₁ = hostExtremalNumber G₂ H₂ :=
  le_antisymm (hostExtremalNumber_le_of_iso eG eH) (hostExtremalNumber_le_of_iso eG.symm eH.symm)

/-- The induced-pair host extremal number `ex(G₀, {F, H-ind})`. -/
noncomputable def hostInducedExtremalNumber {V W₁ W₂ : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (F : SimpleGraph W₁) (H : SimpleGraph W₂) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ G₀ ∧ F.Free G ∧ ¬ (H ⊴ G)).sup fun G ↦
    #G.edgeFinset

theorem hostInducedExtremalNumber_def {V W₁ W₂ : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (F : SimpleGraph W₁) (H : SimpleGraph W₂) :
    hostInducedExtremalNumber G₀ F H = (let _ := Classical.propDecidable
      (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ G₀ ∧ F.Free G ∧ ¬ (H ⊴ G)).sup
        fun G ↦ #G.edgeFinset) := rfl

/-- Every feasible `G ≤ G₀` has at most `hostInducedExtremalNumber G₀ F H` edges. -/
theorem card_edgeFinset_le_hostInducedExtremalNumber {V W₁ W₂ : Type*} [Fintype V]
    {G₀ G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W₁} {H : SimpleGraph W₂}
    (hle : G ≤ G₀) (hF : F.Free G) (hH : ¬ (H ⊴ G)) :
    #G.edgeFinset ≤ hostInducedExtremalNumber G₀ F H := by
  let _ := Classical.propDecidable
  have hmem : G ∈ Finset.univ.filter (fun G' : SimpleGraph V ↦ G' ≤ G₀ ∧ F.Free G' ∧ ¬ (H ⊴ G')) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, hle, hF, hH⟩
  convert Finset.le_sup (f := fun G' : SimpleGraph V ↦ #G'.edgeFinset) hmem; rfl

/-- Attainment of `hostInducedExtremalNumber G₀ F H` when `F ≠ ⊥` and `H ≠ ⊥`. -/
theorem exists_isExtremal_hostInducedExtremalNumber {V W₁ W₂ : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {F : SimpleGraph W₁} {H : SimpleGraph W₂} (hF : F ≠ ⊥) (hH : H ≠ ⊥) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      G ≤ G₀ ∧ F.Free G ∧ ¬ (H ⊴ G) ∧ #G.edgeFinset = hostInducedExtremalNumber G₀ F H := by
  let _ := Classical.propDecidable
  let S := Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ G₀ ∧ F.Free G ∧ ¬ (H ⊴ G)
  obtain ⟨G, hGS, hsup⟩ := Finset.exists_mem_eq_sup S
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, free_bot hF, not_isIndContained_bot hH⟩⟩
    (fun G' ↦ #G'.edgeFinset)
  obtain ⟨_, hle, hF', hH'⟩ := Finset.mem_filter.mp hGS
  exact ⟨G, inferInstance, hle, hF', hH', hsup.symm⟩

/-- Upper-bound characterization of `hostInducedExtremalNumber` when `F ≠ ⊥` and `H ≠ ⊥`. -/
theorem hostInducedExtremalNumber_le_iff {V W₁ W₂ : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {F : SimpleGraph W₁} {H : SimpleGraph W₂} {m : ℕ}
    (hF : F ≠ ⊥) (hH : H ≠ ⊥) : hostInducedExtremalNumber G₀ F H ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj],
        G ≤ G₀ → F.Free G → ¬ (H ⊴ G) → #G.edgeFinset ≤ m := by
  refine ⟨fun h G _ hle hF' hH' ↦
    (card_edgeFinset_le_hostInducedExtremalNumber hle hF' hH').trans h, fun h ↦ ?_⟩
  obtain ⟨G, _, hle, hF', hH', hcard⟩ :=
    exists_isExtremal_hostInducedExtremalNumber (G₀ := G₀) hF hH
  exact hcard ▸ h hle hF' hH'

/-- Strict lower-bound characterization of `hostInducedExtremalNumber` when `F ≠ ⊥` and `H ≠ ⊥`. -/
theorem lt_hostInducedExtremalNumber_iff {V W₁ W₂ : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {F : SimpleGraph W₁} {H : SimpleGraph W₂} {m : ℕ}
    (hF : F ≠ ⊥) (hH : H ≠ ⊥) : m < hostInducedExtremalNumber G₀ F H ↔
      ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
        G ≤ G₀ ∧ F.Free G ∧ ¬ (H ⊴ G) ∧ m < #G.edgeFinset := by
  refine ⟨fun hm ↦ ?_, fun ⟨G, _, hle, hF', hH', hm⟩ ↦
    hm.trans_le (card_edgeFinset_le_hostInducedExtremalNumber hle hF' hH')⟩
  obtain ⟨G, _, hle, hF', hH', hcard⟩ :=
    exists_isExtremal_hostInducedExtremalNumber (G₀ := G₀) hF hH
  exact ⟨G, inferInstance, hle, hF', hH', hcard ▸ hm⟩

/-- `ex(G₀, {F, H-ind}) ≤ ex(G₀, F)`. -/
theorem hostInducedExtremalNumber_le_hostExtremalNumber {V W₁ W₂ : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {F : SimpleGraph W₁} {H : SimpleGraph W₂} :
    hostInducedExtremalNumber G₀ F H ≤ hostExtremalNumber G₀ F := by
  let _ := Classical.propDecidable
  exact Finset.sup_mono fun G hG ↦ by
    obtain ⟨hu, hle, hF, _⟩ := Finset.mem_filter.mp hG; exact Finset.mem_filter.mpr ⟨hu, hle, hF⟩

/-- If `W₁` is empty, `F ⊑ G` holds for every `G`, so `hostInducedExtremalNumber G₀ F H = 0`. -/
@[simp, grind =]
theorem hostInducedExtremalNumber_eq_zero_of_isEmpty_left {V W₁ W₂ : Type*} [Fintype V]
    [IsEmpty W₁] {G₀ : SimpleGraph V} {F : SimpleGraph W₁} {H : SimpleGraph W₂} :
    hostInducedExtremalNumber G₀ F H = 0 := by
  let _ := Classical.propDecidable
  change (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ G₀ ∧ F.Free G ∧ ¬ (H ⊴ G)).sup
      (fun G ↦ #G.edgeFinset) = 0
  have hempty : (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ G₀ ∧ F.Free G ∧ ¬ (H ⊴ G)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h.2.1 IsContained.of_isEmpty
  rw [hempty, Finset.sup_empty, bot_eq_zero]

private lemma hostInducedExtremalNumber_le_of_iso {V₁ V₂ W₁ W₁' W₂ W₂' : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'} {H₁ : SimpleGraph W₂} {H₂ : SimpleGraph W₂'}
    (eG : G₁ ≃g G₂) (eF : F₁ ≃g F₂) (eH : H₁ ≃g H₂) :
    hostInducedExtremalNumber G₁ F₁ H₁ ≤ hostInducedExtremalNumber G₂ F₂ H₂ := by
  let _ := Classical.propDecidable
  refine Finset.sup_le fun G hG ↦ ?_
  obtain ⟨_, hle, hF, hH⟩ := Finset.mem_filter.mp hG
  have hcard : #(G.map eG.toEquiv.toEmbedding).edgeFinset = #G.edgeFinset := by
    convert (Iso.map eG.toEquiv G).card_edgeFinset_eq.symm
  rw [← hcard]
  exact card_edgeFinset_le_hostInducedExtremalNumber (map_iso_le_iff eG hle)
    ((free_congr eF (Iso.map eG.toEquiv G)).mp hF)
    (mt (isIndContained_congr eH (Iso.map eG.toEquiv G)).mpr hH)

/-- Isomorphism invariance of `hostInducedExtremalNumber` in `G₀`, `F`, and `H`. -/
@[congr]
theorem hostInducedExtremalNumber_congr {V₁ V₂ W₁ W₁' W₂ W₂' : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'}
    {H₁ : SimpleGraph W₂} {H₂ : SimpleGraph W₂'} (eG : G₁ ≃g G₂) (eF : F₁ ≃g F₂) (eH : H₁ ≃g H₂) :
    hostInducedExtremalNumber G₁ F₁ H₁ = hostInducedExtremalNumber G₂ F₂ H₂ :=
  le_antisymm (hostInducedExtremalNumber_le_of_iso eG eF eH)
    (hostInducedExtremalNumber_le_of_iso eG.symm eF.symm eH.symm)

/-- Isomorphism invariance of `hostInducedExtremalNumber` in `G₀`. -/
theorem hostInducedExtremalNumber_congr_host {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {F : SimpleGraph W₁} {H : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) : hostInducedExtremalNumber G₁ F H = hostInducedExtremalNumber G₂ F H :=
  hostInducedExtremalNumber_congr eG .refl .refl

/-- Isomorphism invariance of `hostInducedExtremalNumber` in `F`. -/
theorem hostInducedExtremalNumber_congr_left {V W₁ W₁' W₂ : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'} {H : SimpleGraph W₂}
    (eF : F₁ ≃g F₂) : hostInducedExtremalNumber G₀ F₁ H = hostInducedExtremalNumber G₀ F₂ H :=
  hostInducedExtremalNumber_congr .refl eF .refl

/-- Isomorphism invariance of `hostInducedExtremalNumber` in `H`. -/
theorem hostInducedExtremalNumber_congr_right {V W₁ W₂ W₂' : Type*} [Fintype V]
    {G₀ : SimpleGraph V} {F : SimpleGraph W₁} {H₁ : SimpleGraph W₂} {H₂ : SimpleGraph W₂'}
    (eH : H₁ ≃g H₂) : hostInducedExtremalNumber G₀ F H₁ = hostInducedExtremalNumber G₀ F H₂ :=
  hostInducedExtremalNumber_congr .refl .refl eH

/-- The induced-pair Turán number `ex(n, {F, H-ind})` on `K_n`. -/
noncomputable def inducedExtremalNumber (n : ℕ) {W₁ W₂ : Type*}
    (F : SimpleGraph W₁) (H : SimpleGraph W₂) : ℕ :=
  hostInducedExtremalNumber (⊤ : SimpleGraph (Fin n)) F H

theorem inducedExtremalNumber_def (n : ℕ) {W₁ W₂ : Type*}
    (F : SimpleGraph W₁) (H : SimpleGraph W₂) :
    inducedExtremalNumber n F H = hostInducedExtremalNumber (⊤ : SimpleGraph (Fin n)) F H := rfl

/-- Transport of `inducedExtremalNumber n F H` to any `V` with `Fintype.card V = n`. -/
theorem inducedExtremalNumber_of_fintypeCard_eq {n : ℕ} {V W₁ W₂ : Type*} [Fintype V]
    (hc : Fintype.card V = n) (F : SimpleGraph W₁) (H : SimpleGraph W₂) :
    inducedExtremalNumber n F H = hostInducedExtremalNumber (⊤ : SimpleGraph V) F H :=
  hostInducedExtremalNumber_congr_host (Iso.completeGraph (Fintype.equivFinOfCardEq hc).symm)

/-- Every feasible `G : SimpleGraph V` has at most `inducedExtremalNumber (Fintype.card V) F H`
edges. -/
theorem card_edgeFinset_le_inducedExtremalNumber {V W₁ W₂ : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W₁} {H : SimpleGraph W₂}
    (hF : F.Free G) (hH : ¬ (H ⊴ G)) :
    #G.edgeFinset ≤ inducedExtremalNumber (Fintype.card V) F H := by
  rw [inducedExtremalNumber_of_fintypeCard_eq rfl]
  exact card_edgeFinset_le_hostInducedExtremalNumber le_top hF hH

/-- Upper-bound characterization of `inducedExtremalNumber n F H` when `F ≠ ⊥` and `H ≠ ⊥`. -/
theorem inducedExtremalNumber_le_iff {n m : ℕ} {W₁ W₂ : Type*}
    {F : SimpleGraph W₁} {H : SimpleGraph W₂} (hF : F ≠ ⊥) (hH : H ≠ ⊥) :
    inducedExtremalNumber n F H ≤ m ↔
      ∀ ⦃G : SimpleGraph (Fin n)⦄ [DecidableRel G.Adj],
        F.Free G → ¬ (H ⊴ G) → #G.edgeFinset ≤ m := by
  rw [inducedExtremalNumber_def, hostInducedExtremalNumber_le_iff hF hH]
  exact ⟨fun h G _ hF' hH' ↦ h le_top hF' hH', fun h G _ _ hF' hH' ↦ h hF' hH'⟩

/-- `ex(n, {F, H-ind}) ≤ ex(n, F)`. -/
theorem inducedExtremalNumber_le_extremalNumber {n : ℕ} {W₁ W₂ : Type*}
    {F : SimpleGraph W₁} {H : SimpleGraph W₂} :
    inducedExtremalNumber n F H ≤ extremalNumber n F := by
  rw [inducedExtremalNumber_def, ← hostExtremalNumber_top_eq_extremalNumber]
  exact hostInducedExtremalNumber_le_hostExtremalNumber

/-- Isomorphism invariance of `inducedExtremalNumber`. -/
@[congr]
theorem inducedExtremalNumber_congr {n₁ n₂ : ℕ} {W₁ W₁' W₂ W₂' : Type*}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'} {H₁ : SimpleGraph W₂} {H₂ : SimpleGraph W₂'}
    (hn : n₁ = n₂) (eF : F₁ ≃g F₂) (eH : H₁ ≃g H₂) :
    inducedExtremalNumber n₁ F₁ H₁ = inducedExtremalNumber n₂ F₂ H₂ := by
  subst hn; exact hostInducedExtremalNumber_congr .refl eF eH

/-- The bipartite induced-pair Turán number `ex(K_{m, n}, {F, H-ind})`. -/
noncomputable def bipartiteInducedExtremalNumber (m n : ℕ) {W₁ W₂ : Type*}
    (F : SimpleGraph W₁) (H : SimpleGraph W₂) : ℕ :=
  hostInducedExtremalNumber (completeBipartiteGraph (Fin m) (Fin n)) F H

theorem bipartiteInducedExtremalNumber_def (m n : ℕ) {W₁ W₂ : Type*}
    (F : SimpleGraph W₁) (H : SimpleGraph W₂) :
    bipartiteInducedExtremalNumber m n F H =
      hostInducedExtremalNumber (completeBipartiteGraph (Fin m) (Fin n)) F H := rfl

/-- Transport of `bipartiteInducedExtremalNumber m n F H` to `A` and `B` of sizes `m` and `n`. -/
theorem bipartiteInducedExtremalNumber_of_fintypeCard_eq {m n : ℕ} {A B W₁ W₂ : Type*}
    [Fintype A] [Fintype B] (hm : Fintype.card A = m) (hn : Fintype.card B = n)
    (F : SimpleGraph W₁) (H : SimpleGraph W₂) :
    bipartiteInducedExtremalNumber m n F H =
      hostInducedExtremalNumber (completeBipartiteGraph A B) F H :=
  hostInducedExtremalNumber_congr_host
    (completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hm).symm
      (Fintype.equivFinOfCardEq hn).symm)

/-- Every feasible `G ≤ completeBipartiteGraph A B` has at most
`bipartiteInducedExtremalNumber (Fintype.card A) (Fintype.card B) F H` edges. -/
theorem card_edgeFinset_le_bipartiteInducedExtremalNumber {A B W₁ W₂ : Type*}
    [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj]
    {F : SimpleGraph W₁} {H : SimpleGraph W₂}
    (hle : G ≤ completeBipartiteGraph A B) (hF : F.Free G) (hH : ¬ (H ⊴ G)) :
    #G.edgeFinset ≤ bipartiteInducedExtremalNumber (Fintype.card A) (Fintype.card B) F H := by
  rw [bipartiteInducedExtremalNumber_of_fintypeCard_eq rfl rfl]
  exact card_edgeFinset_le_hostInducedExtremalNumber hle hF hH

/-- Upper-bound characterization of `bipartiteInducedExtremalNumber` when `F ≠ ⊥` and `H ≠ ⊥`. -/
theorem bipartiteInducedExtremalNumber_le_iff {m n k : ℕ} {W₁ W₂ : Type*}
    {F : SimpleGraph W₁} {H : SimpleGraph W₂} (hF : F ≠ ⊥) (hH : H ≠ ⊥) :
    bipartiteInducedExtremalNumber m n F H ≤ k ↔
      ∀ ⦃G : SimpleGraph (Fin m ⊕ Fin n)⦄ [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph (Fin m) (Fin n) → F.Free G → ¬ (H ⊴ G) → #G.edgeFinset ≤ k := by
  rw [bipartiteInducedExtremalNumber_def, hostInducedExtremalNumber_le_iff hF hH]

@[simp, grind =]
theorem bipartiteInducedExtremalNumber_eq_zero_of_isEmpty_left {m n : ℕ} {W₁ W₂ : Type*}
    [IsEmpty W₁] {F : SimpleGraph W₁} {H : SimpleGraph W₂} :
    bipartiteInducedExtremalNumber m n F H = 0 := hostInducedExtremalNumber_eq_zero_of_isEmpty_left

/-- Isomorphism invariance of `bipartiteInducedExtremalNumber`. -/
@[congr]
theorem bipartiteInducedExtremalNumber_congr {m₁ m₂ n₁ n₂ : ℕ} {W₁ W₁' W₂ W₂' : Type*}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₁'} {H₁ : SimpleGraph W₂} {H₂ : SimpleGraph W₂'}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (eF : F₁ ≃g F₂) (eH : H₁ ≃g H₂) :
    bipartiteInducedExtremalNumber m₁ n₁ F₁ H₁ = bipartiteInducedExtremalNumber m₂ n₂ F₂ H₂ := by
  subst hm; subst hn; exact hostInducedExtremalNumber_congr .refl eF eH

end ExtremalNumbers

/-! ### 3. Ratio almost-regularity, deletion exponent, and uniform hypergraph cliques -/

section RatioRegularAndDeletion
variable {V W : Type*}

/-- Ratio almost-regularity (`Δ(G) / δ(G) ≤ K` with `0 < δ(G)`). -/
def IsRatioAlmostRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) : Prop :=
  0 < G.minDegree ∧ (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)

theorem isRatioAlmostRegular_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) :
    IsRatioAlmostRegular G K = (0 < G.minDegree ∧ (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)) := rfl

@[simp, grind =]
theorem isRatioAlmostRegular_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℝ} :
    IsRatioAlmostRegular G K ↔ 0 < G.minDegree ∧ (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ) :=
  Iff.rfl

/-- Ratio characterization `0 < G.minDegree ∧ (G.maxDegree : ℝ) / (G.minDegree : ℝ) ≤ K`. -/
theorem isRatioAlmostRegular_iff_div_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : ℝ} : IsRatioAlmostRegular G K ↔
      0 < G.minDegree ∧ (G.maxDegree : ℝ) / (G.minDegree : ℝ) ≤ K :=
  isRatioAlmostRegular_iff.trans <|
    and_congr_right fun hpos ↦ (div_le_iff₀ (Nat.cast_pos.mpr hpos)).symm

/-- Bridge from `SimpleGraph.IsAlmostRegular` to `IsRatioAlmostRegular`. -/
theorem IsAlmostRegular.isRatioAlmostRegular [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K_nat d : ℕ} {K : ℝ}
    (h : G.IsAlmostRegular K_nat d) (hd : 1 ≤ d) (hK : (K_nat : ℝ) ≤ K) :
    IsRatioAlmostRegular G K := by
  have hd_min : d ≤ G.minDegree := G.le_minDegree_of_forall_le_degree d h.le_degree
  have hmax : G.maxDegree ≤ K_nat * d := G.maxDegree_le_of_forall_degree_le _ h.degree_le
  refine ⟨lt_of_lt_of_le (by omega : 0 < d) hd_min, ?_⟩
  calc (G.maxDegree : ℝ) ≤ ((K_nat * d : ℕ) : ℝ) := by exact_mod_cast hmax
    _ = (K_nat : ℝ) * (d : ℝ) := by push_cast; rfl
    _ ≤ K * (d : ℝ) := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg d)
    _ ≤ K * (G.minDegree : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hd_min) (le_trans (Nat.cast_nonneg _) hK)

/-- Monotonicity of `IsRatioAlmostRegular` in `K`. -/
theorem IsRatioAlmostRegular.mono [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K₁ K₂ : ℝ} (h : IsRatioAlmostRegular G K₁) (hK : K₁ ≤ K₂) : IsRatioAlmostRegular G K₂ :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg G.minDegree))⟩

/-- Isomorphism invariance of `IsRatioAlmostRegular`. -/
theorem isRatioAlmostRegular_iff_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {K : ℝ} :
    IsRatioAlmostRegular G K ↔ IsRatioAlmostRegular H K := by
  simp only [isRatioAlmostRegular_iff, e.minDegree_eq, e.maxDegree_eq]

/-- Deletion-method exponent `γ(H) = (|V(H)| - 2) / (|E(H)| - 1)` of a finite simple graph `H`. -/
noncomputable def deletionGamma [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] : ℝ :=
  ((Fintype.card W : ℝ) - 2) / ((#H.edgeFinset : ℝ) - 1)

theorem deletionGamma_def [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    deletionGamma H = ((Fintype.card W : ℝ) - 2) / ((#H.edgeFinset : ℝ) - 1) := rfl

/-- Isomorphic finite graphs have equal `deletionGamma`. -/
theorem deletionGamma_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    deletionGamma G = deletionGamma H := by
  rw [deletionGamma_def, deletionGamma_def, Fintype.card_congr e.toEquiv, e.card_edgeFinset_eq]

end RatioRegularAndDeletion

section Cliques
variable {d : ℕ} {V : Type*}

/-- The finset of `q`-cliques in a `d`-uniform hypergraph `ℋ`. -/
def cliqueFinsets [Fintype V] [DecidableEq V] (ℋ : TauCeti.UniformHypergraph d V) (q : ℕ) :
    Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard q |>.filter fun S ↦ S.powersetCard d ⊆ ℋ.edges

theorem cliqueFinsets_def [Fintype V] [DecidableEq V]
    (ℋ : TauCeti.UniformHypergraph d V) (q : ℕ) :
    cliqueFinsets ℋ q =
      ((Finset.univ : Finset V).powersetCard q).filter (fun S ↦ S.powersetCard d ⊆ ℋ.edges) := rfl

@[simp, grind =]
theorem mem_cliqueFinsets [Fintype V] [DecidableEq V]
    {ℋ : TauCeti.UniformHypergraph d V} {q : ℕ} {S : Finset V} :
    S ∈ cliqueFinsets ℋ q ↔ #S = q ∧ S.powersetCard d ⊆ ℋ.edges := by
  simp [cliqueFinsets, Finset.mem_powersetCard]

/-- Monotonicity of `cliqueFinsets` with respect to hyperedge inclusion. -/
theorem cliqueFinsets_mono [Fintype V] [DecidableEq V]
    {ℋ₁ ℋ₂ : TauCeti.UniformHypergraph d V} (h : ℋ₁.edges ⊆ ℋ₂.edges) (q : ℕ) :
    cliqueFinsets ℋ₁ q ⊆ cliqueFinsets ℋ₂ q := by
  intro S hS; rw [mem_cliqueFinsets] at hS ⊢; exact ⟨hS.1, hS.2.trans h⟩

/-- A `d`-uniform hypergraph on `V` has at most `(Fintype.card V).choose q` cliques of size `q`. -/
theorem card_cliqueFinsets_le [Fintype V] [DecidableEq V]
    (ℋ : TauCeti.UniformHypergraph d V) (q : ℕ) :
    #(cliqueFinsets ℋ q) ≤ (Fintype.card V).choose q := by
  rw [cliqueFinsets_def]
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powersetCard, Finset.card_univ])

end Cliques

end Papers.arxiv_2401_11296
