module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, "On
   Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error",
   arXiv:2405.06261 (v4), https://arxiv.org/abs/2405.06261. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition

import Mathlib.Tactic

/-!
# Preliminaries for `arXiv:2405.06261v4`

This module formalizes Section 2 (`prelim.tex`) of V. Arvind Rameshwar and Anshoo Tandon,
*On Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error*
(`arXiv:2405.06261v4`):

- Fixed occupancy arrays `m : Fin G → Fin L → ℕ`, active user/grid sets `activeUsers` and
  `activeGrids`, and bounded sample universes `GridDataset m U` and `Dataset m U` (with
  `CompactSpace` instances).
- User-level neighbor relations (`UserNeighbors`, `GridUserNeighbors`), bridges to
  `InformationTheory.AdjacentDatasets`, user-level `ε`-DP (`IsUserDP`, `IsGridUserDP`),
  and `ℓ₁`-sensitivity (`userSensitivity`, `gridScalarSensitivity`).
- Grid sample mean and sample variance estimators (unclipped and clipped).
- The Laplace mechanism (`laplaceMechanism`, `thm_dp`) and parallel/adaptive composition theorems
  (`thm_comp_pi`, `thm_comp_adaptive`, `thm_improvcomp_pi`, `thm_improvcomp_adaptive`,
  `cor_naive_pi`, `cor_naive_adaptive`).
-/

namespace Papers.arxiv_2405_06261

open MeasureTheory InformationTheory

public section

/-! ## Occupancy arrays and bounded dataset universes -/

/-- A single-grid dataset with `L` users, fixed occupancy counts `m : Fin L → ℕ`, and bounded
samples in `[0, U]`. -/
@[ext]
structure GridDataset {L : ℕ} (m : Fin L → ℕ) (U : ℝ) where
  /-- Record values contributed by each user `ℓ` in slot `j`. -/
  samples : (ℓ : Fin L) → Fin (m ℓ) → ℝ
  mem_Icc : ∀ ℓ j, samples ℓ j ∈ Set.Icc 0 U

/-- A multi-grid dataset with `G` grids, `L` users, fixed occupancy array `m : Fin G → Fin L → ℕ`,
and bounded samples in `[0, U]`. -/
@[ext]
structure Dataset {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) where
  /-- Record values contributed by user `ℓ` in grid `g`, slot `j`. -/
  samples : (g : Fin G) → (ℓ : Fin L) → Fin (m g ℓ) → ℝ
  mem_Icc : ∀ g ℓ j, samples g ℓ j ∈ Set.Icc 0 U

/-- Extract the records belonging to grid `g` from a multi-grid dataset. -/
def Dataset.toGrid {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D : Dataset m U) (g : Fin G) : GridDataset (m g) U where
  samples := D.samples g
  mem_Icc := D.mem_Icc g

@[simp]
lemma Dataset.toGrid_samples {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D : Dataset m U) (g : Fin G) : (D.toGrid g).samples = D.samples g := by
  unfold Dataset.toGrid
  rfl

/-- Embed a single-grid dataset as a `1`-grid multi-grid dataset. -/
def gridToDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) : Dataset (fun (_ : Fin 1) ↦ m) U where
  samples _ := D.samples
  mem_Icc _ := D.mem_Icc

@[simp]
lemma gridToDataset_toGrid {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (g : Fin 1) : (gridToDataset D).toGrid g = D := by
  ext ℓ j
  unfold Dataset.toGrid gridToDataset
  rfl

/-- Constant-value single-grid dataset when `c ∈ [0, U]`. -/
def constGridDataset {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (c : ℝ) (hc : c ∈ Set.Icc 0 U) :
    GridDataset m U where
  samples _ _ := c
  mem_Icc _ _ := hc

@[simp]
lemma constGridDataset_samples {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (c : ℝ) (hc : c ∈ Set.Icc 0 U)
    (ℓ : Fin L) (j : Fin (m ℓ)) : (constGridDataset m c hc).samples ℓ j = c := by
  unfold constGridDataset
  rfl

/-- Constant-value multi-grid dataset when `c ∈ [0, U]`. -/
def constDataset {G L : ℕ} (m : Fin G → Fin L → ℕ) {U : ℝ} (c : ℝ) (hc : c ∈ Set.Icc 0 U) :
    Dataset m U where
  samples _ _ _ := c
  mem_Icc _ _ _ := hc

@[simp]
lemma constDataset_samples {G L : ℕ} (m : Fin G → Fin L → ℕ) {U : ℝ} (c : ℝ)
    (hc : c ∈ Set.Icc 0 U) (g : Fin G) (ℓ : Fin L) (j : Fin (m g ℓ)) :
    (constDataset m c hc).samples g ℓ j = c := by
  unfold constDataset
  rfl

lemma nonempty_gridDataset_of_nonneg {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) :
    Nonempty (GridDataset m U) :=
  ⟨constGridDataset m 0 ⟨le_rfl, hU⟩⟩

lemma nonempty_dataset_of_nonneg {G L : ℕ} (m : Fin G → Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) :
    Nonempty (Dataset m U) :=
  ⟨constDataset m 0 ⟨le_rfl, hU⟩⟩

instance instTopologicalSpaceGridDataset {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    TopologicalSpace (GridDataset m U) :=
  TopologicalSpace.induced
    (fun D (p : Σ ℓ : Fin L, Fin (m ℓ)) ↦ (⟨D.samples p.1 p.2, D.mem_Icc p.1 p.2⟩ : Set.Icc 0 U))
    inferInstance

instance instTopologicalSpaceDataset {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) :
    TopologicalSpace (Dataset m U) :=
  TopologicalSpace.induced
    (fun D (p : Σ g : Fin G, Σ ℓ : Fin L, Fin (m g ℓ)) ↦
      (⟨D.samples p.1 p.2.1 p.2.2, D.mem_Icc p.1 p.2.1 p.2.2⟩ : Set.Icc 0 U))
    inferInstance

private def gridSampleHomeomorph {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    GridDataset m U ≃ₜ ((Σ ℓ : Fin L, Fin (m ℓ)) → Set.Icc 0 U) where
  toFun D p := ⟨D.samples p.1 p.2, D.mem_Icc p.1 p.2⟩
  invFun f :=
    { samples := fun ℓ j ↦ (f ⟨ℓ, j⟩).1
      mem_Icc := fun ℓ j ↦ (f ⟨ℓ, j⟩).2 }
  left_inv D := by ext ℓ j; rfl
  right_inv f := by ext p; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    have hId : (fun (f : (Σ ℓ : Fin L, Fin (m ℓ)) → Set.Icc 0 U) (p : Σ ℓ : Fin L, Fin (m ℓ)) ↦
        (⟨(f p).1, (f p).2⟩ : Set.Icc 0 U)) = id := by
      ext f p; rfl
    simpa [Function.comp_def, hId] using continuous_id)

private def datasetSampleHomeomorph {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) :
    Dataset m U ≃ₜ ((Σ g : Fin G, Σ ℓ : Fin L, Fin (m g ℓ)) → Set.Icc 0 U) where
  toFun D p := ⟨D.samples p.1 p.2.1 p.2.2, D.mem_Icc p.1 p.2.1 p.2.2⟩
  invFun f :=
    { samples := fun g ℓ j ↦ (f ⟨g, ℓ, j⟩).1
      mem_Icc := fun g ℓ j ↦ (f ⟨g, ℓ, j⟩).2 }
  left_inv D := by ext g ℓ j; rfl
  right_inv f := by ext p; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    have hId : (fun (f : (Σ g : Fin G, Σ ℓ : Fin L, Fin (m g ℓ)) → Set.Icc 0 U)
        (p : Σ g : Fin G, Σ ℓ : Fin L, Fin (m g ℓ)) ↦
          (⟨(f p).1, (f p).2⟩ : Set.Icc 0 U)) = id := by
      ext f p; rfl
    simpa [Function.comp_def, hId] using continuous_id)

instance instCompactSpaceGridDataset {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    CompactSpace (GridDataset m U) := by
  exact (gridSampleHomeomorph m U).symm.compactSpace

instance instCompactSpaceDataset {G L : ℕ} (m : Fin G → Fin L → ℕ) (U : ℝ) :
    CompactSpace (Dataset m U) := by
  exact (datasetSampleHomeomorph m U).symm.compactSpace

lemma continuous_gridSample {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (ℓ : Fin L) (j : Fin (m ℓ)) :
    Continuous (fun D : GridDataset m U ↦ D.samples ℓ j) := by
  have h1 : Continuous fun f : (Σ ℓ' : Fin L, Fin (m ℓ')) → Set.Icc 0 U ↦
      (f ⟨ℓ, j⟩).1 :=
    continuous_subtype_val.comp (continuous_apply (⟨ℓ, j⟩ : Σ ℓ' : Fin L, Fin (m ℓ')))
  have hEq : (fun D : GridDataset m U ↦ D.samples ℓ j) =
      (fun f : (Σ ℓ' : Fin L, Fin (m ℓ')) → Set.Icc 0 U ↦ (f ⟨ℓ, j⟩).1) ∘
        (gridSampleHomeomorph m U) := by
    ext D; rfl
  rw [hEq]
  exact h1.comp (gridSampleHomeomorph m U).continuous

lemma continuous_datasetSample {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (g : Fin G) (ℓ : Fin L) (j : Fin (m g ℓ)) :
    Continuous (fun D : Dataset m U ↦ D.samples g ℓ j) := by
  have h1 : Continuous fun f : (Σ g' : Fin G, Σ ℓ' : Fin L, Fin (m g' ℓ')) → Set.Icc 0 U ↦
      (f ⟨g, ℓ, j⟩).1 :=
    continuous_subtype_val.comp
      (continuous_apply (⟨g, ℓ, j⟩ : Σ g' : Fin G, Σ ℓ' : Fin L, Fin (m g' ℓ')))
  have hEq : (fun D : Dataset m U ↦ D.samples g ℓ j) =
      (fun f : (Σ g' : Fin G, Σ ℓ' : Fin L, Fin (m g' ℓ')) → Set.Icc 0 U ↦
        (f ⟨g, ℓ, j⟩).1) ∘ (datasetSampleHomeomorph m U) := by
    ext D; rfl
  rw [hEq]
  exact h1.comp (datasetSampleHomeomorph m U).continuous

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using continuous_const
    · intro a s ha hs
      have hadd : Continuous fun x ↦ f a x + ∑ i ∈ s, f i x := (hf a).add hs
      simpa [Finset.sum_insert ha] using hadd
  exact h Finset.univ

/-- Users contributing at least one sample to grid `g` (`\mathcal{L}_g`). -/
def activeUsers {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) : Finset (Fin L) :=
  Finset.univ.filter (fun ℓ ↦ 0 < m g ℓ)

lemma mem_activeUsers_iff {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) (ℓ : Fin L) :
    ℓ ∈ activeUsers m g ↔ 0 < m g ℓ := by
  simp [activeUsers]

/-- Grids to which user `ℓ` contributes at least one sample (`\mathcal{G}_\ell`). -/
def activeGrids {G L : ℕ} (m : Fin G → Fin L → ℕ) (ℓ : Fin L) : Finset (Fin G) :=
  Finset.univ.filter (fun g ↦ 0 < m g ℓ)

lemma mem_activeGrids_iff {G L : ℕ} (m : Fin G → Fin L → ℕ) (ℓ : Fin L) (g : Fin G) :
    g ∈ activeGrids m ℓ ↔ 0 < m g ℓ := by
  simp [activeGrids]

/-- Total samples contributed by user `ℓ` across all grids (`m_\ell`). -/
def userTotalSamples {G L : ℕ} (m : Fin G → Fin L → ℕ) (ℓ : Fin L) : ℕ :=
  ∑ g : Fin G, m g ℓ

lemma userTotalSamples_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (ℓ : Fin L) :
    userTotalSamples m ℓ = ∑ g : Fin G, m g ℓ := by
  unfold userTotalSamples
  rfl

/-- Total samples in grid `g`. -/
def gridTotalSamples {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) : ℕ :=
  ∑ ℓ : Fin L, m g ℓ

lemma gridTotalSamples_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) :
    gridTotalSamples m g = ∑ ℓ : Fin L, m g ℓ := by
  unfold gridTotalSamples
  rfl

/-- Maximum contribution of any user in grid `g` (`m_g^\star`). -/
def gridMaxContrib {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) : ℕ :=
  Finset.univ.sup (fun ℓ ↦ m g ℓ)

lemma le_gridMaxContrib {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) (ℓ : Fin L) :
    m g ℓ ≤ gridMaxContrib m g := by
  unfold gridMaxContrib
  exact Finset.le_sup (Finset.mem_univ ℓ)

lemma gridMaxContrib_eq_sup_activeUsers {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) :
    gridMaxContrib m g = (activeUsers m g).sup (fun ℓ ↦ m g ℓ) := by
  unfold gridMaxContrib
  apply le_antisymm
  · refine Finset.sup_le fun ℓ _ ↦ ?_
    by_cases h : 0 < m g ℓ
    · exact Finset.le_sup ((mem_activeUsers_iff m g ℓ).mpr h)
    · have h0 : m g ℓ = 0 := Nat.eq_zero_of_not_pos h
      simp [h0]
  · exact Finset.sup_mono (Finset.filter_subset _ _)

/-- Total samples in a single grid (`\sum_\ell m_\ell`). -/
def singleTotalSamples {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  ∑ ℓ : Fin L, m ℓ

lemma singleTotalSamples_def {L : ℕ} (m : Fin L → ℕ) :
    singleTotalSamples m = ∑ ℓ : Fin L, m ℓ := by
  unfold singleTotalSamples
  rfl

/-- Maximum contribution of any user in a single grid (`m^\star`). -/
def singleMaxContrib {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  Finset.univ.sup m

lemma le_singleMaxContrib {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) :
    m ℓ ≤ singleMaxContrib m := by
  unfold singleMaxContrib
  exact Finset.le_sup (Finset.mem_univ ℓ)

lemma exists_eq_singleMaxContrib {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) :
    ∃ ℓ : Fin L, m ℓ = singleMaxContrib m := by
  unfold singleMaxContrib
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨ℓ, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
  refine ⟨ℓ, ?_⟩
  rw [← hmax]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le Finset.univ_nonempty m fun i hi ↦ Finset.le_sup hi
  · exact Finset.sup_le fun i hi ↦ Finset.le_sup' m hi

/-- Minimum contribution of any user in a single grid (`m_\star`), `0` if `L = 0`. -/
def singleMinContrib {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  if h : (Finset.univ : Finset (Fin L)).Nonempty then Finset.univ.inf' h m else 0

lemma singleMinContrib_le {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) :
    singleMinContrib m ≤ m ℓ := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨ℓ, Finset.mem_univ ℓ⟩
  unfold singleMinContrib
  rw [dite_eq_left hne]
  exact Finset.inf'_le m (Finset.mem_univ ℓ)

lemma singleMinContrib_le_singleMaxContrib {L : ℕ} (m : Fin L → ℕ) :
    singleMinContrib m ≤ singleMaxContrib m := by
  by_cases hL : L = 0
  · subst hL
    simp [singleMinContrib]
  · have hpos : 0 < L := Nat.pos_of_ne_zero hL
    exact (singleMinContrib_le m ⟨0, hpos⟩).trans (le_singleMaxContrib m ⟨0, hpos⟩)

/-- Maximum number of grids occupied by any user (`G_1 = \max_\ell G_\ell`). -/
def maxUserGrids {G L : ℕ} (m : Fin G → Fin L → ℕ) : ℕ :=
  Finset.univ.sup (fun ℓ ↦ (activeGrids m ℓ).card)

lemma card_activeGrids_le_maxUserGrids {G L : ℕ} (m : Fin G → Fin L → ℕ) (ℓ : Fin L) :
    (activeGrids m ℓ).card ≤ maxUserGrids m := by
  unfold maxUserGrids
  exact Finset.le_sup (f := fun ℓ' ↦ (activeGrids m ℓ').card) (Finset.mem_univ ℓ)

/-! ## User-level neighbors, DP, and sensitivity -/

/-- Two multi-grid datasets agree outside user `ℓ₀`. -/
def UserDiffersAt {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : Dataset m U) (ℓ₀ : Fin L) : Prop :=
  ∀ g ℓ, ℓ ≠ ℓ₀ → D₁.samples g ℓ = D₂.samples g ℓ

/-- Two multi-grid datasets are user-level neighbors (`\mathcal{D}_1 \sim \mathcal{D}_2`). -/
def UserNeighbors {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : Dataset m U) : Prop :=
  ∃ ℓ₀ : Fin L, UserDiffersAt D₁ D₂ ℓ₀

lemma userNeighbors_symm {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {D₁ D₂ : Dataset m U} (h : UserNeighbors D₁ D₂) : UserNeighbors D₂ D₁ := by
  rcases h with ⟨ℓ₀, hℓ₀⟩
  exact ⟨ℓ₀, fun g ℓ hne ↦ (hℓ₀ g ℓ hne).symm⟩

/-- Two single-grid datasets agree outside user `ℓ₀`. -/
def GridUserDiffersAt {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : GridDataset m U) (ℓ₀ : Fin L) : Prop :=
  ∀ ℓ, ℓ ≠ ℓ₀ → D₁.samples ℓ = D₂.samples ℓ

/-- Two single-grid datasets are user-level neighbors. -/
def GridUserNeighbors {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : GridDataset m U) : Prop :=
  ∃ ℓ₀ : Fin L, GridUserDiffersAt D₁ D₂ ℓ₀

lemma gridUserNeighbors_symm {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {D₁ D₂ : GridDataset m U} (h : GridUserNeighbors D₁ D₂) : GridUserNeighbors D₂ D₁ := by
  rcases h with ⟨ℓ₀, hℓ₀⟩
  exact ⟨ℓ₀, fun ℓ hne ↦ (hℓ₀ ℓ hne).symm⟩

lemma UserNeighbors.toGrid {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {D₁ D₂ : Dataset m U} (h : UserNeighbors D₁ D₂) (g : Fin G) :
    GridUserNeighbors (D₁.toGrid g) (D₂.toGrid g) := by
  rcases h with ⟨ℓ₀, hℓ₀⟩
  exact ⟨ℓ₀, fun ℓ hne ↦ hℓ₀ g ℓ hne⟩

/-- Encode a multi-grid dataset as a user-indexed table `Fin L → (Fin G → ℕ → ℝ)` for bridging
with `InformationTheory.AdjacentDatasets`. -/
def Dataset.toUserTable {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D : Dataset m U) : Fin L → (Fin G → ℕ → ℝ) :=
  fun ℓ g j ↦ if h : j < m g ℓ then D.samples g ℓ ⟨j, h⟩ else 0

lemma Dataset.toUserTable_injective {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} :
    Function.Injective (Dataset.toUserTable (m := m) (U := U)) := by
  intro D₁ D₂ hEq
  ext g ℓ j
  have hfun := congrFun (congrFun (congrFun hEq ℓ) g) j.1
  simpa [Dataset.toUserTable, j.2] using hfun

lemma userNeighbors_iff_adjacentDatasets {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : Dataset m U) :
    UserNeighbors D₁ D₂ ↔ AdjacentDatasets D₁.toUserTable D₂.toUserTable := by
  rw [adjacentDatasets_iff]
  constructor
  · rintro ⟨ℓ₀, hℓ₀⟩
    refine ⟨ℓ₀, fun ℓ hne ↦ ?_⟩
    funext g j
    simp [Dataset.toUserTable, hℓ₀ g ℓ hne]
  · rintro ⟨ℓ₀, hℓ₀⟩
    refine ⟨ℓ₀, fun g ℓ hne ↦ ?_⟩
    funext j
    have hfun := congrFun (congrFun (hℓ₀ ℓ hne) g) j.1
    simpa [Dataset.toUserTable, j.2] using hfun

/-- User-level `ε`-differential privacy (`prelim.tex:66-71`) phrased via
`InformationTheory.IsApproxIndistinguishable`. -/
def IsUserDP {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} {Y : Type*} [MeasurableSpace Y]
    (M : Dataset m U → Measure Y) (ε : ℝ) : Prop :=
  ∀ D₁ D₂ : Dataset m U, UserNeighbors D₁ D₂ → IsApproxIndistinguishable ε 0 (M D₁) (M D₂)

lemma isUserDP_def {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} {Y : Type*} [MeasurableSpace Y]
    (M : Dataset m U → Measure Y) (ε : ℝ) :
    IsUserDP M ε =
      (∀ D₁ D₂ : Dataset m U, UserNeighbors D₁ D₂ →
        IsApproxIndistinguishable ε 0 (M D₁) (M D₂)) := by
  unfold IsUserDP
  rfl

lemma IsUserDP.mono {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} {Y : Type*} [MeasurableSpace Y]
    {M : Dataset m U → Measure Y} {ε₁ ε₂ : ℝ} (h : IsUserDP M ε₁) (hε : ε₁ ≤ ε₂) :
    IsUserDP M ε₂ :=
  fun D₁ D₂ hN ↦ (h D₁ D₂ hN).mono hε le_rfl

lemma isUserDP_of_isDifferentiallyPrivate {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y] {A : (Fin L → Fin G → ℕ → ℝ) → Measure Y} {ε : ℝ}
    (hA : IsDifferentiallyPrivate A ε 0) :
    IsUserDP (fun D : Dataset m U ↦ A D.toUserTable) ε := by
  intro D₁ D₂ hN
  exact (isDifferentiallyPrivate_iff _ _ _).mp hA D₁.toUserTable D₂.toUserTable
    ((userNeighbors_iff_adjacentDatasets D₁ D₂).mp hN)

/-- User-level `ε`-DP on a single grid. -/
def IsGridUserDP {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {Y : Type*} [MeasurableSpace Y]
    (M : GridDataset m U → Measure Y) (ε : ℝ) : Prop :=
  ∀ D₁ D₂ : GridDataset m U, GridUserNeighbors D₁ D₂ →
    IsApproxIndistinguishable ε 0 (M D₁) (M D₂)

lemma isGridUserDP_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {Y : Type*} [MeasurableSpace Y]
    (M : GridDataset m U → Measure Y) (ε : ℝ) :
    IsGridUserDP M ε =
      (∀ D₁ D₂ : GridDataset m U, GridUserNeighbors D₁ D₂ →
        IsApproxIndistinguishable ε 0 (M D₁) (M D₂)) := by
  unfold IsGridUserDP
  rfl

lemma isUserDP_comp_toGrid {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y] (g : Fin G) {M : GridDataset (m g) U → Measure Y} {ε : ℝ}
    (hM : IsGridUserDP M ε) : IsUserDP (fun D : Dataset m U ↦ M (D.toGrid g)) ε :=
  fun _ _ hN ↦ hM _ _ (hN.toGrid g)

/-- The `ℓ₁`-norm `∑ i, |u i|` (`prelim.tex:3`). -/
def l1Norm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |u i|

lemma l1Norm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ l1Norm u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Norm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : l1Norm (u - v) = l1Norm (v - u) := by
  simp [l1Norm, abs_sub_comm]

/-- User-level `ℓ₁`-sensitivity `Δ_θ` (`prelim.tex:74-78`) for a vector-valued query. -/
noncomputable def userSensitivity {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) : ℝ :=
  sSup { r : ℝ | ∃ D₁ D₂ : Dataset m U, UserNeighbors D₁ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) }

/-- User-level `ℓ₁`-sensitivity on a single grid for a vector-valued query. -/
noncomputable def gridUserSensitivity {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → (Fin d → ℝ)) : ℝ :=
  sSup { r : ℝ | ∃ D₁ D₂ : GridDataset m U, GridUserNeighbors D₁ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) }

/-- Scalar user-level sensitivity on a single grid (`|θ(D₁) - θ(D₂)|`). -/
noncomputable def gridScalarSensitivity {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ D₁ D₂ : GridDataset m U, GridUserNeighbors D₁ D₂ ∧ r = |θ D₁ - θ D₂| }

lemma userSensitivity_nonneg {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) : 0 ≤ userSensitivity θ := by
  apply Real.sSup_nonneg
  rintro _ ⟨D₁, D₂, _, rfl⟩
  exact l1Norm_nonneg _

lemma gridScalarSensitivity_nonneg {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) : 0 ≤ gridScalarSensitivity θ := by
  apply Real.sSup_nonneg
  rintro _ ⟨D₁, D₂, _, rfl⟩
  exact abs_nonneg _

lemma bddAbove_gridScalarSensitivity {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {θ : GridDataset m U → ℝ} (hθ : Continuous θ) :
    BddAbove
      { r : ℝ | ∃ D₁ D₂ : GridDataset m U, GridUserNeighbors D₁ D₂ ∧ r = |θ D₁ - θ D₂| } := by
  have hcomp : IsCompact (Set.univ : Set (GridDataset m U × GridDataset m U)) := isCompact_univ
  have hcont : Continuous (fun p : GridDataset m U × GridDataset m U ↦ |θ p.1 - θ p.2|) :=
    ((hθ.comp continuous_fst).sub (hθ.comp continuous_snd)).abs
  obtain ⟨C, hC⟩ := (hcomp.image hcont).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨D₁, D₂, _, rfl⟩
  exact hC ⟨(D₁, D₂), Set.mem_univ _, rfl⟩

lemma abs_sub_le_gridScalarSensitivity {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {θ : GridDataset m U → ℝ} (hθ : Continuous θ)
    {D₁ D₂ : GridDataset m U} (hN : GridUserNeighbors D₁ D₂) :
    |θ D₁ - θ D₂| ≤ gridScalarSensitivity θ :=
  le_csSup (bddAbove_gridScalarSensitivity hθ) ⟨D₁, D₂, hN, rfl⟩

lemma l1Norm_sub_le_userSensitivity {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {θ : Dataset m U → (Fin d → ℝ)} (hθ : Continuous θ)
    {D₁ D₂ : Dataset m U} (hN : UserNeighbors D₁ D₂) :
    l1Norm (θ D₁ - θ D₂) ≤ userSensitivity θ := by
  have hcomp : IsCompact (Set.univ : Set (Dataset m U × Dataset m U)) := isCompact_univ
  have hcont : Continuous (fun p : Dataset m U × Dataset m U ↦ l1Norm (θ p.1 - θ p.2)) :=
    continuous_sum_univ fun i ↦
      (((continuous_apply i).comp (hθ.comp continuous_fst)).sub
        ((continuous_apply i).comp (hθ.comp continuous_snd))).abs
  obtain ⟨C, hC⟩ := (hcomp.image hcont).bddAbove
  refine le_csSup ⟨C, ?_⟩ ⟨D₁, D₂, hN, rfl⟩
  rintro _ ⟨A, B, _, rfl⟩
  exact hC ⟨(A, B), Set.mem_univ _, rfl⟩

/-- When `U > 0` and at least one cell is positive, strict neighbor pairs (`D₁ ≠ D₂`) yield
the same sensitivity supremum as `UserNeighbors`. -/
lemma userSensitivity_eq_sSup_strict {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (hU : 0 < U) (hm : ∃ g ℓ, 0 < m g ℓ) (θ : Dataset m U → (Fin d → ℝ)) :
    userSensitivity θ =
      sSup { r : ℝ | ∃ D₁ D₂ : Dataset m U,
        UserNeighbors D₁ D₂ ∧ D₁ ≠ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) } := by
  rcases hm with ⟨g₀, ℓ₀, hm₀⟩
  let D₀ : Dataset m U :=
    { samples := fun _ _ _ ↦ 0
      mem_Icc := fun _ _ _ ↦ ⟨le_rfl, hU.le⟩ }
  let D₁ : Dataset m U :=
    { samples := fun g ℓ j ↦ if ℓ = ℓ₀ then U else 0
      mem_Icc := fun g ℓ j ↦ by split_ifs <;> simp [hU.le] }
  have hne₀ : D₁ ≠ D₀ := by
    intro heq
    have hval := congrFun (congrFun (congrFun (congrArg Dataset.samples heq) g₀) ℓ₀) ⟨0, hm₀⟩
    dsimp only [D₁, D₀] at hval
    rw [ite_eq_left rfl] at hval
    linarith
  have hN₀ : UserNeighbors D₁ D₀ := ⟨ℓ₀, fun g ℓ hne ↦ by
    funext j
    dsimp only [D₁, D₀]
    rw [ite_eq_right hne]⟩
  have hne_set :
      ({ r : ℝ | ∃ D₁ D₂ : Dataset m U,
        UserNeighbors D₁ D₂ ∧ D₁ ≠ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) }).Nonempty :=
    ⟨l1Norm (θ D₁ - θ D₀), D₁, D₀, hN₀, hne₀, rfl⟩
  by_cases hbdd : BddAbove
      { r : ℝ | ∃ D₁ D₂ : Dataset m U, UserNeighbors D₁ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) }
  · refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
      · rintro r ⟨A, B, hN, rfl⟩
        by_cases hAB : A = B
        · subst hAB
          simpa [l1Norm] using Real.sSup_nonneg fun x hx ↦ by
            rcases hx with ⟨_, _, _, _, rfl⟩; exact l1Norm_nonneg _
        · have hsub :
              { r : ℝ | ∃ D₁ D₂ : Dataset m U,
                UserNeighbors D₁ D₂ ∧ D₁ ≠ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) } ⊆
              { r : ℝ | ∃ D₁ D₂ : Dataset m U,
                UserNeighbors D₁ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) } := by
            rintro _ ⟨A', B', h', _, hEq⟩; exact ⟨A', B', h', hEq⟩
          exact le_csSup (hbdd.mono hsub) ⟨A, B, hN, hAB, rfl⟩
      · rintro _ ⟨_, _, _, _, rfl⟩; exact l1Norm_nonneg _
    · refine csSup_le hne_set ?_
      rintro _ ⟨A, B, hN, _, rfl⟩
      exact le_csSup hbdd ⟨A, B, hN, rfl⟩
  · have hbdd' : ¬ BddAbove { r : ℝ | ∃ D₁ D₂ : Dataset m U,
        UserNeighbors D₁ D₂ ∧ D₁ ≠ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) } := by
      intro hb
      rcases hb with ⟨C, hC⟩
      apply hbdd
      refine ⟨max C 0, ?_⟩
      rintro _ ⟨A, B, hN, rfl⟩
      by_cases hAB : A = B
      · subst hAB; simp [l1Norm]
      · exact le_max_of_le_left (hC ⟨A, B, hN, hAB, rfl⟩)
    rw [userSensitivity, Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd']

/-! ## Grid sample mean and sample variance estimators -/

/-- Sample mean on a single grid (`eq:meang`, `prelim.tex:52`). -/
noncomputable def singleMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j) / (singleTotalSamples m : ℝ)

/-- Sample variance on a single grid (`eq:varg`, `prelim.tex:57`). -/
noncomputable def singleVar {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), (D.samples ℓ j - singleMean D) ^ 2) /
    (singleTotalSamples m : ℝ)

/-- Clipped sample mean on a single grid (`eq:meanarr`, `pseudo-user.tex:145`). -/
noncomputable def singleClippedMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), if (j : ℕ) < Γ ℓ then D.samples ℓ j else 0) /
    ((∑ ℓ : Fin L, min (Γ ℓ) (m ℓ) : ℕ) : ℝ)

/-- Clipped sample variance on a single grid (`eq:vararr`, `pseudo-user.tex:152`). -/
noncomputable def singleClippedVar {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (m ℓ),
    if (j : ℕ) < Γ ℓ then (D.samples ℓ j - singleClippedMean Γ D) ^ 2 else 0) /
    ((∑ ℓ : Fin L, min (Γ ℓ) (m ℓ) : ℕ) : ℝ)

/-- Sample mean on grid `g` (`\mu_g(\mathcal{D})`). -/
noncomputable def gridMean {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D : Dataset m U) (g : Fin G) : ℝ :=
  singleMean (D.toGrid g)

/-- Sample variance on grid `g` (`\textsf{Var}_g(\mathcal{D})`). -/
noncomputable def gridVar {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D : Dataset m U) (g : Fin G) : ℝ :=
  singleVar (D.toGrid g)

/-- Two-dimensional grid statistic vector
`f_g(\mathcal{D}) = (\mu_g(\mathcal{D}), \textsf{Var}_g(\mathcal{D}))`
(`eq:fg`, `prelim.tex:43-47`). -/
noncomputable def gridStats {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D : Dataset m U) (g : Fin G) : Fin 2 → ℝ :=
  ![gridMean D g, gridVar D g]

/-- Full multi-grid statistic family `f(\mathcal{D}) = (f_g(\mathcal{D}))_{g \in \mathcal{G}}`
(`eq:f`, `prelim.tex:38`). -/
noncomputable def fullStats {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D : Dataset m U) : Fin G → (Fin 2 → ℝ) :=
  fun g ↦ gridStats D g

lemma continuous_singleMean {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    Continuous (singleMean (m := m) (U := U)) :=
  (continuous_sum_univ fun ℓ ↦
    continuous_sum_univ fun j ↦ continuous_gridSample ℓ j).div_const _

lemma continuous_singleVar {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    Continuous (singleVar (m := m) (U := U)) :=
  (continuous_sum_univ fun ℓ ↦
    continuous_sum_univ fun j ↦
      ((continuous_gridSample ℓ j).sub (continuous_singleMean m U)).pow 2).div_const _

lemma continuous_singleClippedMean {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    Continuous (singleClippedMean (m := m) (U := U) Γ) := by
  refine Continuous.div_const ?_ _
  refine continuous_sum_univ fun ℓ ↦ continuous_sum_univ fun j ↦ ?_
  by_cases h : (j : ℕ) < Γ ℓ
  · simp only [ite_eq_left h]; exact continuous_gridSample ℓ j
  · simp only [ite_eq_right h]; exact continuous_const

lemma continuous_singleClippedVar {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    Continuous (singleClippedVar (m := m) (U := U) Γ) := by
  refine Continuous.div_const ?_ _
  refine continuous_sum_univ fun ℓ ↦ continuous_sum_univ fun j ↦ ?_
  by_cases h : (j : ℕ) < Γ ℓ
  · simp only [ite_eq_left h]
    exact ((continuous_gridSample ℓ j).sub (continuous_singleClippedMean m U Γ)).pow 2
  · simp only [ite_eq_right h]; exact continuous_const

lemma singleMean_mem_Icc {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hm : 0 < singleTotalSamples m) (D : GridDataset m U) :
    singleMean D ∈ Set.Icc 0 U := by
  have hden : (0 : ℝ) < (singleTotalSamples m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_nonneg : 0 ≤ ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j :=
    Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦ (D.mem_Icc ℓ j).1
  have hsum_le : ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j ≤
      (singleTotalSamples m : ℝ) * U := by
    calc
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j
        ≤ ∑ ℓ : Fin L, ∑ _j : Fin (m ℓ), U :=
          Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun j _ ↦ (D.mem_Icc ℓ j).2
      _ = (singleTotalSamples m : ℝ) * U := by
          simp [singleTotalSamples, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
  constructor
  · exact div_nonneg hsum_nonneg hden.le
  · exact (div_le_iff₀ hden).mpr (by simpa [mul_comm] using hsum_le)

lemma singleVar_nonneg {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) :
    0 ≤ singleVar D :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-! ## Laplace mechanism (`thm:dp`) and composition (`thm:comp`, `thm:improvcomp`, `cor:naive`) -/

/-- The Laplace mechanism `M^{\mathrm{Lap}}(\mathcal{D}) = \theta(\mathcal{D}) + Z` with
`Z_i \sim \mathrm{Lap}(\Delta / \epsilon)` (`prelim.tex:89-93`); when `Δ = 0` it outputs
the deterministic point mass at `θ(\mathcal{D})`. -/
noncomputable def laplaceMechanism {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) (Δ ε : ℝ) (D : Dataset m U) : Measure (Fin d → ℝ) :=
  if Δ = 0 then Measure.dirac (θ D) else laplacePiMeasure (θ D) (Δ / ε)

lemma laplaceMechanism_of_pos {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) {Δ : ℝ} (hΔ : 0 < Δ) (ε : ℝ) (D : Dataset m U) :
    laplaceMechanism θ Δ ε D = laplacePiMeasure (θ D) (Δ / ε) := by
  unfold laplaceMechanism
  exact ite_eq_right hΔ.ne'

lemma laplaceMechanism_zero {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) (ε : ℝ) (D : Dataset m U) :
    laplaceMechanism θ 0 ε D = Measure.dirac (θ D) := by
  unfold laplaceMechanism
  exact ite_eq_left rfl

lemma isProbabilityMeasure_laplaceMechanism {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε) (D : Dataset m U) :
    IsProbabilityMeasure (laplaceMechanism θ Δ ε D) := by
  by_cases h0 : Δ = 0
  · subst h0; rw [laplaceMechanism_zero]; infer_instance
  · have hpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h0)
    rw [laplaceMechanism_of_pos θ hpos]
    exact isProbabilityMeasure_laplacePiMeasure (div_pos hpos hε) (θ D)

/-- **Theorem (`thm:dp`, `prelim.tex:87-94`)**: The Laplace mechanism tuned to sensitivity `Δ`
and privacy parameter `ε > 0` is user-level `ε`-DP. -/
theorem thm_dp {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hθ : ∀ D₁ D₂ : Dataset m U, UserNeighbors D₁ D₂ → l1Norm (θ D₁ - θ D₂) ≤ Δ) :
    IsUserDP (laplaceMechanism θ Δ ε) ε := by
  intro D₁ D₂ hN
  have hle : l1Norm (θ D₁ - θ D₂) ≤ Δ := hθ D₁ D₂ hN
  by_cases h0 : Δ = 0
  · subst h0
    have hzero : l1Norm (θ D₁ - θ D₂) = 0 := le_antisymm hle (l1Norm_nonneg _)
    have heq : θ D₁ = θ D₂ := by
      funext i
      have hi : |θ D₁ i - θ D₂ i| = 0 := by
        have hsum := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          fun j _ ↦ abs_nonneg (θ D₁ j - θ D₂ j)
        exact hsum.mp hzero i (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hi)
    rw [laplaceMechanism_zero, laplaceMechanism_zero, heq]
    have hself : IsApproxIndistinguishable 0 0 (Measure.dirac (θ D₂)) (Measure.dirac (θ D₂)) := by
      rw [isApproxIndistinguishable_iff_forall]
      intro E _; simp
    exact hself.mono hε.le le_rfl
  · have hpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h0)
    have hb : 0 < Δ / ε := div_pos hpos hε
    rw [laplaceMechanism_of_pos θ hpos, laplaceMechanism_of_pos θ hpos]
    have hpi := isApproxIndistinguishable_laplacePiMeasure (ι := Fin d) hb (θ D₁) (θ D₂)
    refine hpi.mono ?_ le_rfl
    have hdiv : (∑ i : Fin d, |θ D₁ i - θ D₂ i|) / (Δ / ε) ≤ Δ / (Δ / ε) :=
      div_le_div_of_nonneg_right hle hb.le
    simpa [div_div_eq_mul_div, hpos.ne'] using hdiv

/-- **Corollary of `thm:dp` for continuous queries**: Using `Δ = userSensitivity θ`. -/
theorem thm_dp_userSensitivity {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {θ : Dataset m U → (Fin d → ℝ)} (hθ : Continuous θ) {ε : ℝ} (hε : 0 < ε) :
    IsUserDP (laplaceMechanism θ (userSensitivity θ) ε) ε :=
  thm_dp θ (userSensitivity_nonneg θ) hε fun _ _ hN ↦ l1Norm_sub_le_userSensitivity hθ hN

/-- Scalar Laplace mechanism using `TauCeti.Probability.laplaceMeasure`. -/
noncomputable def laplaceScalarMechanism {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → ℝ) (Δ ε : ℝ) (D : Dataset m U) : Measure ℝ :=
  if Δ = 0 then Measure.dirac (θ D) else TauCeti.Probability.laplaceMeasure (θ D) (Δ / ε)

theorem isUserDP_laplaceScalarMechanism {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → ℝ) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hθ : ∀ D₁ D₂ : Dataset m U, UserNeighbors D₁ D₂ → |θ D₁ - θ D₂| ≤ Δ) :
    IsUserDP (laplaceScalarMechanism θ Δ ε) ε := by
  intro D₁ D₂ hN
  have hle : |θ D₁ - θ D₂| ≤ Δ := hθ D₁ D₂ hN
  by_cases h0 : Δ = 0
  · subst h0
    have heq : θ D₁ = θ D₂ := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
    simp only [laplaceScalarMechanism, ↓reduceIte, heq]
    have hself : IsApproxIndistinguishable 0 0 (Measure.dirac (θ D₂)) (Measure.dirac (θ D₂)) := by
      rw [isApproxIndistinguishable_iff_forall]; intro E _; simp
    exact hself.mono hε.le le_rfl
  · have hpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h0)
    have hb : 0 < Δ / ε := div_pos hpos hε
    simp only [laplaceScalarMechanism, ite_eq_right hpos.ne']
    refine (isApproxIndistinguishable_laplaceMeasure hb (θ D₁) (θ D₂)).mono ?_ le_rfl
    have hdiv : |θ D₁ - θ D₂| / (Δ / ε) ≤ Δ / (Δ / ε) :=
      div_le_div_of_nonneg_right hle hb.le
    simpa [div_div_eq_mul_div, hpos.ne'] using hdiv

/-- Sequential (adaptive) composition of `k` mechanisms producing a transcript in `Fin k → Y`. -/
noncomputable def adaptiveCompose {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y] :
    (k : ℕ) → ((i : Fin k) → Dataset m U → (Fin i → Y) → Measure Y) →
      Dataset m U → Measure (Fin k → Y)
  | 0, _, _ => Measure.dirac Fin.elim0
  | k + 1, M, D =>
      (adaptiveCompose k (fun i ↦ M i.castSucc) D).bind fun hist ↦
        (M (Fin.last k) D hist).map (Fin.snoc (α := fun _ ↦ Y) hist)

lemma adaptiveCompose_succ {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (M : (i : Fin (k + 1)) → Dataset m U → (Fin i → Y) → Measure Y) (D : Dataset m U) :
    adaptiveCompose (k + 1) M D =
      (adaptiveCompose k (fun i ↦ M i.castSucc) D).bind fun hist ↦
        (M (Fin.last k) D hist).map (Fin.snoc (α := fun _ ↦ Y) hist) := by
  rw [adaptiveCompose]

private lemma measurable_prodMk_preimage {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {Q : Θ₁ → Measure Θ₂} (hQm : Measurable Q)
    (hQfin : ∀ x, IsFiniteMeasure (Q x)) {E : Set (Θ₁ × Θ₂)} (hE : MeasurableSet E) :
    Measurable fun x ↦ Q x (Prod.mk x ⁻¹' E) := by
  induction E, hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hs
    classical
    have hEq : (fun x ↦ Q x (Prod.mk x ⁻¹' (A ×ˢ B))) =
        A.indicator (fun x ↦ Q x B) := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, Set.indicator]
    rw [hEq]
    exact ((Measure.measurable_coe hB).comp hQm).indicator hA
  | compl s hs ihs =>
    have hEq : (fun x ↦ Q x (Prod.mk x ⁻¹' sᶜ)) =
        fun x ↦ Q x Set.univ - Q x (Prod.mk x ⁻¹' s) := by
      ext x
      rw [Set.preimage_compl,
        measure_compl (measurable_prodMk_left hs) (measure_ne_top (Q x) _)]
    rw [hEq]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hQm).sub ihs
  | iUnion f hfd hfm ihf =>
    have hEq : (fun x ↦ Q x (Prod.mk x ⁻¹' ⋃ i, f i)) =
        fun x ↦ ∑' i, Q x (Prod.mk x ⁻¹' f i) := by
      ext x
      rw [Set.preimage_iUnion, measure_iUnion]
      · exact hfd.mono fun _ _ h ↦ h.preimage _
      · exact fun i ↦ measurable_prodMk_left (hfm i)
    rw [hEq]
    exact Measurable.tsum ihf

private lemma measurable_map_prodMk {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {Q : Θ₁ → Measure Θ₂} (hQm : Measurable Q)
    (hQfin : ∀ x, IsFiniteMeasure (Q x)) :
    Measurable fun x ↦ (Q x).map (Prod.mk x) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  simp_rw [Measure.map_apply measurable_prodMk_left hE]
  exact measurable_prodMk_preimage hQm hQfin hE

private lemma measurable_finSnoc {Y : Type*} [MeasurableSpace Y] (k : ℕ) :
    Measurable (fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · have hEq : (fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2 (Fin.last k)) =
        Prod.snd := by
      ext p; simp
    rw [hEq]
    exact measurable_snd
  · intro j
    have : (fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2 j.castSucc) =
        fun p ↦ p.1 j := by
      ext p; simp
    rw [this]
    exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_map_finSnoc {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    {Q : (Fin k → Y) → Measure Y} (hQm : Measurable Q) (hQfin : ∀ x, IsFiniteMeasure (Q x)) :
    Measurable fun hist : Fin k → Y ↦ (Q hist).map (Fin.snoc (α := fun _ ↦ Y) hist) := by
  have hEq : (fun hist : Fin k → Y ↦ (Q hist).map (Fin.snoc (α := fun _ ↦ Y) hist)) =
      fun hist ↦ ((Q hist).map (Prod.mk hist)).map
        (fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2) := by
    ext hist
    rw [Measure.map_map (measurable_finSnoc k) measurable_prodMk_left]
    rfl
  rw [hEq]
  exact (Measure.measurable_map _ (measurable_finSnoc k)).comp (measurable_map_prodMk hQm hQfin)

lemma isProbabilityMeasure_adaptiveCompose {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y] :
    ∀ (k : ℕ) (M : (i : Fin k) → Dataset m U → (Fin i → Y) → Measure Y)
      (_hProb : ∀ i D hist, IsProbabilityMeasure (M i D hist))
      (_hMeas : ∀ i D, Measurable (M i D)),
      ∀ D, IsProbabilityMeasure (adaptiveCompose k M D)
  | 0, _, _, _, _ => by
      simp only [adaptiveCompose]; infer_instance
  | k + 1, M, hProb, hMeas, D => by
      have : IsProbabilityMeasure (adaptiveCompose k (fun i ↦ M i.castSucc) D) :=
        isProbabilityMeasure_adaptiveCompose k (fun i ↦ M i.castSucc)
          (fun i ↦ hProb i.castSucc) (fun i ↦ hMeas i.castSucc) D
      have hqm : Measurable
          (fun hist ↦ (M (Fin.last k) D hist).map (Fin.snoc (α := fun _ ↦ Y) hist)) :=
        measurable_map_finSnoc k (hMeas (Fin.last k) D) fun hist ↦ by
          have := hProb (Fin.last k) D hist; infer_instance
      constructor
      rw [adaptiveCompose_succ]
      erw [Measure.bind_apply MeasurableSet.univ hqm.aemeasurable]
      have hconst : ∀ hist : Fin ↑(Fin.last k) → Y,
          (M (Fin.last k) D hist).map (Fin.snoc (α := fun _ ↦ Y) hist) Set.univ = 1 := by
        intro hist
        have := hProb (Fin.last k) D hist
        erw [Measure.map_apply
          ((measurable_finSnoc k).comp measurable_prodMk_left) MeasurableSet.univ]
        simp
      simp [hconst]

private lemma adaptiveCompose_eq_map_bindProd {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (M : (i : Fin (k + 1)) → Dataset m U → (Fin i → Y) → Measure Y)
    (hProb : ∀ i D hist, IsProbabilityMeasure (M i D hist))
    (hMeas : ∀ i D, Measurable (M i D)) (D : Dataset m U) :
    adaptiveCompose (k + 1) M D =
      ((adaptiveCompose k (fun i ↦ M i.castSucc) D).bind fun hist ↦
        (M (Fin.last k) D hist).map (Prod.mk hist)).map
          (fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2) := by
  have hmSnoc : Measurable
      (fun hist ↦ (M (Fin.last k) D hist).map (Fin.snoc (α := fun _ ↦ Y) hist)) :=
    measurable_map_finSnoc k (hMeas (Fin.last k) D) fun hist ↦ by
      have := hProb (Fin.last k) D hist; infer_instance
  have hmProd : Measurable (fun hist ↦ (M (Fin.last k) D hist).map (Prod.mk hist)) :=
    measurable_map_prodMk (hMeas (Fin.last k) D) fun hist ↦ by
      have := hProb (Fin.last k) D hist; infer_instance
  ext s hs
  rw [adaptiveCompose_succ]
  erw [Measure.bind_apply hs hmSnoc.aemeasurable,
    Measure.map_apply (measurable_finSnoc k) hs,
    Measure.bind_apply ((measurable_finSnoc k) hs) hmProd.aemeasurable]
  congr 1
  ext hist
  erw [Measure.map_apply ((measurable_finSnoc k).comp measurable_prodMk_left) hs,
    Measure.map_apply measurable_prodMk_left ((measurable_finSnoc k) hs)]
  rfl

/-- A function of a multi-grid dataset depends exclusively on grid `g` (`prelim.tex:107, 122`). -/
def GridLocal {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} {α : Type*}
    (g : Fin G) (F : Dataset m U → α) : Prop :=
  ∀ D₁ D₂ : Dataset m U, D₁.toGrid g = D₂.toGrid g → F D₁ = F D₂

/-- **Theorem (`thm:comp`, `prelim.tex:108-111`, product form)**: Independent composition of
user-level `ε_g`-DP mechanisms is user-level `(∑ g, ε g)`-DP. -/
theorem thm_comp_pi {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Fin G → Type*} [∀ g, MeasurableSpace (Y g)]
    (M : ∀ g : Fin G, Dataset m U → Measure (Y g)) (ε : Fin G → ℝ)
    (hM : ∀ g, IsUserDP (M g) (ε g)) :
    IsUserDP (fun D ↦ Measure.pi fun g ↦ M g D) (∑ g : Fin G, ε g) :=
  fun D₁ D₂ hN ↦ IsApproxIndistinguishable.pi fun g ↦ hM g D₁ D₂ hN

/-- **Theorem (`thm:comp`, `prelim.tex:108-111`, adaptive sequential form)**: Adaptive sequential
composition of user-level `ε_g`-DP probability kernels is user-level `(∑ g, ε g)`-DP. -/
theorem thm_comp_adaptive {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y] :
    ∀ (k : ℕ) (M : (i : Fin k) → Dataset m U → (Fin i → Y) → Measure Y) (ε : Fin k → ℝ)
      (_hProb : ∀ i D hist, IsProbabilityMeasure (M i D hist))
      (_hMeas : ∀ i D, Measurable (M i D))
      (_hDP : ∀ i hist, IsUserDP (fun D ↦ M i D hist) (ε i)),
      IsUserDP (adaptiveCompose k M) (∑ i : Fin k, ε i)
  | 0, _, _, _, _, _ => by
      intro D₁ D₂ _
      simp only [adaptiveCompose, Finset.univ_eq_empty, Finset.sum_empty]
      rw [isApproxIndistinguishable_iff_forall]
      intro E _; simp
  | k + 1, M, ε, hProb, hMeas, hDP => by
      intro D₁ D₂ hN
      have hprev : IsApproxIndistinguishable (∑ i : Fin k, ε i.castSucc) 0
          (adaptiveCompose k (fun i ↦ M i.castSucc) D₁)
          (adaptiveCompose k (fun i ↦ M i.castSucc) D₂) :=
        thm_comp_adaptive k (fun i ↦ M i.castSucc) (fun i ↦ ε i.castSucc)
          (fun i ↦ hProb i.castSucc) (fun i ↦ hMeas i.castSucc)
          (fun i ↦ hDP i.castSucc) D₁ D₂ hN
      have := isProbabilityMeasure_adaptiveCompose k (fun i ↦ M i.castSucc)
        (fun i ↦ hProb i.castSucc) (fun i ↦ hMeas i.castSucc) D₁
      have := isProbabilityMeasure_adaptiveCompose k (fun i ↦ M i.castSucc)
        (fun i ↦ hProb i.castSucc) (fun i ↦ hMeas i.castSucc) D₂
      have hbind := hprev.bindProd_of_isProbabilityMeasure
        (hMeas (Fin.last k) D₁).aemeasurable (hMeas (Fin.last k) D₂).aemeasurable
        (hProb (Fin.last k) D₁) (hProb (Fin.last k) D₂)
        (fun hist ↦ hDP (Fin.last k) hist D₁ D₂ hN)
      rw [adaptiveCompose_eq_map_bindProd k M hProb hMeas D₁,
        adaptiveCompose_eq_map_bindProd k M hProb hMeas D₂]
      simpa [Fin.sum_univ_castSucc, add_zero] using hbind.map (measurable_finSnoc k)

/-- Maximum per-user cumulative privacy budget `\overline{ε} := \max_\ell \sum_{g ∈ G_\ell} ε_g`
(`prelim.tex:122`). -/
def maxUserPrivacyLoss {G L : ℕ} (m : Fin G → Fin L → ℕ) (ε : Fin G → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin L)).Nonempty then
    Finset.univ.sup' h (fun ℓ ↦ ∑ g ∈ activeGrids m ℓ, ε g)
  else 0

lemma sum_activeGrids_le_maxUserPrivacyLoss {G L : ℕ} (m : Fin G → Fin L → ℕ)
    (ε : Fin G → ℝ) (ℓ : Fin L) :
    ∑ g ∈ activeGrids m ℓ, ε g ≤ maxUserPrivacyLoss m ε := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨ℓ, Finset.mem_univ ℓ⟩
  unfold maxUserPrivacyLoss
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun ℓ' ↦ ∑ g ∈ activeGrids m ℓ', ε g) (Finset.mem_univ ℓ)

private lemma adaptiveCompose_gridLocal_bound {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y] :
    ∀ (k : ℕ) (f : Fin k → Fin G)
      (M : (i : Fin k) → Dataset m U → (Fin i → Y) → Measure Y) (ε : Fin k → ℝ)
      (_hProb : ∀ i D hist, IsProbabilityMeasure (M i D hist))
      (_hMeas : ∀ i D, Measurable (M i D))
      (_hDP : ∀ i hist, IsUserDP (fun D ↦ M i D hist) (ε i))
      (_hLoc : ∀ i, GridLocal (f i) (M i))
      {D₁ D₂ : Dataset m U} {ℓ₀ : Fin L} (_hDiff : UserDiffersAt D₁ D₂ ℓ₀),
      IsApproxIndistinguishable
        (∑ i : Fin k, if 0 < m (f i) ℓ₀ then ε i else 0) 0
        (adaptiveCompose k M D₁) (adaptiveCompose k M D₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [adaptiveCompose, Finset.univ_eq_empty, Finset.sum_empty]
      rw [isApproxIndistinguishable_iff_forall]; intro E _; simp
  | k + 1, f, M, ε, hProb, hMeas, hDP, hLoc, D₁, D₂, ℓ₀, hDiff => by
      have hN : UserNeighbors D₁ D₂ := ⟨ℓ₀, hDiff⟩
      have hprev := adaptiveCompose_gridLocal_bound k (fun i ↦ f i.castSucc)
        (fun i ↦ M i.castSucc) (fun i ↦ ε i.castSucc)
        (fun i ↦ hProb i.castSucc) (fun i ↦ hMeas i.castSucc)
        (fun i ↦ hDP i.castSucc) (fun i ↦ hLoc i.castSucc) hDiff
      have := isProbabilityMeasure_adaptiveCompose k (fun i ↦ M i.castSucc)
        (fun i ↦ hProb i.castSucc) (fun i ↦ hMeas i.castSucc) D₁
      have := isProbabilityMeasure_adaptiveCompose k (fun i ↦ M i.castSucc)
        (fun i ↦ hProb i.castSucc) (fun i ↦ hMeas i.castSucc) D₂
      have hstep : ∀ hist : Fin k → Y,
          IsApproxIndistinguishable
            (if 0 < m (f (Fin.last k)) ℓ₀ then ε (Fin.last k) else 0) 0
            (M (Fin.last k) D₁ hist) (M (Fin.last k) D₂ hist) := by
        intro hist
        by_cases hm : 0 < m (f (Fin.last k)) ℓ₀
        · rw [ite_eq_left hm]; exact hDP (Fin.last k) hist D₁ D₂ hN
        · rw [ite_eq_right hm]
          have hm0 : m (f (Fin.last k)) ℓ₀ = 0 := Nat.eq_zero_of_not_pos hm
          have hGridEq : D₁.toGrid (f (Fin.last k)) = D₂.toGrid (f (Fin.last k)) := by
            ext ℓ j
            by_cases hℓ : ℓ = ℓ₀
            · subst hℓ; exact Fin.elim0 (hm0 ▸ j)
            · exact congrFun (hDiff (f (Fin.last k)) ℓ hℓ) j
          have hMeq := congrFun (hLoc (Fin.last k) D₁ D₂ hGridEq) hist
          rw [hMeq, isApproxIndistinguishable_iff_forall]
          intro E _; simp
      have hbind := hprev.bindProd_of_isProbabilityMeasure
        (hMeas (Fin.last k) D₁).aemeasurable (hMeas (Fin.last k) D₂).aemeasurable
        (hProb (Fin.last k) D₁) (hProb (Fin.last k) D₂) hstep
      rw [adaptiveCompose_eq_map_bindProd k M hProb hMeas D₁,
        adaptiveCompose_eq_map_bindProd k M hProb hMeas D₂]
      simpa [Fin.sum_univ_castSucc, add_zero] using hbind.map (measurable_finSnoc k)

/-- **Theorem (`thm:improvcomp`, `prelim.tex:124-127`, product form)**: Composition of grid-local
`ε_g`-DP mechanisms is user-level `\overline{ε}`-DP. -/
theorem thm_improvcomp_pi {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Fin G → Type*} [∀ g, MeasurableSpace (Y g)]
    (M : ∀ g : Fin G, Dataset m U → Measure (Y g)) (ε : Fin G → ℝ)
    (hProb : ∀ g D, IsProbabilityMeasure (M g D))
    (hDP : ∀ g, IsUserDP (M g) (ε g))
    (hLoc : ∀ g, GridLocal g (M g)) :
    IsUserDP (fun D ↦ Measure.pi fun g ↦ M g D) (maxUserPrivacyLoss m ε) := by
  intro D₁ D₂ ⟨ℓ₀, hDiff⟩
  have hcoord : ∀ g : Fin G,
      IsApproxIndistinguishable (if 0 < m g ℓ₀ then ε g else 0) 0 (M g D₁) (M g D₂) := by
    intro g
    by_cases hm : 0 < m g ℓ₀
    · rw [ite_eq_left hm]; exact hDP g D₁ D₂ ⟨ℓ₀, hDiff⟩
    · rw [ite_eq_right hm]
      have hm0 : m g ℓ₀ = 0 := Nat.eq_zero_of_not_pos hm
      have hGridEq : D₁.toGrid g = D₂.toGrid g := by
        ext ℓ j
        by_cases hℓ : ℓ = ℓ₀
        · subst hℓ; exact Fin.elim0 (hm0 ▸ j)
        · exact congrFun (hDiff g ℓ hℓ) j
      have := hProb g D₁
      rw [hLoc g D₁ D₂ hGridEq, isApproxIndistinguishable_iff_forall]
      intro E _; simp
  have hpi := IsApproxIndistinguishable.pi hcoord
  refine hpi.mono ?_ le_rfl
  have hsum : (∑ g : Fin G, if 0 < m g ℓ₀ then ε g else 0) =
      ∑ g ∈ activeGrids m ℓ₀, ε g := by
    rw [← Finset.sum_filter]
    rfl
  rw [hsum]
  exact sum_activeGrids_le_maxUserPrivacyLoss m ε ℓ₀

/-- **Theorem (`thm:improvcomp`, `prelim.tex:124-127`, adaptive sequential form)**: Adaptive
composition of grid-local `ε_g`-DP probability kernels is user-level `\overline{ε}`-DP. -/
theorem thm_improvcomp_adaptive {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y]
    (M : (g : Fin G) → Dataset m U → (Fin g → Y) → Measure Y) (ε : Fin G → ℝ)
    (hProb : ∀ g D hist, IsProbabilityMeasure (M g D hist))
    (hMeas : ∀ g D, Measurable (M g D))
    (hDP : ∀ g hist, IsUserDP (fun D ↦ M g D hist) (ε g))
    (hLoc : ∀ g, GridLocal g (M g)) :
    IsUserDP (adaptiveCompose G M) (maxUserPrivacyLoss m ε) := by
  intro D₁ D₂ ⟨ℓ₀, hDiff⟩
  have hbound := adaptiveCompose_gridLocal_bound G id M ε hProb hMeas hDP hLoc hDiff
  refine hbound.mono ?_ le_rfl
  have hsum : (∑ g : Fin G, if 0 < m (id g) ℓ₀ then ε g else 0) =
      ∑ g ∈ activeGrids m ℓ₀, ε g := by
    rw [← Finset.sum_filter]
    rfl
  rw [hsum]
  exact sum_activeGrids_le_maxUserPrivacyLoss m ε ℓ₀

lemma maxUserPrivacyLoss_const {G L : ℕ} (m : Fin G → Fin L → ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    maxUserPrivacyLoss m (fun _ ↦ ε) = (maxUserGrids m : ℝ) * ε := by
  by_cases hL : L = 0
  · subst hL
    simp [maxUserPrivacyLoss, maxUserGrids]
  · have hpos : 0 < L := Nat.pos_of_ne_zero hL
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    unfold maxUserPrivacyLoss
    rw [dite_eq_left hne]
    simp only [Finset.sum_const, nsmul_eq_mul]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ fun ℓ _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_activeGrids_le_maxUserGrids m ℓ)) hε
    · obtain ⟨ℓ₀, _, hmax⟩ :=
        Finset.exists_mem_eq_sup' hne (fun ℓ : Fin L ↦ (activeGrids m ℓ).card)
      have hcard : maxUserGrids m = (activeGrids m ℓ₀).card := by
        unfold maxUserGrids
        rw [← hmax]
        refine le_antisymm ?_ ?_
        · exact Finset.sup_le (f := fun ℓ ↦ (activeGrids m ℓ).card) fun i hi ↦
            Finset.le_sup' (fun ℓ ↦ (activeGrids m ℓ).card) hi
        · exact Finset.sup'_le hne _ fun i hi ↦
            Finset.le_sup (f := fun ℓ ↦ (activeGrids m ℓ).card) hi
      rw [hcard]
      exact Finset.le_sup' (fun ℓ : Fin L ↦ ((activeGrids m ℓ).card : ℝ) * ε) (Finset.mem_univ ℓ₀)

/-- **Corollary (`cor:naive`, `prelim.tex:137-140`, product form)**: When `ε_g = ε` for all
grids `g`, composition of grid-local mechanisms is `G₁ ε`-DP. -/
theorem cor_naive_pi {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Fin G → Type*} [∀ g, MeasurableSpace (Y g)]
    (M : ∀ g : Fin G, Dataset m U → Measure (Y g)) {ε : ℝ} (hε : 0 ≤ ε)
    (hProb : ∀ g D, IsProbabilityMeasure (M g D))
    (hDP : ∀ g, IsUserDP (M g) ε)
    (hLoc : ∀ g, GridLocal g (M g)) :
    IsUserDP (fun D ↦ Measure.pi fun g ↦ M g D) ((maxUserGrids m : ℝ) * ε) := by
  rw [← maxUserPrivacyLoss_const m hε]
  exact thm_improvcomp_pi M (fun _ ↦ ε) hProb hDP hLoc

/-- **Corollary (`cor:naive`, `prelim.tex:137-140`, adaptive sequential form)**: When `ε_g = ε`
for all grids `g`, adaptive composition of grid-local kernels is `G₁ ε`-DP. -/
theorem cor_naive_adaptive {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {Y : Type*} [MeasurableSpace Y]
    (M : (g : Fin G) → Dataset m U → (Fin g → Y) → Measure Y) {ε : ℝ} (hε : 0 ≤ ε)
    (hProb : ∀ g D hist, IsProbabilityMeasure (M g D hist))
    (hMeas : ∀ g D, Measurable (M g D))
    (hDP : ∀ g hist, IsUserDP (fun D ↦ M g D hist) ε)
    (hLoc : ∀ g, GridLocal g (M g)) :
    IsUserDP (adaptiveCompose G M) ((maxUserGrids m : ℝ) * ε) := by
  rw [← maxUserPrivacyLoss_const m hε]
  exact thm_improvcomp_adaptive M (fun _ ↦ ε) hProb hMeas hDP hLoc

/-- Non-vacuity witness for `Dataset`, `UserNeighbors`, `laplaceMechanism`, and `cor_naive_pi`:
with `2` grids, `2` users where user `0` occupies only grid `0` and user `1` occupies both grids,
grid-local `1`-DP Laplace release achieves `2`-DP overall. -/
theorem nonvacuity_prelim_laplace :
    let m : Fin 2 → Fin 2 → ℕ := ![ ![2, 1], ![0, 3] ]
    ∃ D₁ D₂ : Dataset m 1,
      UserNeighbors D₁ D₂ ∧ D₁ ≠ D₂ ∧ maxUserGrids m = 2 ∧
      IsUserDP (fun D ↦ Measure.pi fun g : Fin 2 ↦
        laplaceMechanism (fun D' : Dataset m 1 ↦ ![gridMean D' g]) 1 1 D) 2 := by
  intro m
  let D₁ : Dataset m 1 :=
    { samples := fun _ _ _ ↦ 0
      mem_Icc := fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩ }
  let D₂ : Dataset m 1 :=
    { samples := fun g ℓ j ↦ if ℓ = 0 then 1 else 0
      mem_Icc := fun g ℓ j ↦ by split_ifs <;> norm_num }
  refine ⟨D₁, D₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, fun g ℓ hne ↦ ?_⟩
    funext j
    dsimp only [D₁, D₂]
    rw [ite_eq_right hne]
  · intro heq
    have h0 : D₁.samples 0 0 ⟨0, by decide⟩ = D₂.samples 0 0 ⟨0, by decide⟩ :=
      congrFun (congrFun (congrFun (congrArg Dataset.samples heq) 0) 0) ⟨0, by decide⟩
    dsimp only [D₁, D₂] at h0
    rw [ite_eq_left rfl] at h0
    linarith
  · unfold maxUserGrids activeGrids
    decide
  · have hDP : ∀ g : Fin 2, IsUserDP
        (laplaceMechanism (fun D' : Dataset m 1 ↦ ![gridMean D' g]) 1 1) 1 := by
      intro g
      refine thm_dp _ zero_le_one zero_lt_one fun A B _ ↦ ?_
      have hA : gridMean A g ∈ Set.Icc 0 1 := by
        refine singleMean_mem_Icc ?_ (A.toGrid g)
        unfold singleTotalSamples
        fin_cases g <;> decide
      have hB : gridMean B g ∈ Set.Icc 0 1 := by
        refine singleMean_mem_Icc ?_ (B.toGrid g)
        unfold singleTotalSamples
        fin_cases g <;> decide
      simp only [l1Norm, Fin.sum_univ_one, Pi.sub_apply, Matrix.cons_val_zero]
      exact abs_sub_le_of_nonneg_of_le hA.1 hA.2 hB.1 hB.2
    have hLoc : ∀ g : Fin 2, GridLocal g
        (laplaceMechanism (fun D' : Dataset m 1 ↦ ![gridMean D' g]) 1 1) := by
      intro g A B hEq
      have hmean : gridMean A g = gridMean B g := congrArg singleMean hEq
      simp [laplaceMechanism, hmean]
    have hProb : ∀ g D, IsProbabilityMeasure
        (laplaceMechanism (fun D' : Dataset m 1 ↦ ![gridMean D' g]) 1 1 D) :=
      fun g D ↦ isProbabilityMeasure_laplaceMechanism _ zero_le_one zero_lt_one D
    have hG : (maxUserGrids m : ℝ) * 1 = 2 := by
      have hg : maxUserGrids m = 2 := by unfold maxUserGrids activeGrids; decide
      rw [hg]; norm_num
    rw [← hG]
    exact cor_naive_pi _ zero_le_one hProb hDP hLoc

/-! ## Public unfolding API lemmas -/

@[simp]
lemma gridToDataset_samples {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (g : Fin 1) (ℓ : Fin L) (j : Fin (m ℓ)) :
    (gridToDataset D).samples g ℓ j = D.samples ℓ j := by
  unfold gridToDataset; rfl

lemma activeUsers_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) :
    activeUsers m g = Finset.univ.filter (fun ℓ ↦ 0 < m g ℓ) := by
  unfold activeUsers; rfl

lemma activeGrids_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (ℓ : Fin L) :
    activeGrids m ℓ = Finset.univ.filter (fun g ↦ 0 < m g ℓ) := by
  unfold activeGrids; rfl

lemma gridMaxContrib_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (g : Fin G) :
    gridMaxContrib m g = Finset.univ.sup (fun ℓ ↦ m g ℓ) := by
  unfold gridMaxContrib; rfl

lemma singleMaxContrib_def {L : ℕ} (m : Fin L → ℕ) :
    singleMaxContrib m = Finset.univ.sup m := by
  unfold singleMaxContrib; rfl

lemma singleMinContrib_def {L : ℕ} (m : Fin L → ℕ) :
    singleMinContrib m =
      if h : (Finset.univ : Finset (Fin L)).Nonempty then Finset.univ.inf' h m else 0 := by
  unfold singleMinContrib; rfl

lemma maxUserGrids_def {G L : ℕ} (m : Fin G → Fin L → ℕ) :
    maxUserGrids m = Finset.univ.sup (fun ℓ ↦ (activeGrids m ℓ).card) := by
  unfold maxUserGrids; rfl

lemma userDiffersAt_iff {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : Dataset m U) (ℓ₀ : Fin L) :
    UserDiffersAt D₁ D₂ ℓ₀ ↔ ∀ g ℓ, ℓ ≠ ℓ₀ → D₁.samples g ℓ = D₂.samples g ℓ := by
  unfold UserDiffersAt; rfl

lemma userNeighbors_iff {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : Dataset m U) :
    UserNeighbors D₁ D₂ ↔ ∃ ℓ₀ : Fin L, UserDiffersAt D₁ D₂ ℓ₀ := by
  unfold UserNeighbors; rfl

lemma gridUserDiffersAt_iff {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : GridDataset m U) (ℓ₀ : Fin L) :
    GridUserDiffersAt D₁ D₂ ℓ₀ ↔ ∀ ℓ, ℓ ≠ ℓ₀ → D₁.samples ℓ = D₂.samples ℓ := by
  unfold GridUserDiffersAt; rfl

lemma gridUserNeighbors_iff {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D₁ D₂ : GridDataset m U) :
    GridUserNeighbors D₁ D₂ ↔ ∃ ℓ₀ : Fin L, GridUserDiffersAt D₁ D₂ ℓ₀ := by
  unfold GridUserNeighbors; rfl

lemma l1Norm_def {d : ℕ} (u : Fin d → ℝ) :
    l1Norm u = ∑ i : Fin d, |u i| := by
  unfold l1Norm; rfl

lemma userSensitivity_def {G L d : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) :
    userSensitivity θ =
      sSup { r : ℝ | ∃ D₁ D₂ : Dataset m U, UserNeighbors D₁ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) } := by
  unfold userSensitivity; rfl

lemma gridUserSensitivity_def {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → (Fin d → ℝ)) :
    gridUserSensitivity θ =
      sSup { r : ℝ | ∃ D₁ D₂ : GridDataset m U,
        GridUserNeighbors D₁ D₂ ∧ r = l1Norm (θ D₁ - θ D₂) } := by
  unfold gridUserSensitivity; rfl

lemma gridScalarSensitivity_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) :
    gridScalarSensitivity θ =
      sSup { r : ℝ | ∃ D₁ D₂ : GridDataset m U,
        GridUserNeighbors D₁ D₂ ∧ r = |θ D₁ - θ D₂| } := by
  unfold gridScalarSensitivity; rfl

lemma singleMean_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) :
    singleMean D =
      (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j) / (singleTotalSamples m : ℝ) := by
  unfold singleMean; rfl

lemma singleVar_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) :
    singleVar D =
      (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), (D.samples ℓ j - singleMean D) ^ 2) /
        (singleTotalSamples m : ℝ) := by
  unfold singleVar; rfl

lemma singleClippedMean_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    singleClippedMean Γ D =
      (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), if (j : ℕ) < Γ ℓ then D.samples ℓ j else 0) /
        ((∑ ℓ : Fin L, min (Γ ℓ) (m ℓ) : ℕ) : ℝ) := by
  unfold singleClippedMean; rfl

lemma singleClippedVar_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    singleClippedVar Γ D =
      (∑ ℓ : Fin L, ∑ j : Fin (m ℓ),
        if (j : ℕ) < Γ ℓ then (D.samples ℓ j - singleClippedMean Γ D) ^ 2 else 0) /
        ((∑ ℓ : Fin L, min (Γ ℓ) (m ℓ) : ℕ) : ℝ) := by
  unfold singleClippedVar; rfl

lemma gridMean_def {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (D : Dataset m U) (g : Fin G) :
    gridMean D g = singleMean (D.toGrid g) := by
  unfold gridMean; rfl

lemma gridVar_def {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (D : Dataset m U) (g : Fin G) :
    gridVar D g = singleVar (D.toGrid g) := by
  unfold gridVar; rfl

lemma gridStats_def {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (D : Dataset m U) (g : Fin G) :
    gridStats D g = ![gridMean D g, gridVar D g] := by
  unfold gridStats; rfl

lemma fullStats_def {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (D : Dataset m U) :
    fullStats D = fun g ↦ gridStats D g := by
  unfold fullStats; rfl

lemma laplaceScalarMechanism_of_pos {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (ε : ℝ) (D : Dataset m U) :
    laplaceScalarMechanism θ Δ ε D = TauCeti.Probability.laplaceMeasure (θ D) (Δ / ε) := by
  unfold laplaceScalarMechanism
  exact ite_eq_right hΔ.ne'

lemma laplaceScalarMechanism_zero {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → ℝ) (ε : ℝ) (D : Dataset m U) :
    laplaceScalarMechanism θ 0 ε D = Measure.dirac (θ D) := by
  unfold laplaceScalarMechanism
  exact ite_eq_left rfl

lemma gridLocal_iff {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} {α : Type*}
    (g : Fin G) (F : Dataset m U → α) :
    GridLocal g F ↔ ∀ D₁ D₂ : Dataset m U, D₁.toGrid g = D₂.toGrid g → F D₁ = F D₂ := by
  unfold GridLocal; rfl

lemma maxUserPrivacyLoss_def {G L : ℕ} (m : Fin G → Fin L → ℕ) (ε : Fin G → ℝ) :
    maxUserPrivacyLoss m ε =
      if h : (Finset.univ : Finset (Fin L)).Nonempty then
        Finset.univ.sup' h (fun ℓ ↦ ∑ g ∈ activeGrids m ℓ, ε g)
      else 0 := by
  unfold maxUserPrivacyLoss; rfl

end

end Papers.arxiv_2405_06261
