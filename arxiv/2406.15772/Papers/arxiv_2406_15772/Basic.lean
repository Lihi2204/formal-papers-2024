module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.FrontierDistance
public import Papers.arxiv_2406_15772.Defs

/-!
# Basic Properties of Center, Radius, Quasi-Center, and Largest Open Balls

This module formalizes Section 3 (center, radius, semi-radius, clopen and empty-interior criteria,
closedness, interior/closure and subspace radius monotonicity, and isometric invariance) and the
core Section 6 results (quasi-center, quasi-radius, semi-quasi-radius, path-metric coincidence,
largest open balls, monotonicity, diameter bounds, and interior concentricity) of Badra and Singh,
*Center and radius of a subset of metric space* (`arXiv:2406.15772v1`), under standard Lean axioms.

## Main declarations

- **Center and radius**:
  - `Papers.arxiv_2406_15772.subsetCenter_of_isClopen`,
    `Papers.arxiv_2406_15772.subsetRadius_of_isClopen`: center and radius of clopen subsets.
  - `Papers.arxiv_2406_15772.subsetCenter_nonempty_iff_subsetRadius_ne_top`: nonemptiness of
    the center vs. finiteness of the radius for nonclopen subsets.
  - `Papers.arxiv_2406_15772.subsetCenter_of_interior_eq_empty`,
    `Papers.arxiv_2406_15772.subsetRadius_of_interior_eq_empty`: subsets with empty interior.
  - `Papers.arxiv_2406_15772.subsetCenter_subset_interior`: inclusion of the center in the
    interior when the interior is nonempty.
  - `Papers.arxiv_2406_15772.interior_eq_empty_iff_subsetRadius_eq_zero`: empty interior iff
    zero radius for nonempty subsets.
  - `Papers.arxiv_2406_15772.isClosed_preimage_subsetCenter`: closedness of `subsetCenter A`
    in the subspace topology of `A`.
  - `Papers.arxiv_2406_15772.subsetRadius_le_subsetRadius_interior`,
    `Papers.arxiv_2406_15772.subsetRadius_le_subsetRadius_closure`: interior and closure radius
    monotonicity.
  - `Papers.arxiv_2406_15772.subsetRadius_le_subsetRadius_subspace`: subspace monotonicity.
  - `Papers.arxiv_2406_15772.image_subsetCenter`,
    `Papers.arxiv_2406_15772.subsetCenter_nonempty_iff_of_isometryEquiv`,
    `Papers.arxiv_2406_15772.subsetRadius_image_isometryEquiv`,
    `Papers.arxiv_2406_15772.not_exists_isometryEquiv_image_eq_of_isConnected`: invariance of
    center and radius under isometric equivalences.
- **Quasi-center, quasi-radius, and largest open balls**:
  - `Papers.arxiv_2406_15772.subsetSemiQuasiRadius_le_subsetRadius`,
    `Papers.arxiv_2406_15772.subsetQuasiRadius_le_subsetRadius_of_nonempty`: comparison with
    radius.
  - `Papers.arxiv_2406_15772.subsetQuasiCenter_eq_subsetCenter`,
    `Papers.arxiv_2406_15772.subsetQuasiRadius_eq_subsetRadius`: coincidence in length spaces.
  - `Papers.arxiv_2406_15772.subsetQuasiCenter_of_subset_frontier`,
    `Papers.arxiv_2406_15772.subsetQuasiRadius_of_subset_frontier`,
    `Papers.arxiv_2406_15772.subsetQuasiCenter_subset_interior`,
    `Papers.arxiv_2406_15772.interior_eq_empty_iff_subsetQuasiRadius_eq_zero`: empty-interior
    and interior-inclusion properties of the quasi-center.
  - `Papers.arxiv_2406_15772.eball_subsetQuasiRadius_subset`,
    `Papers.arxiv_2406_15772.eball_subset_imp_le_subsetSemiQuasiRadius`,
    `Papers.arxiv_2406_15772.exists_larger_open_ball_of_subsetQuasiCenter_eq_empty`,
    `Papers.arxiv_2406_15772.not_exists_largest_open_ball_of_subsetQuasiCenter_eq_empty`,
    `Papers.arxiv_2406_15772.largest_open_ball_iff_mem_subsetQuasiCenter`,
    `Papers.arxiv_2406_15772.largest_open_ball_iff_of_interior_nonempty`: characterization of
    the largest open balls contained in `A`.
  - `Papers.arxiv_2406_15772.subsetQuasiRadius_mono`,
    `Papers.arxiv_2406_15772.subsetRadius_mono_of_isLengthSpace`,
    `Papers.arxiv_2406_15772.subsetRadius_le_ediam`,
    `Papers.arxiv_2406_15772.two_mul_subsetRadius_le_ediam`: inclusion monotonicity and
    diameter upper bounds.
  - `Papers.arxiv_2406_15772.areConcentric_interior_of_isLengthSpace`,
    `Papers.arxiv_2406_15772.subsetRadius_interior_eq_of_isLengthSpace`: concentricity of `A`
    and `interior A` in length spaces.

## Source correspondence

- `arXiv:2406.15772v1`, Section 3 (Lemma 3.11, Theorem 3.12, Lemma 3.13, Lemma 3.14,
  Theorem 3.15, Theorem 3.16, Theorem 3.17, Theorem 3.19, Lemma 3.21, Theorem 3.22,
  Remark 3.23).
- `arXiv:2406.15772v1`, Section 6 (Lemma 6.5, Theorem 6.6, Lemma 6.7, Lemma 6.8,
  Theorem 6.9, empty-quasi-center remark, Theorem 6.10, Corollary 6.11, Corollary 6.12,
  diameter remark, Theorem 6.19).
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Clopen, Nonclopen, Interior, and Closedness Properties -/

section Section3Basic

variable {X : Type*} [PseudoMetricSpace X]

/-- If `A` is clopen in `X`, then `subsetCenter A = A`. -/
theorem subsetCenter_of_isClopen {A : Set X} (hA : IsClopen A) :
    subsetCenter A = A := by
  have hfr : frontier A = ∅ := isClopen_iff_frontier_eq_empty.mp hA
  ext a
  simp [subsetCenter_def, hfr]

/-- If `A` is clopen in `X`, then `subsetRadius A = ⊤`. -/
theorem subsetRadius_of_isClopen {A : Set X} (hA : IsClopen A) :
    subsetRadius A = ⊤ := by
  have hfr : frontier A = ∅ := isClopen_iff_frontier_eq_empty.mp hA
  simp [subsetRadius_def, hfr]

/-- For any nonclopen subset `A` of a pseudometric space `X`, `subsetCenter A` is nonempty if and
only if `subsetRadius A` is finite (`subsetRadius A ≠ ⊤`). -/
theorem subsetCenter_nonempty_iff_subsetRadius_ne_top {A : Set X} (hA : ¬ IsClopen A) :
    (subsetCenter A).Nonempty ↔ subsetRadius A ≠ ⊤ := by
  have hfr : (frontier A).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hA (isClopen_iff_frontier_eq_empty.mpr h)
  constructor
  · rintro ⟨a, ha⟩
    rw [subsetRadius_eq_infEDist_of_mem ha]
    exact infEDist_ne_top hfr
  · intro hfin
    rcases (subsetCenter A).eq_empty_or_nonempty with hempty | hne
    · exact False.elim (hfin (subsetRadius_eq_top_of_center_empty hempty))
    · exact hne

/-- If `A` has empty interior, then every point of `A` lies on `frontier A`, so
`subsetCenter A = A`. -/
theorem subsetCenter_of_interior_eq_empty {A : Set X} (hint : interior A = ∅) :
    subsetCenter A = A := by
  have hsub : A ⊆ frontier A := by
    intro a ha
    rw [frontier, Set.mem_sdiff, hint]
    exact ⟨subset_closure ha, notMem_empty a⟩
  ext a
  simp only [mem_subsetCenter_iff]
  refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun b hb ↦ ?_⟩⟩
  rw [infEDist_zero_of_mem (hsub ha), infEDist_zero_of_mem (hsub hb)]

/-- If `A` is nonempty and has empty interior, then `subsetRadius A = 0`. -/
theorem subsetRadius_of_interior_eq_empty {A : Set X} (hne : A.Nonempty)
    (hint : interior A = ∅) : subsetRadius A = 0 := by
  obtain ⟨a, ha⟩ := hne
  have ha_cent : a ∈ subsetCenter A := by
    rwa [subsetCenter_of_interior_eq_empty hint]
  have ha_fr : a ∈ frontier A := by
    rw [frontier, Set.mem_sdiff, hint]
    exact ⟨subset_closure ha, notMem_empty a⟩
  rw [subsetRadius_eq_infEDist_of_mem ha_cent]
  exact infEDist_zero_of_mem ha_fr

/-- If `A` has nonempty interior, then `subsetCenter A ⊆ interior A`. -/
theorem subsetCenter_subset_interior {A : Set X} (hint : (interior A).Nonempty) :
    subsetCenter A ⊆ interior A := by
  by_cases hclop : IsClopen A
  · rw [subsetCenter_of_isClopen hclop, hclop.2.interior_eq]
  · obtain ⟨x₀, hx₀⟩ := hint
    have hx₀_pos : 0 < infEDist x₀ (frontier A) := by
      rw [infEDist_pos_iff_notMem_closure, isClosed_frontier.closure_eq]
      intro hfr
      exact hfr.2 hx₀
    intro a ha
    obtain ⟨ha_mem, ha_max⟩ := mem_subsetCenter_iff.mp ha
    by_contra ha_nint
    have ha_fr : a ∈ frontier A := ⟨subset_closure ha_mem, ha_nint⟩
    have ha_zero : infEDist a (frontier A) = 0 := infEDist_zero_of_mem ha_fr
    have hle : infEDist x₀ (frontier A) ≤ infEDist a (frontier A) :=
      ha_max x₀ (interior_subset hx₀)
    exact hx₀_pos.not_ge (ha_zero ▸ hle)

/-- For a nonempty subset `A` of a pseudometric space `X`, `interior A = ∅` if and only if
`subsetRadius A = 0`. -/
theorem interior_eq_empty_iff_subsetRadius_eq_zero {A : Set X} (hne : A.Nonempty) :
    interior A = ∅ ↔ subsetRadius A = 0 := by
  refine ⟨subsetRadius_of_interior_eq_empty hne, fun hrad ↦ ?_⟩
  have hnclop : ¬ IsClopen A := fun hcl ↦ by
    have htop := subsetRadius_of_isClopen hcl
    rw [hrad] at htop
    exact ENNReal.zero_ne_top htop
  have hfin : subsetRadius A ≠ ⊤ := hrad ▸ ENNReal.zero_ne_top
  obtain ⟨a, ha⟩ := (subsetCenter_nonempty_iff_subsetRadius_ne_top hnclop).mpr hfin
  have ha0 : infEDist a (frontier A) = 0 := by
    rw [← subsetRadius_eq_infEDist_of_mem ha, hrad]
  have ha_fr : a ∈ frontier A := (mem_iff_infEDist_zero_of_closed isClosed_frontier).mpr ha0
  by_contra hint_ne
  have hint : (interior A).Nonempty := nonempty_iff_ne_empty.mpr hint_ne
  exact ha_fr.2 (subsetCenter_subset_interior hint ha)

/-- The center `subsetCenter A` is closed in the subspace topology of `A`, meaning
`(Subtype.val : A → X) ⁻¹' subsetCenter A` is closed in `A`. -/
theorem isClosed_preimage_subsetCenter (A : Set X) :
    IsClosed ((Subtype.val : A → X) ⁻¹' subsetCenter A) := by
  have h_eq : ((Subtype.val : A → X) ⁻¹' subsetCenter A) =
      {x : A | subsetRadius A ≤ infEDist x.1 (frontier A)} := by
    ext ⟨a, ha⟩
    simp only [mem_preimage, mem_subsetCenter_iff_eq_subsetRadius, ha, true_and, mem_ofPred_eq]
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (infEDist_le_subsetRadius ha) h⟩
  rw [h_eq]
  exact isClosed_le continuous_const (continuous_infEDist.comp continuous_subtype_val)

/-- Every nonempty compact subset `A` of a pseudometric space `X` has nonempty center. -/
theorem subsetCenter_nonempty_of_isCompact {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) :
    (subsetCenter A).Nonempty := by
  obtain ⟨x, hxA, hmax⟩ := hA.exists_isMaxOn hne continuous_infEDist.continuousOn
  exact ⟨x, mem_subsetCenter_iff.mpr ⟨hxA, fun y hy ↦ hmax hy⟩⟩

/-- If `(subsetCenter A).Nonempty`, then `subsetRadius A ≤ subsetRadius (interior A)`. -/
theorem subsetRadius_le_subsetRadius_interior {A : Set X} (hne : (subsetCenter A).Nonempty) :
    subsetRadius A ≤ subsetRadius (interior A) := by
  rw [← subsetSemiRadius_eq_subsetRadius_of_nonempty hne, subsetSemiRadius_le_iff]
  intro a ha
  by_cases ha_int : a ∈ interior A
  · calc
      infEDist a (frontier A) ≤ infEDist a (frontier (interior A)) :=
        infEDist_anti frontier_interior_subset
      _ ≤ subsetRadius (interior A) := infEDist_le_subsetRadius ha_int
  · have ha_fr : a ∈ frontier A := ⟨subset_closure ha, ha_int⟩
    rw [infEDist_zero_of_mem ha_fr]
    exact bot_le

/-- If `(subsetCenter A).Nonempty`, then `subsetRadius A ≤ subsetRadius (closure A)`. -/
theorem subsetRadius_le_subsetRadius_closure {A : Set X} (hne : (subsetCenter A).Nonempty) :
    subsetRadius A ≤ subsetRadius (closure A) := by
  rw [← subsetSemiRadius_eq_subsetRadius_of_nonempty hne, subsetSemiRadius_le_iff]
  intro a ha
  calc
    infEDist a (frontier A) ≤ infEDist a (frontier (closure A)) :=
      infEDist_anti frontier_closure_subset
    _ ≤ subsetRadius (closure A) := infEDist_le_subsetRadius (subset_closure ha)

/-- Subspace monotonicity of the radius: if `A ⊆ Y` in `X` and `(subsetCenter A).Nonempty`, then
`subsetRadius A ≤ subsetRadius ((Subtype.val : Y → X) ⁻¹' A)` in the subspace `Y`. -/
theorem subsetRadius_le_subsetRadius_subspace {Y A : Set X} (hAY : A ⊆ Y)
    (hne : (subsetCenter A).Nonempty) :
    subsetRadius A ≤ subsetRadius ((Subtype.val : Y → X) ⁻¹' A) := by
  rw [← subsetSemiRadius_eq_subsetRadius_of_nonempty hne, subsetSemiRadius_le_iff]
  intro a ha
  let aY : Y := ⟨a, hAY ha⟩
  have haY : aY ∈ (Subtype.val : Y → X) ⁻¹' A := ha
  have hsub := Topology.frontier_subtype_val_subset Y A
  have hed : infEDist (aY : X) (Subtype.val '' frontier ((Subtype.val : Y → X) ⁻¹' A)) =
      infEDist aY (frontier ((Subtype.val : Y → X) ⁻¹' A)) :=
    infEDist_image isometry_subtype_coe
  calc
    infEDist a (frontier A)
        ≤ infEDist (aY : X) (Subtype.val '' frontier ((Subtype.val : Y → X) ⁻¹' A)) :=
      infEDist_anti hsub
    _ = infEDist aY (frontier ((Subtype.val : Y → X) ⁻¹' A)) := hed
    _ ≤ subsetRadius ((Subtype.val : Y → X) ⁻¹' A) := infEDist_le_subsetRadius haY

end Section3Basic

/-! ### Isometric Equivalence Invariance -/

section IsometryInvariance

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- An isometric equivalence maps `subsetCenter A` onto `subsetCenter (f '' A)`. -/
theorem image_subsetCenter (f : X ≃ᵢ Y) (A : Set X) :
    f '' subsetCenter A = subsetCenter (f '' A) := by
  have hfr : f '' frontier A = frontier (f '' A) := f.toHomeomorph.image_frontier A
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  simp only [mem_image, f.injective.eq_iff, exists_eq_right, mem_subsetCenter_iff,
    ← hfr, infEDist_image f.isometry]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h _ ⟨b, hb, rfl⟩
    rw [infEDist_image f.isometry]
    exact h b hb
  · intro h b hb
    simpa only [infEDist_image f.isometry] using h (f b) ⟨b, hb, rfl⟩

/-- An isometric equivalence preserves nonemptiness of `subsetCenter`. -/
theorem subsetCenter_nonempty_iff_of_isometryEquiv (f : X ≃ᵢ Y) (A : Set X) :
    (subsetCenter A).Nonempty ↔ (subsetCenter (f '' A)).Nonempty := by
  rw [← image_subsetCenter f A, image_nonempty]

/-- An isometric equivalence preserves `subsetRadius`. -/
theorem subsetRadius_image_isometryEquiv (f : X ≃ᵢ Y) (A : Set X) :
    subsetRadius (f '' A) = subsetRadius A := by
  have hfr : f '' frontier A = frontier (f '' A) := f.toHomeomorph.image_frontier A
  rw [subsetRadius_def, ← image_subsetCenter f A, ← hfr, subsetRadius_def,
    setEDist_def, setEDist_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨x, hx⟩ ↦ ?_
    have hfx : f x ∈ f '' subsetCenter A := mem_image_of_mem f hx
    refine (iInf_le (fun z : ↥(f '' subsetCenter A) ↦
      infEDist z.1 (f '' frontier A)) ⟨f x, hfx⟩).trans_eq ?_
    exact infEDist_image f.isometry
  · refine le_iInf fun ⟨y, hy⟩ ↦ ?_
    rcases hy with ⟨x, hx, rfl⟩
    refine (iInf_le (fun z : subsetCenter A ↦
      infEDist z.1 (frontier A)) ⟨x, hx⟩).trans_eq ?_
    exact (infEDist_image f.isometry).symm

/-- An isometric equivalence preserves `subsetSemiRadius`. -/
theorem subsetSemiRadius_image_isometryEquiv (f : X ≃ᵢ Y) (A : Set X) :
    subsetSemiRadius (f '' A) = subsetSemiRadius A := by
  have hfr : f '' frontier A = frontier (f '' A) := f.toHomeomorph.image_frontier A
  rw [subsetSemiRadius_def, subsetSemiRadius_def, ← hfr]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨y, hy⟩ ↦ ?_
    rcases hy with ⟨x, hx, rfl⟩
    rw [infEDist_image f.isometry]
    exact le_iSup (fun z : A ↦ infEDist z.1 (frontier A)) ⟨x, hx⟩
  · refine iSup_le fun ⟨x, hx⟩ ↦ ?_
    rw [← infEDist_image f.isometry (x := x) (t := frontier A)]
    exact le_iSup (fun z : ↥(f '' A) ↦ infEDist z.1 (f '' frontier A))
      ⟨f x, mem_image_of_mem f hx⟩

/-- Obstruction from connectedness of centers: if `subsetCenter A` is connected while
`subsetCenter B` is not connected, no isometric equivalence `f : X ≃ᵢ Y` can satisfy
`f '' A = B`. -/
theorem not_exists_isometryEquiv_image_eq_of_isConnected {A : Set X} {B : Set Y}
    (hA : IsConnected (subsetCenter A)) (hB : ¬ IsConnected (subsetCenter B)) :
    ¬ ∃ f : X ≃ᵢ Y, f '' A = B := by
  rintro ⟨f, rfl⟩
  exact hB (image_subsetCenter f A ▸ hA.image f f.continuous.continuousOn)

end IsometryInvariance

/-! ### Quasi-Center, Quasi-Radius, and Largest Open Balls -/

section Section6Quasi

variable {X : Type*} [PseudoMetricSpace X]

/-- For every subset `A ⊆ X`, `subsetSemiQuasiRadius A ≤ subsetSemiRadius A`. -/
theorem subsetSemiQuasiRadius_le_subsetSemiRadius (A : Set X) :
    subsetSemiQuasiRadius A ≤ subsetSemiRadius A := by
  rw [subsetSemiQuasiRadius_le_iff]
  intro a ha
  exact (infEDist_compl_le_infEDist_frontier a A).trans (infEDist_le_subsetSemiRadius ha)

/-- For every subset `A ⊆ X`, `subsetSemiQuasiRadius A ≤ subsetRadius A`. -/
theorem subsetSemiQuasiRadius_le_subsetRadius (A : Set X) :
    subsetSemiQuasiRadius A ≤ subsetRadius A :=
  (subsetSemiQuasiRadius_le_subsetSemiRadius A).trans (subsetSemiRadius_le_subsetRadius A)

/-- If `(subsetQuasiCenter A).Nonempty`, then `subsetQuasiRadius A ≤ subsetRadius A`. -/
theorem subsetQuasiRadius_le_subsetRadius_of_nonempty {A : Set X}
    (hne : (subsetQuasiCenter A).Nonempty) :
    subsetQuasiRadius A ≤ subsetRadius A := by
  rw [← subsetSemiQuasiRadius_eq_subsetQuasiRadius_of_nonempty hne]
  exact subsetSemiQuasiRadius_le_subsetRadius A

/-- If `A ⊆ frontier A`, then `subsetQuasiCenter A = A`. -/
theorem subsetQuasiCenter_of_subset_frontier {A : Set X} (hsub : A ⊆ frontier A) :
    subsetQuasiCenter A = A := by
  ext a
  simp only [mem_subsetQuasiCenter_iff]
  refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun b hb ↦ ?_⟩⟩
  have ha0 : infEDist a Aᶜ = 0 := by
    rw [infEDist_compl_eq_infEDist_compl_interior]
    exact infEDist_zero_of_mem (hsub ha).2
  have hb0 : infEDist b Aᶜ = 0 := by
    rw [infEDist_compl_eq_infEDist_compl_interior]
    exact infEDist_zero_of_mem (hsub hb).2
  rw [ha0, hb0]

/-- If `A` is nonempty and `A ⊆ frontier A`, then `subsetQuasiRadius A = 0`. -/
theorem subsetQuasiRadius_of_subset_frontier {A : Set X} (hne : A.Nonempty)
    (hsub : A ⊆ frontier A) : subsetQuasiRadius A = 0 := by
  obtain ⟨a, ha⟩ := hne
  have ha_qc : a ∈ subsetQuasiCenter A := by
    rwa [subsetQuasiCenter_of_subset_frontier hsub]
  rw [subsetQuasiRadius_eq_infEDist_of_mem ha_qc, infEDist_compl_eq_infEDist_compl_interior]
  exact infEDist_zero_of_mem (hsub ha).2

/-- If `A` has nonempty interior, then `subsetQuasiCenter A ⊆ interior A`. -/
theorem subsetQuasiCenter_subset_interior {A : Set X} (hint : (interior A).Nonempty) :
    subsetQuasiCenter A ⊆ interior A := by
  obtain ⟨x₀, hx₀⟩ := hint
  have hx₀_pos : 0 < infEDist x₀ Aᶜ := by
    rw [infEDist_pos_iff_notMem_closure, closure_compl]
    exact notMem_compl_iff.mpr hx₀
  intro a ha
  by_contra ha_nint
  have ha0 : infEDist a Aᶜ = 0 := by
    rw [infEDist_compl_eq_infEDist_compl_interior]
    exact infEDist_zero_of_mem ha_nint
  have hle : infEDist x₀ Aᶜ ≤ infEDist a Aᶜ :=
    (mem_subsetQuasiCenter_iff.mp ha).2 x₀ (interior_subset hx₀)
  exact hx₀_pos.not_ge (ha0 ▸ hle)

/-- For a nonempty subset `A ⊆ X`, `interior A = ∅` if and only if `subsetQuasiRadius A = 0`. -/
theorem interior_eq_empty_iff_subsetQuasiRadius_eq_zero {A : Set X} (hne : A.Nonempty) :
    interior A = ∅ ↔ subsetQuasiRadius A = 0 := by
  constructor
  · intro hint
    refine subsetQuasiRadius_of_subset_frontier hne fun a ha ↦ ?_
    rw [frontier, Set.mem_sdiff, hint]
    exact ⟨subset_closure ha, notMem_empty a⟩
  · intro hqrad
    have hqc_ne : (subsetQuasiCenter A).Nonempty := by
      rcases (subsetQuasiCenter A).eq_empty_or_nonempty with hemp | hne'
      · have htop := subsetQuasiRadius_eq_top_of_center_empty hemp
        rw [hqrad] at htop
        exact False.elim (ENNReal.zero_ne_top htop)
      · exact hne'
    obtain ⟨a, ha⟩ := hqc_ne
    have ha0 : infEDist a Aᶜ = 0 := by
      rw [← subsetQuasiRadius_eq_infEDist_of_mem ha, hqrad]
    have ha_cl : a ∈ closure Aᶜ := mem_closure_iff_infEDist_zero.mpr ha0
    rw [closure_compl] at ha_cl
    by_contra hint_ne
    have hint : (interior A).Nonempty := nonempty_iff_ne_empty.mpr hint_ne
    exact ha_cl (subsetQuasiCenter_subset_interior hint ha)

/-- Every open extended ball `eball a (subsetQuasiRadius A)` centered at `a ∈ subsetQuasiCenter A`
is contained in `A`. -/
theorem eball_subsetQuasiRadius_subset {A : Set X} {a : X} (ha : a ∈ subsetQuasiCenter A) :
    eball a (subsetQuasiRadius A) ⊆ A := by
  rw [subsetQuasiRadius_eq_infEDist_of_mem ha]
  intro y hy
  rw [mem_eball, edist_comm] at hy
  by_contra hyA
  exact (infEDist_le_edist_of_mem hyA).not_gt hy

/-- Any open extended ball `eball a r` centered at `a ∈ A` and contained in `A` has radius
`r ≤ subsetSemiQuasiRadius A` (and hence `r ≤ subsetQuasiRadius A`). -/
theorem eball_subset_imp_le_subsetSemiQuasiRadius {A : Set X} {a : X} (ha : a ∈ A) {r : ℝ≥0∞}
    (hsub : eball a r ⊆ A) : r ≤ subsetSemiQuasiRadius A := by
  refine (le_infEDist.mpr fun b hb ↦ ?_).trans (infEDist_compl_le_subsetSemiQuasiRadius ha)
  by_contra hlt
  push Not at hlt
  rw [edist_comm] at hlt
  exact hb (hsub hlt)

/-- When `subsetQuasiCenter A = ∅`, any open ball `ball a r` centered in `A` and contained in `A`
is strictly exceeded in radius by another open ball `ball b s ⊆ A` with `b ∈ A` and `r < s`. -/
theorem exists_larger_open_ball_of_subsetQuasiCenter_eq_empty {A : Set X}
    (hqc : subsetQuasiCenter A = ∅) {a : X} (ha : a ∈ A) {r : ℝ} (hsub : ball a r ⊆ A) :
    ∃ b ∈ A, ∃ s : ℝ, r < s ∧ ball b s ⊆ A := by
  have ha_not : a ∉ subsetQuasiCenter A := hqc ▸ notMem_empty a
  simp only [mem_subsetQuasiCenter_iff, ha, true_and, not_forall, not_le] at ha_not
  obtain ⟨b, hb, hlt⟩ := ha_not
  by_cases hr0 : r < 0
  · exact ⟨b, hb, 0, hr0, by simp⟩
  · push Not at hr0
    have hr_le : ENNReal.ofReal r ≤ infEDist a Aᶜ := by
      rw [le_infEDist]
      intro y hy
      by_contra hlt_y
      push Not at hlt_y
      rw [edist_comm, edist_dist] at hlt_y
      have hy_ball : y ∈ ball a r := by
        rw [mem_ball]
        rcases eq_or_lt_of_le hr0 with rfl | hr_pos
        · exact absurd hlt_y (by simp)
        · exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hlt_y
      exact hy (hsub hy_ball)
    obtain ⟨s, hs_pos, hrs, hs_lt⟩ : ∃ s : ℝ, 0 < s ∧ r < s ∧
        ENNReal.ofReal s < infEDist b Aᶜ := by
      obtain ⟨s, _, hrs_e, hs_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (hr_le.trans_lt hlt)
      have hs_pos : 0 < s := by
        by_contra hle
        push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hrs_e
        exact not_lt_of_ge bot_le hrs_e
      exact ⟨s, hs_pos, (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hrs_e, hs_lt⟩
    refine ⟨b, hb, s, hrs, fun y hy ↦ ?_⟩
    by_contra hyc
    rw [mem_ball, dist_comm, ← ENNReal.ofReal_lt_ofReal_iff hs_pos, ← edist_dist] at hy
    exact (infEDist_le_edist_of_mem hyc).not_gt (hy.trans hs_lt)

/-- When `subsetQuasiCenter A = ∅`, no open ball centered in `A` and contained in `A` attains the
largest radius among open balls of `X` contained in `A`. -/
theorem not_exists_largest_open_ball_of_subsetQuasiCenter_eq_empty {A : Set X}
    (hqc : subsetQuasiCenter A = ∅) :
    ¬ ∃ a ∈ A, ∃ r : ℝ, ball a r ⊆ A ∧ ∀ b : X, ∀ s : ℝ, ball b s ⊆ A → s ≤ r := by
  rintro ⟨a, ha, r, hsub, hmax⟩
  obtain ⟨b, _, s, hrs, hs_sub⟩ :=
    exists_larger_open_ball_of_subsetQuasiCenter_eq_empty hqc ha hsub
  exact hrs.not_ge (hmax b s hs_sub)

/-- For a proper subset `A` of `X` with nonempty quasi-center, an open ball `ball a r` with
`a ∈ A` and `0 ≤ r` has the maximum possible real radius `(subsetQuasiRadius A).toReal` among all
open balls of `X` contained in `A` if and only if `a ∈ subsetQuasiCenter A` and
`r = (subsetQuasiRadius A).toReal`. -/
theorem largest_open_ball_iff_mem_subsetQuasiCenter {A : Set X} (hproper : A ≠ Set.univ)
    (hqc : (subsetQuasiCenter A).Nonempty) {a : X} (ha : a ∈ A) {r : ℝ} (hr : 0 ≤ r) :
    (ball a r ⊆ A ∧ ∀ b : X, ∀ s : ℝ, ball b s ⊆ A → s ≤ r) ↔
      a ∈ subsetQuasiCenter A ∧ r = (subsetQuasiRadius A).toReal := by
  have hcompl : Aᶜ.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hproper (compl_empty_iff.mp h)
  obtain ⟨c₀, hc₀⟩ := hqc
  have hqfin : subsetQuasiRadius A ≠ ⊤ := by
    rw [subsetQuasiRadius_eq_infEDist_of_mem hc₀]
    exact infEDist_ne_top hcompl
  have hball_eq : ∀ (x : X) {t : ℝ}, 0 ≤ t → eball x (ENNReal.ofReal t) = ball x t := by
    intro x t ht
    ext y
    rw [mem_eball, mem_ball, edist_dist]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [dist_nonneg]
    · exact ENNReal.ofReal_lt_ofReal_iff ht_pos
  constructor
  · rintro ⟨hsub, hmax⟩
    have hc₀_sub : ball c₀ (subsetQuasiRadius A).toReal ⊆ A := by
      rw [← hball_eq c₀ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hqfin]
      exact eball_subsetQuasiRadius_subset hc₀
    have hq_le_r : (subsetQuasiRadius A).toReal ≤ r :=
      hmax c₀ (subsetQuasiRadius A).toReal hc₀_sub
    have hr_le_a : ENNReal.ofReal r ≤ infEDist a Aᶜ := by
      rw [le_infEDist]
      intro y hy
      by_contra hlt
      push Not at hlt
      rw [edist_comm] at hlt
      have hy_ball : y ∈ ball a r := by
        rw [← hball_eq a hr]
        exact hlt
      exact hy (hsub hy_ball)
    have ha_le_q : infEDist a Aᶜ ≤ subsetQuasiRadius A := infEDist_compl_le_subsetQuasiRadius ha
    have hr_le_q : r ≤ (subsetQuasiRadius A).toReal := by
      have h1 := ENNReal.toReal_mono hqfin (hr_le_a.trans ha_le_q)
      rwa [ENNReal.toReal_ofReal hr] at h1
    have hr_eq : r = (subsetQuasiRadius A).toReal := le_antisymm hr_le_q hq_le_r
    have ha_eq : infEDist a Aᶜ = subsetQuasiRadius A := by
      refine le_antisymm ha_le_q ?_
      rw [← ENNReal.ofReal_toReal hqfin, ← hr_eq]
      exact hr_le_a
    refine ⟨mem_subsetQuasiCenter_iff.mpr ⟨ha, fun b hb ↦ ?_⟩, hr_eq⟩
    rw [ha_eq]
    exact infEDist_compl_le_subsetQuasiRadius hb
  · rintro ⟨ha_qc, rfl⟩
    refine ⟨?_, fun b s hs_sub ↦ ?_⟩
    · rw [← hball_eq a ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hqfin]
      exact eball_subsetQuasiRadius_subset ha_qc
    · by_cases hs0 : s ≤ 0
      · exact hs0.trans ENNReal.toReal_nonneg
      · push Not at hs0
        have hb : b ∈ A := hs_sub (mem_ball_self hs0)
        have hesub : eball b (ENNReal.ofReal s) ⊆ A := by
          rwa [hball_eq b hs0.le]
        have hle := (eball_subset_imp_le_subsetSemiQuasiRadius hb hesub).trans
          (subsetSemiQuasiRadius_le_subsetQuasiRadius A)
        have htr := ENNReal.toReal_mono hqfin hle
        rwa [ENNReal.toReal_ofReal hs0.le] at htr

/-- When `A` is a proper subset of `X` with nonempty interior and nonempty quasi-center, an
unrestricted open ball `ball a r` (`a : X`, `r : ℝ`) has the maximum radius among all open balls
of `X` contained in `A` if and only if `a ∈ subsetQuasiCenter A` and
`r = (subsetQuasiRadius A).toReal`. -/
theorem largest_open_ball_iff_of_interior_nonempty {A : Set X} (hproper : A ≠ Set.univ)
    (hint : (interior A).Nonempty) (hqc : (subsetQuasiCenter A).Nonempty) {a : X} {r : ℝ} :
    (ball a r ⊆ A ∧ ∀ b : X, ∀ s : ℝ, ball b s ⊆ A → s ≤ r) ↔
      a ∈ subsetQuasiCenter A ∧ r = (subsetQuasiRadius A).toReal := by
  have hcompl : Aᶜ.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hproper (compl_empty_iff.mp h)
  obtain ⟨c₀, hc₀⟩ := hqc
  have hqfin : subsetQuasiRadius A ≠ ⊤ := by
    rw [subsetQuasiRadius_eq_infEDist_of_mem hc₀]
    exact infEDist_ne_top hcompl
  have hqpos : 0 < (subsetQuasiRadius A).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) hqfin
    have hneA : A.Nonempty := hint.mono interior_subset
    exact hint.ne_empty ((interior_eq_empty_iff_subsetQuasiRadius_eq_zero hneA).mpr h0)
  have hc₀_sub : ball c₀ (subsetQuasiRadius A).toReal ⊆ A :=
    ((largest_open_ball_iff_mem_subsetQuasiCenter hproper ⟨c₀, hc₀⟩
      (subsetQuasiCenter_subset A hc₀) ENNReal.toReal_nonneg).mpr ⟨hc₀, rfl⟩).1
  constructor
  · rintro ⟨hsub, hmax⟩
    have hr_pos : 0 < r := hqpos.trans_le (hmax c₀ (subsetQuasiRadius A).toReal hc₀_sub)
    have haA : a ∈ A := hsub (mem_ball_self hr_pos)
    exact (largest_open_ball_iff_mem_subsetQuasiCenter hproper ⟨c₀, hc₀⟩ haA hr_pos.le).mp
      ⟨hsub, hmax⟩
  · rintro ⟨ha_qc, rfl⟩
    exact (largest_open_ball_iff_mem_subsetQuasiCenter hproper ⟨c₀, hc₀⟩
      (subsetQuasiCenter_subset A ha_qc) ENNReal.toReal_nonneg).mpr ⟨ha_qc, rfl⟩

/-- Monotonicity of `subsetQuasiRadius` under inclusion when `(subsetQuasiCenter A).Nonempty`. -/
theorem subsetQuasiRadius_mono {A B : Set X} (hAB : A ⊆ B)
    (hne : (subsetQuasiCenter A).Nonempty) :
    subsetQuasiRadius A ≤ subsetQuasiRadius B := by
  rw [← subsetSemiQuasiRadius_eq_subsetQuasiRadius_of_nonempty hne, subsetSemiQuasiRadius_le_iff]
  intro a ha
  exact (infEDist_anti (compl_subset_compl.mpr hAB)).trans
    (infEDist_compl_le_subsetQuasiRadius (hAB ha))

/-- For a nonclopen subset `A ⊆ X` with `(subsetCenter A).Nonempty`,
`subsetRadius A ≤ ediam (closure A)`. -/
theorem subsetRadius_le_ediam_closure {A : Set X} (hnclop : ¬ IsClopen A)
    (hne : (subsetCenter A).Nonempty) :
    subsetRadius A ≤ ediam (closure A) := by
  obtain ⟨a, ha⟩ := hne
  have hfr : (frontier A).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hnclop (isClopen_iff_frontier_eq_empty.mpr h)
  obtain ⟨b, hb⟩ := hfr
  rw [subsetRadius_eq_infEDist_of_mem ha]
  exact (infEDist_le_edist_of_mem hb).trans
    (edist_le_ediam_of_mem (subset_closure (mem_subsetCenter_iff.mp ha).1) hb.1)

/-- For any nonclopen subset `A ⊆ X` with `(subsetCenter A).Nonempty`,
`subsetRadius A ≤ ediam A`. -/
theorem subsetRadius_le_ediam {A : Set X} (hnclop : ¬ IsClopen A)
    (hne : (subsetCenter A).Nonempty) :
    subsetRadius A ≤ ediam A := by
  simpa [ediam_closure] using subsetRadius_le_ediam_closure hnclop hne

end Section6Quasi

/-! ### Path-Metric / Length-Space Coincidence, Monotonicity, and Concentricity -/

section LengthSpaceCenter

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsLengthSpace X]

/-- In a length space, `subsetQuasiCenter A = subsetCenter A` for every subset `A ⊆ X`. -/
theorem subsetQuasiCenter_eq_subsetCenter (A : Set X) :
    subsetQuasiCenter A = subsetCenter A := by
  ext a
  simp only [mem_subsetQuasiCenter_iff, mem_subsetCenter_iff]
  refine and_congr_right fun ha ↦ forall₂_congr fun b hb ↦ ?_
  rw [Metric.infEDist_frontier_eq_infEDist_compl ha,
    Metric.infEDist_frontier_eq_infEDist_compl hb]

/-- In a length space, `subsetQuasiRadius A = subsetRadius A` for every subset `A ⊆ X`. -/
theorem subsetQuasiRadius_eq_subsetRadius (A : Set X) :
    subsetQuasiRadius A = subsetRadius A := by
  rcases (subsetCenter A).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · have hqemp : subsetQuasiCenter A = ∅ := by
      rwa [subsetQuasiCenter_eq_subsetCenter A]
    rw [subsetRadius_eq_top_of_center_empty hemp,
      subsetQuasiRadius_eq_top_of_center_empty hqemp]
  · have ha_qc : a ∈ subsetQuasiCenter A := by
      rwa [subsetQuasiCenter_eq_subsetCenter A]
    rw [subsetQuasiRadius_eq_infEDist_of_mem ha_qc,
      subsetRadius_eq_infEDist_of_mem ha,
      Metric.infEDist_frontier_eq_infEDist_compl (mem_subsetCenter_iff.mp ha).1]

/-- In a length space, if `A ⊆ B` and `(subsetCenter A).Nonempty`, then
`subsetRadius A ≤ subsetRadius B`. -/
theorem subsetRadius_mono_of_isLengthSpace {A B : Set X} (hAB : A ⊆ B)
    (hne : (subsetCenter A).Nonempty) :
    subsetRadius A ≤ subsetRadius B := by
  rw [← subsetQuasiRadius_eq_subsetRadius A,
    ← subsetQuasiRadius_eq_subsetRadius B]
  refine subsetQuasiRadius_mono hAB ?_
  rwa [subsetQuasiCenter_eq_subsetCenter A]

/-- In a length space, if `A` has nonempty interior and nonempty center, then
`subsetRadius (interior A) = subsetRadius A`. -/
theorem subsetRadius_interior_eq_of_isLengthSpace {A : Set X} (hint : (interior A).Nonempty)
    (hne : (subsetCenter A).Nonempty) :
    subsetRadius (interior A) = subsetRadius A := by
  refine le_antisymm ?_ (subsetRadius_le_subsetRadius_interior hne)
  rw [← subsetQuasiRadius_eq_subsetRadius (interior A),
    ← subsetQuasiRadius_eq_subsetRadius A]
  have hqc_eq : ∀ x, infEDist x (interior A)ᶜ = infEDist x Aᶜ :=
    fun x ↦ (infEDist_compl_eq_infEDist_compl_interior x A).symm
  obtain ⟨c, hc⟩ := hne
  obtain ⟨hc_mem, hc_max⟩ := mem_subsetCenter_iff.mp hc
  have hc_int : c ∈ interior A := subsetCenter_subset_interior hint hc
  have hc_qcent_int : c ∈ subsetQuasiCenter (interior A) := by
    rw [mem_subsetQuasiCenter_iff]
    refine ⟨hc_int, fun b hb ↦ ?_⟩
    rw [hqc_eq b, hqc_eq c,
      ← Metric.infEDist_frontier_eq_infEDist_compl (interior_subset hb),
      ← Metric.infEDist_frontier_eq_infEDist_compl hc_mem]
    exact hc_max b (interior_subset hb)
  have hc_qcent : c ∈ subsetQuasiCenter A := by
    rwa [subsetQuasiCenter_eq_subsetCenter A]
  rw [subsetQuasiRadius_eq_infEDist_of_mem hc_qcent_int,
    subsetQuasiRadius_eq_infEDist_of_mem hc_qcent, hqc_eq c]

/-- In a length space, if `A` has nonempty interior and nonempty center, then `A` and `interior A`
are concentric (`AreConcentric A (interior A)`). -/
theorem areConcentric_interior_of_isLengthSpace {A : Set X} (hint : (interior A).Nonempty)
    (hne : (subsetCenter A).Nonempty) :
    AreConcentric A (interior A) := by
  rw [areConcentric_iff]
  refine ⟨hne, ?_⟩
  rw [← subsetQuasiCenter_eq_subsetCenter A,
    ← subsetQuasiCenter_eq_subsetCenter (interior A)]
  have hqc_eq : ∀ x, infEDist x (interior A)ᶜ = infEDist x Aᶜ :=
    fun x ↦ (infEDist_compl_eq_infEDist_compl_interior x A).symm
  ext x
  simp only [mem_subsetQuasiCenter_iff]
  constructor
  · intro hx
    have hx_int : x ∈ interior A :=
      subsetQuasiCenter_subset_interior hint (mem_subsetQuasiCenter_iff.mpr hx)
    refine ⟨hx_int, fun b hb ↦ ?_⟩
    rw [hqc_eq b, hqc_eq x]
    exact hx.2 b (interior_subset hb)
  · intro hx
    refine ⟨interior_subset hx.1, fun b hb ↦ ?_⟩
    by_cases hb_int : b ∈ interior A
    · rw [← hqc_eq b, ← hqc_eq x]
      exact hx.2 b hb_int
    · have hb0 : infEDist b Aᶜ = 0 := by
        rw [← hqc_eq b]
        exact infEDist_zero_of_mem hb_int
      rw [hb0]
      exact bot_le

end LengthSpaceCenter

/-! ### Normed-Space Diameter Upper Bound -/

section NormedDiameterBound

/-- In a nontrivial real normed vector space, for any subset `A` with nonempty center,
`2 * subsetRadius A ≤ ediam A`. -/
theorem two_mul_subsetRadius_le_ediam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {A : Set E} (hne : (subsetCenter A).Nonempty) :
    2 * subsetRadius A ≤ ediam A := by
  obtain ⟨a, ha⟩ := hne
  rw [← subsetQuasiRadius_eq_subsetRadius A]
  have ha_qc : a ∈ subsetQuasiCenter A := by
    rwa [subsetQuasiCenter_eq_subsetCenter A]
  rw [subsetQuasiRadius_eq_infEDist_of_mem ha_qc]
  exact NormedSpace.two_mul_infEDist_compl_le_ediam A a

end NormedDiameterBound

end Papers.arxiv_2406_15772
