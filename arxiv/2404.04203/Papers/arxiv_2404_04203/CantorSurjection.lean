module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nebojša Elez and Ognjen Papaz,
"On a generalization of compact and connected spaces", arXiv:2404.04203 (v1),
https://arxiv.org/abs/2404.04203v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2404_04203.CCC

import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Papers.arxiv_2404_04203.RealLine

/-!
# Cantor-Product Surjection and Coincidence of GCC and CCC Spaces on the Real Line

This module formalizes the compact component-selector characterization of generalized compact and
connected (GCC) subspaces of `ℝ`, the equivalence between GCC spaces and continuous images of
products of compact and connected spaces (CCC spaces) for all subspaces of `ℝ`, and the existence
of a continuous surjection from `cantorSet × ℝ` onto every nonempty GCC subspace of `ℝ`, from
Nebojša Elez and Ognjen Papaz, *On a generalization of compact and connected spaces*
(`arXiv:2404.04203v1`, `main.tex`, lines 98--101, 174--177, and
382--428), under standard Lean axioms.

## Main declarations

- **Canonical component selector on `ℝ`**:
  - `Papers.arxiv_2404_04203.canonicalComponentSelector`,
    `Papers.arxiv_2404_04203.canonicalComponentSelector_def`,
    `Papers.arxiv_2404_04203.diff_interior_subset_canonicalComponentSelector`,
    `Papers.arxiv_2404_04203.canonicalComponentSelector_subset`,
    `Papers.arxiv_2404_04203.canonicalComponentSelector_sub`,
    `Papers.arxiv_2404_04203.canonicalComponentSelector_inter_interior`,
    `Papers.arxiv_2404_04203.canonicalComponentSelector_of_interior_eq_empty`.
- **Compact component-selector characterization of GCC subspaces of `ℝ`**:
  - `Papers.arxiv_2404_04203.isGCCSpace_iff_isCompact_iUnion_component_selector`: for any
    subspace `X ⊆ ℝ` and any selector `φ` picking all non-interior points and a single interior
    point (when nonempty) from each connected component of `X`, `↥X` is a GCC space if and only if
    `⋃ C, φ C` is compact in `ℝ`.
  - `Papers.arxiv_2404_04203.isGCCSpace_iff_isCompact_iUnion_connectedComponents_selector`:
    equivalent formulation indexed by the component quotient `ConnectedComponents ↥X`.
- **Coincidence of GCC and CCC spaces on the real line**:
  - `Papers.arxiv_2404_04203.isGCCSpace_iff_isCCCSpace`: for every subset `X : Set ℝ`,
    `IsGCCSpace ↥X ↔ IsCCCSpace ↥X`.
- **Continuous surjections from `ℝ` and `cantorSet × ℝ`**:
  - `Papers.arxiv_2404_04203.exists_continuous_surjective_real_of_isConnected`: every nonempty
    connected subset `C` of `ℝ` is a continuous surjective image of `ℝ`.
  - `Papers.arxiv_2404_04203.exists_continuous_surjective_cantorSet_prod_real_of_isGCCSpace`:
    every nonempty GCC subspace `X ⊆ ℝ` admits a continuous surjection `cantorSet × ℝ → ↥X`.
  - `Papers.arxiv_2404_04203.exists_continuous_range_cantorSet_prod_real_eq_of_isGCCSpace`: range
    formulation `∃ f : cantorSet × ℝ → ℝ, Continuous f ∧ Set.range f = X` for nonempty GCC subspaces
    of `ℝ`.
  - `Papers.arxiv_2404_04203.isGCCSpace_iff_exists_continuous_surjective_cantorSet_prod_real`: a
    nonempty subspace `X ⊆ ℝ` is a GCC space if and only if it is a continuous surjective image of
    `cantorSet × ℝ`.

## Source correspondence

- Lemma 1 (`main.tex` lines 384--396):
  `Papers.arxiv_2404_04203.canonicalComponentSelector`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_isCompact_iUnion_component_selector`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_isCompact_iUnion_connectedComponents_selector`.
- Equality of the GCC and CCC classes on the real line (`main.tex` Abstract line 100 and
  Introduction line 176):
  `Papers.arxiv_2404_04203.isGCCSpace_iff_isCCCSpace`.
- Theorem 4 (`main.tex` lines 398--427):
  `Papers.arxiv_2404_04203.exists_continuous_surjective_real_of_isConnected`,
  `Papers.arxiv_2404_04203.exists_continuous_surjective_cantorSet_prod_real_of_isGCCSpace`,
  `Papers.arxiv_2404_04203.exists_continuous_range_cantorSet_prod_real_eq_of_isGCCSpace`,
  `Papers.arxiv_2404_04203.isGCCSpace_iff_exists_continuous_surjective_cantorSet_prod_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04203

open Filter Function Set TopologicalSpace Topology

/-! ### Canonical component selector -/

section CanonicalSelector

attribute [local instance] Classical.propDecidable

/-- Canonical component selector for a subset `X` of `ℝ`: for each connected component `C` of `X`
(viewed as an element of `connectedComponentIn X '' X`), `canonicalComponentSelector X C` consists
of the non-interior points `C \ interior C` together with one chosen point of `interior C` whenever
`interior C` is nonempty. -/
noncomputable def canonicalComponentSelector (X : Set ℝ)
    (C : ↥(connectedComponentIn X '' X)) : Set ℝ :=
  (C.1 \ interior C.1) ∪ if h : (interior C.1).Nonempty then {Classical.choose h} else ∅

/-- Definitional unfolding of `Papers.arxiv_2404_04203.canonicalComponentSelector`. -/
theorem canonicalComponentSelector_def (X : Set ℝ) (C : ↥(connectedComponentIn X '' X)) :
    canonicalComponentSelector X C =
      ((C.1 \ interior C.1) ∪
        if h : (interior C.1).Nonempty then {Classical.choose h} else ∅) := by
  rfl

/-- Every non-interior point of a component `C` belongs to
`Papers.arxiv_2404_04203.canonicalComponentSelector X C`. -/
theorem diff_interior_subset_canonicalComponentSelector (X : Set ℝ)
    (C : ↥(connectedComponentIn X '' X)) :
    C.1 \ interior C.1 ⊆ canonicalComponentSelector X C :=
  subset_union_left

/-- The canonical component selector `Papers.arxiv_2404_04203.canonicalComponentSelector X C` is
contained in `C`. -/
theorem canonicalComponentSelector_subset (X : Set ℝ) (C : ↥(connectedComponentIn X '' X)) :
    canonicalComponentSelector X C ⊆ C.1 := by
  refine union_subset sdiff_subset ?_
  split_ifs with h
  · exact singleton_subset_iff.mpr (interior_subset (Classical.choose_spec h))
  · exact empty_subset _

/-- The canonical component selector sandwiches `C \ interior C` inside `C`. -/
theorem canonicalComponentSelector_sub (X : Set ℝ) (C : ↥(connectedComponentIn X '' X)) :
    C.1 \ interior C.1 ⊆ canonicalComponentSelector X C ∧ canonicalComponentSelector X C ⊆ C.1 :=
  ⟨diff_interior_subset_canonicalComponentSelector X C, canonicalComponentSelector_subset X C⟩

/-- Whenever `interior C.1` is nonempty, `Papers.arxiv_2404_04203.canonicalComponentSelector X C`
meets `interior C.1`
in the singleton `{Classical.choose h}`. -/
theorem canonicalComponentSelector_inter_interior (X : Set ℝ)
    {C : ↥(connectedComponentIn X '' X)} (h : (interior C.1).Nonempty) :
    canonicalComponentSelector X C ∩ interior C.1 = {Classical.choose h} := by
  rw [canonicalComponentSelector_def, dite_eq_left h]
  ext z
  simp only [mem_inter_iff, mem_union, Set.mem_sdiff, mem_singleton_iff]
  exact ⟨fun hz ↦ hz.1.resolve_left (fun hd ↦ hd.2 hz.2),
    fun hzeq ↦ ⟨Or.inr hzeq, hzeq ▸ Classical.choose_spec h⟩⟩

/-- When `interior C.1` is empty, `Papers.arxiv_2404_04203.canonicalComponentSelector X C` equals
`C.1`. -/
@[simp, grind =]
theorem canonicalComponentSelector_of_interior_eq_empty (X : Set ℝ)
    {C : ↥(connectedComponentIn X '' X)} (h : interior C.1 = ∅) :
    canonicalComponentSelector X C = C.1 := by
  have hne : ¬ (interior C.1).Nonempty := by simp [h]
  rw [canonicalComponentSelector_def, dite_eq_right hne, h, sdiff_empty, union_empty]

end CanonicalSelector

/-! ### Private sequential and order-topological helpers -/

section PrivateHelpers

private lemma exists_const_or_strictMono_or_strictAnti_subseq {α : Type*} [LinearOrder α]
    (z : ℕ → α) :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ ((∃ c, ∀ k, z (φ k) = c) ∨ StrictMono (z ∘ φ) ∨ StrictAnti (z ∘ φ)) := by
  classical
  let Peak : ℕ → Prop := fun m ↦ ∀ n > m, z n ≤ z m
  by_cases hinf : ∀ k, ∃ m > k, Peak m
  · obtain ⟨m₀, -, hm₀⟩ := hinf 0
    choose g hg_gt hg_peak using hinf
    let φ₁ : ℕ → ℕ := fun k ↦ g^[k] m₀
    have hφ₁_peak : ∀ k, Peak (φ₁ k) := by
      intro k
      induction k with
      | zero => exact hm₀
      | succ k _ =>
        dsimp only [φ₁]
        rw [Function.iterate_succ_apply']
        exact hg_peak _
    have hφ₁_lt : ∀ k, φ₁ k < φ₁ (k + 1) := fun k ↦ by
      dsimp only [φ₁]
      rw [Function.iterate_succ_apply']
      exact hg_gt _
    have hφ₁ : StrictMono φ₁ := strictMono_nat_of_lt_succ hφ₁_lt
    let w : ℕ → α := z ∘ φ₁
    have hw_anti : Antitone w := antitone_nat_of_succ_le fun k ↦ hφ₁_peak k (φ₁ (k + 1)) (hφ₁_lt k)
    by_cases hstab : ∃ M, ∀ k ≥ M, w k = w M
    · obtain ⟨M, hM⟩ := hstab
      refine ⟨fun k ↦ φ₁ (M + k),
        hφ₁.comp (strictMono_nat_of_lt_succ fun k ↦ by omega),
        Or.inl ⟨w M, fun k ↦ hM (M + k) (by omega)⟩⟩
    · push Not at hstab
      have hstep : ∀ M, ∃ k > M, w k < w M := by
        intro M
        obtain ⟨k, hkM, hne⟩ := hstab M
        have hlt : M < k := lt_of_le_of_ne hkM fun heq ↦ hne (heq ▸ rfl)
        exact ⟨k, hlt, lt_of_le_of_ne (hw_anti hkM) hne⟩
      choose h hh_gt hh_lt using hstep
      let ψ : ℕ → ℕ := fun k ↦ h^[k] 0
      have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
        dsimp only [ψ]
        rw [Function.iterate_succ_apply']
        exact hh_gt _
      have hanti : StrictAnti (z ∘ (φ₁ ∘ ψ)) := strictAnti_nat_of_succ_lt fun k ↦ by
        change w (ψ (k + 1)) < w (ψ k)
        dsimp only [ψ]
        rw [Function.iterate_succ_apply']
        exact hh_lt _
      exact ⟨φ₁ ∘ ψ, hφ₁.comp hψ, Or.inr (Or.inr hanti)⟩
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    have hstep : ∀ m ≥ N + 1, ∃ n > m, z m < z n := by
      intro m hm
      have hnot : ¬ Peak m := hN m (by omega)
      dsimp only [Peak] at hnot
      push Not at hnot
      exact hnot
    choose g hg_gt hg_lt using fun m : {m : ℕ // N + 1 ≤ m} ↦ hstep m.1 m.2
    let step : {m : ℕ // N + 1 ≤ m} → {m : ℕ // N + 1 ≤ m} :=
      fun m ↦ ⟨g m, le_trans m.2 (hg_gt m).le⟩
    let ψ : ℕ → {m : ℕ // N + 1 ≤ m} := fun k ↦ step^[k] ⟨N + 1, le_rfl⟩
    refine ⟨fun k ↦ (ψ k).1, strictMono_nat_of_lt_succ fun k ↦ ?_,
      Or.inr (Or.inl (strictMono_nat_of_lt_succ fun k ↦ ?_))⟩
    · dsimp only [ψ]
      rw [Function.iterate_succ_apply']
      exact hg_gt (ψ k)
    · dsimp only [ψ, Function.comp_apply]
      rw [Function.iterate_succ_apply']
      exact hg_lt (ψ k)

private def altInterleave {α : Type*} (c d : ℕ → α) (k : ℕ) : α :=
  if k % 2 = 0 then c (k / 2) else d (k / 2)

private lemma altInterleave_even {α : Type*} (c d : ℕ → α) (n : ℕ) :
    altInterleave c d (2 * n) = c n := by
  have hdiv : (2 * n) / 2 = n := by omega
  simp [altInterleave, hdiv]

private lemma altInterleave_odd {α : Type*} (c d : ℕ → α) (n : ℕ) :
    altInterleave c d (2 * n + 1) = d n := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [altInterleave, hdiv]

private lemma strictMono_altInterleave {α : Type*} [Preorder α] {c d : ℕ → α}
    (hcd : ∀ n, c n < d n) (hdc : ∀ n, d n < c (n + 1)) :
    StrictMono (altInterleave c d) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [altInterleave_even, altInterleave_odd]
    exact hcd n
  · have hsucc : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [altInterleave_odd, hsucc, altInterleave_even]
    exact hdc n

private lemma strictAnti_altInterleave {α : Type*} [Preorder α] {c d : ℕ → α}
    (hcd : ∀ n, d n < c n) (hdc : ∀ n, c (n + 1) < d n) :
    StrictAnti (altInterleave c d) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [altInterleave_even, altInterleave_odd]
    exact hcd n
  · have hsucc : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [altInterleave_odd, hsucc, altInterleave_even]
    exact hdc n

private lemma tendsto_of_monotone_subseq {y : ℕ → ℝ} {ψ : ℕ → ℕ} (hy : Monotone y)
    (hψ : StrictMono ψ) {l : ℝ} (hlim : Tendsto (y ∘ ψ) atTop (𝓝 l)) :
    Tendsto y atTop (𝓝 l) := by
  have hle_l : ∀ k, y k ≤ l := fun k ↦
    ge_of_tendsto hlim
      (eventually_atTop.mpr ⟨k, fun n hn ↦ hy ((hψ.id_le k).trans (hψ.monotone hn))⟩)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_,
    fun b hb ↦ Eventually.of_forall fun k ↦ (hle_l k).trans_lt hb⟩
  obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds ha)).exists
  exact eventually_atTop.mpr ⟨ψ N, fun k hk ↦ hN.trans_le (hy hk)⟩

private lemma tendsto_of_antitone_subseq {y : ℕ → ℝ} {ψ : ℕ → ℕ} (hy : Antitone y)
    (hψ : StrictMono ψ) {l : ℝ} (hlim : Tendsto (y ∘ ψ) atTop (𝓝 l)) :
    Tendsto y atTop (𝓝 l) := by
  have hneg : Tendsto (fun k ↦ -y k) atTop (𝓝 (-l)) :=
    tendsto_of_monotone_subseq hy.neg hψ hlim.neg
  simpa using hneg.neg

private lemma component_subset {X : Set ℝ} (C : ↥(connectedComponentIn X '' X)) :
    C.1 ⊆ X := by
  obtain ⟨x, _, hC⟩ := C.2
  exact hC ▸ connectedComponentIn_subset X x

private lemma isPreconnected_component {X : Set ℝ} (C : ↥(connectedComponentIn X '' X)) :
    IsPreconnected C.1 := by
  obtain ⟨x, _, hC⟩ := C.2
  exact hC ▸ isPreconnected_connectedComponentIn

private lemma isConnected_component {X : Set ℝ} (C : ↥(connectedComponentIn X '' X)) :
    IsConnected C.1 := by
  obtain ⟨x, hx, hC⟩ := C.2
  exact hC ▸ isConnected_connectedComponentIn_iff.mpr hx

private lemma ordConnected_component {X : Set ℝ} (C : ↥(connectedComponentIn X '' X)) :
    C.1.OrdConnected :=
  isPreconnected_iff_ordConnected.mp (isPreconnected_component C)

private lemma component_eq_of_mem {X : Set ℝ} {C₁ C₂ : ↥(connectedComponentIn X '' X)} {z : ℝ}
    (hz₁ : z ∈ C₁.1) (hz₂ : z ∈ C₂.1) : C₁ = C₂ := by
  obtain ⟨x₁, -, hC₁⟩ := C₁.2
  obtain ⟨x₂, -, hC₂⟩ := C₂.2
  apply Subtype.ext
  rw [← hC₁, ← hC₂]
  have heq₁ : connectedComponentIn X x₁ = connectedComponentIn X z :=
    connectedComponentIn_eq (hC₁ ▸ hz₁)
  have heq₂ : connectedComponentIn X x₂ = connectedComponentIn X z :=
    connectedComponentIn_eq (hC₂ ▸ hz₂)
  exact heq₁.trans heq₂.symm

private lemma iUnion_selector_subset {X : Set ℝ} {φ : ↥(connectedComponentIn X '' X) → Set ℝ}
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1) :
    (⋃ C : ↥(connectedComponentIn X '' X), φ C) ⊆ X :=
  iUnion_subset fun C ↦ (hφ_sub C).2.trans (component_subset C)

private lemma iUnion_selector_inter_component_eq {X : Set ℝ}
    {φ : ↥(connectedComponentIn X '' X) → Set ℝ}
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1)
    (C : ↥(connectedComponentIn X '' X)) :
    (⋃ C' : ↥(connectedComponentIn X '' X), φ C') ∩ C.1 = φ C := by
  refine Subset.antisymm ?_ (subset_inter (subset_iUnion φ C) (hφ_sub C).2)
  rintro z ⟨hzU, hzC⟩
  obtain ⟨C', hzC'⟩ := mem_iUnion.mp hzU
  have heq : C' = C := component_eq_of_mem ((hφ_sub C').2 hzC') hzC
  exact heq ▸ hzC'

private lemma not_four_lt_mem_selector {X : Set ℝ} {φ : ↥(connectedComponentIn X '' X) → Set ℝ}
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1)
    (hφ_int : ∀ C : ↥(connectedComponentIn X '' X),
      (interior C.1).Nonempty → ∃ y : ℝ, φ C ∩ interior C.1 = {y})
    {C : ↥(connectedComponentIn X '' X)} {a₀ a₁ a₂ a₃ : ℝ}
    (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (ha₀ : a₀ ∈ φ C) (ha₁ : a₁ ∈ φ C) (ha₂ : a₂ ∈ φ C) (ha₃ : a₃ ∈ φ C) : False := by
  have hIoo : Set.Ioo a₀ a₃ ⊆ interior C.1 :=
    isOpen_Ioo.subset_interior_iff.mpr <|
      Set.Ioo_subset_Icc_self.trans <|
        (ordConnected_component C).out ((hφ_sub C).2 ha₀) ((hφ_sub C).2 ha₃)
  have ha₁_int : a₁ ∈ interior C.1 := hIoo ⟨h01, h12.trans h23⟩
  have ha₂_int : a₂ ∈ interior C.1 := hIoo ⟨h01.trans h12, h23⟩
  obtain ⟨w, hw⟩ := hφ_int C ⟨a₁, ha₁_int⟩
  have hw₁ : a₁ = w := mem_singleton_iff.mp (hw ▸ ⟨ha₁, ha₁_int⟩)
  have hw₂ : a₂ = w := mem_singleton_iff.mp (hw ▸ ⟨ha₂, ha₂_int⟩)
  exact h12.ne (hw₁.trans hw₂.symm)

private lemma nonempty_Ioo_diff_of_four_lt_mem_iUnion_selector {X : Set ℝ}
    {φ : ↥(connectedComponentIn X '' X) → Set ℝ}
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1)
    (hφ_int : ∀ C : ↥(connectedComponentIn X '' X),
      (interior C.1).Nonempty → ∃ y : ℝ, φ C ∩ interior C.1 = {y})
    {a₀ a₁ a₂ a₃ : ℝ} (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (ha₀ : a₀ ∈ ⋃ C, φ C) (ha₁ : a₁ ∈ ⋃ C, φ C)
    (ha₂ : a₂ ∈ ⋃ C, φ C) (ha₃ : a₃ ∈ ⋃ C, φ C) :
    (Set.Ioo a₀ a₃ \ X).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
  have hYX : (⋃ C, φ C) ⊆ X := iUnion_selector_subset hφ_sub
  have ha₀X : a₀ ∈ X := hYX ha₀
  have ha₃X : a₃ ∈ X := hYX ha₃
  have hIccX : Set.Icc a₀ a₃ ⊆ X := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hlt₁
    · exact ha₀X
    · rcases eq_or_lt_of_le hz.2 with rfl | hlt₂
      · exact ha₃X
      · exact hemp ⟨hlt₁, hlt₂⟩
  let C₀ : ↥(connectedComponentIn X '' X) := ⟨connectedComponentIn X a₀, a₀, ha₀X, rfl⟩
  have h03 : a₀ ≤ a₃ := (h01.trans (h12.trans h23)).le
  have hIccC : Set.Icc a₀ a₃ ⊆ C₀.1 :=
    isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr h03) hIccX
  have hinter := iUnion_selector_inter_component_eq hφ_sub C₀
  have hm₀ : a₀ ∈ φ C₀ := hinter ▸ ⟨ha₀, hIccC ⟨le_rfl, h03⟩⟩
  have hm₁ : a₁ ∈ φ C₀ := hinter ▸ ⟨ha₁, hIccC ⟨h01.le, (h12.trans h23).le⟩⟩
  have hm₂ : a₂ ∈ φ C₀ := hinter ▸ ⟨ha₂, hIccC ⟨(h01.trans h12).le, h23.le⟩⟩
  have hm₃ : a₃ ∈ φ C₀ := hinter ▸ ⟨ha₃, hIccC ⟨h03, le_rfl⟩⟩
  exact not_four_lt_mem_selector hφ_sub hφ_int h01 h12 h23 hm₀ hm₁ hm₂ hm₃

private lemma mem_iUnion_selector_of_tendsto_alternating {X : Set ℝ}
    {φ : ↥(connectedComponentIn X '' X) → Set ℝ}
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1)
    {x : ℕ → ℝ} (heven : ∀ n, x (2 * n) ∈ Xᶜ) {l : ℝ} (hlX : l ∈ X)
    (hlim : Tendsto x atTop (𝓝 l)) :
    l ∈ ⋃ C : ↥(connectedComponentIn X '' X), φ C := by
  let C_l : ↥(connectedComponentIn X '' X) := ⟨connectedComponentIn X l, l, hlX, rfl⟩
  have hl_mem : l ∈ C_l.1 := mem_connectedComponentIn hlX
  have hl_not_int : l ∉ interior C_l.1 := by
    intro hlint
    have heven_lim : Tendsto (fun n ↦ x (2 * n)) atTop (𝓝 l) :=
      hlim.comp (strictMono_nat_of_lt_succ fun n : ℕ ↦ by omega).tendsto_atTop
    obtain ⟨N, hN⟩ := (heven_lim.eventually (isOpen_interior.mem_nhds hlint)).exists
    exact heven N (component_subset C_l (interior_subset hN))
  exact mem_iUnion.mpr ⟨C_l, (hφ_sub C_l).1 ⟨hl_mem, hl_not_int⟩⟩

private lemma isCCCSpace_of_isCompact_iUnion_selector {X : Set ℝ}
    {φ : ↥(connectedComponentIn X '' X) → Set ℝ}
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1)
    (hφ_int : ∀ C : ↥(connectedComponentIn X '' X),
      (interior C.1).Nonempty → ∃ y : ℝ, φ C ∩ interior C.1 = {y})
    (hY : IsCompact (⋃ C : ↥(connectedComponentIn X '' X), φ C)) :
    IsCCCSpace ↥X := by
  let Y : Set ℝ := ⋃ C : ↥(connectedComponentIn X '' X), φ C
  have hYX : Y ⊆ X := iUnion_selector_subset hφ_sub
  let K : Set ↥X := Subtype.val ⁻¹' Y
  have hK_img : Subtype.val '' K = Y := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hYX]
  have hK_compact : IsCompact K :=
    IsInducing.subtypeVal.isCompact_iff.mpr (hK_img.symm ▸ hY)
  rw [isCCCSpace_iff_exists_isCompact_inter_connectedComponent]
  refine ⟨K, hK_compact, fun p ↦ ?_⟩
  let C : ↥(connectedComponentIn X '' X) := ⟨connectedComponentIn X p.1, p.1, p.2, rfl⟩
  have hC_img : C.1 = Subtype.val '' connectedComponent p := connectedComponentIn_eq_image p.2
  by_cases hint : (interior C.1).Nonempty
  · obtain ⟨y, hy⟩ := hφ_int C hint
    have hy_mem : y ∈ φ C ∩ interior C.1 := hy.symm ▸ mem_singleton y
    have hyY : y ∈ Y := mem_iUnion.mpr ⟨C, hy_mem.1⟩
    have hyC : y ∈ C.1 := interior_subset hy_mem.2
    obtain ⟨q, hq_conn, hq_eq⟩ := hC_img ▸ hyC
    exact ⟨q, show q.1 ∈ Y from hq_eq.symm ▸ hyY, hq_conn⟩
  · have hemp : interior C.1 = ∅ := not_nonempty_iff_eq_empty.mp hint
    have hpC : p.1 ∈ C.1 \ interior C.1 := ⟨mem_connectedComponentIn p.2, hemp ▸ notMem_empty p.1⟩
    have hpY : p.1 ∈ Y := mem_iUnion.mpr ⟨C, (hφ_sub C).1 hpC⟩
    exact ⟨p, hpY, mem_connectedComponent⟩

end PrivateHelpers

/-! ### Compact component-selector characterization and coincidence of GCC and CCC on `ℝ` -/

/-- For any subset `X` of `ℝ` and any component-indexed family
`φ : ↥(connectedComponentIn X '' X) → Set ℝ` satisfying `C \ interior C ⊆ φ C ⊆ C` and picking a
singleton in `interior C` whenever `interior C` is nonempty, `↥X` is a GCC space if and only if
`⋃ C, φ C` is compact in `ℝ`. -/
theorem isGCCSpace_iff_isCompact_iUnion_component_selector (X : Set ℝ)
    (φ : ↥(connectedComponentIn X '' X) → Set ℝ)
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1)
    (hφ_int : ∀ C : ↥(connectedComponentIn X '' X),
      (interior C.1).Nonempty → ∃ y : ℝ, φ C ∩ interior C.1 = {y}) :
    IsGCCSpace ↥X ↔ IsCompact (⋃ C : ↥(connectedComponentIn X '' X), φ C) := by
  let Y : Set ℝ := ⋃ C : ↥(connectedComponentIn X '' X), φ C
  have hYX : Y ⊆ X := iUnion_selector_subset hφ_sub
  constructor
  · intro _
    rw [isCompact_iff_isSeqCompact]
    intro z hz
    obtain ⟨ψ, hψ, hcases⟩ := exists_const_or_strictMono_or_strictAnti_subseq z
    rcases hcases with ⟨c, hc⟩ | hmono | hanti
    · have hcY : c ∈ Y := hc 0 ▸ hz (ψ 0)
      refine ⟨c, hcY, ψ, hψ, ?_⟩
      have heq : z ∘ ψ = fun _ ↦ c := funext hc
      rw [heq]
      exact tendsto_const_nhds
    · let y : ℕ → ℝ := z ∘ ψ
      have hyY : ∀ k, y k ∈ Y := fun k ↦ hz (ψ k)
      have hgap : ∀ n, (Set.Ioo (y (4 * n)) (y (4 * (n + 1))) \ X).Nonempty := fun n ↦
        nonempty_Ioo_diff_of_four_lt_mem_iUnion_selector hφ_sub hφ_int
          (hmono (by omega : 4 * n < 4 * n + 1))
          (hmono (by omega : 4 * n + 1 < 4 * n + 2))
          (hmono (by omega : 4 * n + 2 < 4 * (n + 1)))
          (hyY (4 * n)) (hyY (4 * n + 1)) (hyY (4 * n + 2)) (hyY (4 * (n + 1)))
      choose c hc using hgap
      let x : ℕ → ℝ := altInterleave c (fun n ↦ y (4 * (n + 1)))
      have hx_mono : StrictMono x :=
        strictMono_altInterleave (fun n ↦ (hc n).1.2) (fun n ↦ (hc (n + 1)).1.1)
      have halt := (isGCCSpace_iff_alternating_monotone_tendsto X).mp ‹IsGCCSpace ↥X›
      obtain ⟨l, hlX, hxlim⟩ := halt x (Or.inl hx_mono.monotone)
        (fun n ↦ by dsimp only [x]; rw [altInterleave_odd]; exact hYX (hyY _))
        (fun n ↦ by dsimp only [x]; rw [altInterleave_even]; exact (hc n).2)
      have hlY : l ∈ Y := mem_iUnion_selector_of_tendsto_alternating hφ_sub
        (fun n ↦ by dsimp only [x]; rw [altInterleave_even]; exact (hc n).2) hlX hxlim
      have hsub_lim : Tendsto (fun n ↦ y (4 * (n + 1))) atTop (𝓝 l) := by
        have hcomp := hxlim.comp (strictMono_nat_of_lt_succ fun n : ℕ ↦
          show 2 * n + 1 < 2 * (n + 1) + 1 by omega).tendsto_atTop
        simpa [Function.comp_def, x, altInterleave_odd] using hcomp
      have hylim : Tendsto y atTop (𝓝 l) :=
        tendsto_of_monotone_subseq hmono.monotone
          (strictMono_nat_of_lt_succ fun n ↦ by omega) hsub_lim
      exact ⟨l, hlY, ψ, hψ, hylim⟩
    · let y : ℕ → ℝ := z ∘ ψ
      have hyY : ∀ k, y k ∈ Y := fun k ↦ hz (ψ k)
      have hgap : ∀ n, (Set.Ioo (y (4 * (n + 1))) (y (4 * n)) \ X).Nonempty := fun n ↦
        nonempty_Ioo_diff_of_four_lt_mem_iUnion_selector hφ_sub hφ_int
          (hanti (by omega : 4 * n + 2 < 4 * (n + 1)))
          (hanti (by omega : 4 * n + 1 < 4 * n + 2))
          (hanti (by omega : 4 * n < 4 * n + 1))
          (hyY (4 * (n + 1))) (hyY (4 * n + 2)) (hyY (4 * n + 1)) (hyY (4 * n))
      choose c hc using hgap
      let x : ℕ → ℝ := altInterleave c (fun n ↦ y (4 * (n + 1)))
      have hx_anti : StrictAnti x :=
        strictAnti_altInterleave (fun n ↦ (hc n).1.1) (fun n ↦ (hc (n + 1)).1.2)
      have halt := (isGCCSpace_iff_alternating_monotone_tendsto X).mp ‹IsGCCSpace ↥X›
      obtain ⟨l, hlX, hxlim⟩ := halt x (Or.inr hx_anti.antitone)
        (fun n ↦ by dsimp only [x]; rw [altInterleave_odd]; exact hYX (hyY _))
        (fun n ↦ by dsimp only [x]; rw [altInterleave_even]; exact (hc n).2)
      have hlY : l ∈ Y := mem_iUnion_selector_of_tendsto_alternating hφ_sub
        (fun n ↦ by dsimp only [x]; rw [altInterleave_even]; exact (hc n).2) hlX hxlim
      have hsub_lim : Tendsto (fun n ↦ y (4 * (n + 1))) atTop (𝓝 l) := by
        have hcomp := hxlim.comp (strictMono_nat_of_lt_succ fun n : ℕ ↦
          show 2 * n + 1 < 2 * (n + 1) + 1 by omega).tendsto_atTop
        simpa [Function.comp_def, x, altInterleave_odd] using hcomp
      have hylim : Tendsto y atTop (𝓝 l) :=
        tendsto_of_antitone_subseq hanti.antitone
          (strictMono_nat_of_lt_succ fun n ↦ by omega) hsub_lim
      exact ⟨l, hlY, ψ, hψ, hylim⟩
  · intro hY
    have : IsCCCSpace ↥X := isCCCSpace_of_isCompact_iUnion_selector hφ_sub hφ_int hY
    exact isGCCSpace_of_isCCCSpace

/-- Quotient-indexed compact component-selector characterization of GCC subspaces of `ℝ` over
`ConnectedComponents ↥X`. -/
theorem isGCCSpace_iff_isCompact_iUnion_connectedComponents_selector (X : Set ℝ)
    (φ : ConnectedComponents ↥X → Set ℝ)
    (hφ_sub : ∀ C : ConnectedComponents ↥X,
      (Subtype.val '' (ConnectedComponents.mk ⁻¹' {C})) \
        interior (Subtype.val '' (ConnectedComponents.mk ⁻¹' {C})) ⊆ φ C ∧
      φ C ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}))
    (hφ_int : ∀ C : ConnectedComponents ↥X,
      (interior (Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}))).Nonempty →
        ∃ y : ℝ, φ C ∩ interior (Subtype.val '' (ConnectedComponents.mk ⁻¹' {C})) = {y}) :
    IsGCCSpace ↥X ↔ IsCompact (⋃ C : ConnectedComponents ↥X, φ C) := by
  let toSub : ConnectedComponents ↥X → ↥(connectedComponentIn X '' X) := fun C ↦
    ⟨Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}), by
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
      refine ⟨p.1, p.2, ?_⟩
      rw [connectedComponents_preimage_singleton, ← connectedComponentIn_eq_image p.2]⟩
  have hbij : Bijective toSub := by
    refine ⟨fun C₁ C₂ heq ↦ ?_, fun ⟨S, x, hx, hS⟩ ↦ ?_⟩
    · obtain ⟨p₁, rfl⟩ := ConnectedComponents.surjective_coe C₁
      obtain ⟨p₂, rfl⟩ := ConnectedComponents.surjective_coe C₂
      have hval : Subtype.val '' connectedComponent p₁ = Subtype.val '' connectedComponent p₂ := by
        simpa only [toSub, Subtype.mk.injEq, connectedComponents_preimage_singleton] using heq
      have hp₁_mem : p₁.1 ∈ Subtype.val '' connectedComponent p₂ :=
        hval ▸ mem_image_of_mem Subtype.val mem_connectedComponent
      obtain ⟨q, hq_conn, hq_eq⟩ := hp₁_mem
      have hpq : p₁ = q := Subtype.ext hq_eq.symm
      exact ConnectedComponents.coe_eq_coe'.mpr (hpq ▸ hq_conn)
    · refine ⟨ConnectedComponents.mk ⟨x, hx⟩, Subtype.ext ?_⟩
      dsimp only [toSub]
      rw [connectedComponents_preimage_singleton, ← connectedComponentIn_eq_image hx, hS]
  let e : ConnectedComponents ↥X ≃ ↥(connectedComponentIn X '' X) := Equiv.ofBijective toSub hbij
  have hcomp_eq : ∀ D : ↥(connectedComponentIn X '' X),
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {e.symm D}) = D.1 := fun D ↦
    congrArg Subtype.val (e.apply_symm_apply D)
  let ψ : ↥(connectedComponentIn X '' X) → Set ℝ := fun D ↦ φ (e.symm D)
  have hψ_sub : ∀ D : ↥(connectedComponentIn X '' X), D.1 \ interior D.1 ⊆ ψ D ∧ ψ D ⊆ D.1 := by
    intro D
    simpa only [ψ, hcomp_eq D] using hφ_sub (e.symm D)
  have hψ_int : ∀ D : ↥(connectedComponentIn X '' X),
      (interior D.1).Nonempty → ∃ y : ℝ, ψ D ∩ interior D.1 = {y} := by
    intro D hD
    simpa only [ψ, hcomp_eq D] using hφ_int (e.symm D) (by rwa [hcomp_eq D])
  have hiUnion : (⋃ D : ↥(connectedComponentIn X '' X), ψ D) = ⋃ C : ConnectedComponents ↥X, φ C :=
    e.symm.surjective.iUnion_comp φ
  rw [isGCCSpace_iff_isCompact_iUnion_component_selector X ψ hψ_sub hψ_int, hiUnion]

/-- On the real line, the classes of GCC spaces and CCC spaces coincide: a subset `X` of `ℝ` is a
GCC space if and only if it is a CCC space. -/
theorem isGCCSpace_iff_isCCCSpace (X : Set ℝ) :
    IsGCCSpace ↥X ↔ IsCCCSpace ↥X := by
  refine ⟨fun hGCC ↦ ?_, fun _ ↦ isGCCSpace_of_isCCCSpace⟩
  have hcompact :
      IsCompact (⋃ C : ↥(connectedComponentIn X '' X), canonicalComponentSelector X C) :=
    (isGCCSpace_iff_isCompact_iUnion_component_selector X (canonicalComponentSelector X)
      (canonicalComponentSelector_sub X)
      (fun C hC ↦ ⟨Classical.choose hC, canonicalComponentSelector_inter_interior X hC⟩)).mp hGCC
  exact isCCCSpace_of_isCompact_iUnion_selector (canonicalComponentSelector_sub X)
    (fun C hC ↦ ⟨Classical.choose hC, canonicalComponentSelector_inter_interior X hC⟩) hcompact

/-! ### Continuous surjections onto connected subsets and GCC subspaces of `ℝ` -/

section ConnectedSurjection

private noncomputable def piecewiseInterp (d : ℕ → ℝ) (t : ℝ) : ℝ :=
  (1 - (t - (⌊t⌋₊ : ℝ))) * d ⌊t⌋₊ + (t - (⌊t⌋₊ : ℝ)) * d (⌊t⌋₊ + 1)

private lemma piecewiseInterp_natCast (d : ℕ → ℝ) (n : ℕ) :
    piecewiseInterp d (n : ℝ) = d n := by
  simp [piecewiseInterp]

private lemma piecewiseInterp_eq_on_Icc (d : ℕ → ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    piecewiseInterp d t = (1 - (t - (n : ℝ))) * d n + (t - (n : ℝ)) * d (n + 1) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, piecewiseInterp_natCast]
    push_cast
    ring
  · have hfloor : ⌊t⌋₊ = n :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht.1)).mpr ⟨ht.1, hlt⟩
    simp only [piecewiseInterp, hfloor]

private lemma continuousOn_piecewiseInterp (d : ℕ → ℝ) :
    ContinuousOn (piecewiseInterp d) (Set.Ici 0) := by
  let seg : ℕ → Set ℝ := fun n ↦ Set.Icc (n : ℝ) ((n : ℝ) + 1)
  have hcov : ⋃ n : ℕ, seg n = Set.Ici 0 := by
    ext t
    simp only [seg, mem_iUnion, mem_Icc, mem_Ici]
    refine ⟨fun ⟨n, hn₁, _⟩ ↦ le_trans (Nat.cast_nonneg n) hn₁, fun ht ↦ ?_⟩
    exact ⟨⌊t⌋₊, Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  have hlf : LocallyFinite seg := by
    intro x
    let N : ℕ := ⌊max x 0⌋₊ + 2
    have hxN : x < (N : ℝ) := by
      have hlt : max x 0 < (⌊max x 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max x 0)
      have hle : x ≤ max x 0 := le_max_left x 0
      dsimp only [N]
      push_cast
      linarith
    refine ⟨Set.Iio (N : ℝ), Iio_mem_nhds hxN, (Set.finite_Iio N).subset ?_⟩
    intro n ⟨w, hw_seg, hw_lt⟩
    simp only [mem_Iio] at hw_lt ⊢
    exact Nat.cast_lt.mp (hw_seg.1.trans_lt hw_lt)
  rw [← hcov]
  refine hlf.continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun n ↦ ?_
  have hlin : Continuous (fun t : ℝ ↦ (1 - (t - (n : ℝ))) * d n + (t - (n : ℝ)) * d (n + 1)) := by
    fun_prop
  exact hlin.continuousOn.congr fun t ht ↦ piecewiseInterp_eq_on_Icc d n ht

/-- Every nonempty connected subset `C` of `ℝ` is a continuous surjective image of `ℝ`. -/
theorem exists_continuous_surjective_real_of_isConnected {C : Set ℝ} (hC : IsConnected C) :
    ∃ g : ℝ → ↥C, Continuous g ∧ Function.Surjective g := by
  classical
  have : Nonempty ↥C := hC.nonempty.to_subtype
  have : SeparableSpace ↥C := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨s, hs_dense⟩ := TopologicalSpace.exists_dense_seq ↥C
  have hord : C.OrdConnected := isPreconnected_iff_ordConnected.mp hC.isPreconnected
  let d : ℕ → ℝ
    | 0 => if hmin : ∃ m ∈ C, ∀ z ∈ C, m ≤ z then Classical.choose hmin else (s 0).1
    | 1 => if hmax : ∃ M ∈ C, ∀ z ∈ C, z ≤ M then Classical.choose hmax else (s 0).1
    | n + 2 => (s n).1
  have hd_mem : ∀ n, d n ∈ C
    | 0 => by
      dsimp only [d]
      split_ifs with hmin
      · exact (Classical.choose_spec hmin).1
      · exact (s 0).2
    | 1 => by
      dsimp only [d]
      split_ifs with hmax
      · exact (Classical.choose_spec hmax).1
      · exact (s 0).2
    | n + 2 => (s n).2
  let raw : ℝ → ℝ := fun y ↦ piecewiseInterp d |y|
  have hraw_cont : Continuous raw :=
    (continuousOn_piecewiseInterp d).comp_continuous continuous_abs abs_nonneg
  have hraw_mem : ∀ y : ℝ, raw y ∈ C := by
    intro y
    let t : ℝ := |y|
    have ht : 0 ≤ t := abs_nonneg y
    let n : ℕ := ⌊t⌋₊
    let u : ℝ := t - (n : ℝ)
    have hu₀ : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le ht)
    have hu₁ : u ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    have hmem_uIcc : (1 - u) * d n + u * d (n + 1) ∈ Set.uIcc (d n) (d (n + 1)) := by
      rw [Set.uIcc]
      rcases le_total (d n) (d (n + 1)) with hle | hge
      · rw [min_eq_left hle, max_eq_right hle]
        refine ⟨?_, ?_⟩ <;> nlinarith
      · rw [min_eq_right hge, max_eq_left hge]
        refine ⟨?_, ?_⟩ <;> nlinarith
    exact hord.uIcc_subset (hd_mem n) (hd_mem (n + 1)) hmem_uIcc
  let g : ℝ → ↥C := fun y ↦ ⟨raw y, hraw_mem y⟩
  refine ⟨g, hraw_cont.subtype_mk _, fun z ↦ ?_⟩
  have hraw_nat : ∀ k : ℕ, raw (k : ℝ) = d k := fun k ↦ by
    dsimp only [raw]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), piecewiseInterp_natCast]
  by_cases hleast : ∀ w ∈ C, z.1 ≤ w
  · have hmin : ∃ m ∈ C, ∀ w ∈ C, m ≤ w := ⟨z.1, z.2, hleast⟩
    have hd0 : d 0 = z.1 := by
      dsimp only [d]
      rw [dite_eq_left hmin]
      exact le_antisymm ((Classical.choose_spec hmin).2 z.1 z.2)
        (hleast _ (Classical.choose_spec hmin).1)
    exact ⟨0, Subtype.ext (by simpa [hd0] using hraw_nat 0)⟩
  · by_cases hgreatest : ∀ w ∈ C, w ≤ z.1
    · have hmax : ∃ M ∈ C, ∀ w ∈ C, w ≤ M := ⟨z.1, z.2, hgreatest⟩
      have hd1 : d 1 = z.1 := by
        dsimp only [d]
        rw [dite_eq_left hmax]
        exact le_antisymm (hgreatest _ (Classical.choose_spec hmax).1)
          ((Classical.choose_spec hmax).2 z.1 z.2)
      exact ⟨1, Subtype.ext (by simpa [hd1] using hraw_nat 1)⟩
    · push Not at hleast hgreatest
      obtain ⟨u, huC, huz⟩ := hleast
      obtain ⟨v, hvC, hzv⟩ := hgreatest
      obtain ⟨i, hi⟩ : ∃ i : ℕ, (s i).1 < z.1 := by
        obtain ⟨q, hq_open, hq_range⟩ :=
          hs_dense.inter_open_nonempty (Subtype.val ⁻¹' Set.Iio z.1)
            (isOpen_Iio.preimage continuous_subtype_val) ⟨⟨u, huC⟩, huz⟩
        obtain ⟨i, rfl⟩ := hq_range
        exact ⟨i, show (s i).1 < z.1 from hq_open⟩
      obtain ⟨j, hj⟩ : ∃ j : ℕ, z.1 < (s j).1 := by
        obtain ⟨q, hq_open, hq_range⟩ :=
          hs_dense.inter_open_nonempty (Subtype.val ⁻¹' Set.Ioi z.1)
            (isOpen_Ioi.preimage continuous_subtype_val) ⟨⟨v, hvC⟩, hzv⟩
        obtain ⟨j, rfl⟩ := hq_range
        exact ⟨j, show z.1 < (s j).1 from hq_open⟩
      have hri : raw ((i + 2 : ℕ) : ℝ) < z.1 := by
        rw [hraw_nat (i + 2)]
        exact hi
      have hrj : z.1 < raw ((j + 2 : ℕ) : ℝ) := by
        rw [hraw_nat (j + 2)]
        exact hj
      have hz_mem : z.1 ∈ Set.uIcc (raw ((i + 2 : ℕ) : ℝ)) (raw ((j + 2 : ℕ) : ℝ)) :=
        Set.Icc_subset_uIcc ⟨hri.le, hrj.le⟩
      obtain ⟨y, -, hy_eq⟩ := intermediate_value_uIcc hraw_cont.continuousOn hz_mem
      exact ⟨y, Subtype.ext hy_eq⟩

end ConnectedSurjection

section CantorProductSurjection

private noncomputable def selectorCompOf {X A : Set ℝ} (hAX : A ⊆ X) (a : ↥A) :
    ↥(connectedComponentIn X '' X) :=
  ⟨connectedComponentIn X a.1, a.1, hAX a.2, rfl⟩

private noncomputable def selectorProdMap {X A : Set ℝ} (hAX : A ⊆ X)
    (g : ∀ C : ↥(connectedComponentIn X '' X), ℝ → ↥C.1) (p : ↥A × ℝ) : ↥X :=
  have := Classical.propDecidable (p.1.1 ∈ interior (selectorCompOf hAX p.1).1)
  if p.1.1 ∈ interior (selectorCompOf hAX p.1).1 then
    ⟨(g (selectorCompOf hAX p.1) p.2).1,
      connectedComponentIn_subset X p.1.1 (g (selectorCompOf hAX p.1) p.2).2⟩
  else
    ⟨p.1.1, hAX p.1.2⟩

private lemma continuousAt_selectorProdMap_of_notMem_interior {X : Set ℝ}
    {φ : ↥(connectedComponentIn X '' X) → Set ℝ}
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1)
    (hφ_int : ∀ C : ↥(connectedComponentIn X '' X),
      (interior C.1).Nonempty → ∃ y : ℝ, φ C ∩ interior C.1 = {y})
    (g : ∀ C : ↥(connectedComponentIn X '' X), ℝ → ↥C.1)
    (a : ↥(⋃ C, φ C)) (y : ℝ)
    (ha_int : a.1 ∉ interior (selectorCompOf (iUnion_selector_subset hφ_sub) a).1) :
    ContinuousAt (selectorProdMap (iUnion_selector_subset hφ_sub) g) (a, y) := by
  classical
  let A : Set ℝ := ⋃ C, φ C
  have hAX : A ⊆ X := iUnion_selector_subset hφ_sub
  let compOf : ↥A → ↥(connectedComponentIn X '' X) := selectorCompOf hAX
  let f : ↥A × ℝ → ↥X := selectorProdMap hAX g
  let C₀ := compOf a
  have ha_mem_φ : ∀ b : ↥A, b.1 ∈ φ (compOf b) := fun b ↦ by
    have hinter := iUnion_selector_inter_component_eq hφ_sub (compOf b)
    rw [← hinter]
    exact ⟨b.2, mem_connectedComponentIn (hAX b.2)⟩
  rw [IsInducing.subtypeVal.continuousAt_iff, ContinuousAt]
  have hfa : (Subtype.val ∘ f) (a, y) = a.1 := by
    simp only [Function.comp_apply, f, selectorProdMap]
    rw [ite_eq_right ha_int]
  rw [hfa, Metric.tendsto_nhds]
  intro ε hε
  let badComp : ℝ → Set ℝ := fun r ↦
    if connectedComponentIn X r = C₀.1 then ∅ else connectedComponentIn X r
  have hclosed_bad : ∀ r : ℝ, IsClosed ((Subtype.val : ↥A → ℝ) ⁻¹' badComp r) := by
    intro r
    dsimp only [badComp]
    split_ifs with hEq
    · simp only [preimage_empty, isClosed_empty]
    · by_cases hrX : r ∈ X
      · let inc : ↥A → ↥X := fun b ↦ ⟨b.1, hAX b.2⟩
        have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
        have hpre : (Subtype.val : ↥A → ℝ) ⁻¹' connectedComponentIn X r =
            inc ⁻¹' connectedComponent ⟨r, hrX⟩ := by
          rw [connectedComponentIn_eq_image hrX]
          ext b
          simp only [mem_preimage, mem_image, Subtype.exists]
          exact ⟨fun ⟨w, hwX, hw_conn, hweq⟩ ↦ by
            convert hw_conn using 1; exact Subtype.ext hweq.symm,
            fun hb ↦ ⟨b.1, hAX b.2, hb, rfl⟩⟩
        rw [hpre]
        exact isClosed_connectedComponent.preimage hinc
      · rw [connectedComponentIn_eq_empty hrX, preimage_empty]
        exact isClosed_empty
  have hclosed_int : IsClosed ((Subtype.val : ↥A → ℝ) ⁻¹' (φ C₀ ∩ interior C₀.1)) := by
    by_cases hint₀ : (interior C₀.1).Nonempty
    · obtain ⟨w, hw⟩ := hφ_int C₀ hint₀
      rw [hw]
      exact isClosed_singleton.preimage continuous_subtype_val
    · have hemp : interior C₀.1 = ∅ := not_nonempty_iff_eq_empty.mp hint₀
      rw [hemp, inter_empty, preimage_empty]
      exact isClosed_empty
  let rem : Set ℝ := (φ C₀ ∩ interior C₀.1) ∪ badComp (a.1 - ε) ∪ badComp (a.1 + ε)
  let V : Set ↥A := Subtype.val ⁻¹' (Set.Ioo (a.1 - ε) (a.1 + ε) \ rem)
  have hV_open : IsOpen V := by
    change IsOpen (Subtype.val ⁻¹' Set.Ioo (a.1 - ε) (a.1 + ε) \
      (Subtype.val ⁻¹' (φ C₀ ∩ interior C₀.1) ∪
        Subtype.val ⁻¹' badComp (a.1 - ε) ∪
        Subtype.val ⁻¹' badComp (a.1 + ε)))
    exact (isOpen_Ioo.preimage continuous_subtype_val).sdiff
      ((hclosed_int.union (hclosed_bad (a.1 - ε))).union (hclosed_bad (a.1 + ε)))
  have ha_not_bad : ∀ r : ℝ, a.1 ∉ badComp r := by
    intro r har
    dsimp only [badComp] at har
    split_ifs at har with hEq
    · exact notMem_empty a.1 har
    · exact hEq (connectedComponentIn_eq har)
  have haV : a ∈ V := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro ((⟨-, haint⟩ | hbad₁) | hbad₂)
    · exact ha_int haint
    · exact ha_not_bad (a.1 - ε) hbad₁
    · exact ha_not_bad (a.1 + ε) hbad₂
  have hmaps : ∀ b ∈ V, ∀ y' : ℝ, (f (b, y')).1 ∈ Set.Ioo (a.1 - ε) (a.1 + ε) := by
    intro b hb y'
    obtain ⟨hb_Ioo, hb_nrem⟩ := hb
    by_cases hb_int : b.1 ∈ interior (compOf b).1
    · have hfb_mem : (f (b, y')).1 ∈ (compOf b).1 := by
        simp only [f, selectorProdMap]
        rw [ite_eq_left hb_int]
        exact (g (compOf b) y').2
      have hne_C₀ : (compOf b).1 ≠ C₀.1 := by
        intro heq
        have hC_eq : compOf b = C₀ := Subtype.ext heq
        exact hb_nrem (Or.inl (Or.inl ⟨hC_eq ▸ ha_mem_φ b, hC_eq ▸ hb_int⟩))
      have hnot_end : ∀ r : ℝ, (r = a.1 - ε ∨ r = a.1 + ε) → r ∉ (compOf b).1 := by
        intro r hr hr_mem
        have hr_comp : connectedComponentIn X r = (compOf b).1 :=
          (connectedComponentIn_eq hr_mem).symm
        have hb_bad : b.1 ∈ badComp r := by
          dsimp only [badComp]
          rw [ite_eq_right (hr_comp.symm ▸ hne_C₀), hr_comp]
          exact mem_connectedComponentIn (hAX b.2)
        rcases hr with rfl | rfl
        · exact hb_nrem (Or.inl (Or.inr hb_bad))
        · exact hb_nrem (Or.inr hb_bad)
      have hord_b : (compOf b).1.OrdConnected := ordConnected_component (compOf b)
      have hb_comp : b.1 ∈ (compOf b).1 := mem_connectedComponentIn (hAX b.2)
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        exact hnot_end (a.1 - ε) (Or.inl rfl)
          (hord_b.out hfb_mem hb_comp ⟨hle, hb_Ioo.1.le⟩)
      · by_contra hge
        push Not at hge
        exact hnot_end (a.1 + ε) (Or.inr rfl)
          (hord_b.out hb_comp hfb_mem ⟨hb_Ioo.2.le, hge⟩)
    · simp only [f, selectorProdMap]
      rw [ite_eq_right hb_int]
      exact hb_Ioo
  refine Filter.eventually_of_mem
    ((hV_open.prod isOpen_univ).mem_nhds ⟨haV, mem_univ y⟩) fun p hp ↦ ?_
  have hmem : (f p).1 ∈ Set.Ioo (a.1 - ε) (a.1 + ε) := hmaps p.1 hp.1 p.2
  dsimp only [Function.comp_apply]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma exists_continuous_surjective_selector_prod_real {X : Set ℝ}
    {φ : ↥(connectedComponentIn X '' X) → Set ℝ}
    (hφ_sub : ∀ C : ↥(connectedComponentIn X '' X), C.1 \ interior C.1 ⊆ φ C ∧ φ C ⊆ C.1)
    (hφ_int : ∀ C : ↥(connectedComponentIn X '' X),
      (interior C.1).Nonempty → ∃ y : ℝ, φ C ∩ interior C.1 = {y}) :
    ∃ f : ↥(⋃ C, φ C) × ℝ → ↥X, Continuous f ∧ Surjective f := by
  classical
  let A : Set ℝ := ⋃ C, φ C
  have hAX : A ⊆ X := iUnion_selector_subset hφ_sub
  choose g hg_cont hg_surj using fun C : ↥(connectedComponentIn X '' X) ↦
    exists_continuous_surjective_real_of_isConnected (isConnected_component C)
  let compOf : ↥A → ↥(connectedComponentIn X '' X) := selectorCompOf hAX
  have ha_mem_φ : ∀ a : ↥A, a.1 ∈ φ (compOf a) := fun a ↦ by
    have hinter := iUnion_selector_inter_component_eq hφ_sub (compOf a)
    rw [← hinter]
    exact ⟨a.2, mem_connectedComponentIn (hAX a.2)⟩
  let f : ↥A × ℝ → ↥X := selectorProdMap hAX g
  refine ⟨f, continuous_iff_continuousAt.mpr fun ⟨a, y⟩ ↦ ?_, fun z ↦ ?_⟩
  · let C₀ := compOf a
    by_cases ha_int : a.1 ∈ interior C₀.1
    · have hsingle : (Subtype.val : ↥A → ℝ) ⁻¹' interior C₀.1 = {a} := by
        ext b
        simp only [mem_preimage, mem_singleton_iff]
        refine ⟨fun hb_int ↦ ?_, fun hba ↦ hba ▸ ha_int⟩
        have hinter := iUnion_selector_inter_component_eq hφ_sub C₀
        have hb_φ : b.1 ∈ φ C₀ := by
          rw [← hinter]
          exact ⟨b.2, interior_subset hb_int⟩
        obtain ⟨w, hw⟩ := hφ_int C₀ ⟨a.1, ha_int⟩
        have hb_w : b.1 = w := mem_singleton_iff.mp (hw ▸ ⟨hb_φ, hb_int⟩)
        have ha_w : a.1 = w := mem_singleton_iff.mp (hw ▸ ⟨ha_mem_φ a, ha_int⟩)
        exact Subtype.ext (hb_w.trans ha_w.symm)
      have hopen_a : IsOpen ({a} : Set ↥A) :=
        hsingle ▸ isOpen_interior.preimage continuous_subtype_val
      let f₀ : ↥A × ℝ → ↥X := fun p ↦
        ⟨(g C₀ p.2).1, connectedComponentIn_subset X a.1 (g C₀ p.2).2⟩
      have hf₀_cont : Continuous f₀ :=
        (((hg_cont C₀).comp continuous_snd).subtype_val).subtype_mk _
      have heq : f =ᶠ[𝓝 (a, y)] f₀ := by
        refine Filter.eventuallyEq_of_mem
          ((hopen_a.prod isOpen_univ).mem_nhds ⟨mem_singleton a, mem_univ y⟩) ?_
        rintro ⟨b, y'⟩ ⟨hb, -⟩
        rw [mem_singleton_iff] at hb
        subst hb
        dsimp only [f, selectorProdMap, f₀, C₀]
        exact Subtype.ext (congrArg Subtype.val (by rw [ite_eq_left ha_int]))
      exact hf₀_cont.continuousAt.congr heq.symm
    · exact continuousAt_selectorProdMap_of_notMem_interior hφ_sub hφ_int g a y ha_int
  · let C : ↥(connectedComponentIn X '' X) := ⟨connectedComponentIn X z.1, z.1, z.2, rfl⟩
    by_cases hint : (interior C.1).Nonempty
    · obtain ⟨w, hw⟩ := hφ_int C hint
      have hw_inter : w ∈ φ C ∩ interior C.1 := hw.symm ▸ mem_singleton w
      let a : ↥A := ⟨w, mem_iUnion.mpr ⟨C, hw_inter.1⟩⟩
      have hcomp_a : compOf a = C :=
        component_eq_of_mem (mem_connectedComponentIn (hAX a.2)) (interior_subset hw_inter.2)
      have ha_int : a.1 ∈ interior (compOf a).1 := by
        simpa only [a, hcomp_a] using hw_inter.2
      have hz_comp : z.1 ∈ (compOf a).1 := by
        rw [hcomp_a]
        exact mem_connectedComponentIn z.2
      obtain ⟨y, hy⟩ := hg_surj (compOf a) ⟨z.1, hz_comp⟩
      refine ⟨(a, y), Subtype.ext ?_⟩
      dsimp only [f, selectorProdMap]
      rw [ite_eq_left ha_int]
      dsimp only
      exact congrArg Subtype.val hy
    · have hemp : interior C.1 = ∅ := not_nonempty_iff_eq_empty.mp hint
      have hz_φ : z.1 ∈ φ C :=
        (hφ_sub C).1 ⟨mem_connectedComponentIn z.2, hemp ▸ notMem_empty z.1⟩
      let a : ↥A := ⟨z.1, mem_iUnion.mpr ⟨C, hz_φ⟩⟩
      have ha_not_int : a.1 ∉ interior (compOf a).1 := by
        change z.1 ∉ interior C.1
        rw [hemp]
        exact notMem_empty z.1
      refine ⟨(a, 0), Subtype.ext ?_⟩
      dsimp only [f, selectorProdMap]
      rw [ite_eq_right ha_not_int]

/-- Every nonempty GCC subspace `X` of `ℝ` is a continuous surjective image of `cantorSet × ℝ`. -/
theorem exists_continuous_surjective_cantorSet_prod_real_of_isGCCSpace {X : Set ℝ}
    (hX : X.Nonempty) [IsGCCSpace ↥X] :
    ∃ f : cantorSet × ℝ → ↥X, Continuous f ∧ Surjective f := by
  let φ : ↥(connectedComponentIn X '' X) → Set ℝ := canonicalComponentSelector X
  let A : Set ℝ := ⋃ C : ↥(connectedComponentIn X '' X), φ C
  have hφ_sub := canonicalComponentSelector_sub X
  have hφ_int : ∀ C : ↥(connectedComponentIn X '' X),
      (interior C.1).Nonempty → ∃ y : ℝ, φ C ∩ interior C.1 = {y} :=
    fun C hC ↦ ⟨Classical.choose hC, canonicalComponentSelector_inter_interior X hC⟩
  have hA_compact : IsCompact A :=
    (isGCCSpace_iff_isCompact_iUnion_component_selector X φ hφ_sub hφ_int).mp ‹IsGCCSpace ↥X›
  have hA_ne : A.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX
    let C₀ : ↥(connectedComponentIn X '' X) := ⟨connectedComponentIn X x₀, x₀, hx₀, rfl⟩
    by_cases hint : (interior C₀.1).Nonempty
    · exact ⟨Classical.choose hint, mem_iUnion.mpr ⟨C₀,
        ((canonicalComponentSelector_inter_interior X hint).symm ▸ mem_singleton _).1⟩⟩
    · have hemp : interior C₀.1 = ∅ := not_nonempty_iff_eq_empty.mp hint
      exact ⟨x₀, mem_iUnion.mpr ⟨C₀,
        (hφ_sub C₀).1 ⟨mem_connectedComponentIn hx₀, hemp ▸ notMem_empty x₀⟩⟩⟩
  have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA_compact
  have : Nonempty ↥A := hA_ne.to_subtype
  obtain ⟨q₀, hq₀_cont, hq₀_surj⟩ := exists_nat_bool_continuous_surjective_of_compact ↥A
  let q : cantorSet → ↥A := q₀ ∘ cantorSetHomeomorphNatToBool
  have hq_cont : Continuous q := hq₀_cont.comp cantorSetHomeomorphNatToBool.continuous
  have hq_surj : Surjective q := hq₀_surj.comp cantorSetHomeomorphNatToBool.surjective
  obtain ⟨f, hf_cont, hf_surj⟩ := exists_continuous_surjective_selector_prod_real hφ_sub hφ_int
  exact ⟨fun p ↦ f (q p.1, p.2), hf_cont.comp (hq_cont.prodMap continuous_id),
    hf_surj.comp (hq_surj.prodMap surjective_id)⟩

/-- Every nonempty GCC subspace `X` of `ℝ` is the range of a continuous map `cantorSet × ℝ → ℝ`. -/
theorem exists_continuous_range_cantorSet_prod_real_eq_of_isGCCSpace {X : Set ℝ}
    (hX : X.Nonempty) [IsGCCSpace ↥X] :
    ∃ f : cantorSet × ℝ → ℝ, Continuous f ∧ Set.range f = X := by
  obtain ⟨f, hf_cont, hf_surj⟩ :=
    exists_continuous_surjective_cantorSet_prod_real_of_isGCCSpace hX
  refine ⟨Subtype.val ∘ f, continuous_subtype_val.comp hf_cont, ?_⟩
  rw [Set.range_comp, hf_surj.range_eq, Set.image_univ, Subtype.range_val]

/-- A nonempty subspace `X` of `ℝ` is a GCC space if and only if there exists a continuous
surjection from `cantorSet × ℝ` onto `↥X`. -/
theorem isGCCSpace_iff_exists_continuous_surjective_cantorSet_prod_real {X : Set ℝ}
    (hX : X.Nonempty) :
    IsGCCSpace ↥X ↔ ∃ f : cantorSet × ℝ → ↥X, Continuous f ∧ Surjective f := by
  refine ⟨fun _ ↦ exists_continuous_surjective_cantorSet_prod_real_of_isGCCSpace hX, ?_⟩
  rintro ⟨f, hf_cont, hf_surj⟩
  have : CompactSpace ↥cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : PreconnectedSpace ℝ := ⟨isPreconnected_iff_ordConnected.mpr Set.ordConnected_univ⟩
  have : ConnectedSpace ℝ := ⟨⟨0⟩⟩
  have : IsGCCSpace (↥cantorSet × ℝ) := isGCCSpace_prod_of_compactSpace_of_connectedSpace
  exact IsGCCSpace.of_continuous_surjective hf_cont hf_surj

end CantorProductSurjection

end Papers.arxiv_2404_04203
