module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_09214.CauchyFluxCubes

/-!
# Continuity and Two-Sided Identity for Hyperplane Cube Slices

This module formalizes Lemma 7.13 (`\label{lem:flux_cube_continuity}`) of Gui-Qiang G. Chen,
Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula
and Cauchy Fluxes* (`arXiv:2410.09214v1`), together with a two-dimensional counterexample showing
why the cube endpoints $\{a_j, b_j\}$ must be excluded from the continuity domain.

## Main declarations & source correspondence

- **Cube-slice continuity and two-sided identity** (Lemma 7.13, `\label{lem:flux_cube_continuity}`,
  `\label{eq:Q_flux_map}`, `\label{eq:hyperplane_cube_twosided}`, lines 3137–3247):
  `cubeSideBoundary`, `cubeFluxBadSet`, `volume_cubeFluxBadSet`,
  `extendedCauchyFluxMeasure_openCube_pos_eq_neg`,
  `continuousOn_extendedCauchyFluxMeasure_openCube`,
  `aemeasurable_extendedCauchyFluxMeasure_openCube`,
  `nullMeasurable_extendedCauchyFluxMeasure_openCube`,
  `exists_null_set_cube_flux_continuity`.
- **Shared measurability helper for `CauchyFluxHyperplanes`**:
  `measurable_indicator_of_continuousOn`.

## Formalization notes

In Lemma 7.13 (`main.tex:3139–3143`, `arXiv:2410.09214v1`), the literal statement chooses an
$\mathcal{L}^1$-null set $\mathcal{N}_{j,Q} \subset (a_j, b_j)$ and claims that
$t \mapsto \mathcal{F}_{H_{j,+}^t}(Q \cap \partial H_{j,+}^t)$ is continuous on
$\mathbb{R} \setminus \mathcal{N}_{j,Q}$. Even for a divergence-free filament flux on
$\mathbb{R}^2$ ($n = 2 \ge 2$), the map equals $-1$ on $(a_j, b_j)$ and $0$ outside $(a_j, b_j)$,
so jump discontinuities occur at $t = a_j, b_j$ unless $\{a_j, b_j\} \subseteq \mathcal{N}_{j,Q}$.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

local notation "Euc" => EuclideanSpace ℝ
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))

/-! ### 1. Lemma 7.13: Continuity and two-sided identity for hyperplane cube slices -/

section CubeSliceContinuity

variable {n : ℕ}

/-- A function that is continuous on the complement of a Borel set `N ⊆ ℝ` becomes Borel
measurable when zeroed on `N`. -/
theorem measurable_indicator_of_continuousOn {N : Set ℝ} {g : ℝ → ℝ}
    (hN : MeasurableSet N) (hg : ContinuousOn g Nᶜ) :
    Measurable (Nᶜ.indicator g) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : Nᶜ.indicator g ⁻¹' U = (Nᶜ ∩ g ⁻¹' U) ∪ (N ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' U) := by
    ext t; by_cases ht : t ∈ N <;> simp [Set.indicator, ht]
  rw [hpre]
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hU.preimage hg.domRestrict)
  have h1 : Nᶜ ∩ g ⁻¹' U = Nᶜ ∩ V := by
    ext t; simp only [mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨ht, hgt⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hVt⟩ ↦ ⟨ht, ?_⟩⟩
    · exact (Set.ext_iff.mp hV_eq ⟨t, ht⟩).mpr hgt
    · exact (Set.ext_iff.mp hV_eq ⟨t, ht⟩).mp hVt
  rw [h1]
  exact (hN.compl.inter hV_open.measurableSet).union (hN.inter (measurable_const hU.measurableSet))

private lemma abs_signedMeasure_apply_le_variation {τ : SignM n} {S : Set (Euc (Fin n))} :
    |τ S| ≤ (τ.variation S).toReal := by
  have htr := ENNReal.toReal_mono (measure_ne_top τ.variation S) (τ.eNorm_measure_le_variation S)
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr

/-- Lateral boundary $(a_j, b_j) \times \partial Q'$ of the cube `openCube a b` parallel to
coordinate `j`. -/
def cubeSideBoundary (a b : Fin n → ℝ) (j : Fin n) : Set (Euc (Fin n)) :=
  {x ∈ closedCube a b | a j < x j ∧ x j < b j ∧ ∃ i : Fin n, i ≠ j ∧ (x i = a i ∨ x i = b i)}

theorem cubeSideBoundary_def (a b : Fin n → ℝ) (j : Fin n) :
    cubeSideBoundary a b j =
      {x ∈ closedCube a b |
        a j < x j ∧ x j < b j ∧ ∃ i : Fin n, i ≠ j ∧ (x i = a i ∨ x i = b i)} := (rfl)

@[grind =] theorem mem_cubeSideBoundary {a b : Fin n → ℝ} {j : Fin n} {x : Euc (Fin n)} :
    x ∈ cubeSideBoundary a b j ↔
      x ∈ closedCube a b ∧ a j < x j ∧ x j < b j ∧
        ∃ i : Fin n, i ≠ j ∧ (x i = a i ∨ x i = b i) := Iff.rfl

theorem measurableSet_cubeSideBoundary (a b : Fin n → ℝ) (j : Fin n) :
    MeasurableSet (cubeSideBoundary a b j) := by
  have heq : cubeSideBoundary a b j =
      closedCube a b ∩ ({x : Euc (Fin n) | a j < x j} ∩ {x : Euc (Fin n) | x j < b j}) ∩
        ⋃ i ∈ (Finset.univ.erase j : Finset (Fin n)),
          (coordHyperplane i (a i) ∪ coordHyperplane i (b i)) := by
    ext x
    simp only [mem_cubeSideBoundary, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop,
      Finset.mem_erase, Finset.mem_univ, and_true, mem_union, mem_coordHyperplane]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  rw [heq]
  refine ((measurableSet_closedCube a b).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).measurableSet.inter
      (isOpen_lt (EuclideanSpace.proj j).continuous continuous_const).measurableSet)).inter ?_
  exact Finset.measurableSet_biUnion _ fun i _ ↦
    (measurableSet_coordHyperplane i (a i)).union (measurableSet_coordHyperplane i (b i))

/-- Borel exceptional parameter set $\mathcal{N}_{j,Q} \subseteq \mathbb{R}$ for Lemma 7.13
(including $\mathcal{N}_{j,\mu} \cup \mathcal{M}_{j,\sigma} \cup \{a_j, b_j\}$, the null set
where $\mu_{H_{j,+}^t}^{n-1}$ charges the lateral boundary `cubeSideBoundary a b j`, and the
countable set where lateral face limits $\mu_{H_{i,+}^{a_i}}^{n-1}, \mu_{H_{i,-}^{b_i}}^{n-1}$
($i \neq j$) charge `coordHyperplane j t`). -/
noncomputable def cubeFluxBadSet (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (a b : Fin n → ℝ) (j : Fin n) : Set ℝ :=
  toMeasurable volume
    (badHyperplaneSetMu Ω μ j ∪ badHyperplaneSetSigma σ j ∪ {a j, b j} ∪
      {t : ℝ | hyperplaneCollarLimit Ω μ j t (cubeSideBoundary a b j) ≠ 0} ∪
      ⋃ i ∈ (Finset.univ.erase j : Finset (Fin n)),
        ({t : ℝ | hyperplaneCollarLimit Ω μ i (a i) (coordHyperplane j t) ≠ 0} ∪
         {t : ℝ | hyperplaneCollarLimit Ω μ i (b i) (coordHyperplane j t) ≠ 0}))

theorem cubeFluxBadSet_def (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (a b : Fin n → ℝ) (j : Fin n) :
    cubeFluxBadSet Ω σ μ a b j =
      toMeasurable volume
        (badHyperplaneSetMu Ω μ j ∪ badHyperplaneSetSigma σ j ∪ {a j, b j} ∪
          {t : ℝ | hyperplaneCollarLimit Ω μ j t (cubeSideBoundary a b j) ≠ 0} ∪
          ⋃ i ∈ (Finset.univ.erase j : Finset (Fin n)),
            ({t : ℝ | hyperplaneCollarLimit Ω μ i (a i) (coordHyperplane j t) ≠ 0} ∪
             {t : ℝ | hyperplaneCollarLimit Ω μ i (b i) (coordHyperplane j t) ≠ 0})) := (rfl)

theorem measurableSet_cubeFluxBadSet (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (a b : Fin n → ℝ) (j : Fin n) :
    MeasurableSet (cubeFluxBadSet Ω σ μ a b j) :=
  measurableSet_toMeasurable _ _

theorem badHyperplaneSetMu_union_sigma_subset_cubeFluxBadSet (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (a b : Fin n → ℝ) (j : Fin n) :
    badHyperplaneSetMu Ω μ j ∪ badHyperplaneSetSigma σ j ⊆ cubeFluxBadSet Ω σ μ a b j :=
  ((subset_union_left.trans subset_union_left).trans subset_union_left).trans
    (subset_toMeasurable _ _)

theorem endpoints_subset_cubeFluxBadSet (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (a b : Fin n → ℝ) (j : Fin n) :
    {a j, b j} ⊆ cubeFluxBadSet Ω σ μ a b j :=
  ((subset_union_right.trans subset_union_left).trans subset_union_left).trans
    (subset_toMeasurable _ _)

theorem volume_cubeFluxBadSet {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (σ : SignM n)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    {a b : Fin n → ℝ}
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (j : Fin n) :
    volume (cubeFluxBadSet Ω σ μ a b j) = 0 := by
  rw [cubeFluxBadSet_def, measure_toMeasurable]
  have hside_null : μ (cubeSideBoundary a b j) = 0 := by
    have hsub : cubeSideBoundary a b j ⊆ ⋃ i ∈ (Finset.univ.erase j : Finset (Fin n)),
        (coordHyperplane i (a i) ∪ coordHyperplane i (b i)) := by
      intro x hx
      obtain ⟨_, _, _, i, hij, hxi⟩ := mem_cubeSideBoundary.mp hx
      exact mem_biUnion (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        (hxi.imp mem_coordHyperplane.mpr mem_coordHyperplane.mpr)
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
      fun i _ ↦ measure_union_null (measure_coordHyperplane_eq_zero_of_notMem hμΩ (hgood i).1)
        (measure_coordHyperplane_eq_zero_of_notMem hμΩ (hgood i).2))
  have hside_t : volume {t : ℝ | hyperplaneCollarLimit Ω μ j t (cubeSideBoundary a b j) ≠ 0} = 0 :=
    ae_iff.mp (ae_hyperplaneCollarLimit_eq_zero_of_measure_eq_zero hΩ hμΩ j
      (measurableSet_cubeSideBoundary a b j) hside_null)
  have hpair_null : volume ({a j, b j} : Set ℝ) = 0 :=
    Set.Countable.measure_zero (by simp) _
  have hlat_null : volume (⋃ i ∈ (Finset.univ.erase j : Finset (Fin n)),
      ({t : ℝ | hyperplaneCollarLimit Ω μ i (a i) (coordHyperplane j t) ≠ 0} ∪
       {t : ℝ | hyperplaneCollarLimit Ω μ i (b i) (coordHyperplane j t) ≠ 0})) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i _ ↦ ?_
    let _ := (tendstoWeakStarOn_coordHalfSpacePos_of_notMem (hgood i).1).isFiniteMeasure
    let _ := (tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem (hgood i).2).isFiniteMeasure
    exact measure_union_null
      (volume_coordHyperplane_measure_ne_zero (hyperplaneCollarLimit Ω μ i (a i)) j)
      (volume_coordHyperplane_measure_ne_zero (hyperplaneCollarLimit Ω μ i (b i)) j)
  exact measure_union_null
    (measure_union_null
      (measure_union_null
        (measure_union_null (volume_badHyperplaneSetMu hΩ hμΩ j) (volume_badHyperplaneSetSigma σ j))
        hpair_null)
      hside_t)
    hlat_null

private lemma cubeTwoSkeleton_slice_subset {a b : Fin n → ℝ} (j : Fin n) {s t : ℝ}
    (hs_gt : a j < s) (ht_lt : t < b j) :
    cubeTwoSkeleton (Function.update a j s) (Function.update b j t) ⊆
      cubeTwoSkeleton a b ∪ coordHyperplane j s ∪ coordHyperplane j t := by
  intro x hx
  obtain ⟨hx_cl, k₁, k₂, hk_ne, hk₁, hk₂⟩ := mem_cubeTwoSkeleton.mp hx
  have hx_cl_Q : x ∈ closedCube a b := mem_closedCube.mpr fun i ↦ by
    have hi := mem_closedCube.mp hx_cl i
    by_cases hij : i = j
    · subst hij; simp only [Function.update_self, mem_Icc] at hi
      exact ⟨hs_gt.le.trans hi.1, hi.2.trans ht_lt.le⟩
    · simpa [Function.update_of_ne hij] using hi
  by_cases h1 : k₁ = j
  · subst h1; simp only [Function.update_self] at hk₁
    rcases hk₁ with hxs | hxt
    · exact Or.inl (Or.inr (mem_coordHyperplane.mpr hxs))
    · exact Or.inr (mem_coordHyperplane.mpr hxt)
  · by_cases h2 : k₂ = j
    · subst h2; simp only [Function.update_self] at hk₂
      rcases hk₂ with hxs | hxt
      · exact Or.inl (Or.inr (mem_coordHyperplane.mpr hxs))
      · exact Or.inr (mem_coordHyperplane.mpr hxt)
    · simp only [Function.update_of_ne h1] at hk₁
      simp only [Function.update_of_ne h2] at hk₂
      exact Or.inl (Or.inl (mem_cubeTwoSkeleton.mpr ⟨hx_cl_Q, k₁, k₂, hk_ne, hk₁, hk₂⟩))

private lemma cubeTwoSkeleton_slice_inter_coordHyperplane_subset {a b : Fin n → ℝ} (j : Fin n)
    {s t c : ℝ} (hs_gt : a j < s) (ht_lt : t < b j) (hc : c = s ∨ c = t) (hst : s < t) :
    cubeTwoSkeleton (Function.update a j s) (Function.update b j t) ∩ coordHyperplane j c ⊆
      cubeSideBoundary a b j := by
  intro x ⟨hx, hxc⟩
  obtain ⟨hx_cl, k₁, k₂, hk_ne, hk₁, hk₂⟩ := mem_cubeTwoSkeleton.mp hx
  have hx_cl_Q : x ∈ closedCube a b := mem_closedCube.mpr fun i ↦ by
    have hi := mem_closedCube.mp hx_cl i
    by_cases hij : i = j
    · subst hij; simp only [Function.update_self, mem_Icc] at hi
      exact ⟨hs_gt.le.trans hi.1, hi.2.trans ht_lt.le⟩
    · simpa [Function.update_of_ne hij] using hi
  have hxj : a j < x j ∧ x j < b j := by
    rw [mem_coordHyperplane.mp hxc]
    rcases hc with rfl | rfl
    · exact ⟨hs_gt, hst.trans ht_lt⟩
    · exact ⟨hs_gt.trans hst, ht_lt⟩
  refine ⟨hx_cl_Q, hxj.1, hxj.2, ?_⟩
  by_cases h1 : k₁ = j
  · have h2 : k₂ ≠ j := fun h ↦ hk_ne (h1.trans h.symm)
    simp only [Function.update_of_ne h2] at hk₂
    exact ⟨k₂, h2, hk₂⟩
  · simp only [Function.update_of_ne h1] at hk₁
    exact ⟨k₁, h1, hk₁⟩

private lemma hasNullCubeTwoSkeleton_slice {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (σ : SignM n)
    {μ : Measure (Euc (Fin n))} {a b : Fin n → ℝ}
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) {s t : ℝ}
    (hs_gt : a j < s) (hst : s < t) (ht_lt : t < b j)
    (hs_good : s ∉ cubeFluxBadSet Ω σ μ a b j) (ht_good : t ∉ cubeFluxBadSet Ω σ μ a b j) :
    HasNullCubeTwoSkeleton Ω μ (Function.update a j s) (Function.update b j t) := by
  have hnot_mem (u : ℝ) (hu : u ∉ cubeFluxBadSet Ω σ μ a b j) :
      hyperplaneCollarLimit Ω μ j u (cubeSideBoundary a b j) = 0 ∧
      ∀ i : Fin n, i ≠ j →
        hyperplaneCollarLimit Ω μ i (a i) (coordHyperplane j u) = 0 ∧
        hyperplaneCollarLimit Ω μ i (b i) (coordHyperplane j u) = 0 := by
    have hu' := fun h ↦ hu (subset_toMeasurable _ _ h)
    refine ⟨by_contra fun hne ↦ hu' (Or.inl (Or.inr hne)), fun i hij ↦ ?_⟩
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    exact ⟨by_contra fun hne ↦ hu' (Or.inr (mem_biUnion hi_mem (Or.inl hne))),
      by_contra fun hne ↦ hu' (Or.inr (mem_biUnion hi_mem (Or.inr hne)))⟩
  obtain ⟨hs_side, hs_lat⟩ := hnot_mem s hs_good
  obtain ⟨ht_side, ht_lat⟩ := hnot_mem t ht_good
  rw [hasNullCubeTwoSkeleton_iff]
  intro i
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    have hconc (u : ℝ) : hyperplaneCollarLimit Ω μ i u (coordHyperplane i u)ᶜ = 0 :=
      isMeasureConcentratedOn_iff.mp
        ((isMeasureConcentratedOn_hyperplaneCollarLimit hΩ μ i u).mono inter_subset_right)
    have hsplit (u : ℝ) (hu : u = s ∨ u = t) (hu_side : hyperplaneCollarLimit Ω μ i u
        (cubeSideBoundary a b i) = 0) :
        hyperplaneCollarLimit Ω μ i u
          (cubeTwoSkeleton (Function.update a i s) (Function.update b i t)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (hconc u) hu_side)
      by_cases hxu : x ∈ coordHyperplane i u
      · exact Or.inr
          (cubeTwoSkeleton_slice_inter_coordHyperplane_subset i hs_gt ht_lt hu hst ⟨hx, hxu⟩)
      · exact Or.inl hxu
    exact ⟨hsplit s (Or.inl rfl) hs_side, hsplit t (Or.inr rfl) ht_side⟩
  · simp only [Function.update_of_ne hij]
    have hsub := cubeTwoSkeleton_slice_subset j hs_gt ht_lt
    exact ⟨measure_mono_null hsub (measure_union_null
        (measure_union_null ((hasNullCubeTwoSkeleton_iff.mp hskel) i).1 (hs_lat i hij).1)
        (ht_lat i hij).1),
      measure_mono_null hsub (measure_union_null
        (measure_union_null ((hasNullCubeTwoSkeleton_iff.mp hskel) i).2 (hs_lat i hij).2)
        (ht_lat i hij).2)⟩

private lemma slice_balance_eq {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) {s t : ℝ}
    (hs_gt : a j < s) (hst : s < t) (ht_lt : t < b j)
    (hs_good : s ∉ cubeFluxBadSet Ω σ μ a b j) (ht_good : t ∉ cubeFluxBadSet Ω σ μ a b j) :
    let a' := Function.update a j s
    let b' := Function.update b j t
    let Q := openCube a b
    let Q' := openCube a' b'
    extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j s) (Q ∩ coordHyperplane j s) +
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t) (Q ∩ coordHyperplane j t) =
      σ Q' - ∑ i ∈ Finset.univ.erase j,
        (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))
            (frontier Q' ∩ coordHyperplane i (a i)) +
          extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))
            (frontier Q' ∩ coordHyperplane i (b i))) := by
  intro a' b' Q Q'
  have hab' : ∀ i : Fin n, a' i < b' i := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa [a', b'] using hst
    · simpa [a', b', Function.update_of_ne hij] using hab i
  have hQ'sub : Q' ⊆ Q := fun x hx ↦ mem_openCube.mpr fun i ↦ by
    have hi := mem_openCube.mp hx i
    by_cases hij : i = j
    · subst hij; simp only [a', b', Function.update_self, mem_Ioo] at hi
      exact ⟨hs_gt.trans hi.1, hi.2.trans ht_lt⟩
    · simpa [a', b', Function.update_of_ne hij] using hi
  have hQ'Ω : IsCompactlyContained Q' Ω := hQΩ.mono_left hQ'sub
  have hs_mu : s ∉ badHyperplaneSetMu Ω μ j :=
    fun h ↦ hs_good (badHyperplaneSetMu_union_sigma_subset_cubeFluxBadSet Ω σ μ a b j (Or.inl h))
  have ht_mu : t ∉ badHyperplaneSetMu Ω μ j :=
    fun h ↦ ht_good (badHyperplaneSetMu_union_sigma_subset_cubeFluxBadSet Ω σ μ a b j (Or.inl h))
  have hgood' : ∀ i : Fin n, a' i ∉ badHyperplaneSetMu Ω μ i ∧ b' i ∉ badHyperplaneSetMu Ω μ i := by
    intro i; by_cases hij : i = j
    · subst hij; simpa [a', b'] using And.intro hs_mu ht_mu
    · simpa [a', b', Function.update_of_ne hij] using hgood i
  have hskel' : HasNullCubeTwoSkeleton Ω μ a' b' :=
    hasNullCubeTwoSkeleton_slice hℱ.isOpen_domain σ hskel j hs_gt hst ht_lt hs_good ht_good
  have hbal := hℱ.balance (isOpen_openCube a' b') hQ'Ω
  have hloc := cauchyFlux_openCube_eq_sum_faces hℱ hab' hQ'Ω hgood' hskel'
    isClosed_frontier.measurableSet Subset.rfl
  rw [hbal] at hloc
  have hsplit_sum := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun i ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a' i))
        (frontier Q' ∩ coordHyperplane i (a' i)) +
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b' i))
        (frontier Q' ∩ coordHyperplane i (b' i)))
    (Finset.mem_univ j)
  rw [← hsplit_sum] at hloc
  have hsum_eq : ∑ i ∈ Finset.univ.erase j,
      (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a' i))
          (frontier Q' ∩ coordHyperplane i (a' i)) +
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b' i))
          (frontier Q' ∩ coordHyperplane i (b' i))) =
      ∑ i ∈ Finset.univ.erase j,
        (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))
            (frontier Q' ∩ coordHyperplane i (a i)) +
          extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))
            (frontier Q' ∩ coordHyperplane i (b i))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [a', b', Function.update_of_ne hij]
  have hface_eq (c : ℝ) (hc : c = s ∨ c = t) (τ : SignM n)
      (hτ_sk : τ.variation (cubeTwoSkeleton a' b') = 0) :
      τ (frontier Q' ∩ coordHyperplane j c) = τ (Q ∩ coordHyperplane j c) := by
    have hsub1 : Q ∩ coordHyperplane j c ⊆ frontier Q' ∩ coordHyperplane j c := by
      intro x ⟨hxQ, hxc⟩
      refine ⟨?_, hxc⟩
      rw [frontier_openCube hab']
      refine ⟨mem_closedCube.mpr fun i ↦ ?_, fun hxQ' ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; rw [mem_coordHyperplane.mp hxc]
          simp only [a', b', Function.update_self, mem_Icc]
          rcases hc with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
        · simp only [a', b', Function.update_of_ne hij]
          exact Ioo_subset_Icc_self (mem_openCube.mp hxQ i)
      · have hj' := mem_openCube.mp hxQ' j
        rw [mem_coordHyperplane.mp hxc] at hj'
        simp only [a', b', Function.update_self, mem_Ioo] at hj'
        rcases hc with rfl | rfl <;> linarith [hj'.1, hj'.2]
    have hdiff_sub : (frontier Q' ∩ coordHyperplane j c) \ (Q ∩ coordHyperplane j c) ⊆
        cubeTwoSkeleton a' b' := by
      intro x ⟨⟨hxfr, hxc⟩, hnotQ⟩
      rw [frontier_openCube hab'] at hxfr
      have hxj : x j = a' j ∨ x j = b' j := by
        rw [mem_coordHyperplane.mp hxc]; simp only [a', b', Function.update_self]; exact hc
      have hnot_all : ¬ ∀ i, x i ∈ Ioo (a i) (b i) :=
        fun hall ↦ hnotQ ⟨mem_openCube.mpr hall, hxc⟩
      push Not at hnot_all
      obtain ⟨k, hk⟩ := hnot_all
      have hkj : k ≠ j := by
        intro h; subst h; rw [mem_coordHyperplane.mp hxc] at hk
        rcases hc with rfl | rfl
        · exact hk ⟨hs_gt, hst.trans ht_lt⟩
        · exact hk ⟨hs_gt.trans hst, ht_lt⟩
      have hxk_cl := mem_closedCube.mp hxfr.1 k
      simp only [a', b', Function.update_of_ne hkj, mem_Icc] at hxk_cl
      have hxk_eq : x k = a' k ∨ x k = b' k := by
        simp only [a', b', Function.update_of_ne hkj]
        by_contra! hne
        exact hk ⟨lt_of_le_of_ne hxk_cl.1 hne.1.symm, lt_of_le_of_ne hxk_cl.2 hne.2⟩
      exact mem_cubeTwoSkeleton.mpr ⟨hxfr.1, j, k, hkj.symm, hxj, hxk_eq⟩
    have hm_fr : MeasurableSet (frontier Q' ∩ coordHyperplane j c) :=
      isClosed_frontier.measurableSet.inter (measurableSet_coordHyperplane j c)
    have hm_Q : MeasurableSet (Q ∩ coordHyperplane j c) :=
      (measurableSet_openCube a b).inter (measurableSet_coordHyperplane j c)
    have h0 : τ ((frontier Q' ∩ coordHyperplane j c) \ (Q ∩ coordHyperplane j c)) = 0 :=
      (VectorMeasure.variation_apply_eq_zero (measurableSet_cubeTwoSkeleton a' b')).mp hτ_sk _
        hdiff_sub (hm_fr.diff hm_Q)
    conv_lhs => rw [← Set.union_sdiff_cancel hsub1]
    rw [τ.of_union disjoint_sdiff_self_right hm_Q (hm_fr.diff hm_Q), h0, add_zero]
  have hpos_eq : extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j (a' j))
        (frontier Q' ∩ coordHyperplane j (a' j)) =
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j s) (Q ∩ coordHyperplane j s) := by
    have ha'j : a' j = s := Function.update_self j s a
    rw [ha'j]
    exact hface_eq s (Or.inl rfl) _ (nonpos_iff_eq_zero.mp
      ((variation_extendedCauchyFluxMeasure_coordHalfSpacePos_le hℱ hs_mu _).trans_eq
        (ha'j ▸ ((hasNullCubeTwoSkeleton_iff.mp hskel') j).1)))
  have hneg_eq : extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j (b' j))
        (frontier Q' ∩ coordHyperplane j (b' j)) =
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t) (Q ∩ coordHyperplane j t) := by
    have hb'j : b' j = t := Function.update_self j t b
    rw [hb'j]
    exact hface_eq t (Or.inr rfl) _ (nonpos_iff_eq_zero.mp
      ((variation_extendedCauchyFluxMeasure_coordHalfSpaceNeg_le hℱ ht_mu _).trans_eq
        (hb'j ▸ ((hasNullCubeTwoSkeleton_iff.mp hskel') j).2)))
  rw [hpos_eq, hneg_eq, hsum_eq] at hloc
  linarith

private lemma exists_slab_variation_lt {lam : Measure (Euc (Fin n))} [IsFiniteMeasure lam]
    (j : Fin n) {t₀ : ℝ} (h0 : lam (coordHyperplane j t₀) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, (lam {x : Euc (Fin n) | |x j - t₀| ≤ δ}).toReal < η := by
  let S : ℕ → Set (Euc (Fin n)) := fun m ↦ {x : Euc (Fin n) | |x j - t₀| ≤ ((m : ℝ) + 1)⁻¹}
  have hS_meas (m : ℕ) : MeasurableSet (S m) :=
    isClosed_le ((EuclideanSpace.proj j).continuous.sub continuous_const).abs continuous_const
      |>.measurableSet
  have hS_anti : Antitone S := fun m₁ m₂ hle x hx ↦ by
    have hpos : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have hle' : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
    exact mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (inv_anti₀ hpos hle'))
  have hS_inter : (⋂ m : ℕ, S m) = coordHyperplane j t₀ := by
    ext x; simp only [S, mem_iInter, mem_ofPred_eq, mem_coordHyperplane]
    constructor
    · intro hx
      have habs : |x j - t₀| = 0 := le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
          have h1 : ((m : ℝ) + 1)⁻¹ ≤ ε := by
            rw [inv_le_comm₀ (by positivity) hε]; linarith
          linarith [hx m])
        (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · intro hx m; rw [hx, sub_self, abs_zero]; positivity
  have htend : Tendsto (fun m ↦ lam (S m)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hS_inter, h0] using tendsto_measure_iInter_atTop
      (fun m ↦ (hS_meas m).nullMeasurableSet) hS_anti ⟨0, measure_ne_top lam (S 0)⟩
  have htend_real : Tendsto (fun m ↦ (lam (S m)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp htend
  obtain ⟨m, hm⟩ := (htend_real.eventually (Iio_mem_nhds hη)).exists
  exact ⟨((m : ℝ) + 1)⁻¹, by positivity, hm⟩

private lemma exists_slice_delta_bound {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) {t₀ : ℝ}
    (ht₀ : t₀ ∉ cubeFluxBadSet Ω σ μ a b j) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t : ℝ, a j < s → s < t → t < b j →
      s ∉ cubeFluxBadSet Ω σ μ a b j → t ∉ cubeFluxBadSet Ω σ μ a b j →
      |s - t₀| ≤ δ → |t - t₀| ≤ δ →
      |extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j s) (openCube a b ∩ coordHyperplane j s) +
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t)
          (openCube a b ∩ coordHyperplane j t)| < ε := by
  let η : ℝ := ε / (2 * (n : ℝ) + 1)
  have hη : 0 < η := by positivity
  have ht₀_sig : t₀ ∉ badHyperplaneSetSigma σ j :=
    fun h ↦ ht₀ (badHyperplaneSetMu_union_sigma_subset_cubeFluxBadSet Ω σ μ a b j (Or.inr h))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_slab_variation_lt (lam := σ.variation) j
    (notMem_badHyperplaneSetSigma_iff.mp ht₀_sig) hη
  have hlat_var (i : Fin n) (hij : i ≠ j) :
      (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))).variation
          (coordHyperplane j t₀) = 0 ∧
      (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))).variation
          (coordHyperplane j t₀) = 0 := by
    have ht₀' := fun h ↦ ht₀ (subset_toMeasurable _ _ h)
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have ha0 : hyperplaneCollarLimit Ω μ i (a i) (coordHyperplane j t₀) = 0 :=
      by_contra fun hne ↦ ht₀' (Or.inr (mem_biUnion hi_mem (Or.inl hne)))
    have hb0 : hyperplaneCollarLimit Ω μ i (b i) (coordHyperplane j t₀) = 0 :=
      by_contra fun hne ↦ ht₀' (Or.inr (mem_biUnion hi_mem (Or.inr hne)))
    exact ⟨nonpos_iff_eq_zero.mp
        ((variation_extendedCauchyFluxMeasure_coordHalfSpacePos_le hℱ (hgood i).1 _).trans_eq ha0),
      nonpos_iff_eq_zero.mp
        ((variation_extendedCauchyFluxMeasure_coordHalfSpaceNeg_le hℱ (hgood i).2 _).trans_eq hb0)⟩
  have hex_i (i : Fin n) : ∃ δᵢ > 0, i ≠ j →
      ((extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))).variation
          {x : Euc (Fin n) | |x j - t₀| ≤ δᵢ}).toReal < η ∧
      ((extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))).variation
          {x : Euc (Fin n) | |x j - t₀| ≤ δᵢ}).toReal < η := by
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h ↦ absurd hij h⟩
    · obtain ⟨h1, h2⟩ := hlat_var i hij
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_slab_variation_lt j h1 hη
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_slab_variation_lt j h2 hη
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun _ ↦ ?_⟩
      have hsub1 : {x : Euc (Fin n) | |x j - t₀| ≤ min δ₁ δ₂} ⊆
          {x : Euc (Fin n) | |x j - t₀| ≤ δ₁} :=
        fun _ hx ↦ mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (min_le_left _ _))
      have hsub2 : {x : Euc (Fin n) | |x j - t₀| ≤ min δ₁ δ₂} ⊆
          {x : Euc (Fin n) | |x j - t₀| ≤ δ₂} :=
        fun _ hx ↦ mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (min_le_right _ _))
      exact ⟨(ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub1)).trans_lt hδ₁,
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub2)).trans_lt hδ₂⟩
  choose δi hδi_pos hδi using hex_i
  let δ : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨j, Finset.mem_univ j⟩
    (fun i ↦ min δ₀ (δi i))
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ lt_min hδ₀_pos (hδi_pos i)
  have hδ_le0 : δ ≤ δ₀ := (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _)
  have hδ_lei (i : Fin n) : δ ≤ δi i :=
    (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, fun s t hs_gt hst ht_lt hs_good ht_good hs_d ht_d ↦ ?_⟩
  rw [slice_balance_eq hℱ hab hQΩ hgood hskel j hs_gt hst ht_lt hs_good ht_good]
  let Q' := openCube (Function.update a j s) (Function.update b j t)
  have hQ'_sub : Q' ⊆ {x : Euc (Fin n) | |x j - t₀| ≤ δ} := fun x hx ↦ by
    have hxj := mem_openCube.mp hx j
    simp only [Function.update_self, mem_Ioo] at hxj
    exact mem_ofPred_eq.mpr (abs_le.mpr ⟨by linarith [(abs_le.mp hs_d).1, hxj.1],
      by linarith [(abs_le.mp ht_d).2, hxj.2]⟩)
  have hfr_sub : frontier Q' ⊆ {x : Euc (Fin n) | |x j - t₀| ≤ δ} := fun x hx ↦ by
    have hab' : ∀ i : Fin n, Function.update a j s i < Function.update b j t i := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa using hst
      · simpa [Function.update_of_ne hij] using hab i
    rw [frontier_openCube hab'] at hx
    have hxj := mem_closedCube.mp hx.1 j
    simp only [Function.update_self, mem_Icc] at hxj
    exact mem_ofPred_eq.mpr (abs_le.mpr ⟨by linarith [(abs_le.mp hs_d).1, hxj.1],
      by linarith [(abs_le.mp ht_d).2, hxj.2]⟩)
  have hσ_bd : |σ Q'| < η := by
    calc |σ Q'| ≤ (σ.variation Q').toReal := abs_signedMeasure_apply_le_variation
      _ ≤ (σ.variation {x : Euc (Fin n) | |x j - t₀| ≤ δ₀}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (hQ'_sub.trans fun _ hx ↦
              mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans hδ_le0)))
      _ < η := hδ₀
  have hsum_bd : |∑ i ∈ Finset.univ.erase j,
      (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))
          (frontier Q' ∩ coordHyperplane i (a i)) +
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))
          (frontier Q' ∩ coordHyperplane i (b i)))| ≤
      ∑ i ∈ Finset.univ.erase j, (2 * η) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    obtain ⟨h1, h2⟩ := hδi i hij
    have hsub_i : frontier Q' ⊆ {x : Euc (Fin n) | |x j - t₀| ≤ δi i} :=
      hfr_sub.trans fun _ hx ↦ mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (hδ_lei i))
    have hb1 : |extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))
        (frontier Q' ∩ coordHyperplane i (a i))| < η :=
      abs_signedMeasure_apply_le_variation.trans_lt
        ((ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (inter_subset_left.trans hsub_i))).trans_lt h1)
    have hb2 : |extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))
        (frontier Q' ∩ coordHyperplane i (b i))| < η :=
      abs_signedMeasure_apply_le_variation.trans_lt
        ((ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (inter_subset_left.trans hsub_i))).trans_lt h2)
    linarith [abs_add_le (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))
        (frontier Q' ∩ coordHyperplane i (a i)))
      (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))
        (frontier Q' ∩ coordHyperplane i (b i)))]
  have hcard : ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_erase_le.trans (by simp))
  have hsum_val : ∑ _i ∈ Finset.univ.erase j, (2 * η) ≤ 2 * (n : ℝ) * η := by
    rw [Finset.sum_const, nsmul_eq_mul]; nlinarith
  have htot : η + 2 * (n : ℝ) * η = ε := by dsimp [η]; field_simp; ring
  have habs_sub := abs_sub (σ Q') (∑ i ∈ Finset.univ.erase j,
    (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))
        (frontier Q' ∩ coordHyperplane i (a i)) +
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))
        (frontier Q' ∩ coordHyperplane i (b i))))
  linarith

private lemma openCube_inter_coordHyperplane_eq_empty_of_notMem_Ioo {a b : Fin n → ℝ}
    {j : Fin n} {t : ℝ} (ht : t ∉ Ioo (a j) (b j)) :
    openCube a b ∩ coordHyperplane j t = ∅ := by
  ext x; simp only [mem_inter_iff, mem_openCube, mem_coordHyperplane, mem_empty_iff_false,
    iff_false, not_and]
  intro hx hxt; exact ht (hxt ▸ hx j)

/-- **Two-sided hyperplane identity on a good cube** (Lemma 7.13,
`\label{eq:hyperplane_cube_twosided}`): for every $t \notin \mathcal{N}_{j,Q}$,
$\mathcal{F}_{H_{j,+}^t}(Q \cap \partial H_{j,+}^t) =
-\mathcal{F}_{H_{j,-}^t}(Q \cap \partial H_{j,-}^t)$. -/
theorem extendedCauchyFluxMeasure_openCube_pos_eq_neg {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) {t₀ : ℝ}
    (ht₀ : t₀ ∉ cubeFluxBadSet Ω σ μ a b j) :
    extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t₀)
        (openCube a b ∩ coordHyperplane j t₀) =
      - extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t₀)
          (openCube a b ∩ coordHyperplane j t₀) := by
  let _ := hℱ.isFiniteMeasure_mu
  by_cases hmem : t₀ ∈ Ioo (a j) (b j)
  · set gp0 := extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t₀)
      (openCube a b ∩ coordHyperplane j t₀)
    set gm0 := extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t₀)
      (openCube a b ∩ coordHyperplane j t₀)
    suffices hsum : gp0 + gm0 = 0 by linarith
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨δ, hδ_pos, hbd⟩ := exists_slice_delta_bound hℱ hab hQΩ hgood hskel j ht₀ hε3
    have hN_null := volume_cubeFluxBadSet hℱ.isOpen_domain σ hℱ.isMeasureConcentratedOn_mu hgood j
    have hex_good (u v : ℝ) (huv : u < v) :
        ∃ w ∈ Ioo u v, w ∉ cubeFluxBadSet Ω σ μ a b j := by
      by_contra! hsub
      have hpos : (0 : ℝ≥0∞) < volume (Ioo u v) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
      exact hpos.ne' (measure_mono_null hsub hN_null)
    obtain ⟨s, ⟨hs1, hs2⟩, hs_good⟩ := hex_good (max (a j) (t₀ - δ)) t₀
      (max_lt hmem.1 (by linarith))
    obtain ⟨t, ⟨ht1, ht2⟩, ht_good⟩ := hex_good t₀ (min (b j) (t₀ + δ))
      (lt_min hmem.2 (by linarith))
    have hs_gt : a j < s := (le_max_left _ _).trans_lt hs1
    have ht_lt : t < b j := ht2.trans_le (min_le_left _ _)
    have hs_d : |s - t₀| ≤ δ :=
      abs_le.mpr ⟨by linarith [(le_max_right _ _).trans_lt hs1], by linarith⟩
    have ht_d : |t - t₀| ≤ δ :=
      abs_le.mpr ⟨by linarith, by linarith [ht2.trans_le (min_le_right _ _)]⟩
    have h1 := hbd s t₀ hs_gt hs2 hmem.2 hs_good ht₀ hs_d (by simp [hδ_pos.le])
    have h2 := hbd t₀ t hmem.1 ht1 ht_lt ht₀ ht_good (by simp [hδ_pos.le]) ht_d
    have h3 := hbd s t hs_gt (hs2.trans ht1) ht_lt hs_good ht_good hs_d ht_d
    set gps := extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j s)
      (openCube a b ∩ coordHyperplane j s)
    set gmt := extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t)
      (openCube a b ∩ coordHyperplane j t)
    have hid : gp0 + gm0 = (gp0 + gmt) + -(gps + gmt) + (gps + gm0) := by ring
    have htri : |gp0 + gm0| ≤ |gp0 + gmt| + |gps + gmt| + |gps + gm0| := by
      rw [hid]
      linarith [abs_add_le (gp0 + gmt) (-(gps + gmt)),
        abs_add_le (gp0 + gmt + -(gps + gmt)) (gps + gm0), abs_neg (gps + gmt)]
    linarith
  · rw [openCube_inter_coordHyperplane_eq_empty_of_notMem_Ioo hmem]; simp

/-- **Continuity of the hyperplane flux map on a good cube** (Lemma 7.13,
`\label{lem:flux_cube_continuity}`, repaired with $\{a_j, b_j\} \subseteq \mathcal{N}_{j,Q}$):
`t ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) (openCube a b ∩ coordHyperplane j t)`
is continuous on `(cubeFluxBadSet Ω σ μ a b j)ᶜ`. -/
theorem continuousOn_extendedCauchyFluxMeasure_openCube {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) :
    ContinuousOn
      (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (openCube a b ∩ coordHyperplane j t))
      (cubeFluxBadSet Ω σ μ a b j)ᶜ := by
  let g : ℝ → ℝ := fun t ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
    (openCube a b ∩ coordHyperplane j t)
  change ContinuousOn g (cubeFluxBadSet Ω σ μ a b j)ᶜ
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hne_a : t₀ ≠ a j := fun h ↦
    ht₀ (endpoints_subset_cubeFluxBadSet Ω σ μ a b j (h ▸ Or.inl rfl))
  have hne_b : t₀ ≠ b j := fun h ↦
    ht₀ (endpoints_subset_cubeFluxBadSet Ω σ μ a b j (h ▸ Or.inr rfl))
  by_cases hmem : t₀ ∈ Ioo (a j) (b j)
  · obtain ⟨δ₀, hδ₀_pos, hbd⟩ := exists_slice_delta_bound hℱ hab hQΩ hgood hskel j ht₀ hε
    let δ : ℝ := min δ₀ (min (t₀ - a j) (b j - t₀))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2))
    refine ⟨δ, hδ_pos, fun u hu hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hu_d : |u - t₀| ≤ δ₀ := hdist.le.trans (min_le_left _ _)
    have hu_Ioo : a j < u ∧ u < b j := by
      have h1 : |u - t₀| < t₀ - a j := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |u - t₀| < b j - t₀ := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
    rcases lt_trichotomy u t₀ with hlt | rfl | hgt
    · have h2s := extendedCauchyFluxMeasure_openCube_pos_eq_neg hℱ hab hQΩ hgood hskel j ht₀
      have hsub : g u - g t₀ =
          extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j u)
            (openCube a b ∩ coordHyperplane j u) +
          extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t₀)
            (openCube a b ∩ coordHyperplane j t₀) := by dsimp [g]; rw [h2s]; ring
      rw [hsub]
      exact hbd u t₀ hu_Ioo.1 hlt hmem.2 hu ht₀ hu_d (by simp [hδ₀_pos.le])
    · simpa using hε
    · have h2s := extendedCauchyFluxMeasure_openCube_pos_eq_neg hℱ hab hQΩ hgood hskel j hu
      have hsub : g u - g t₀ =
          -(extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t₀)
              (openCube a b ∩ coordHyperplane j t₀) +
            extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j u)
              (openCube a b ∩ coordHyperplane j u)) := by dsimp [g]; rw [h2s]; ring
      rw [hsub, abs_neg]
      exact hbd t₀ u hmem.1 hgt hu_Ioo.2 ht₀ hu (by simp [hδ₀_pos.le]) hu_d
  · have houtside : t₀ < a j ∨ b j < t₀ := by
      simp only [mem_Ioo, not_and_or, not_lt] at hmem
      rcases hmem with hle | hge
      · exact Or.inl (lt_of_le_of_ne hle hne_a)
      · exact Or.inr (lt_of_le_of_ne hge hne_b.symm)
    rcases houtside with hlt | hgt
    · refine ⟨a j - t₀, sub_pos.mpr hlt, fun u _ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hu_lt : u < a j := by linarith [(abs_lt.mp hdist).2]
      have hgu : g u = 0 := by
        dsimp [g]; rw [openCube_inter_coordHyperplane_eq_empty_of_notMem_Ioo
          (fun h ↦ lt_asymm hu_lt h.1)]; simp
      have hgt0 : g t₀ = 0 := by
        dsimp [g]; rw [openCube_inter_coordHyperplane_eq_empty_of_notMem_Ioo hmem]; simp
      simpa [hgu, hgt0] using hε
    · refine ⟨t₀ - b j, sub_pos.mpr hgt, fun u _ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hu_gt : b j < u := by linarith [(abs_lt.mp hdist).1]
      have hgu : g u = 0 := by
        dsimp [g]; rw [openCube_inter_coordHyperplane_eq_empty_of_notMem_Ioo
          (fun h ↦ lt_asymm hu_gt h.2)]; simp
      have hgt0 : g t₀ = 0 := by
        dsimp [g]; rw [openCube_inter_coordHyperplane_eq_empty_of_notMem_Ioo hmem]; simp
      simpa [hgu, hgt0] using hε

/-- **Lebesgue a.e. measurability of the hyperplane flux map on a good cube** (Lemma 7.13). -/
theorem aemeasurable_extendedCauchyFluxMeasure_openCube {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) :
    AEMeasurable
      (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (openCube a b ∩ coordHyperplane j t))
      volume := by
  let _ := hℱ.isFiniteMeasure_mu
  have hm := measurable_indicator_of_continuousOn
    (measurableSet_cubeFluxBadSet Ω σ μ a b j)
    (continuousOn_extendedCauchyFluxMeasure_openCube hℱ hab hQΩ hgood hskel j)
  refine hm.aemeasurable.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_cubeFluxBadSet hℱ.isOpen_domain σ hℱ.isMeasureConcentratedOn_mu hgood j)] with t ht
  exact Set.indicator_of_mem ht _

/-- **Lebesgue null-measurability of the hyperplane flux map on a good cube** (Lemma 7.13). -/
theorem nullMeasurable_extendedCauchyFluxMeasure_openCube {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) :
    NullMeasurable
      (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (openCube a b ∩ coordHyperplane j t))
      volume :=
  (aemeasurable_extendedCauchyFluxMeasure_openCube hℱ hab hQΩ hgood hskel j).nullMeasurable

/-- **Repaired Lemma 7.13** (`\label{lem:flux_cube_continuity}`): packaging the Borel null set
$\mathcal{N}_{j,Q} \subseteq \mathbb{R}$ (containing
$\mathcal{N}_{j,\mu} \cup \mathcal{M}_{j,\sigma} \cup \{a_j, b_j\}$) together with its interior
trace $\mathcal{N}'_{j,Q} \subseteq (a_j, b_j)$, continuity on
$\mathbb{R} \setminus \mathcal{N}_{j,Q}$ (and on $(a_j, b_j) \setminus \mathcal{N}'_{j,Q}$),
Lebesgue measurability, and the two-sided identity `\eqref{eq:hyperplane_cube_twosided}`. -/
theorem exists_null_set_cube_flux_continuity {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) :
    ∃ N : Set ℝ,
      MeasurableSet N ∧ volume N = 0 ∧
      badHyperplaneSetMu Ω μ j ∪ badHyperplaneSetSigma σ j ⊆ N ∧
      {a j, b j} ⊆ N ∧
      ContinuousOn
        (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
          (openCube a b ∩ coordHyperplane j t))
        Nᶜ ∧
      ContinuousOn
        (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
          (openCube a b ∩ coordHyperplane j t))
        (Ioo (a j) (b j) \ (N ∩ Ioo (a j) (b j))) ∧
      AEMeasurable
        (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
          (openCube a b ∩ coordHyperplane j t))
        volume ∧
      ∀ t ∉ N,
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
            (openCube a b ∩ coordHyperplane j t) =
          - extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t)
              (openCube a b ∩ coordHyperplane j t) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hcont := continuousOn_extendedCauchyFluxMeasure_openCube hℱ hab hQΩ hgood hskel j
  refine ⟨cubeFluxBadSet Ω σ μ a b j,
    measurableSet_cubeFluxBadSet Ω σ μ a b j,
    volume_cubeFluxBadSet hℱ.isOpen_domain σ hℱ.isMeasureConcentratedOn_mu hgood j,
    badHyperplaneSetMu_union_sigma_subset_cubeFluxBadSet Ω σ μ a b j,
    endpoints_subset_cubeFluxBadSet Ω σ μ a b j,
    hcont,
    hcont.mono (fun t ⟨htI, htN⟩ ht_bad ↦ htN ⟨ht_bad, htI⟩),
    aemeasurable_extendedCauchyFluxMeasure_openCube hℱ hab hQΩ hgood hskel j,
    fun t ht ↦ extendedCauchyFluxMeasure_openCube_pos_eq_neg hℱ hab hQΩ hgood hskel j ht⟩

end CubeSliceContinuity

end Papers.arxiv_2410_09214
