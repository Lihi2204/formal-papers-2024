module

public import PaperLib.Geometry.Euclidean.EuclideanGH
public import PaperLib.Topology.Coarse.MetricNet
public import PaperLib.Topology.MetricSpace.ExtendedGH

/-!
# Preliminaries: Correspondences, Realizations, and Mémoli's Inequality

This module formalizes Section 2 (*Preliminaries*, lines 133–242) of I. N. Mikhailov and
A. A. Tuzhilin, *When the Gromov–Hausdorff distance between finite-dimensional space and its subset
is finite?* (`main.tex`, `arXiv:2411.13539v1`), connecting the
paper's preliminary definitions, four metric-geometry claims, Mémoli's Euclidean comparison
theorem, and its bounded-set closure corollary to `Metric.realizationEGHDist`,
`Metric.IsCorrespondence`, `Metric.thicken`, and `EuclideanGeometry.euclideanHausdorffDist`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2411_13539`:

- **Set-to-set infimum distance and Hausdorff thickening characterization**:
  - `setInfEDist`, `setInfEDist_def`, `setInfDist`, `setInfDist_def`, `setInfEDist_empty_left`,
    `setInfEDist_empty_right`, `setInfEDist_eq_iInf_infEDist`, `setInfEDist_singleton_left`,
    `setInfEDist_singleton_right`, `setInfEDist_comm`, `setInfDist_comm`, `setInfEDist_ne_top`,
    `setInfDist_eq_sInf`: extended and real set-to-set infimum distances
    $\mathrm{d}(A, B) = \inf \{|ab| : a \in A, b \in B\}$.
  - `hausdorffEDist_le_of_subset_thicken`, `hausdorffEDist_eq_iInf_pos_thicken`,
    `hausdorffDist_eq_sInf_pos_thicken`: Hausdorff distance via positive closed $r$-neighborhoods
    $B_r(B) = \bigcup_{b \in B} B_r(b)$.
- **Metric realizations and extended Gromov–Hausdorff distance**:
  - `isMetricRealization_iff_symm`, `ghEDist_eq_iInf_pos_isMetricRealization`: characterization of
    `Metric.IsMetricRealization` and `Metric.realizationEGHDist` as the infimum over positive radii
    $r > 0$ admitting a metric realization with $\mathrm{d}_H(X', Y') \le r$.
- **Correspondences, relational images and preimages, and distortion**:
  - `isCorrespondence_iff_surjective_fst_snd`, `setRel_image_eq`, `setRel_preimage_eq`,
    `isCorrespondence_image_nonempty`, `isCorrespondence_preimage_nonempty`,
    `isCorrespondence_iff_image_univ_preimage_univ`: projection-surjectivity and relational slice
    characterizations of correspondences.
  - `edistortion_eq_iSup_ofReal_abs`, `distortion_eq_sSup`: supremum formulas for extended and
    real relational distortion.
- **Gromov–Hausdorff correspondence formula, composition, close pairs, and diameter bounds**:
  - `two_mul_ghEDist_le_edistortion`, `ghEDist_lt_top_and_two_mul_toReal_le_distortion`,
    `exists_isCorrespondence_edistortion_lt_of_two_mul_ghEDist_lt`,
    `ghEDist_lt_top_iff_exists_isCorrespondence_edistortion_lt_top`,
    `two_mul_toReal_ghEDist_eq_sInf_distortion`: correspondence realization of
    $2\,\mathrm{d}_{GH}(X, Y)$ (alongside `Metric.two_mul_realizationEGHDist_eq_iInf_edistortion`).
  - `setRel_comp_eq`, `edistortion_comp_ne_top`, `distortion_comp_le`,
    `isCorrespondence_and_distortion_comp_le`: relational composition and real distortion
    subadditivity.
  - `isCorrespondence_and_distortion_closePairs_le`: correspondence property and $2c$ distortion
    bound for the $c$-close-pair relation when $\mathrm{d}_H(A, B) < c$.
  - `half_ediam_diff_le_ghEDist`, `ediam_ne_top_and_half_abs_diam_sub_le_ghEDist`,
    `isBounded_and_abs_diam_sub_le_two_mul_ghEDist`: diameter-difference lower bounds and
    boundedness transfer across finite Gromov–Hausdorff distance.
- **Euclidean Gromov–Hausdorff distance and Mémoli's inequality**:
  - `ghEDist_le_euclideanHausdorffEDist`, `euclideanHausdorffDist_closure`,
    `euclideanHausdorffDist_eq_sInf_range_of_isBounded`,
    `exists_isometry_hausdorffEDist_lt_of_dist_lt`: isometric-infimum properties and closure
    invariance of Euclidean Gromov–Hausdorff distance.
  - `ghEDist_le_euclideanHausdorff_and_memoli_of_isCompact`,
    `ghEDist_le_euclideanHausdorff_and_memoli_of_isBounded`: Mémoli's two-sided comparison for
    nonempty compact subsets of $\mathbb{R}^n$ and its extension to nonempty bounded subsets via
    closure compactness.

## Source correspondence

Coverage of Section 2 (`main.tex`, lines 133–242, inside
`namespace Papers.arxiv_2411_13539`):
- Set-to-set infimum distance & Definition 1 (`lines 136–143`):
  `setInfEDist`, `setInfEDist_def`, `setInfDist`, `setInfDist_def`, `setInfEDist_empty_left`,
  `setInfEDist_empty_right`, `setInfEDist_eq_iInf_infEDist`, `setInfEDist_singleton_left`,
  `setInfEDist_singleton_right`, `setInfEDist_comm`, `setInfDist_comm`, `setInfEDist_ne_top`,
  `setInfDist_eq_sInf`, `hausdorffEDist_le_of_subset_thicken`,
  `hausdorffEDist_eq_iInf_pos_thicken`, `hausdorffDist_eq_sInf_pos_thicken`.
- Definitions 2 & 3 (`lines 145–151`):
  `Metric.IsMetricRealization`, `Metric.realizationEGHDist`, `isMetricRealization_iff_symm`,
  `ghEDist_eq_iInf_pos_isMetricRealization`.
- Definitions 4, 5, & 6 (`lines 153–174`):
  `isCorrespondence_iff_surjective_fst_snd`, `setRel_image_eq`, `setRel_preimage_eq`,
  `isCorrespondence_image_nonempty`, `isCorrespondence_preimage_nonempty`,
  `isCorrespondence_iff_image_univ_preimage_univ`, `edistortion_eq_iSup_ofReal_abs`,
  `distortion_eq_sSup`.
- Claim 1 (`\label{claim:distGHformula}`, `lines 177–182`):
  `Metric.two_mul_realizationEGHDist_eq_iInf_edistortion`, `two_mul_ghEDist_le_edistortion`,
  `ghEDist_lt_top_and_two_mul_toReal_le_distortion`,
  `exists_isCorrespondence_edistortion_lt_of_two_mul_ghEDist_lt`,
  `ghEDist_lt_top_iff_exists_isCorrespondence_edistortion_lt_top`,
  `two_mul_toReal_ghEDist_eq_sInf_distortion`.
- Relational composition & Claim 2 (`\label{corrcomposition}`, `lines 184–191`):
  `setRel_comp_eq`, `Metric.IsCorrespondence.comp`, `Metric.edistortion_comp_le`,
  `edistortion_comp_ne_top`, `distortion_comp_le`, `isCorrespondence_and_distortion_comp_le`.
- Claim 3 (`\label{claim:GHAB}`, `lines 193–205`):
  `isCorrespondence_and_distortion_closePairs_le`.
- Claim 4 (`\label{ineqdiam}`, `lines 207–212`):
  `half_ediam_diff_le_ghEDist`, `ediam_ne_top_and_half_abs_diam_sub_le_ghEDist`,
  `isBounded_and_abs_diam_sub_le_two_mul_ghEDist`.
- Definition 7 (`lines 216–221`):
  `EuclideanGeometry.euclideanHausdorffEDist`, `EuclideanGeometry.euclideanHausdorffDist`,
  `ghEDist_le_euclideanHausdorffEDist`, `euclideanHausdorffDist_closure`,
  `euclideanHausdorffDist_eq_sInf_range_of_isBounded`,
  `exists_isometry_hausdorffEDist_lt_of_dist_lt`.
- Theorem 2.1 (`\label{theorem:ineqMemoli}`, `lines 223–229`):
  `ghEDist_le_euclideanHausdorff_and_memoli_of_isCompact`.
- Corollary 1 (`\label{corMemoli}`, `lines 231–241`):
  `ghEDist_le_euclideanHausdorff_and_memoli_of_isBounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_13539

open Set Metric EuclideanGeometry
open scoped ENNReal NNReal

universe u v

/-! ### Set-to-Set Infimum Distance and Hausdorff Thickening Characterization -/

section SetInfAndHausdorff

/-- Extended infimum distance $\inf_{a \in A,\, b \in B} \mathrm{edist}(a, b) \in [0, \infty]$
between two subsets $A, B$ of a pseudo-emetric space. -/
noncomputable def setInfEDist {X : Type*} [PseudoEMetricSpace X] (A B : Set X) : ℝ≥0∞ :=
  ⨅ a ∈ A, ⨅ b ∈ B, edist a b

/-- Equational unfolding of `setInfEDist`. -/
theorem setInfEDist_def {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    setInfEDist A B = ⨅ a ∈ A, ⨅ b ∈ B, edist a b :=
  rfl

/-- Real-valued infimum distance between subsets $A, B$ of a pseudo-emetric space, obtained via
`(setInfEDist A B).toReal`. -/
noncomputable def setInfDist {X : Type*} [PseudoEMetricSpace X] (A B : Set X) : ℝ :=
  (setInfEDist A B).toReal

/-- Equational unfolding of `setInfDist`. -/
theorem setInfDist_def {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    setInfDist A B = (setInfEDist A B).toReal :=
  rfl

/-- The extended infimum distance with the empty set on the left is `⊤`. -/
@[simp, grind =]
theorem setInfEDist_empty_left {X : Type*} [PseudoEMetricSpace X] (B : Set X) :
    setInfEDist (∅ : Set X) B = ⊤ := by
  simp [setInfEDist_def]

/-- The extended infimum distance with the empty set on the right is `⊤`. -/
@[simp, grind =]
theorem setInfEDist_empty_right {X : Type*} [PseudoEMetricSpace X] (A : Set X) :
    setInfEDist A (∅ : Set X) = ⊤ := by
  simp [setInfEDist_def]

/-- `setInfEDist A B` equals the infimum over $a \in A$ of the point-to-set distance
`infEDist a B`. -/
theorem setInfEDist_eq_iInf_infEDist {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    setInfEDist A B = ⨅ a ∈ A, infEDist a B := by
  simp only [setInfEDist_def, infEDist]

/-- On a singleton `{a}` on the left, `setInfEDist {a} B` reduces to `infEDist a B`. -/
@[simp]
theorem setInfEDist_singleton_left {X : Type*} [PseudoEMetricSpace X] (a : X) (B : Set X) :
    setInfEDist {a} B = infEDist a B := by
  simp [setInfEDist_eq_iInf_infEDist]

/-- Symmetry of `setInfEDist`. -/
theorem setInfEDist_comm {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    setInfEDist A B = setInfEDist B A := by
  rw [setInfEDist_def, setInfEDist_def, iInf₂_comm]
  exact iInf_congr fun b ↦ iInf_congr fun _ ↦ iInf_congr fun a ↦ iInf_congr fun _ ↦
    edist_comm a b

/-- On a singleton `{b}` on the right, `setInfEDist A {b}` reduces to `infEDist b A`. -/
@[simp]
theorem setInfEDist_singleton_right {X : Type*} [PseudoEMetricSpace X] (A : Set X) (b : X) :
    setInfEDist A {b} = infEDist b A := by
  rw [setInfEDist_comm, setInfEDist_singleton_left]

/-- Symmetry of `setInfDist`. -/
theorem setInfDist_comm {X : Type*} [PseudoEMetricSpace X] (A B : Set X) :
    setInfDist A B = setInfDist B A := by
  rw [setInfDist_def, setInfDist_def, setInfEDist_comm]

/-- Nonempty subsets of a pseudometric space have finite `setInfEDist`. -/
theorem setInfEDist_ne_top {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    setInfEDist A B ≠ ⊤ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ne_top_of_le_ne_top (edist_ne_top a b) ?_
  rw [setInfEDist_def]
  exact iInf₂_le_of_le a ha (iInf₂_le b hb)

/-- On nonempty subsets $A, B$ of a pseudometric space, `setInfDist A B` coincides with the real
infimum $\inf \{ \mathrm{dist}(a, b) : a \in A,\, b \in B \}$. -/
theorem setInfDist_eq_sInf {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    setInfDist A B = sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d} := by
  let S : Set ℝ := {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d}
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hSne : S.Nonempty := ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨a, -, b, -, rfl⟩; exact dist_nonneg⟩
  have hSnonneg : 0 ≤ sInf S := le_csInf hSne (by rintro _ ⟨a, -, b, -, rfl⟩; exact dist_nonneg)
  have hfin : setInfEDist A B ≠ ⊤ := setInfEDist_ne_top ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [setInfDist_def]
    refine ENNReal.toReal_le_of_le_ofReal dist_nonneg ?_
    rw [← edist_dist, setInfEDist_def]
    exact iInf₂_le_of_le a ha (iInf₂_le b hb)
  · have hed : ENNReal.ofReal (sInf S) ≤ setInfEDist A B := by
      rw [setInfEDist_def]
      refine le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦ ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (csInf_le hSbdd ⟨a, ha, b, hb, rfl⟩)
    rw [setInfDist_def]
    simpa only [ENNReal.toReal_ofReal hSnonneg] using ENNReal.toReal_mono hfin hed

/-- Mutual inclusion in closed $r$-thickenings bounds `hausdorffEDist A B` by `ENNReal.ofReal r`. -/
theorem hausdorffEDist_le_of_subset_thicken {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {r : ℝ} (hAB : A ⊆ thicken r B) (hBA : B ⊆ thicken r A) :
    hausdorffEDist A B ≤ ENNReal.ofReal r := by
  refine hausdorffEDist_le_of_mem_edist (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨b, hb, hab⟩ := mem_thicken.mp (hAB ha)
    exact ⟨b, hb, edist_dist a b ▸ ENNReal.ofReal_le_ofReal hab⟩
  · obtain ⟨a, ha, hba⟩ := mem_thicken.mp (hBA hb)
    exact ⟨a, ha, edist_dist b a ▸ ENNReal.ofReal_le_ofReal hba⟩

/-- Characterization of `Metric.hausdorffEDist` as the infimum of `ENNReal.ofReal r` over strictly
positive radii $r > 0$ satisfying $A \subseteq B_r(B)$ and $B \subseteq B_r(A)$. -/
theorem hausdorffEDist_eq_iInf_pos_thicken {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    hausdorffEDist A B =
      ⨅ (r : ℝ) (_ : 0 < r) (_ : A ⊆ thicken r B ∧ B ⊆ thicken r A), ENNReal.ofReal r := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun h ↦
      hausdorffEDist_le_of_subset_thicken h.1 h.2
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
    let r : ℝ := (hausdorffEDist A B).toReal + (ε : ℝ)
    have hr : 0 < r := by
      have hε' : 0 < (ε : ℝ) := hε
      linarith [ENNReal.toReal_nonneg (a := hausdorffEDist A B)]
    have hofReal : ENNReal.ofReal r = hausdorffEDist A B + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
        ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_coe_nnreal]
    have hlt : hausdorffEDist A B < ENNReal.ofReal r := by
      rw [hofReal]
      exact ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.mpr hε).ne'
    have hAB : A ⊆ thicken r B := by
      refine Subset.trans (fun a ha ↦ ?_) (thickening_subset_thicken r B)
      obtain ⟨b, hb, hab⟩ := exists_edist_lt_of_hausdorffEDist_lt ha hlt
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hab
      exact mem_thickening_iff.mpr ⟨b, hb, hab⟩
    have hBA : B ⊆ thicken r A := by
      have hlt' : hausdorffEDist B A < ENNReal.ofReal r := by rwa [hausdorffEDist_comm]
      refine Subset.trans (fun b hb ↦ ?_) (thickening_subset_thicken r A)
      obtain ⟨a, ha, hba⟩ := exists_edist_lt_of_hausdorffEDist_lt hb hlt'
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hba
      exact mem_thickening_iff.mpr ⟨a, ha, hba⟩
    exact (iInf_le _ r).trans <| (iInf_le _ hr).trans <|
      (iInf_le _ ⟨hAB, hBA⟩).trans_eq hofReal

/-- When `hausdorffEDist A B ≠ ⊤`, the real Hausdorff distance `hausdorffDist A B` equals the real
infimum $\inf \{ r > 0 : A \subseteq B_r(B) \wedge B \subseteq B_r(A) \}$. -/
theorem hausdorffDist_eq_sInf_pos_thicken {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hfin : hausdorffEDist A B ≠ ⊤) :
    hausdorffDist A B = sInf {r : ℝ | 0 < r ∧ A ⊆ thicken r B ∧ B ⊆ thicken r A} := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ A ⊆ thicken r B ∧ B ⊆ thicken r A}
  have hmem : ∀ δ : ℝ, 0 < δ → hausdorffDist A B + δ ∈ S := fun δ hδ ↦ by
    let r : ℝ := hausdorffDist A B + δ
    have hr : 0 < r := by linarith [hausdorffDist_nonneg (s := A) (t := B)]
    have hlt : hausdorffEDist A B < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by dsimp [r, hausdorffDist]; linarith)
    refine ⟨hr, ?_, ?_⟩
    · refine Subset.trans (fun a ha ↦ ?_) (thickening_subset_thicken r B)
      obtain ⟨b, hb, hab⟩ := exists_edist_lt_of_hausdorffEDist_lt ha hlt
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hab
      exact mem_thickening_iff.mpr ⟨b, hb, hab⟩
    · have hlt' : hausdorffEDist B A < ENNReal.ofReal r := by rwa [hausdorffEDist_comm]
      refine Subset.trans (fun b hb ↦ ?_) (thickening_subset_thicken r A)
      obtain ⟨a, ha, hba⟩ := exists_edist_lt_of_hausdorffEDist_lt hb hlt'
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hba
      exact mem_thickening_iff.mpr ⟨a, ha, hba⟩
  have hSne : S.Nonempty := ⟨hausdorffDist A B + 1, hmem 1 zero_lt_one⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne fun r hr ↦ ?_
    rw [hausdorffDist]
    exact ENNReal.toReal_le_of_le_ofReal hr.1.le
      (hausdorffEDist_le_of_subset_thicken hr.2.1 hr.2.2)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    exact csInf_le hSbdd (hmem δ hδ)

end SetInfAndHausdorff

/-! ### Metric Realizations and Gromov–Hausdorff Distance via Positive Radii -/

section Realizations

/-- Symmetry of isometric equivalence direction in `Metric.IsMetricRealization`: subsets
$X', Y' \subseteq Z$ form a metric realization of $(X, Y)$ if and only if $X'$ is isometric to $X$
and $Y'$ is isometric to $Y$. -/
theorem isMetricRealization_iff_symm {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {Z : Type*} [MetricSpace Z] {X' Y' : Set Z} :
    IsMetricRealization X Y Z X' Y' ↔ Nonempty (X' ≃ᵢ X) ∧ Nonempty (Y' ≃ᵢ Y) := by
  rw [isMetricRealization_iff]
  exact ⟨fun ⟨⟨eX⟩, ⟨eY⟩⟩ ↦ ⟨⟨eX.symm⟩, ⟨eY.symm⟩⟩,
    fun ⟨⟨eX⟩, ⟨eY⟩⟩ ↦ ⟨⟨eX.symm⟩, ⟨eY.symm⟩⟩⟩

/-- Extended Gromov–Hausdorff distance `Metric.realizationEGHDist X Y` expressed as the infimum
over strictly positive real radii $r > 0$ admitting a metric realization $(X', Y', Z)$ with
$\mathrm{ed}_H(X', Y') \le r$. -/
theorem ghEDist_eq_iInf_pos_isMetricRealization (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    realizationEGHDist X Y =
      ⨅ (r : ℝ) (_ : 0 < r)
        (_ : ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (X' Y' : Set Z),
          IsMetricRealization X Y Z X' Y' ∧ hausdorffEDist X' Y' ≤ ENNReal.ofReal r),
        ENNReal.ofReal r := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf ?_
    rintro ⟨Z, instZ, X', Y', hreal, hle⟩
    let _ : MetricSpace Z := instZ
    exact (realizationEGHDist_le_of_isMetricRealization hreal).trans hle
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
    have hlt : realizationEGHDist X Y < realizationEGHDist X Y + (ε : ℝ≥0∞) :=
      ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.mpr hε).ne'
    rw [realizationEGHDist_eq_iInf_hausdorffEDist X Y, iInf_lt_iff] at hlt
    obtain ⟨M, hH⟩ := hlt
    let r : ℝ := (realizationEGHDist X Y).toReal + (ε : ℝ)
    have hr : 0 < r := by
      have hε' : 0 < (ε : ℝ) := hε
      linarith [ENNReal.toReal_nonneg (a := realizationEGHDist X Y)]
    have hofReal : ENNReal.ofReal r = realizationEGHDist X Y + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
        ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_coe_nnreal]
    have hex : ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (X' Y' : Set Z),
        IsMetricRealization X Y Z X' Y' ∧ hausdorffEDist X' Y' ≤ ENNReal.ofReal r :=
      ⟨M.Z, inferInstance, M.X', M.Y', ⟨⟨M.isoX⟩, ⟨M.isoY⟩⟩,
        hH.le.trans_eq
          ((congrArg (· + (ε : ℝ≥0∞))
            (realizationEGHDist_eq_iInf_hausdorffEDist X Y)).symm.trans hofReal.symm)⟩
    exact (iInf_le _ r).trans <| (iInf_le _ hr).trans <| (iInf_le _ hex).trans_eq hofReal

end Realizations

/-! ### Correspondences, Relational Images and Preimages, and Distortion -/

section CorrespondencesAndDistortion

/-- A relation $R \subseteq X \times Y$ is a correspondence if and only if both coordinate
projections $\pi_X|_R : R \to X$ and $\pi_Y|_R : R \to Y$ are surjective. -/
theorem isCorrespondence_iff_surjective_fst_snd {X Y : Type*} {R : Set (X × Y)} :
    IsCorrespondence R ↔
      Function.Surjective (fun p : R ↦ p.1.1) ∧ Function.Surjective (fun p : R ↦ p.1.2) := by
  rw [isCorrespondence_iff]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨fun x ↦ let ⟨y, hxy⟩ := hL x; ⟨⟨(x, y), hxy⟩, rfl⟩,
      fun y ↦ let ⟨x, hxy⟩ := hR y; ⟨⟨(x, y), hxy⟩, rfl⟩⟩
  · rintro ⟨hL, hR⟩
    exact ⟨fun x ↦ let ⟨⟨⟨x', y⟩, hxy⟩, hx⟩ := hL x; ⟨y, hx ▸ hxy⟩,
      fun y ↦ let ⟨⟨⟨x, y'⟩, hxy⟩, hy⟩ := hR y; ⟨x, hy ▸ hxy⟩⟩

/-- Relational image characterization $R(A) = \{y \in Y \mid \exists x \in A,\, (x, y) \in R\}$. -/
theorem setRel_image_eq {X Y : Type*} (R : Set (X × Y)) (A : Set X) :
    SetRel.image R A = {y : Y | ∃ x ∈ A, (x, y) ∈ R} := by
  ext y
  exact SetRel.mem_image

/-- Relational preimage characterization
$R^{-1}(B) = \{x \in X \mid \exists y \in B,\, (x, y) \in R\}$. -/
theorem setRel_preimage_eq {X Y : Type*} (R : Set (X × Y)) (B : Set Y) :
    SetRel.preimage R B = {x : X | ∃ y ∈ B, (x, y) ∈ R} := by
  ext x
  exact SetRel.mem_preimage

/-- Under a correspondence $R \subseteq X \times Y$, the relational image `SetRel.image R A` of any
nonempty subset $A \subseteq X$ is nonempty. -/
theorem isCorrespondence_image_nonempty {X Y : Type*} {R : Set (X × Y)} {A : Set X}
    (hR : IsCorrespondence R) (hA : A.Nonempty) :
    (SetRel.image R A).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hxy⟩ := hR.exists_right x
  exact ⟨y, SetRel.mem_image.mpr ⟨x, hx, hxy⟩⟩

/-- Under a correspondence $R \subseteq X \times Y$, the relational preimage `SetRel.preimage R B`
of any nonempty subset $B \subseteq Y$ is nonempty. -/
theorem isCorrespondence_preimage_nonempty {X Y : Type*} {R : Set (X × Y)} {B : Set Y}
    (hR : IsCorrespondence R) (hB : B.Nonempty) :
    (SetRel.preimage R B).Nonempty := by
  obtain ⟨y, hy⟩ := hB
  obtain ⟨x, hxy⟩ := hR.exists_left y
  exact ⟨x, SetRel.mem_preimage.mpr ⟨y, hy, hxy⟩⟩

/-- Characterization of `Metric.IsCorrespondence` by full-space relational image and preimage:
$R(X) = Y$ and $R^{-1}(Y) = X$. -/
theorem isCorrespondence_iff_image_univ_preimage_univ {X Y : Type*} {R : Set (X × Y)} :
    IsCorrespondence R ↔
      SetRel.image R Set.univ = Set.univ ∧ SetRel.preimage R Set.univ = Set.univ := by
  rw [isCorrespondence_iff, eq_univ_iff_forall, eq_univ_iff_forall, and_comm]
  simp only [SetRel.mem_image, SetRel.mem_preimage, mem_univ, true_and]

/-- Explicit set-builder formula for relational composition
`SetRel.comp R₁ R₂ = {(x, z) | ∃ y, (x, y) ∈ R₁ ∧ (y, z) ∈ R₂}`. -/
theorem setRel_comp_eq {X Y Z : Type*} (R₁ : Set (X × Y)) (R₂ : Set (Y × Z)) :
    SetRel.comp R₁ R₂ = {p : X × Z | ∃ y : Y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂} := by
  ext ⟨x, z⟩
  exact SetRel.mem_comp

/-- Extended distortion expressed as the supremum of
`ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2|` over pairs $p, q \in R$. -/
theorem edistortion_eq_iSup_ofReal_abs {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : Set (X × Y)) :
    edistortion R = ⨆ (p ∈ R) (q ∈ R), ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| := by
  rw [edistortion_def]
  exact iSup_congr fun p ↦ iSup_congr fun _ ↦ iSup_congr fun q ↦ iSup_congr fun _ ↦ by
    rw [edist_dist, Real.dist_eq]

/-- For a nonempty relation $R \subseteq X \times Y$ with finite extended distortion, the real
distortion `distortion R` equals $\sup \{ |\mathrm{dist}(x, x') - \mathrm{dist}(y, y')| :
(x, y), (x', y') \in R \}$. -/
theorem distortion_eq_sSup {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : Set (X × Y)} (hR : R.Nonempty) (hfin : edistortion R ≠ ⊤) :
    distortion R = sSup {d : ℝ | ∃ p ∈ R, ∃ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| = d} := by
  let S : Set ℝ := {d : ℝ | ∃ p ∈ R, ∃ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| = d}
  obtain ⟨p₀, hp₀⟩ := hR
  have h0S : (0 : ℝ) ∈ S := ⟨p₀, hp₀, p₀, hp₀, by simp⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := by
    refine ⟨distortion R, ?_⟩
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact abs_dist_sub_le_distortion hfin hp hq
  have hSnonneg : 0 ≤ sSup S := le_csSup hSbdd h0S
  refine le_antisymm ?_ ?_
  · rw [distortion_def]
    refine ENNReal.toReal_le_of_le_ofReal hSnonneg ?_
    rw [edistortion_le_iff]
    intro p hp q hq
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (le_csSup hSbdd ⟨p, hp, q, hq, rfl⟩)
  · refine csSup_le hSne ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact abs_dist_sub_le_distortion hfin hp hq

end CorrespondencesAndDistortion

/-! ### Correspondence Formula, Composition, Close Pairs, and Diameter Bounds -/

section ClaimsOneToFour

/-- For any correspondence $R \subseteq X \times Y$ between metric spaces,
`2 * realizationEGHDist X Y ≤ edistortion R`. -/
theorem two_mul_ghEDist_le_edistortion {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {R : Set (X × Y)} (hR : IsCorrespondence R) :
    2 * realizationEGHDist X Y ≤ edistortion R := by
  rw [two_mul_realizationEGHDist_eq_iInf_edistortion]
  exact iInf₂_le R hR

/-- If $R \subseteq X \times Y$ is a correspondence with finite extended distortion, then
`realizationEGHDist X Y < ⊤` and `2 * (realizationEGHDist X Y).toReal ≤ distortion R`. -/
theorem ghEDist_lt_top_and_two_mul_toReal_le_distortion {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {R : Set (X × Y)} (hR : IsCorrespondence R)
    (hfin : edistortion R ≠ ⊤) :
    realizationEGHDist X Y < ⊤ ∧ 2 * (realizationEGHDist X Y).toReal ≤ distortion R := by
  have hle : 2 * realizationEGHDist X Y ≤ edistortion R := two_mul_ghEDist_le_edistortion hR
  have h2ne : 2 * realizationEGHDist X Y ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  have hgh_ne : realizationEGHDist X Y ≠ ⊤ := fun htop ↦
    h2ne (by rw [htop, ENNReal.mul_top two_ne_zero])
  refine ⟨hgh_ne.lt_top, ?_⟩
  rw [distortion_def]
  have hmul : (2 * realizationEGHDist X Y).toReal =
      2 * (realizationEGHDist X Y).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact hmul ▸ ENNReal.toReal_mono hfin hle

/-- Whenever `2 * realizationEGHDist X Y < c`, there exists a correspondence
$R \subseteq X \times Y$ with `edistortion R < c`. -/
theorem exists_isCorrespondence_edistortion_lt_of_two_mul_ghEDist_lt
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {c : ℝ≥0∞}
    (h : 2 * realizationEGHDist X Y < c) :
    ∃ R : Set (X × Y), IsCorrespondence R ∧ edistortion R < c := by
  rw [two_mul_realizationEGHDist_eq_iInf_edistortion] at h
  simpa only [iInf_lt_iff, exists_prop] using h

/-- The extended Gromov–Hausdorff distance `realizationEGHDist X Y` is finite if and only if there
exists a correspondence between `X` and `Y` of finite extended distortion. -/
theorem ghEDist_lt_top_iff_exists_isCorrespondence_edistortion_lt_top
    (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    realizationEGHDist X Y < ⊤ ↔ ∃ R : Set (X × Y), IsCorrespondence R ∧ edistortion R < ⊤ := by
  constructor
  · intro h
    have h2 : 2 * realizationEGHDist X Y < ⊤ :=
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h.ne).lt_top
    exact exists_isCorrespondence_edistortion_lt_of_two_mul_ghEDist_lt h2
  · rintro ⟨R, hR, hfin⟩
    exact (ghEDist_lt_top_and_two_mul_toReal_le_distortion hR hfin.ne).1

/-- Real infimum correspondence formula when `realizationEGHDist X Y < ⊤`: twice
`(realizationEGHDist X Y).toReal` equals the infimum of real distortions over finite-distortion
correspondences between `X` and `Y`. -/
theorem two_mul_toReal_ghEDist_eq_sInf_distortion {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (h : realizationEGHDist X Y < ⊤) :
    2 * (realizationEGHDist X Y).toReal =
      sInf (distortion '' {R : Set (X × Y) | IsCorrespondence R ∧ edistortion R ≠ ⊤}) := by
  let S : Set (Set (X × Y)) := {R : Set (X × Y) | IsCorrespondence R ∧ edistortion R ≠ ⊤}
  obtain ⟨R₀, hR₀, hfin₀⟩ :=
    (ghEDist_lt_top_iff_exists_isCorrespondence_edistortion_lt_top X Y).mp h
  have hSne : (distortion '' S).Nonempty := ⟨distortion R₀, R₀, ⟨hR₀, hfin₀.ne⟩, rfl⟩
  have hSbdd : BddBelow (distortion '' S) :=
    ⟨0, by rintro _ ⟨R, -, rfl⟩; exact distortion_nonneg R⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro _ ⟨R, ⟨hR, hfin⟩, rfl⟩
    exact (ghEDist_lt_top_and_two_mul_toReal_le_distortion hR hfin).2
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let c : ℝ := 2 * (realizationEGHDist X Y).toReal + ε
    have hc : 0 < c := by linarith [ENNReal.toReal_nonneg (a := realizationEGHDist X Y)]
    have h2lt : 2 * realizationEGHDist X Y < ENNReal.ofReal c := by
      have heq : ENNReal.ofReal (2 * (realizationEGHDist X Y).toReal) =
          2 * realizationEGHDist X Y := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal h.ne]
      rw [← heq]
      exact (ENNReal.ofReal_lt_ofReal_iff hc).mpr (by dsimp [c]; linarith)
    obtain ⟨R, hR, hRlt⟩ := exists_isCorrespondence_edistortion_lt_of_two_mul_ghEDist_lt h2lt
    have hRS : R ∈ S := ⟨hR, ne_top_of_lt hRlt⟩
    have hdis_le : distortion R ≤ c := by
      rw [distortion_def]
      exact ENNReal.toReal_le_of_le_ofReal hc.le hRlt.le
    exact (csInf_le hSbdd ⟨R, hRS, rfl⟩).trans hdis_le

/-- Relational composition preserves finiteness of extended metric distortion. -/
theorem edistortion_comp_ne_top {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {R₁ : Set (X × Y)} {R₂ : Set (Y × Z)}
    (hR₁ : edistortion R₁ ≠ ⊤) (hR₂ : edistortion R₂ ≠ ⊤) :
    edistortion (SetRel.comp R₁ R₂) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hR₁, hR₂⟩) (edistortion_comp_le R₁ R₂)

/-- Subadditivity of real metric distortion under relational composition when both relations have
finite extended distortion: `distortion (SetRel.comp R₁ R₂) ≤ distortion R₁ + distortion R₂`. -/
theorem distortion_comp_le {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {R₁ : Set (X × Y)} {R₂ : Set (Y × Z)}
    (hR₁ : edistortion R₁ ≠ ⊤) (hR₂ : edistortion R₂ ≠ ⊤) :
    distortion (SetRel.comp R₁ R₂) ≤ distortion R₁ + distortion R₂ := by
  rw [distortion_def, distortion_def, distortion_def, ← ENNReal.toReal_add hR₁ hR₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hR₁, hR₂⟩) (edistortion_comp_le R₁ R₂)

/-- Combined correspondence composition and real distortion bound: composing finite-distortion
correspondences $R_1 \subseteq X \times Y$ and $R_2 \subseteq Y \times Z$ yields a
finite-distortion correspondence `SetRel.comp R₁ R₂` with
`distortion (SetRel.comp R₁ R₂) ≤ distortion R₁ + distortion R₂`. -/
theorem isCorrespondence_and_distortion_comp_le {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {R₁ : Set (X × Y)} {R₂ : Set (Y × Z)}
    (h₁ : IsCorrespondence R₁) (h₂ : IsCorrespondence R₂)
    (hf₁ : edistortion R₁ ≠ ⊤) (hf₂ : edistortion R₂ ≠ ⊤) :
    IsCorrespondence (SetRel.comp R₁ R₂) ∧
      edistortion (SetRel.comp R₁ R₂) ≠ ⊤ ∧
      distortion (SetRel.comp R₁ R₂) ≤ distortion R₁ + distortion R₂ :=
  ⟨h₁.comp h₂, edistortion_comp_ne_top hf₁ hf₂, distortion_comp_le hf₁ hf₂⟩

/-- If subsets $A, B \subseteq X$ of a pseudometric space satisfy
`hausdorffEDist A B < ENNReal.ofReal c`, then `closePairs A B c` is a correspondence between `A`
and `B` with extended distortion at most `ENNReal.ofReal (2 * c)` and real distortion at most
`2 * c`. -/
theorem isCorrespondence_and_distortion_closePairs_le {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} {c : ℝ} (h : hausdorffEDist A B < ENNReal.ofReal c) :
    IsCorrespondence (closePairs A B c) ∧
      edistortion (closePairs A B c) ≤ ENNReal.ofReal (2 * c) ∧
      distortion (closePairs A B c) ≤ 2 * c := by
  have hc : 0 < c := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  exact ⟨isCorrespondence_closePairs h, edistortion_closePairs_le A B c,
    distortion_closePairs_le A B hc.le⟩

/-- Extended half-diameter-difference lower bound on `Metric.realizationEGHDist X Y` for arbitrary
metric spaces `X` and `Y`. -/
theorem half_ediam_diff_le_ghEDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    (1 / 2 : ℝ≥0∞) *
        ((ediam (Set.univ : Set X) - ediam (Set.univ : Set Y)) ⊔
          (ediam (Set.univ : Set Y) - ediam (Set.univ : Set X))) ≤
      realizationEGHDist X Y := by
  calc
    (1 / 2 : ℝ≥0∞) *
        ((ediam (Set.univ : Set X) - ediam (Set.univ : Set Y)) ⊔
          (ediam (Set.univ : Set Y) - ediam (Set.univ : Set X)))
      ≤ (1 / 2 : ℝ≥0∞) * (2 * realizationEGHDist X Y) := by
        gcongr
        exact ediam_sub_le_two_mul_realizationEGHDist
    _ = ((1 / 2 : ℝ≥0∞) * 2) * realizationEGHDist X Y := (mul_assoc _ _ _).symm
    _ = realizationEGHDist X Y := by
        rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- If `X` has finite extended diameter and `realizationEGHDist X Y < ⊤`, then `Y` also has finite
extended diameter and $\frac{1}{2} |\mathrm{diam}(X) - \mathrm{diam}(Y)| \le \mathrm{d}_{GH}(X, Y)$.
-/
theorem ediam_ne_top_and_half_abs_diam_sub_le_ghEDist {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y]
    (hX : ediam (Set.univ : Set X) ≠ ⊤) (hgh : realizationEGHDist X Y < ⊤) :
    ediam (Set.univ : Set Y) ≠ ⊤ ∧
      (1 / 2 : ℝ) * |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| ≤
        (realizationEGHDist X Y).toReal := by
  have hY : ediam (Set.univ : Set Y) ≠ ⊤ := by
    intro hYtop
    have h2ne : 2 * realizationEGHDist X Y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hgh.ne
    have hbound :
        ediam (Set.univ : Set Y) - ediam (Set.univ : Set X) ≤ 2 * realizationEGHDist X Y :=
      le_sup_right.trans ediam_sub_le_two_mul_realizationEGHDist
    rw [hYtop, ENNReal.top_sub hX] at hbound
    exact h2ne (top_unique hbound)
  refine ⟨hY, ?_⟩
  have hhalf := half_abs_diam_sub_le_toReal_realizationEGHDist hX hY hgh.ne
  linarith

/-- Subset specialization of the diameter lower bound: if $X', Y' \subseteq Z$ are subsets of a
metric space $Z$ such that $X'$ is bounded and `realizationEGHDist X' Y' < ⊤`, then $Y'$ is also
bounded and $|\mathrm{diam}(X') - \mathrm{diam}(Y')| \le 2\,\mathrm{d}_{GH}(X', Y')$. -/
theorem isBounded_and_abs_diam_sub_le_two_mul_ghEDist {Z : Type*} [MetricSpace Z]
    {X' Y' : Set Z} (hbX : Bornology.IsBounded X') (hgh : realizationEGHDist X' Y' < ⊤) :
    Bornology.IsBounded Y' ∧ |diam X' - diam Y'| ≤ 2 * (realizationEGHDist X' Y').toReal := by
  have hedX : ediam (Set.univ : Set X') = ediam X' := by
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
      ((isometry_subtype_coe : Isometry ((↑) : X' → Z)).ediam_range).symm
  have hedY : ediam (Set.univ : Set Y') = ediam Y' := by
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
      ((isometry_subtype_coe : Isometry ((↑) : Y' → Z)).ediam_range).symm
  have hXfin : ediam (Set.univ : Set X') ≠ ⊤ := by
    rw [hedX]
    exact isBounded_iff_ediam_ne_top.mp hbX
  obtain ⟨hYfin, hhalf⟩ := ediam_ne_top_and_half_abs_diam_sub_le_ghEDist hXfin hgh
  have hbY : Bornology.IsBounded Y' := isBounded_iff_ediam_ne_top.mpr (hedY ▸ hYfin)
  have hdX : diam (Set.univ : Set X') = diam X' := congrArg ENNReal.toReal hedX
  have hdY : diam (Set.univ : Set Y') = diam Y' := congrArg ENNReal.toReal hedY
  rw [hdX, hdY] at hhalf
  exact ⟨hbY, by linarith⟩

end ClaimsOneToFour

/-! ### Euclidean Gromov–Hausdorff Distance and Mémoli's Inequality -/

section EuclideanComparison

/-- For arbitrary subsets $X, Y \subseteq \mathbb{R}^n$, the extended Gromov–Hausdorff distance
`Metric.realizationEGHDist X Y` is bounded above by `euclideanHausdorffEDist X Y`. -/
theorem ghEDist_le_euclideanHausdorffEDist {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.realizationEGHDist X Y ≤ euclideanHausdorffEDist X Y := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_le_euclideanHausdorffEDist X Y

/-- Replacing both subsets $X, Y \subseteq \mathbb{R}^n$ by their closures preserves the real
Euclidean Hausdorff distance `euclideanHausdorffDist`. -/
theorem euclideanHausdorffDist_closure {n : ℕ}
    (X Y : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanHausdorffDist (closure X) (closure Y) = euclideanHausdorffDist X Y := by
  rw [euclideanHausdorffDist_def, euclideanHausdorffDist_def, euclideanHausdorffEDist_closure]

/-- On nonempty bounded subsets $X, Y \subseteq \mathbb{R}^n$, the real Euclidean Hausdorff
distance equals $\inf_{T \in \mathrm{Iso}(\mathbb{R}^n)} \mathrm{d}_H(X, T(Y))$. -/
theorem euclideanHausdorffDist_eq_sInf_range_of_isBounded {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))} (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y) :
    euclideanHausdorffDist X Y =
      sInf (Set.range fun T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) ↦
        Metric.hausdorffDist X (T '' Y)) := by
  let f : (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun T ↦ Metric.hausdorffDist X (T '' Y)
  have hfinT : ∀ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
      Metric.hausdorffEDist X (T '' Y) ≠ ⊤ := fun T ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hXne (hYne.image T) hbX
      (T.isometry.lipschitzWith.isBounded_image hbY)
  have hfin : euclideanHausdorffEDist X Y ≠ ⊤ :=
    euclideanHausdorffEDist_ne_top_of_isBounded hXne hYne hbX hbY
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact Metric.hausdorffDist_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨T, rfl⟩
    dsimp only [f]
    rw [euclideanHausdorffDist_def]
    exact ENNReal.toReal_mono (hfinT T) (by rw [euclideanHausdorffEDist_def]; exact iInf_le _ T)
  · have hnonneg : 0 ≤ sInf (Set.range f) :=
      le_csInf hne (by rintro _ ⟨T, rfl⟩; exact Metric.hausdorffDist_nonneg)
    have hed : ENNReal.ofReal (sInf (Set.range f)) ≤ euclideanHausdorffEDist X Y := by
      rw [euclideanHausdorffEDist_def]
      refine le_iInf fun T ↦ ?_
      rw [← ENNReal.ofReal_toReal (hfinT T)]
      exact ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨T, rfl⟩)
    rw [euclideanHausdorffDist_def]
    simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono hfin hed

/-- For nonempty bounded subsets $X, Y \subseteq \mathbb{R}^n$, any strict upper bound
`euclideanHausdorffDist X Y < c` yields an ambient Euclidean isometry $T$ with
`Metric.hausdorffEDist X (T '' Y) < ENNReal.ofReal c`. -/
theorem exists_isometry_hausdorffEDist_lt_of_dist_lt {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y)
    (h : euclideanHausdorffDist X Y < c) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
      Metric.hausdorffEDist X (T '' Y) < ENNReal.ofReal c := by
  have hc : 0 < c := (euclideanHausdorffDist_nonneg X Y).trans_lt h
  have hfin : euclideanHausdorffEDist X Y ≠ ⊤ :=
    euclideanHausdorffEDist_ne_top_of_isBounded hXne hYne hbX hbY
  have hlt : euclideanHausdorffEDist X Y < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hfin, ← euclideanHausdorffDist_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hc).mpr h
  exact euclideanHausdorffEDist_lt_iff.mp hlt

/-- Mémoli's two-sided comparison inequality for nonempty compact subsets
$X, Y \subseteq \mathbb{R}^n$:
$\mathrm{d}_{GH}(X, Y) \le \mathrm{d}_{EH}(X, Y) \le C_n M^{1/2} \mathrm{d}_{GH}(X, Y)^{1/2}$,
where $M = \max(\mathrm{diam}(X), \mathrm{diam}(Y))$ and $C_n = \mathrm{memoliConst}\; n$. -/
theorem ghEDist_le_euclideanHausdorff_and_memoli_of_isCompact {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))}
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hXc : IsCompact X) (hYc : IsCompact Y) :
    (Metric.realizationEGHDist X Y).toReal ≤ euclideanHausdorffDist X Y ∧
      euclideanHausdorffDist X Y ≤
        memoliConst n * (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *
          (Metric.realizationEGHDist X Y).toReal ^ (1 / 2 : ℝ) := by
  let _ : Nonempty X := hXne.to_subtype
  let _ : Nonempty Y := hYne.to_subtype
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hXc
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hYc
  have hgh : (Metric.realizationEGHDist X Y).toReal = GromovHausdorff.ghDist X Y := by
    rw [Metric.realizationEGHDist_eq_correspondenceEGHDist,
      ← GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist X Y]
  rw [hgh]
  exact ghDist_le_euclideanHausdorffDist_and_le_memoli_of_isCompact

/-- Bounded-subset corollary of Mémoli's comparison inequality in $\mathbb{R}^n$: for nonempty
bounded subsets $X, Y \subseteq \mathbb{R}^n$, passing to the compact closures $\overline{X}$ and
$\overline{Y}$ yields
$\mathrm{d}_{GH}(X, Y) \le \mathrm{d}_{EH}(X, Y) \le C_n M^{1/2} \mathrm{d}_{GH}(X, Y)^{1/2}$. -/
theorem ghEDist_le_euclideanHausdorff_and_memoli_of_isBounded {n : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin n))}
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hbX : Bornology.IsBounded X) (hbY : Bornology.IsBounded Y) :
    (Metric.realizationEGHDist X Y).toReal ≤ euclideanHausdorffDist X Y ∧
      euclideanHausdorffDist X Y ≤
        memoliConst n * (max (Metric.diam X) (Metric.diam Y)) ^ (1 / 2 : ℝ) *
          (Metric.realizationEGHDist X Y).toReal ^ (1 / 2 : ℝ) := by
  have hcl := ghEDist_le_euclideanHausdorff_and_memoli_of_isCompact
    hXne.closure hYne.closure hbX.isCompact_closure hbY.isCompact_closure
  rwa [Metric.realizationEGHDist_closure X Y, euclideanHausdorffDist_closure X Y,
    Metric.diam_closure, Metric.diam_closure] at hcl

end EuclideanComparison

end Papers.arxiv_2411_13539
