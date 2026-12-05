module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Johnny, Shahrokh Valaee, "Reflection
   Map Construction: Enhancing and Speeding Up Indoor Localization", arXiv:2406.00563 (v1),
   https://arxiv.org/abs/2406.00563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2406_00563.PlacementStrategy
public import Papers.arxiv_2406_00563.ReflectorConstruction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Localization Accuracy Lower Bound and Log-Scale Accuracy Ratio

This module formalizes Section V.A (`main.tex:662-718`) and Appendix E (`\label{appendix0}`,
`main.tex:1039-1104`) of Johnny and Valaee (`arXiv:2406.00563v1`). Sections V.B–V.D are in
`Papers.arxiv_2406_00563.LocalizationStrategy`.

## Source correspondence

- Definitions 7–10 (`main.tex:665-712`): `ReflectivityParam`,
  `ambiguitySetFinite`, `ambiguitySet`, `ambiguityArea`, `isCoveringSheaf_dirac_self`,
  `logScaleAccuracyRatio`.
- Theorem 1, Eq. (20), & Figure 4 (`\label{thm1}`, `main.tex:686-717`):
  `ambiguityAreaLowerBound`, `logScaleAccuracyUpperBound`, `theorem1_ambiguityArea_lowerBound`,
  `theorem1_ambiguityArea_lowerBound_of_partition`,
  `theorem1_ambiguityArea_lowerBound_of_dirac_sheaf`, `logScaleAccuracyRatio_lt_upperBound`,
  `logScaleAccuracyUpperBound_mono_coveringSheaf`, `theorem1_partition_nonvacuous`,
  `theorem1_unconditional_counterexample_at_zero_reflectivity`, `fig4_curve_vs_theorem1_lowerBound`.
- Definition 11 & Appendix E (`\label{appendix0}`, `main.tex:1039-1103`):
  `candidateCellCount`, `IsLocalizationPartition`, `mappedPartition`, `IsFalseCellPathMatch`,
  `diam_mappedPartition_le`, `norm_fderiv_reflectorMap_eq_norm_gradient_radius`,
  `disjoint_mappedPartition_of_notMem_cthickening`,
  `guardStripNonHitLowerBound_le_measureReal_compl_div`,
  `notMem_isFalseCellPathMatch_of_anchor_mem_compl_cthickening`,
  `guardStripNonHitLowerBound_strip_le`, `singlePathFalseMatchProb`, `cellFalseMatchProb`,
  `totalFalseMatchProb`.

## Formalization notes

- Definition 8 (`\label{defsu}`, `main.tex:674-678`) is formalized with a general observation
  index type `ι : Type*` in `ambiguitySet` (specializing to `ℕ` in
  `ambiguitySet_eq_iUnion_ambiguitySetFinite`), since any countable `ℕ`-indexed subset of
  $\mathbb{R}^2$ has Lebesgue measure zero under `Measure.dirac`.
- Theorem 1 (`\label{thm1}`, `main.tex:686-693`) leaves implicit Eq. (74) (`main.tex:1097`),
  $K \cdot p^{n_r} < 1$; `theorem1_unconditional_counterexample_at_zero_reflectivity` shows
  equality at $n_r = 0$.
- Figure 4 (`lowerbound1.pdf`, `main.tex:714-716`) plots the increasing curve
  $(x / (1 + x))^{n_r}$ on $[0, 1]$ rather than Theorem 1's decreasing Eq. (19) lower bound
  $(1 + x)^{-n_r}$; `fig4_curve_vs_theorem1_lowerBound` formalizes the discrepancy.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2406_00563

/-! ### Definitions 7–10: Reflectivity parameter, ambiguity set, ambiguity area, accuracy ratio -/

/-- The reflectivity parameter $n_r \in \{0, 1, 2, \dots\}$ (Definition 7, `main.tex:665-667`). -/
abbrev ReflectivityParam : Type := ℕ

/-- Finite-sample localization error ambiguity set $\mathcal{S}_{u,n}$ (Definition 8, Eq. (18),
`main.tex:670-679`). -/
def ambiguitySetFinite {α : Type*} (T : α → Point2D) (Y : ℕ → α) (p_u : Point2D)
    (n : ℕ) : Set Point2D :=
  {e : Point2D | ∃ i < n, e = T (Y i) - p_u}

theorem ambiguitySetFinite_def {α : Type*} (T : α → Point2D) (Y : ℕ → α) (p_u : Point2D)
    (n : ℕ) :
    ambiguitySetFinite T Y p_u n = {e : Point2D | ∃ i < n, e = T (Y i) - p_u} := by
  unfold ambiguitySetFinite; rfl

/-- Asymptotic localization error ambiguity set $\mathcal{S}_u$ (Definition 8,
`main.tex:670-679`), indexed by an observation ensemble `ι`. -/
def ambiguitySet {α ι : Type*} (T : α → Point2D) (Y : ι → α) (p_u : Point2D) :
    Set Point2D :=
  {e : Point2D | ∃ i : ι, e = T (Y i) - p_u}

theorem ambiguitySet_def {α ι : Type*} (T : α → Point2D) (Y : ι → α) (p_u : Point2D) :
    ambiguitySet T Y p_u = {e : Point2D | ∃ i : ι, e = T (Y i) - p_u} := by
  unfold ambiguitySet; rfl

theorem ambiguitySet_eq_iUnion_ambiguitySetFinite {α : Type*} (T : α → Point2D) (Y : ℕ → α)
    (p_u : Point2D) :
    ambiguitySet T Y p_u = ⋃ n : ℕ, ambiguitySetFinite T Y p_u n := by
  ext e
  simp only [ambiguitySet_def, ambiguitySetFinite_def, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, h⟩, fun ⟨_, i, _, h⟩ ↦ ⟨i, h⟩⟩

/-- The ambiguity area $\mathrm{Vol}(\mathcal{S}_u)$ (Definition 9, `main.tex:682-684`). -/
noncomputable def ambiguityArea (S_u : Set Point2D) : ℝ := volume.real S_u

theorem ambiguityArea_def (S_u : Set Point2D) : ambiguityArea S_u = volume.real S_u := by
  unfold ambiguityArea; rfl

/-- Under zero-noise Dirac measurements ($\mu(\mathbf{p}) = \delta_{\mathbf{p}}$ as
$\mathrm{SNR} \to \infty$), any bounded measurable set $\mathcal{S}_u \subseteq \mathbb{R}^2$ is
its own $\epsilon$-covering sheaf for $0 \le \epsilon < 1$, and every covering sheaf of
$\mathcal{S}_u$ has volume equal to the ambiguity area $\mathrm{Vol}(\mathcal{S}_u)$
(connecting Definition 5 and Definition 9, `main.tex:576-581, 682-684`). -/
theorem isCoveringSheaf_dirac_self {S_u : Set Point2D} (hbdd : Bornology.IsBounded S_u)
    (hmeas : MeasurableSet S_u) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsCoveringSheaf S_u Measure.dirac ε S_u ∧
      ∀ S' : Set Point2D, IsCoveringSheaf S_u Measure.dirac ε S' →
        volume.real S' = ambiguityArea S_u := by
  have hsub_of_cov : ∀ S' : Set Point2D, IsEpsilonCoveringSet S_u Measure.dirac ε S' → S_u ⊆ S' :=
    fun S' hS' p hp ↦ by
      rw [isEpsilonCoveringSet_def] at hS'
      by_contra hpS'
      have hcov := hS'.2.2 p hp
      have hzero : (Measure.dirac p).real S' = 0 := by
        simp [Measure.real, hpS']
      linarith
  have hself_cov : IsEpsilonCoveringSet S_u Measure.dirac ε S_u := by
    rw [isEpsilonCoveringSet_def]
    refine ⟨hbdd, hmeas, fun p hp ↦ ?_⟩
    have hone : (Measure.dirac p).real S_u = 1 := by
      simp [Measure.real, Measure.dirac_apply_of_mem hp]
    linarith
  have hself_sheaf : IsCoveringSheaf S_u Measure.dirac ε S_u := by
    rw [isCoveringSheaf_def]
    refine ⟨hself_cov, fun S' hS' ↦ ?_⟩
    rw [isEpsilonCoveringSet_def] at hS'
    exact measureReal_mono (hsub_of_cov S' ((isEpsilonCoveringSet_def _ _ _ _).mpr hS'))
      hS'.1.measure_lt_top.ne
  refine ⟨hself_sheaf, fun S' hS' ↦ ?_⟩
  rw [isCoveringSheaf_def] at hS' hself_sheaf
  rw [ambiguityArea_def]
  exact le_antisymm (hS'.2 S_u hself_cov) (hself_sheaf.2 S' hS'.1)

/-- Log-scale accuracy ratio $R_a = \log_2(\mathrm{Vol}(\mathcal{S}_A)/\mathrm{Vol}(\mathcal{S}_u))$
(Definition 10, `main.tex:706-708`). -/
noncomputable def logScaleAccuracyRatio (vol_S_A vol_S_u : ℝ) : ℝ :=
  Real.logb 2 (vol_S_A / vol_S_u)

theorem logScaleAccuracyRatio_def (vol_S_A vol_S_u : ℝ) :
    logScaleAccuracyRatio vol_S_A vol_S_u = Real.logb 2 (vol_S_A / vol_S_u) := by
  unfold logScaleAccuracyRatio; rfl

/-! ### Definition 11 and Appendix E: Partition and false-match bounds -/

/-- Candidate cell count $K = \mathrm{Vol}(\mathcal{S}_A) / \mathrm{Vol}(\mathcal{S}_u)$
(Appendix E, `main.tex:1041`). -/
noncomputable def candidateCellCount (vol_S_A vol_S_u : ℝ) : ℝ := vol_S_A / vol_S_u

theorem candidateCellCount_def (vol_S_A vol_S_u : ℝ) :
    candidateCellCount vol_S_A vol_S_u = vol_S_A / vol_S_u := by
  unfold candidateCellCount; rfl

/-- Partition predicate $\mathcal{PL} = \{\mathcal{P}_1, \dots, \mathcal{P}_K\}$ of
$\mathcal{S}_A$ (Appendix E, `main.tex:1041-1042`). -/
def IsLocalizationPartition (S_A : Set Point2D) {K : ℕ} (P : Fin K → Set Point2D) : Prop :=
  (∀ i j : Fin K, i ≠ j → Disjoint (P i) (P j)) ∧ (⋃ i : Fin K, P i) = S_A

theorem isLocalizationPartition_def (S_A : Set Point2D) {K : ℕ} (P : Fin K → Set Point2D) :
    IsLocalizationPartition S_A P ↔
      (∀ i j : Fin K, i ≠ j → Disjoint (P i) (P j)) ∧ (⋃ i : Fin K, P i) = S_A := by
  unfold IsLocalizationPartition; rfl

/-- Equal-area measurable partitions satisfy
$K \cdot \mathrm{Vol}(\mathcal{S}_u) = \mathrm{Vol}(\mathcal{S}_A)$. -/
theorem isLocalizationPartition_card_mul_eq_volume {S_A S_u : Set Point2D} {K : ℕ}
    {P : Fin K → Set Point2D} (hP : IsLocalizationPartition S_A P)
    (hmeas : ∀ i : Fin K, MeasurableSet (P i))
    (hcell : ∀ i : Fin K, volume.real (P i) = ambiguityArea S_u) (hfin : volume S_A ≠ ⊤) :
    (K : ℝ) * ambiguityArea S_u = volume.real S_A := by
  have hP_fin : ∀ i : Fin K, volume (P i) ≠ ⊤ := fun i ↦
    (lt_of_le_of_lt (measure_mono (hP.2 ▸ Set.subset_iUnion P i)) hfin.lt_top).ne
  have hsum : volume S_A = ∑ i : Fin K, volume (P i) := by
    rw [← hP.2, measure_iUnion (fun i j hij ↦ hP.1 i j hij) hmeas, tsum_fintype]
  have hreal : volume.real S_A = ∑ i : Fin K, volume.real (P i) := by
    change (volume S_A).toReal = ∑ i : Fin K, (volume (P i)).toReal
    rw [hsum, ENNReal.toReal_sum (fun i _ ↦ hP_fin i)]
  rw [hreal]; simp_rw [hcell]; simp [Finset.sum_const, nsmul_eq_mul]

/-- Positive-volume equal-area partitions satisfy $K > 0$ and `candidateCellCount = K`. -/
theorem isLocalizationPartition_candidateCellCount_eq {S_A S_u : Set Point2D} {K : ℕ}
    {P : Fin K → Set Point2D} (hP : IsLocalizationPartition S_A P)
    (hmeas : ∀ i : Fin K, MeasurableSet (P i))
    (hcell : ∀ i : Fin K, volume.real (P i) = ambiguityArea S_u)
    (hA_pos : 0 < volume.real S_A) (hA_fin : volume S_A ≠ ⊤)
    (hu_pos : 0 < ambiguityArea S_u) :
    0 < K ∧ candidateCellCount (volume.real S_A) (ambiguityArea S_u) = (K : ℝ) := by
  have hmul := isLocalizationPartition_card_mul_eq_volume hP hmeas hcell hA_fin
  have hK_pos : 0 < K := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_mul] at hmul; linarith
  exact ⟨hK_pos, by rw [candidateCellCount_def, ← hmul, mul_div_cancel_right₀ _ hu_pos.ne']⟩

/-- Mapped partition $\mathcal{P}'(\tau_i, \theta_i, \mathcal{P}_j)$ (Definition 11, Eq. (64),
`main.tex:1043-1049`). -/
noncomputable def mappedPartition (c0 τ θ : ℝ) (P_j : Set Point2D) : Set Point2D :=
  reflectorMap c0 τ θ '' P_j

theorem mappedPartition_def (c0 τ θ : ℝ) (P_j : Set Point2D) :
    mappedPartition c0 τ θ P_j = reflectorMap c0 τ θ '' P_j := by unfold mappedPartition; rfl

@[simp]
theorem mem_mappedPartition_iff (c0 τ θ : ℝ) (P_j : Set Point2D) (q : Point2D) :
    q ∈ mappedPartition c0 τ θ P_j ↔ ∃ p ∈ P_j, reflectorMap c0 τ θ p = q := by
  unfold mappedPartition; rfl

/-- False-cell path-matching error condition $\mathcal{E}_{ji}$ (Eq. (65), `main.tex:1050-1053`). -/
def IsFalseCellPathMatch (c0 τ θ : ℝ) (P_j S_eps : Set Point2D) : Prop :=
  ∃ p' ∈ P_j, reflectorMap c0 τ θ p' ∈ S_eps

theorem isFalseCellPathMatch_def (c0 τ θ : ℝ) (P_j S_eps : Set Point2D) :
    IsFalseCellPathMatch c0 τ θ P_j S_eps ↔
      ∃ p' ∈ P_j, reflectorMap c0 τ θ p' ∈ S_eps := by unfold IsFalseCellPathMatch; rfl

theorem isFalseCellPathMatch_iff_inter_nonempty (c0 τ θ : ℝ) (P_j S_eps : Set Point2D) :
    IsFalseCellPathMatch c0 τ θ P_j S_eps ↔
      (mappedPartition c0 τ θ P_j ∩ S_eps).Nonempty :=
  ⟨fun ⟨p', hp', hmem⟩ ↦ ⟨reflectorMap c0 τ θ p', ⟨p', hp', rfl⟩, hmem⟩,
    fun ⟨_, ⟨p', hp', rfl⟩, hmem⟩ ↦ ⟨p', hp', hmem⟩⟩

/-- Diameter bound Eq. (66) (`main.tex:1055-1061`). -/
theorem diam_mappedPartition_le {c0 τ θ L : ℝ} {P_j : Set Point2D}
    (hP_bdd : Bornology.IsBounded P_j) (hL_nonneg : 0 ≤ L)
    (h_lip : ∀ p₁ ∈ P_j, ∀ p₂ ∈ P_j,
      dist (reflectorMap c0 τ θ p₁) (reflectorMap c0 τ θ p₂) ≤ L * dist p₁ p₂) :
    Metric.diam (mappedPartition c0 τ θ P_j) ≤ L * Metric.diam P_j := by
  apply Metric.diam_le_of_forall_dist_le (mul_nonneg hL_nonneg Metric.diam_nonneg)
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
  exact (h_lip p₁ hp₁ p₂ hp₂).trans
    (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hP_bdd hp₁ hp₂) hL_nonneg)

/-- `LipschitzOnWith` form of Eq. (66). -/
theorem diam_mappedPartition_le_of_lipschitzOnWith {c0 τ θ : ℝ} {L : NNReal}
    {P_j : Set Point2D} (hP_bdd : Bornology.IsBounded P_j)
    (h_lip : LipschitzOnWith L (reflectorMap c0 τ θ) P_j) :
    Metric.diam (mappedPartition c0 τ θ P_j) ≤ (L : ℝ) * Metric.diam P_j :=
  diam_mappedPartition_le hP_bdd L.coe_nonneg fun p₁ hp₁ p₂ hp₂ ↦
    h_lip.dist_le_mul p₁ hp₁ p₂ hp₂

/-- Derivative-norm form of Eq. (66) (`main.tex:1056`) on a convex bounded cell inside
$\{\mathbf{p} \mid \lVert \mathbf{p} \rVert < c_0 \tau\}$. -/
theorem diam_mappedPartition_le_of_fderiv_bound {c0 τ θ L : ℝ} {P_j : Set Point2D}
    (hP_conv : Convex ℝ P_j) (hP_bdd : Bornology.IsBounded P_j) (hL : 0 ≤ L)
    (hτ : ∀ p ∈ P_j, ‖p‖ < c0 * τ)
    (hfderiv : ∀ p ∈ P_j, ‖fderiv ℝ (reflectorMap c0 τ θ) p‖ ≤ L) :
    Metric.diam (mappedPartition c0 τ θ P_j) ≤ L * Metric.diam P_j := by
  refine diam_mappedPartition_le hP_bdd hL fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [dist_comm, dist_eq_norm, dist_comm p₁ p₂, dist_eq_norm]
  exact hP_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp ↦ differentiableAt_reflectorMap θ (hτ p hp)) hfderiv hp₁ hp₂

/-- For $\lVert \mathbf{p} \rVert < c_0 \tau$, the Fréchet derivative norm of the Cartesian
reflector map equals the Euclidean norm of the gradient of the polar radius
(`main.tex:1065`, Eq. (68)). -/
theorem norm_fderiv_reflectorMap_eq_norm_gradient_radius {c0 τ : ℝ} (θ : ℝ) {p : Point2D}
    (hτ : ‖p‖ < c0 * τ) :
    ‖fderiv ℝ (reflectorMap c0 τ θ) p‖ = ‖gradient (reflectorMapRadius c0 τ θ) p‖ := by
  let u : Point2D := point2D (Real.cos θ) (Real.sin θ)
  have hu_norm : ‖u‖ = 1 := by simpa [u] using norm_point2D_mul_cos_sin zero_le_one θ
  have heq : reflectorMap c0 τ θ = fun x ↦ reflectorMapRadius c0 τ θ x • u := by
    ext x i
    fin_cases i <;> simp [reflectorMap_def, u]
  have hr_diff : DifferentiableAt ℝ (reflectorMapRadius c0 τ θ) p :=
    differentiableAt_reflectorMapRadius θ hτ
  have hfd :
      HasFDerivAt (reflectorMap c0 τ θ)
        ((fderiv ℝ (reflectorMapRadius c0 τ θ) p).smulRight u) p := by
    rw [heq]
    exact hr_diff.hasFDerivAt.smul_const u
  rw [hfd.fderiv, ContinuousLinearMap.norm_smulRight_apply, hu_norm, mul_one,
    ← (InnerProductSpace.toDual ℝ Point2D).norm_map (gradient (reflectorMapRadius c0 τ θ) p),
    toDual_gradient]

/-- Gradient-norm form of Eq. (66) via Eq. (68) (`main.tex:1056, 1065`) on a convex bounded cell
inside $\{\mathbf{p} \mid \lVert \mathbf{p} \rVert < c_0 \tau\}$. -/
theorem diam_mappedPartition_le_of_gradient_bound {c0 τ θ L : ℝ} {P_j : Set Point2D}
    (hP_conv : Convex ℝ P_j) (hP_bdd : Bornology.IsBounded P_j) (hL : 0 ≤ L)
    (hτ : ∀ p ∈ P_j, ‖p‖ < c0 * τ)
    (hgrad : ∀ p ∈ P_j, ‖gradient (reflectorMapRadius c0 τ θ) p‖ ≤ L) :
    Metric.diam (mappedPartition c0 τ θ P_j) ≤ L * Metric.diam P_j :=
  diam_mappedPartition_le_of_fderiv_bound hP_conv hP_bdd hL hτ fun p hp ↦ by
    rw [norm_fderiv_reflectorMap_eq_norm_gradient_radius θ (hτ p hp)]
    exact hgrad p hp

/-- Guard-strip exclusion (`main.tex:1075`): a point outside `Metric.cthickening d_max S_eps`
when `Metric.diam ≤ d_max` forces disjointness and no false cell match. -/
theorem disjoint_mappedPartition_of_notMem_cthickening {c0 τ θ d_max : ℝ}
    {P_j S_eps : Set Point2D} (hbdd : Bornology.IsBounded (mappedPartition c0 τ θ P_j))
    (hdiam : Metric.diam (mappedPartition c0 τ θ P_j) ≤ d_max)
    (hnot : ∃ x' ∈ mappedPartition c0 τ θ P_j, x' ∉ Metric.cthickening d_max S_eps) :
    Disjoint (mappedPartition c0 τ θ P_j) S_eps ∧ ¬IsFalseCellPathMatch c0 τ θ P_j S_eps := by
  obtain ⟨x', hx', hx'_not⟩ := hnot
  have hdisj : Disjoint (mappedPartition c0 τ θ P_j) S_eps := Set.disjoint_left.mpr fun y hy ↦ by
    intro hy_eps; apply hx'_not; rw [Metric.mem_cthickening_iff]
    calc Metric.infEDist x' S_eps ≤ edist x' y := Metric.infEDist_le_edist_of_mem hy_eps
      _ = ENNReal.ofReal (dist x' y) := edist_dist x' y
      _ ≤ ENNReal.ofReal (Metric.diam (mappedPartition c0 τ θ P_j)) :=
        ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem hbdd hx' hy)
      _ ≤ ENNReal.ofReal d_max := ENNReal.ofReal_le_ofReal hdiam
  refine ⟨hdisj, ?_⟩
  rw [isFalseCellPathMatch_iff_inter_nonempty, Set.not_nonempty_iff_eq_empty]
  exact hdisj.inter_eq

/-- Guard-strip lower bound Eq. (69) (`\label{1pro}`, `main.tex:1070-1074`). -/
noncomputable def guardStripNonHitLowerBound (vol_S_A vol_S_eps d_max l_S : ℝ) : ℝ :=
  (vol_S_A - d_max * l_S) / (vol_S_eps + vol_S_A)

theorem guardStripNonHitLowerBound_def (vol_S_A vol_S_eps d_max l_S : ℝ) :
    guardStripNonHitLowerBound vol_S_A vol_S_eps d_max l_S =
      (vol_S_A - d_max * l_S) / (vol_S_eps + vol_S_A) := by
  unfold guardStripNonHitLowerBound; rfl

/-- Complementary guard-strip upper bound Eq. (70) (`main.tex:1077-1081`). -/
noncomputable def guardStripHitUpperBound (vol_S_A vol_S_eps d_max l_S : ℝ) : ℝ :=
  (vol_S_eps + d_max * l_S) / (vol_S_eps + vol_S_A)

theorem guardStripHitUpperBound_def (vol_S_A vol_S_eps d_max l_S : ℝ) :
    guardStripHitUpperBound vol_S_A vol_S_eps d_max l_S =
      (vol_S_eps + d_max * l_S) / (vol_S_eps + vol_S_A) := by
  unfold guardStripHitUpperBound; rfl

theorem one_sub_guardStripNonHitLowerBound {vol_S_A vol_S_eps : ℝ}
    (hden : vol_S_eps + vol_S_A ≠ 0) (d_max l_S : ℝ) :
    1 - guardStripNonHitLowerBound vol_S_A vol_S_eps d_max l_S =
      guardStripHitUpperBound vol_S_A vol_S_eps d_max l_S := by
  rw [guardStripNonHitLowerBound_def, guardStripHitUpperBound_def]; field_simp [hden]; ring

/-- Measure-theoretic proof of Eq. (69) (`\label{1pro}`, `main.tex:1070-1075`) via
`Metric.cthickening`. -/
theorem guardStripNonHitLowerBound_le_measureReal_compl_div {U S_eps S_A : Set Point2D}
    {d_max l_S : ℝ} (hsub : S_eps ⊆ U) (hSA : S_A = U \ S_eps)
    (hS_eps : MeasurableSet S_eps) (hU : MeasurableSet U) (hU_fin : volume U ≠ ⊤)
    (hU_pos : 0 < volume.real U)
    (hguard : volume.real ((U ∩ Metric.cthickening d_max S_eps) \ S_eps) ≤ d_max * l_S) :
    volume.real U = volume.real S_eps + volume.real S_A ∧
      guardStripNonHitLowerBound (volume.real S_A) (volume.real S_eps) d_max l_S ≤
        volume.real (U \ Metric.cthickening d_max S_eps) / volume.real U := by
  have hS_eps_fin : volume S_eps ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) hU_fin.lt_top).ne
  have hSA_fin : volume S_A ≠ ⊤ := by
    rw [hSA]; exact (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU_fin.lt_top).ne
  have hU_eq_vol : volume U = volume S_eps + volume S_A := by
    rw [hSA]; conv_lhs => rw [← Set.union_sdiff_cancel hsub]
    exact measure_union disjoint_sdiff_self_right (hU.diff hS_eps)
  have hU_eq : volume.real U = volume.real S_eps + volume.real S_A := by
    change (volume U).toReal = (volume S_eps).toReal + (volume S_A).toReal
    rw [hU_eq_vol, ENNReal.toReal_add hS_eps_fin hSA_fin]
  refine ⟨hU_eq, ?_⟩
  set C := U \ Metric.cthickening d_max S_eps
  set G := (U ∩ Metric.cthickening d_max S_eps) \ S_eps
  have hSA_sub : S_A ⊆ C ∪ G := fun p hp ↦ by
    rw [hSA] at hp
    by_cases hct : p ∈ Metric.cthickening d_max S_eps
    · exact Or.inr ⟨⟨hp.1, hct⟩, hp.2⟩
    · exact Or.inl ⟨hp.1, hct⟩
  have hC_fin : volume C ≠ ⊤ := (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU_fin.lt_top).ne
  have hG_fin : volume G ≠ ⊤ := (lt_of_le_of_lt
    (measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)) hU_fin.lt_top).ne
  have hSA_le : volume.real S_A ≤ volume.real C + volume.real G := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hC_fin, hG_fin⟩)
      ((measure_mono hSA_sub).trans (measure_union_le C G))
    simpa [Measure.real, ENNReal.toReal_add hC_fin hG_fin] using hto
  rw [guardStripNonHitLowerBound_def, ← hU_eq]
  exact div_le_div_of_nonneg_right (by linarith) hU_pos.le

/-- Guard-strip anchor exclusion bridging `disjoint_mappedPartition_of_notMem_cthickening` and
`guardStripNonHitLowerBound_le_measureReal_compl_div` (`main.tex:1070-1075`): if an anchor point
$\mathbf{x}' \in \mathcal{P}'(\tau, \theta, \mathcal{P}_j)$ lies in the complement
$U \setminus \mathrm{cthickening}_{d_{\max}}(\mathcal{S}_\epsilon)$ of the guard strip, then no
false cell path match $\mathcal{E}_{ji}$ occurs. -/
theorem notMem_isFalseCellPathMatch_of_anchor_mem_compl_cthickening {c0 τ θ d_max : ℝ}
    {U P_j S_eps : Set Point2D} {x' : Point2D}
    (hbdd : Bornology.IsBounded (mappedPartition c0 τ θ P_j))
    (hdiam : Metric.diam (mappedPartition c0 τ θ P_j) ≤ d_max)
    (hx' : x' ∈ mappedPartition c0 τ θ P_j)
    (hx'_compl : x' ∈ U \ Metric.cthickening d_max S_eps) :
    ¬IsFalseCellPathMatch c0 τ θ P_j S_eps :=
  (disjoint_mappedPartition_of_notMem_cthickening hbdd hdiam ⟨x', hx', hx'_compl.2⟩).2

private def rectBox (A B : Set ℝ) : Set Point2D := {p : Point2D | pointX p ∈ A ∧ pointY p ∈ B}

private theorem measurableSet_rectBox {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : MeasurableSet (rectBox A B) := by
  have hx : Measurable pointX :=
    (show pointX = (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ) from by
      ext p; rw [pointX_def]; rfl) ▸
      (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ).continuous.measurable
  have hy : Measurable pointY :=
    (show pointY = (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ) from by
      ext p; rw [pointY_def]; rfl) ▸
      (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ).continuous.measurable
  exact (hx hA).inter (hy hB)

private theorem volume_rectBox {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume (rectBox A B) = volume A * volume B := by
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → Point2D) ⁻¹' rectBox A B =
      MeasurableEquiv.finTwoArrow ⁻¹' (A ×ˢ B) := by ext v; simp [rectBox, pointX_def, pointY_def]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (measurableSet_rectBox hA hB).nullMeasurableSet, hpre,
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).measure_preimage
      (hA.prod hB).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]

private theorem volume_real_rectBox {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : volume.real (rectBox A B) = volume.real A * volume.real B := by
  change (volume (rectBox A B)).toReal = (volume A).toReal * (volume B).toReal
  rw [volume_rectBox hA hB, ENNReal.toReal_mul]

/-- Concrete strip instantiation of Eq. (69) (`main.tex:1070-1075`) on
$U = [0, l_S] \times [0, h_\epsilon + h_A]$ and $\mathcal{S}_\epsilon = [0, l_S] \times
[0, h_\epsilon]$: when $0 \le d_{\max} \le h_A$, the thickened guard strip inside $U \setminus
\mathcal{S}_\epsilon$ equals $[0, l_S] \times (h_\epsilon, h_\epsilon + d_{\max}]$ of area
$d_{\max} l_S$, so Eq. (69) holds with exact equality. -/
theorem guardStripNonHitLowerBound_strip_le {l_S h_eps h_A d_max : ℝ} (hl : 0 < l_S)
    (hε : 0 < h_eps) (hA : 0 < h_A) (hd : 0 ≤ d_max) (hdA : d_max ≤ h_A) :
    let U := {p : Point2D | pointX p ∈ Set.Icc 0 l_S ∧ pointY p ∈ Set.Icc 0 (h_eps + h_A)}
    let S_eps := {p : Point2D | pointX p ∈ Set.Icc 0 l_S ∧ pointY p ∈ Set.Icc 0 h_eps}
    (U ∩ Metric.cthickening d_max S_eps) \ S_eps =
        {p : Point2D | pointX p ∈ Set.Icc 0 l_S ∧ pointY p ∈ Set.Ioc h_eps (h_eps + d_max)} ∧
      volume.real ((U ∩ Metric.cthickening d_max S_eps) \ S_eps) = d_max * l_S ∧
      volume.real ((U ∩ Metric.cthickening d_max S_eps) \ S_eps) ≤ d_max * l_S ∧
      guardStripNonHitLowerBound (volume.real (U \ S_eps)) (volume.real S_eps) d_max l_S =
        volume.real (U \ Metric.cthickening d_max S_eps) / volume.real U ∧
      guardStripNonHitLowerBound (volume.real (U \ S_eps)) (volume.real S_eps) d_max l_S ≤
        volume.real (U \ Metric.cthickening d_max S_eps) / volume.real U := by
  intro U S_eps
  have hsub : S_eps ⊆ U := fun p ⟨hx, hy0, hy1⟩ ↦ ⟨hx, hy0, by linarith⟩
  have hU_meas : MeasurableSet U := measurableSet_rectBox measurableSet_Icc measurableSet_Icc
  have hS_meas : MeasurableSet S_eps := measurableSet_rectBox measurableSet_Icc measurableSet_Icc
  have hU_fin : volume U ≠ ⊤ := by
    rw [show U = rectBox (Set.Icc 0 l_S) (Set.Icc 0 (h_eps + h_A)) from rfl,
      volume_rectBox measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hU_pos : 0 < volume.real U := by
    have hUr : volume.real U = l_S * (h_eps + h_A) := by
      rw [show U = rectBox (Set.Icc 0 l_S) (Set.Icc 0 (h_eps + h_A)) from rfl,
        volume_real_rectBox measurableSet_Icc measurableSet_Icc]
      simp [Measure.real, Real.volume_Icc, hl.le, (add_pos hε hA).le]
    rw [hUr]; positivity
  set G_box := rectBox (Set.Icc 0 l_S) (Set.Ioc h_eps (h_eps + d_max))
  have hG_eq : (U ∩ Metric.cthickening d_max S_eps) \ S_eps = G_box := by
    apply Set.Subset.antisymm
    · rintro p ⟨⟨⟨hx, hy⟩, hct⟩, hnot⟩
      have hpy_gt : h_eps < pointY p := by
        by_contra hle; push Not at hle; exact hnot ⟨hx, hy.1, hle⟩
      have hle_dist : ∀ q ∈ S_eps, pointY p - h_eps ≤ dist p q := fun q hq ↦ by
        have hsq : (pointY p - h_eps) ^ 2 ≤ dist p q ^ 2 := by
          rw [dist_eq_norm, norm_sq_eq_pointX_sq_add_pointY_sq]
          have hy_le : pointY p - h_eps ≤ pointY p - pointY q := by linarith [hq.2.2]
          have h1 : (pointY p - h_eps) ^ 2 ≤ pointY (p - q) ^ 2 := by
            rw [pointY_sub]
            exact sq_le_sq' (by linarith [hpy_gt]) hy_le
          linarith [sq_nonneg (pointX (p - q))]
        exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2
      have hinf : ENNReal.ofReal (pointY p - h_eps) ≤ Metric.infEDist p S_eps :=
        Metric.le_infEDist.mpr fun q hq ↦ by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hle_dist q hq)
      have hof := hinf.trans (Metric.mem_cthickening_iff.mp hct)
      exact ⟨hx, hpy_gt, by linarith [(ENNReal.ofReal_le_ofReal_iff hd).mp hof]⟩
    · rintro p ⟨hx, hpy_gt, hpy_le⟩
      have hpU : p ∈ U := ⟨hx, by linarith, by linarith⟩
      have hp_not_S : p ∉ S_eps := fun hpS ↦ by linarith [hpS.2.2]
      let q : Point2D := point2D (pointX p) h_eps
      have hqS : q ∈ S_eps := ⟨by simpa [q] using hx, by simp [q, hε.le]⟩
      have hdist_le : dist p q ≤ d_max := by
        have hsq : dist p q ^ 2 = (pointY p - h_eps) ^ 2 := by
          rw [dist_eq_norm, norm_sq_eq_pointX_sq_add_pointY_sq]
          simp [q]
        have hdist_eq : dist p q = pointY p - h_eps := by
          rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq (by linarith)]
        linarith
      have hct : p ∈ Metric.cthickening d_max S_eps := by
        rw [Metric.mem_cthickening_iff]
        calc Metric.infEDist p S_eps ≤ edist p q := Metric.infEDist_le_edist_of_mem hqS
          _ = ENNReal.ofReal (dist p q) := edist_dist p q
          _ ≤ ENNReal.ofReal d_max := ENNReal.ofReal_le_ofReal hdist_le
      exact ⟨⟨hpU, hct⟩, hp_not_S⟩
  have hG_vol : volume G_box = ENNReal.ofReal l_S * ENNReal.ofReal d_max := by
    rw [volume_rectBox measurableSet_Icc measurableSet_Ioc, Real.volume_Icc, Real.volume_Ioc,
      sub_zero, add_sub_cancel_left]
  have hG_real : volume.real G_box = d_max * l_S := by
    change (volume G_box).toReal = d_max * l_S
    rw [hG_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le, ENNReal.toReal_ofReal hd,
      mul_comm]
  have hguard_eq : volume.real ((U ∩ Metric.cthickening d_max S_eps) \ S_eps) = d_max * l_S := by
    rw [hG_eq, hG_real]
  have hle_res := guardStripNonHitLowerBound_le_measureReal_compl_div hsub rfl hS_meas hU_meas
    hU_fin hU_pos hguard_eq.le
  set C := U \ Metric.cthickening d_max S_eps
  set G := (U ∩ Metric.cthickening d_max S_eps) \ S_eps
  have hSA_eq_union : U \ S_eps = C ∪ G := by
    ext p
    simp only [C, G, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun ⟨hpU, hpS⟩ ↦ ?_, ?_⟩
    · by_cases hct : p ∈ Metric.cthickening d_max S_eps
      · exact Or.inr ⟨⟨hpU, hct⟩, hpS⟩
      · exact Or.inl ⟨hpU, hct⟩
    · rintro (⟨hpU, hnot⟩ | ⟨⟨hpU, _⟩, hpS⟩)
      · exact ⟨hpU, fun hpS ↦ hnot (Metric.self_subset_cthickening S_eps hpS)⟩
      · exact ⟨hpU, hpS⟩
  have hCG_disj : Disjoint C G :=
    Set.disjoint_left.mpr fun _ hC hG ↦ hC.2 hG.1.2
  have hG_meas : MeasurableSet G :=
    (hU_meas.inter Metric.isClosed_cthickening.measurableSet).diff hS_meas
  have hC_fin : volume C ≠ ⊤ := (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU_fin.lt_top).ne
  have hG_fin : volume G ≠ ⊤ := (lt_of_le_of_lt
    (measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)) hU_fin.lt_top).ne
  have hSA_vol : volume.real (U \ S_eps) = volume.real C + volume.real G := by
    change (volume (U \ S_eps)).toReal = (volume C).toReal + (volume G).toReal
    rw [hSA_eq_union, measure_union hCG_disj hG_meas, ENNReal.toReal_add hC_fin hG_fin]
  have heq_prob :
      guardStripNonHitLowerBound (volume.real (U \ S_eps)) (volume.real S_eps) d_max l_S =
        volume.real (U \ Metric.cthickening d_max S_eps) / volume.real U := by
    rw [guardStripNonHitLowerBound_def, ← hle_res.1, hSA_vol, hguard_eq, add_sub_cancel_right]
  exact ⟨hG_eq, hguard_eq, hguard_eq.le, heq_prob, hle_res.2⟩

/-- Single-path asymptotic false-match probability Eq. (70) (`main.tex:1080-1083`). -/
noncomputable def singlePathFalseMatchProb (vol_S_A vol_S_eps : ℝ) : ℝ :=
  vol_S_eps / (vol_S_eps + vol_S_A)

theorem singlePathFalseMatchProb_def (vol_S_A vol_S_eps : ℝ) :
    singlePathFalseMatchProb vol_S_A vol_S_eps = vol_S_eps / (vol_S_eps + vol_S_A) := by
  unfold singlePathFalseMatchProb; rfl

theorem guardStripHitUpperBound_tendsto (vol_S_A vol_S_eps l_S : ℝ) :
    Filter.Tendsto (fun d_max : ℝ ↦ guardStripHitUpperBound vol_S_A vol_S_eps d_max l_S)
      (nhds 0) (nhds (singlePathFalseMatchProb vol_S_A vol_S_eps)) := by
  have hcont : Continuous
      (fun d_max : ℝ ↦ guardStripHitUpperBound vol_S_A vol_S_eps d_max l_S) := by
    simp_rw [guardStripHitUpperBound_def]
    exact (continuous_const.add (continuous_id.mul continuous_const)).div_const _
  simpa [guardStripHitUpperBound_def, singlePathFalseMatchProb_def] using hcont.tendsto 0

theorem singlePathFalseMatchProb_eq_inv {vol_S_A vol_S_eps : ℝ} (h_eps : vol_S_eps ≠ 0) :
    singlePathFalseMatchProb vol_S_A vol_S_eps = (1 + vol_S_A / vol_S_eps)⁻¹ := by
  rw [singlePathFalseMatchProb_def]; field_simp [h_eps]

theorem singlePathFalseMatchProb_mem_Ioo {vol_S_A vol_S_eps : ℝ} (hA : 0 < vol_S_A)
    (h_eps : 0 < vol_S_eps) :
    0 < singlePathFalseMatchProb vol_S_A vol_S_eps ∧
      singlePathFalseMatchProb vol_S_A vol_S_eps < 1 := by
  rw [singlePathFalseMatchProb_def]
  exact ⟨div_pos h_eps (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Single false-cell error probability $\mathbb{P}(\mathcal{E}_j) = p^{n_r}$ (Eq. (71),
`main.tex:1084-1087`). -/
noncomputable def cellFalseMatchProb (vol_S_A vol_S_eps : ℝ) (n_r : ℕ) : ℝ :=
  singlePathFalseMatchProb vol_S_A vol_S_eps ^ n_r

theorem cellFalseMatchProb_def (vol_S_A vol_S_eps : ℝ) (n_r : ℕ) :
    cellFalseMatchProb vol_S_A vol_S_eps n_r =
      singlePathFalseMatchProb vol_S_A vol_S_eps ^ n_r := by unfold cellFalseMatchProb; rfl

theorem cellFalseMatchProb_eq_prod (vol_S_A vol_S_eps : ℝ) (n_r : ℕ) :
    (∏ _i : Fin n_r, singlePathFalseMatchProb vol_S_A vol_S_eps) =
      cellFalseMatchProb vol_S_A vol_S_eps n_r := by simp [cellFalseMatchProb_def]

/-- Total false-cell error probability $\mathbb{P}(\mathcal{E}) = 1 - (1 - p^{n_r})^{K - 1}$
(Appendix E, Eq. (72), `main.tex:1088-1091`). -/
noncomputable def totalFalseMatchProb (vol_S_A vol_S_eps : ℝ) (n_r K : ℕ) : ℝ :=
  1 - (1 - cellFalseMatchProb vol_S_A vol_S_eps n_r) ^ (K - 1)

theorem totalFalseMatchProb_def (vol_S_A vol_S_eps : ℝ) (n_r K : ℕ) :
    totalFalseMatchProb vol_S_A vol_S_eps n_r K =
      1 - (1 - cellFalseMatchProb vol_S_A vol_S_eps n_r) ^ (K - 1) := by
  unfold totalFalseMatchProb; rfl

/-- Union bound $\mathbb{P}(\mathcal{E}) \le (K - 1) p^{n_r}$ (Eq. (73), `main.tex:1091-1093`). -/
theorem totalFalseMatchProb_le_union_bound {vol_S_A vol_S_eps : ℝ} (hA : 0 < vol_S_A)
    (h_eps : 0 < vol_S_eps) (n_r K : ℕ) :
    totalFalseMatchProb vol_S_A vol_S_eps n_r K ≤
      ((K - 1 : ℕ) : ℝ) * cellFalseMatchProb vol_S_A vol_S_eps n_r := by
  rw [totalFalseMatchProb_def]
  set q := cellFalseMatchProb vol_S_A vol_S_eps n_r
  have hp := singlePathFalseMatchProb_mem_Ioo hA h_eps
  have hq_nonneg : 0 ≤ q := pow_nonneg hp.1.le n_r
  have hq_le_one : q ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
  have h_bern : ∀ m : ℕ, 1 - (1 - q) ^ m ≤ (m : ℝ) * q := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : 1 - (1 - q) ^ (m + 1) = (1 - (1 - q) ^ m) * (1 - q) + q := by rw [pow_succ]; ring
      have h2 : (1 - (1 - q) ^ m) * (1 - q) ≤ ((m : ℝ) * q) * 1 := by
        have := pow_le_one₀ (sub_nonneg.mpr hq_le_one) (sub_le_self 1 hq_nonneg) (n := m)
        nlinarith
      push_cast; linarith
  exact h_bern (K - 1)

/-! ### Theorem 1 and Log-scale accuracy ratio upper bound -/

/-- Ambiguity area lower bound Eq. (19) / Eq. (75) (`main.tex:686-693, 1100-1102`). -/
noncomputable def ambiguityAreaLowerBound (vol_S_A vol_S_eps : ℝ) (n_r : ℕ) : ℝ :=
  vol_S_A * (2 : ℝ) ^ (-(n_r : ℝ) * Real.logb 2 (1 + vol_S_A / vol_S_eps))

theorem ambiguityAreaLowerBound_def (vol_S_A vol_S_eps : ℝ) (n_r : ℕ) :
    ambiguityAreaLowerBound vol_S_A vol_S_eps n_r =
      vol_S_A * (2 : ℝ) ^ (-(n_r : ℝ) * Real.logb 2 (1 + vol_S_A / vol_S_eps)) := by
  unfold ambiguityAreaLowerBound; rfl

/-- Log-scale accuracy ratio upper bound Eq. (20) (`main.tex:710-712`). -/
noncomputable def logScaleAccuracyUpperBound (vol_S_A vol_S_eps : ℝ) (n_r : ℕ) : ℝ :=
  (n_r : ℝ) * Real.logb 2 (1 + vol_S_A / vol_S_eps)

theorem logScaleAccuracyUpperBound_def (vol_S_A vol_S_eps : ℝ) (n_r : ℕ) :
    logScaleAccuracyUpperBound vol_S_A vol_S_eps n_r =
      (n_r : ℝ) * Real.logb 2 (1 + vol_S_A / vol_S_eps) := by
  unfold logScaleAccuracyUpperBound; rfl

theorem ambiguityAreaLowerBound_eq_mul_cellFalseMatchProb {vol_S_A vol_S_eps : ℝ}
    (hA : 0 < vol_S_A) (h_eps : 0 < vol_S_eps) (n_r : ℕ) :
    ambiguityAreaLowerBound vol_S_A vol_S_eps n_r =
      vol_S_A * cellFalseMatchProb vol_S_A vol_S_eps n_r := by
  rw [ambiguityAreaLowerBound_def, cellFalseMatchProb_def,
    singlePathFalseMatchProb_eq_inv h_eps.ne']
  congr 1
  have h_pos : 0 < 1 + vol_S_A / vol_S_eps := by positivity
  have h_rpow : (2 : ℝ) ^ (-(n_r : ℝ) * Real.logb 2 (1 + vol_S_A / vol_S_eps)) =
      ((2 : ℝ) ^ Real.logb 2 (1 + vol_S_A / vol_S_eps)) ^ (-(n_r : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  rw [h_rpow, Real.rpow_logb (by norm_num) (by norm_num) h_pos,
    Real.rpow_neg h_pos.le, Real.rpow_natCast, inv_pow]

@[simp]
theorem ambiguityAreaLowerBound_zero (vol_S_A vol_S_eps : ℝ) :
    ambiguityAreaLowerBound vol_S_A vol_S_eps 0 = vol_S_A := by simp [ambiguityAreaLowerBound_def]

theorem logScaleAccuracyRatio_lt_upperBound_iff_threshold {vol_S_A vol_S_eps vol_S_u : ℝ}
    (hA : 0 < vol_S_A) (h_eps : 0 < vol_S_eps) (n_r : ℕ) :
    logScaleAccuracyRatio vol_S_A vol_S_u <
        logScaleAccuracyUpperBound vol_S_A vol_S_eps n_r ↔
      Real.log (vol_S_A / vol_S_u) / Real.log (1 + vol_S_A / vol_S_eps) < (n_r : ℝ) := by
  rw [logScaleAccuracyRatio_def, logScaleAccuracyUpperBound_def, Real.logb, Real.logb]
  have h1 : 1 < 1 + vol_S_A / vol_S_eps := by have := div_pos hA h_eps; linarith
  rw [div_lt_iff₀ (Real.log_pos h1), ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num))]

theorem ambiguityArea_gt_lowerBound_iff_logScaleAccuracyRatio_lt
    {vol_S_A vol_S_eps vol_S_u : ℝ} (hA : 0 < vol_S_A) (h_u : 0 < vol_S_u) (n_r : ℕ) :
    ambiguityAreaLowerBound vol_S_A vol_S_eps n_r < vol_S_u ↔
      logScaleAccuracyRatio vol_S_A vol_S_u <
        logScaleAccuracyUpperBound vol_S_A vol_S_eps n_r := by
  rw [ambiguityAreaLowerBound_def, logScaleAccuracyRatio_def, logScaleAccuracyUpperBound_def]
  set B := (n_r : ℝ) * Real.logb 2 (1 + vol_S_A / vol_S_eps)
  rw [show -(n_r : ℝ) * Real.logb 2 (1 + vol_S_A / vol_S_eps) = -B by ring,
    Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
    div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) B), mul_comm vol_S_u, ← div_lt_iff₀ h_u]
  have h_ratio_pos : 0 < vol_S_A / vol_S_u := div_pos hA h_u
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h_ratio_pos h
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  · have hrpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h
    rwa [Real.rpow_logb (by norm_num) (by norm_num) h_ratio_pos] at hrpow

/-- Theorem 1 (`\label{thm1}`, Eq. (19), Eq. (75)) under threshold Eq. (74). -/
theorem theorem1_ambiguityArea_lowerBound {vol_S_A vol_S_eps vol_S_u : ℝ}
    (hA : 0 < vol_S_A) (h_eps : 0 < vol_S_eps) (h_u : 0 < vol_S_u) (n_r : ℕ)
    (hthresh : Real.log (vol_S_A / vol_S_u) / Real.log (1 + vol_S_A / vol_S_eps) < (n_r : ℝ)) :
    ambiguityAreaLowerBound vol_S_A vol_S_eps n_r < vol_S_u :=
  (ambiguityArea_gt_lowerBound_iff_logScaleAccuracyRatio_lt hA h_u n_r).mpr
    ((logScaleAccuracyRatio_lt_upperBound_iff_threshold hA h_eps n_r).mpr hthresh)

/-- Log-scale accuracy ratio upper bound Eq. (20) (`main.tex:709-712`). -/
theorem logScaleAccuracyRatio_lt_upperBound {vol_S_A vol_S_eps vol_S_u : ℝ}
    (hA : 0 < vol_S_A) (h_u : 0 < vol_S_u) (n_r : ℕ)
    (h_thm1 : ambiguityAreaLowerBound vol_S_A vol_S_eps n_r < vol_S_u) :
    logScaleAccuracyRatio vol_S_A vol_S_u < logScaleAccuracyUpperBound vol_S_A vol_S_eps n_r :=
  (ambiguityArea_gt_lowerBound_iff_logScaleAccuracyRatio_lt hA h_u n_r).mp h_thm1

theorem ambiguityArea_gt_lowerBound_iff_expected_false_matches_lt_one
    {vol_S_A vol_S_eps vol_S_u : ℝ} (hA : 0 < vol_S_A) (h_eps : 0 < vol_S_eps)
    (h_u : 0 < vol_S_u) (n_r : ℕ) :
    ambiguityAreaLowerBound vol_S_A vol_S_eps n_r < vol_S_u ↔
      candidateCellCount vol_S_A vol_S_u * cellFalseMatchProb vol_S_A vol_S_eps n_r < 1 := by
  rw [ambiguityAreaLowerBound_eq_mul_cellFalseMatchProb hA h_eps n_r, candidateCellCount_def,
    div_mul_eq_mul_div, div_lt_one h_u]

/-- Partition-wired Appendix E consequence: $K \cdot p^{n_r} < 1$ implies
`totalFalseMatchProb < 1` (Eqs. (72)–(73)) and Eq. (74). -/
theorem totalFalseMatchProb_lt_one_and_threshold_of_partition {S_A S_eps S_u : Set Point2D}
    {K : ℕ} {P : Fin K → Set Point2D} (hP : IsLocalizationPartition S_A P)
    (hmeas : ∀ i : Fin K, MeasurableSet (P i))
    (hcell : ∀ i : Fin K, volume.real (P i) = ambiguityArea S_u)
    (hA_pos : 0 < volume.real S_A) (hA_fin : volume S_A ≠ ⊤)
    (hu_pos : 0 < ambiguityArea S_u) (h_eps : 0 < volume.real S_eps) (n_r : ℕ)
    (h_exp : (K : ℝ) * cellFalseMatchProb (volume.real S_A) (volume.real S_eps) n_r < 1) :
    totalFalseMatchProb (volume.real S_A) (volume.real S_eps) n_r K < 1 ∧
      Real.log (volume.real S_A / ambiguityArea S_u) /
        Real.log (1 + volume.real S_A / volume.real S_eps) < (n_r : ℝ) := by
  have hq : 0 ≤ cellFalseMatchProb (volume.real S_A) (volume.real S_eps) n_r := by
    rw [cellFalseMatchProb_def]
    exact pow_nonneg (singlePathFalseMatchProb_mem_Ioo hA_pos h_eps).1.le n_r
  have htot := ((totalFalseMatchProb_le_union_bound hA_pos h_eps n_r K).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K 1)) hq)).trans_lt h_exp
  have hK := (isLocalizationPartition_candidateCellCount_eq hP hmeas hcell hA_pos hA_fin hu_pos).2
  rw [← hK] at h_exp
  have h_lb := (ambiguityArea_gt_lowerBound_iff_expected_false_matches_lt_one hA_pos h_eps
    hu_pos n_r).mpr h_exp
  exact ⟨htot, (logScaleAccuracyRatio_lt_upperBound_iff_threshold hA_pos h_eps n_r).mp
    (logScaleAccuracyRatio_lt_upperBound hA_pos hu_pos n_r h_lb)⟩

/-- Partition-wired Theorem 1 (`\label{thm1}`, Eqs. (19)–(20)): an equal-area measurable partition
with $K \cdot p^{n_r} < 1$ implies both Eq. (19) and Eq. (20). -/
theorem theorem1_ambiguityArea_lowerBound_of_partition {S_A S_eps S_u : Set Point2D}
    {K : ℕ} {P : Fin K → Set Point2D} (hP : IsLocalizationPartition S_A P)
    (hmeas : ∀ i : Fin K, MeasurableSet (P i))
    (hcell : ∀ i : Fin K, volume.real (P i) = ambiguityArea S_u)
    (hA_pos : 0 < volume.real S_A) (hA_fin : volume S_A ≠ ⊤)
    (hu_pos : 0 < ambiguityArea S_u) (h_eps : 0 < volume.real S_eps) (n_r : ℕ)
    (h_exp : (K : ℝ) * cellFalseMatchProb (volume.real S_A) (volume.real S_eps) n_r < 1) :
    ambiguityAreaLowerBound (volume.real S_A) (volume.real S_eps) n_r < ambiguityArea S_u ∧
      logScaleAccuracyRatio (volume.real S_A) (ambiguityArea S_u) <
        logScaleAccuracyUpperBound (volume.real S_A) (volume.real S_eps) n_r := by
  have hK := (isLocalizationPartition_candidateCellCount_eq hP hmeas hcell hA_pos hA_fin hu_pos).2
  rw [← hK] at h_exp
  have h_lb := (ambiguityArea_gt_lowerBound_iff_expected_false_matches_lt_one hA_pos h_eps
    hu_pos n_r).mpr h_exp
  exact ⟨h_lb, logScaleAccuracyRatio_lt_upperBound hA_pos hu_pos n_r h_lb⟩

/-- Zero-noise Dirac-sheaf Theorem 1 (`\label{thm1}`, Eqs. (19)–(20)): connects the ambiguity
set $\mathcal{S}_u$ (`ambiguitySet T Y p_u`, Definition 8), any zero-noise Dirac covering sheaf
$\mathcal{S}_{\epsilon'}(\mathcal{S}_u)$ (`IsCoveringSheaf ... Measure.dirac ε' S_u_cov`,
Definition 9 via `isCoveringSheaf_dirac_self`), and an equal-area measurable partition
`IsLocalizationPartition S_A P` (Definition 11) satisfying $K \cdot p^{n_r} < 1$ to establish
both Eq. (19) and Eq. (20) in terms of `volume.real S_u_cov`. -/
theorem theorem1_ambiguityArea_lowerBound_of_dirac_sheaf
    {α ι : Type*} {T : α → Point2D} {Y : ι → α} {p_u : Point2D}
    {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε'1 : ε' < 1)
    {S_u_cov : Set Point2D} (hmeas_u : MeasurableSet (ambiguitySet T Y p_u))
    (hS_u_cov : IsCoveringSheaf (ambiguitySet T Y p_u) Measure.dirac ε' S_u_cov)
    {S_A S_eps : Set Point2D} {K : ℕ} {P : Fin K → Set Point2D}
    (hP : IsLocalizationPartition S_A P) (hmeas : ∀ i : Fin K, MeasurableSet (P i))
    (hcell : ∀ i : Fin K, volume.real (P i) = ambiguityArea (ambiguitySet T Y p_u))
    (hA_pos : 0 < volume.real S_A) (h_eps : 0 < volume.real S_eps) (n_r : ℕ)
    (h_exp : (K : ℝ) * cellFalseMatchProb (volume.real S_A) (volume.real S_eps) n_r < 1) :
    ambiguityAreaLowerBound (volume.real S_A) (volume.real S_eps) n_r < volume.real S_u_cov ∧
      logScaleAccuracyRatio (volume.real S_A) (volume.real S_u_cov) <
        logScaleAccuracyUpperBound (volume.real S_A) (volume.real S_eps) n_r := by
  have hS_eps := (isEpsilonCoveringSet_def _ _ _ _).mp ((isCoveringSheaf_def _ _ _ _).mp hS_u_cov).1
  have hsub : ambiguitySet T Y p_u ⊆ S_u_cov := fun p hp ↦ by
    by_contra hp_not
    have hcov := hS_eps.2.2 p hp
    have hzero : (Measure.dirac p).real S_u_cov = 0 := by simp [Measure.real, hp_not]
    linarith
  have hbdd : Bornology.IsBounded (ambiguitySet T Y p_u) := hS_eps.1.subset hsub
  have hA_fin : volume S_A ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hA_pos).2.ne
  have hmul := isLocalizationPartition_card_mul_eq_volume hP hmeas hcell hA_fin
  have hu_pos : 0 < ambiguityArea (ambiguitySet T Y p_u) := by
    by_contra hu_le
    have hnn : 0 ≤ ambiguityArea (ambiguitySet T Y p_u) := by
      rw [ambiguityArea_def]
      exact measureReal_nonneg
    have hu_eq : ambiguityArea (ambiguitySet T Y p_u) = 0 := le_antisymm (not_lt.mp hu_le) hnn
    rw [hu_eq, mul_zero] at hmul
    linarith
  have hvol_cov : volume.real S_u_cov = ambiguityArea (ambiguitySet T Y p_u) :=
    (isCoveringSheaf_dirac_self hbdd hmeas_u hε'0 hε'1).2 S_u_cov hS_u_cov
  rw [hvol_cov]
  exact theorem1_ambiguityArea_lowerBound_of_partition hP hmeas hcell hA_pos hA_fin hu_pos h_eps
    n_r h_exp

/-- Counterexample showing Eqs. (19)–(20) fail without Eq. (74) at $n_r = 0$ when
$\mathrm{Vol}(\mathcal{S}_u) = \mathrm{Vol}(\mathcal{S}_A)$. -/
theorem theorem1_unconditional_counterexample_at_zero_reflectivity {S_A S_eps S_u : Set Point2D}
    (hA : 0 < volume.real S_A) (hu : ambiguityArea S_u = volume.real S_A) :
    0 < ambiguityArea S_u ∧
      ambiguityAreaLowerBound (volume.real S_A) (volume.real S_eps) 0 = ambiguityArea S_u ∧
      ¬(ambiguityAreaLowerBound (volume.real S_A) (volume.real S_eps) 0 < ambiguityArea S_u) ∧
      logScaleAccuracyRatio (volume.real S_A) (ambiguityArea S_u) =
        logScaleAccuracyUpperBound (volume.real S_A) (volume.real S_eps) 0 ∧
      ¬(logScaleAccuracyRatio (volume.real S_A) (ambiguityArea S_u) <
        logScaleAccuracyUpperBound (volume.real S_A) (volume.real S_eps) 0) := by
  rw [hu, ambiguityAreaLowerBound_zero, logScaleAccuracyRatio_def, logScaleAccuracyUpperBound_def,
    div_self hA.ne']; simp [hA]

theorem ambiguityAreaLowerBound_strictAnti_n_r {vol_S_A vol_S_eps : ℝ} (hA : 0 < vol_S_A)
    (h_eps : 0 < vol_S_eps) {n₁ n₂ : ℕ} (hn : n₁ < n₂) :
    ambiguityAreaLowerBound vol_S_A vol_S_eps n₂ <
      ambiguityAreaLowerBound vol_S_A vol_S_eps n₁ := by
  rw [ambiguityAreaLowerBound_eq_mul_cellFalseMatchProb hA h_eps n₁,
    ambiguityAreaLowerBound_eq_mul_cellFalseMatchProb hA h_eps n₂, cellFalseMatchProb_def,
    cellFalseMatchProb_def]
  have hp := singlePathFalseMatchProb_mem_Ioo hA h_eps
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hp.1 hp.2 hn) hA

theorem logScaleAccuracyUpperBound_strictMono_n_r {vol_S_A vol_S_eps : ℝ} (hA : 0 < vol_S_A)
    (h_eps : 0 < vol_S_eps) {n₁ n₂ : ℕ} (hn : n₁ < n₂) :
    logScaleAccuracyUpperBound vol_S_A vol_S_eps n₁ <
      logScaleAccuracyUpperBound vol_S_A vol_S_eps n₂ := by
  rw [logScaleAccuracyUpperBound_def, logScaleAccuracyUpperBound_def]
  have h1 : 1 < 1 + vol_S_A / vol_S_eps := by have := div_pos hA h_eps; linarith
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hn) (Real.logb_pos (by norm_num) h1)

theorem logScaleAccuracyUpperBound_strictAnti_vol_eps {vol_S_A V₁ V₂ : ℝ} (hA : 0 < vol_S_A)
    (hV₁ : 0 < V₁) (hV : V₁ < V₂) {n_r : ℕ} (hn : 0 < n_r) :
    logScaleAccuracyUpperBound vol_S_A V₂ n_r < logScaleAccuracyUpperBound vol_S_A V₁ n_r := by
  rw [logScaleAccuracyUpperBound_def, logScaleAccuracyUpperBound_def]
  have hV₂ : 0 < V₂ := lt_trans hV₁ hV
  have h_div : vol_S_A / V₂ < vol_S_A / V₁ := div_lt_div_of_pos_left hA hV₁ hV
  have h_arg : 0 < 1 + vol_S_A / V₂ := by positivity
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb (by norm_num) h_arg (by linarith)) (Nat.cast_pos.mpr hn)

/-- Monotonicity of the log-scale accuracy upper bound Eq. (20) (`main.tex:710-712`) with respect
to the covering-sheaf error tolerance $\epsilon$ (Definition 5, `main.tex:584`): since
$\epsilon_1 \le \epsilon_2$ yields $\mathrm{Vol}(\mathcal{S}_{\epsilon_2}(\mathcal{M}_s)) \le
\mathrm{Vol}(\mathcal{S}_{\epsilon_1}(\mathcal{M}_s))$ (`coveringSheaf_volume_anti`), the
log-scale upper bound $R_a^{\max}$ is non-decreasing in $\epsilon$. -/
theorem logScaleAccuracyUpperBound_mono_coveringSheaf {M_s : Set Point2D}
    {μ : Point2D → Measure Point2D} {ε₁ ε₂ : ℝ} {S₁ S₂ S_A : Set Point2D}
    (hS₁ : IsCoveringSheaf M_s μ ε₁ S₁) (hS₂ : IsCoveringSheaf M_s μ ε₂ S₂)
    (hε : ε₁ ≤ ε₂) (hA : 0 < volume.real S_A) (hS₂_pos : 0 < volume.real S₂) (n_r : ℕ) :
    logScaleAccuracyUpperBound (volume.real S_A) (volume.real S₁) n_r ≤
      logScaleAccuracyUpperBound (volume.real S_A) (volume.real S₂) n_r := by
  have hvol : volume.real S₂ ≤ volume.real S₁ := coveringSheaf_volume_anti hε hS₁ hS₂
  have h_div : volume.real S_A / volume.real S₁ ≤ volume.real S_A / volume.real S₂ :=
    div_le_div_of_nonneg_left hA.le hS₂_pos hvol
  have h_arg₁ : 0 < 1 + volume.real S_A / volume.real S₁ := by positivity
  have h_arg₂ : 0 < 1 + volume.real S_A / volume.real S₂ := by positivity
  rw [logScaleAccuracyUpperBound_def, logScaleAccuracyUpperBound_def]
  exact mul_le_mul_of_nonneg_left
    ((Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) h_arg₁ h_arg₂).mpr (by linarith))
    (Nat.cast_nonneg n_r)

/-- Joint non-vacuity witness for `theorem1_ambiguityArea_lowerBound_of_partition` on
$\mathcal{S}_A = [0,1]^2$, $K = 2$, $n_r = 3$, $\mathcal{S}_\epsilon = [0,1/2]\times[0,1]$. -/
theorem theorem1_partition_nonvacuous :
    let S_A : Set Point2D := {p | pointX p ∈ Set.Icc 0 1 ∧ pointY p ∈ Set.Icc 0 1}
    let P : Fin 2 → Set Point2D := fun i ↦
      if i = 0 then {p | pointX p ∈ Set.Icc 0 (1 / 2) ∧ pointY p ∈ Set.Icc 0 1}
      else {p | pointX p ∈ Set.Ioc (1 / 2) 1 ∧ pointY p ∈ Set.Icc 0 1}
    let S_u : Set Point2D := P 0
    let S_eps : Set Point2D := P 0
    IsLocalizationPartition S_A P ∧ (∀ i : Fin 2, MeasurableSet (P i)) ∧
      (∀ i : Fin 2, volume.real (P i) = ambiguityArea S_u) ∧
      0 < volume.real S_A ∧ volume S_A ≠ ⊤ ∧ 0 < ambiguityArea S_u ∧ 0 < volume.real S_eps ∧
      (2 : ℝ) * cellFalseMatchProb (volume.real S_A) (volume.real S_eps) 3 < 1 ∧
      ambiguityAreaLowerBound (volume.real S_A) (volume.real S_eps) 3 < ambiguityArea S_u ∧
      logScaleAccuracyRatio (volume.real S_A) (ambiguityArea S_u) <
        logScaleAccuracyUpperBound (volume.real S_A) (volume.real S_eps) 3 := by
  intro S_A P S_u S_eps
  have hP0_eq : P 0 = rectBox (Set.Icc 0 (1 / 2)) (Set.Icc 0 1) := by simp [P, rectBox]
  have hP1_eq : P 1 = rectBox (Set.Ioc (1 / 2) 1) (Set.Icc 0 1) := by simp [P, rectBox]
  have hSA_eq : S_A = rectBox (Set.Icc 0 1) (Set.Icc 0 1) := rfl
  have hP : IsLocalizationPartition S_A P := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · exact Set.disjoint_left.mpr fun p h0 h1 ↦ by
          change p ∈ P 0 at h0; change p ∈ P 1 at h1
          rw [hP0_eq] at h0; rw [hP1_eq] at h1; linarith [h0.1.2, h1.1.1]
      · exact Set.disjoint_left.mpr fun p h1 h0 ↦ by
          change p ∈ P 1 at h1; change p ∈ P 0 at h0
          rw [hP1_eq] at h1; rw [hP0_eq] at h0; linarith [h0.1.2, h1.1.1]
    · ext p
      simp only [Set.mem_iUnion, Fin.exists_fin_two, hP0_eq, hP1_eq, hSA_eq, rectBox,
        Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
      refine ⟨?_, ?_⟩
      · rintro (⟨⟨hx0, hx1⟩, hy⟩ | ⟨⟨hx0, hx1⟩, hy⟩) <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
      · rintro ⟨⟨hx0, hx1⟩, hy⟩
        rcases le_or_gt (pointX p) (1 / 2) with hle | hlt
        · exact Or.inl ⟨⟨hx0, hle⟩, hy⟩
        · exact Or.inr ⟨⟨hlt, hx1⟩, hy⟩
  have hmeas : ∀ i : Fin 2, MeasurableSet (P i) := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [hP0_eq]; exact measurableSet_rectBox measurableSet_Icc measurableSet_Icc
    · rw [hP1_eq]; exact measurableSet_rectBox measurableSet_Ioc measurableSet_Icc
  have hP0 : volume.real (P 0) = 1 / 2 := by
    rw [hP0_eq, volume_real_rectBox measurableSet_Icc measurableSet_Icc]
    norm_num [Measure.real, Real.volume_Icc]
  have hP1 : volume.real (P 1) = 1 / 2 := by
    rw [hP1_eq, volume_real_rectBox measurableSet_Ioc measurableSet_Icc]
    norm_num [Measure.real, Real.volume_Ioc, Real.volume_Icc]
  have hcell : ∀ i : Fin 2, volume.real (P i) = ambiguityArea S_u := fun i ↦ by
    fin_cases i <;> simp [S_u, ambiguityArea_def, hP0, hP1]
  have hSA_vol : volume S_A = 1 := by
    rw [hSA_eq, volume_rectBox measurableSet_Icc measurableSet_Icc, Real.volume_Icc]; simp
  have hSA_fin : volume S_A ≠ ⊤ := by rw [hSA_vol]; simp
  have hSA_real : volume.real S_A = 1 := by change (volume S_A).toReal = 1; rw [hSA_vol]; simp
  have h_eps : volume.real S_eps = 1 / 2 := hP0
  have hu_pos : 0 < ambiguityArea S_u := by rw [ambiguityArea_def, hP0]; norm_num
  have h_exp : (2 : ℝ) * cellFalseMatchProb (volume.real S_A) (volume.real S_eps) 3 < 1 := by
    rw [cellFalseMatchProb_def, singlePathFalseMatchProb_def, hSA_real, h_eps]; norm_num
  have h_thm1 := theorem1_ambiguityArea_lowerBound_of_partition hP hmeas hcell
    (by rw [hSA_real]; norm_num) hSA_fin hu_pos (by rw [h_eps]; norm_num) 3 h_exp
  exact ⟨hP, hmeas, hcell, by rw [hSA_real]; norm_num, hSA_fin, hu_pos,
    by rw [h_eps]; norm_num, h_exp, h_thm1.1, h_thm1.2⟩

/-- Normalized Theorem 1 lower bound ratio
$\mathrm{Vol}(\mathcal{S}_A) 2^{-n_r \log_2(1 + x)} / \mathrm{Vol}(\mathcal{S}_A) =
(1 + x)^{-n_r}$ for $x = \mathrm{Vol}(\mathcal{S}_A) / \mathrm{Vol}(\mathcal{S}_\epsilon)$. -/
theorem ambiguityAreaLowerBound_div_eq {vol_S_A vol_S_eps : ℝ} (hA : 0 < vol_S_A)
    (h_eps : 0 < vol_S_eps) (n_r : ℕ) :
    ambiguityAreaLowerBound vol_S_A vol_S_eps n_r / vol_S_A =
      (1 + vol_S_A / vol_S_eps) ^ (-(n_r : ℝ)) := by
  rw [ambiguityAreaLowerBound_def, mul_div_cancel_left₀ _ hA.ne']
  have hpos : 0 < 1 + vol_S_A / vol_S_eps := by positivity
  have h_rpow : (2 : ℝ) ^ (-(n_r : ℝ) * Real.logb 2 (1 + vol_S_A / vol_S_eps)) =
      ((2 : ℝ) ^ Real.logb 2 (1 + vol_S_A / vol_S_eps)) ^ (-(n_r : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  rw [h_rpow, Real.rpow_logb (by norm_num) (by norm_num) hpos]

/-- Comparison between Theorem 1 Eq. (19) and Figure 4 (`lowerbound1.pdf`, `main.tex:714-716`):
for $n_r > 0$, the normalized Theorem 1 lower bound $(1 + x)^{-n_r}$ is strictly decreasing on
$(0, 1]$, whereas Figure 4's plotted curve $(x / (1 + x))^{n_r}$ is strictly increasing on
$(0, 1]$ from $0$ at $x = 0$ to $2^{-n_r}$ at $x = 1$ (equaling $1/4, 1/8, 1/16$ for
$n_r = 2, 3, 4$) and lies strictly below $(1 + x)^{-n_r}$ on $(0, 1)$. -/
theorem fig4_curve_vs_theorem1_lowerBound {n_r : ℕ} (hn : 0 < n_r) :
    StrictAntiOn (fun x : ℝ ↦ (1 + x) ^ (-(n_r : ℝ))) (Set.Ioc 0 1) ∧
      StrictMonoOn (fun x : ℝ ↦ (x / (1 + x)) ^ n_r) (Set.Ioc 0 1) ∧
      ((0 : ℝ) / (1 + 0)) ^ n_r = 0 ∧
      ((1 : ℝ) / (1 + 1)) ^ n_r = (2 : ℝ) ^ (-(n_r : ℝ)) ∧
      (1 + (1 : ℝ)) ^ (-(n_r : ℝ)) = (2 : ℝ) ^ (-(n_r : ℝ)) ∧
      ((1 : ℝ) / (1 + 1)) ^ 2 = (1 / 4 : ℝ) ∧
      ((1 : ℝ) / (1 + 1)) ^ 3 = (1 / 8 : ℝ) ∧
      ((1 : ℝ) / (1 + 1)) ^ 4 = (1 / 16 : ℝ) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, (x / (1 + x)) ^ n_r < (1 + x) ^ (-(n_r : ℝ)) := by
  have hanti : StrictAntiOn (fun x : ℝ ↦ (1 + x) ^ (-(n_r : ℝ))) (Set.Ioc 0 1) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    have h1 : 0 < 1 + x₁ := by linarith [hx₁.1]
    have h2 : 0 < 1 + x₂ := by linarith [hx₂.1]
    rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le, Real.rpow_natCast, Real.rpow_natCast,
      ← inv_pow, ← inv_pow]
    exact pow_lt_pow_left₀ ((inv_lt_inv₀ h2 h1).mpr (by linarith)) (inv_nonneg.mpr h2.le) hn.ne'
  have hmono : StrictMonoOn (fun x : ℝ ↦ (x / (1 + x)) ^ n_r) (Set.Ioc 0 1) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    have h1 : 0 < 1 + x₁ := by linarith [hx₁.1]
    have h2 : 0 < 1 + x₂ := by linarith [hx₂.1]
    have hdiv : x₁ / (1 + x₁) < x₂ / (1 + x₂) := by
      rw [div_lt_div_iff₀ h1 h2]
      linarith
    exact pow_lt_pow_left₀ hdiv (div_nonneg hx₁.1.le h1.le) hn.ne'
  have hzero : ((0 : ℝ) / (1 + 0)) ^ n_r = 0 := by rw [zero_div, zero_pow hn.ne']
  have hone_fig : ((1 : ℝ) / (1 + 1)) ^ n_r = (2 : ℝ) ^ (-(n_r : ℝ)) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast,
      ← inv_pow, one_div]
  have hone_thm : (1 + (1 : ℝ)) ^ (-(n_r : ℝ)) = (2 : ℝ) ^ (-(n_r : ℝ)) := by norm_num
  have hlt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (x / (1 + x)) ^ n_r < (1 + x) ^ (-(n_r : ℝ)) := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← inv_pow, ← one_div]
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hx.2 h1) (div_nonneg hx.1.le h1.le) hn.ne'
  exact ⟨hanti, hmono, hzero, hone_fig, hone_thm, by norm_num, by norm_num, by norm_num, hlt⟩

end Papers.arxiv_2406_00563
