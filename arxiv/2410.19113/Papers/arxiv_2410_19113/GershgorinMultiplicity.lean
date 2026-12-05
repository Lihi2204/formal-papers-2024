module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C Bronski, Vera Mikyoung Hur, Sarah E
   Simpson, "Bounds on unstable spectrum for dispersive Hamiltonian PDEs", arXiv:2410.19113 (v1),
   https://arxiv.org/abs/2410.19113. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import Papers.arxiv_2410_19113.CompactResolventSymmetry

import PaperLib.Analysis.Spectral.CollectivelyCompact
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Gershgorin Cluster Multiplicity, Homotopy Rank Invariance, and Unstable Mode Counts

This module formalizes the spectral-multiplicity and symmetry-reality arguments of Bronski, Hur,
and Simpson (`arXiv:2410.19113v1`), Sections 1, 2 (Theorem 2.1 Parts 2–3), and 4, proved under
standard Lean axioms:

1. **Local finiteness and isolating spectral cycles** (`locallyFinite_generalGershgorinDisk`,
   `isCompact_biUnion_generalGershgorinDisk`, `exists_cycle_generalGershgorinCluster`): under
   `HasCompactDispersion`, any bounded subset of `ℂ` meets only finitely many unified Gershgorin
   disks, every finite disk cluster `S : Finset ℤ` separated from `Sᶜ` forms a compact clopen
   spectral set `spectrum ∩ ⋃ k ∈ S, D_k` uniform along `τ ∈ [0, 1]`, and admits a common isolating
   contour cycle `C`.
2. **Homotopy rank invariance** (`finrank_range_rieszProjection_generalDispersiveHomotopy_eq`,
   `finrank_range_rieszProjection_eq_card_of_centers_disjoint`, Theorem 2.1 Parts 2–3): joint
   operator-norm continuity of `τ ↦ A_τ.rieszProjection C` on `[0, 1]` combined with Kato's
   two-projection equivalence preserves `Module.finrank ℂ (range (A_τ.rieszProjection C)) = #S` for
   every `τ ∈ [0, 1]` whenever the unperturbed centers `{i γ(ξ_k) : k ∈ S}` are distinct from
   outside centers (with an explicit generic-center corollary and single-disk `finrank = 1`
   simple-pole specialization).
3. **Single-disk simple-pole uniqueness (`Theorem 2.1 Part 3`)**: for any isolated disk `D_{k₀}`
   disjoint from all `D_{k'}` (`k' ≠ k₀`), `A_τ` possesses a unique spectral point `z₀ ∈ D_{k₀}`
   (`existsUnique_eigenvalue_in_disjoint_generalGershgorinDisk`), which is an isolated simple
   spectral pole of algebraic multiplicity `1`
   (`isSimpleSpectralPole_in_disjoint_generalGershgorinDisk`).

## Main declarations

* `locallyFinite_generalGershgorinDisk`, `isCompact_biUnion_generalGershgorinDisk`,
  `isClosed_biUnion_generalGershgorinDisk`,
  `exists_cycle_generalGershgorinCluster`, `isSpectralCycle_generalGershgorinCluster`.
* `continuousOn_rieszProjection_generalDispersiveHomotopy`,
  `finrank_range_rieszProjection_generalDispersiveHomotopy_eq`,
  `finrank_range_rieszProjection_zero_eq_card`,
  `finrank_range_rieszProjection_eq_card_of_cluster`,
  `finrank_range_rieszProjection_eq_sum_pointRieszProjection`,
  `existsUnique_eigenvalue_in_disjoint_generalGershgorinDisk`,
  `isSimpleSpectralPole_in_disjoint_generalGershgorinDisk`.

## Source correspondence

* `main.tex`, Section 2, Theorem 2.1 Parts 2–3 (lines 153–193):
  `exists_cycle_generalGershgorinCluster`, `isSpectralCycle_generalGershgorinCluster`,
  `finrank_range_rieszProjection_eq_card_of_cluster`,
  `existsUnique_eigenvalue_in_disjoint_generalGershgorinDisk`,
  `isSimpleSpectralPole_in_disjoint_generalGershgorinDisk`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped BigOperators InnerProduct InnerProductSpace Interval Real

namespace Papers.arxiv_2410_19113

/-! ## Section 1: Local Finiteness and Isolating Contours for Gershgorin Clusters -/

section LocalFinitenessAndContours

variable {T : ℝ} [Fact (0 < T)]

omit [Fact (0 < T)] in
/-- Under `HasCompactDispersion`, the family of unified Gershgorin disks `k ↦ D_k(qNorm)` is
locally finite in `ℂ`: every point has a neighborhood meeting only finitely many disks. -/
theorem locallyFinite_generalGershgorinDisk {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (qNorm : ℝ) :
    LocallyFinite fun k : ℤ ↦ generalGershgorinDisk γ β T μ qNorm k := by
  rw [hasCompactDispersion_iff] at hdisp
  intro z
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one, ?_⟩
  let q := max 0 qNorm
  have hev_rat := hdisp.2.eventually (Metric.ball_mem_nhds 0 (show 0 < (2 * (q + 1))⁻¹ by
    positivity))
  have hev_gam := hdisp.1.eventually_gt_atTop (2 * (|z.im| + 1) + 2)
  rw [eventually_cofinite] at hev_rat hev_gam
  refine (hev_rat.union hev_gam).subset fun k hk ↦ ?_
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨w, hwD, hwB⟩ := hk
  have hrat : |β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|) <
      (2 * (q + 1))⁻¹ := by
    have hlt : dist (|β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|)) 0 <
        (2 * (q + 1))⁻¹ := by
      by_contra hle; exact hnot.1 (by simpa using hle)
    rwa [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
  have hgam : 2 * (|z.im| + 1) + 2 < |γ (floquetWaveNumber T μ k)| := by
    by_contra hle; exact hnot.2 (by simpa using hle)
  have hwz : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hwB
  have hwim : |w.im| < |z.im| + 1 := by
    have him : |w.im - z.im| < 1 := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans_lt hwz
    have htri : |w.im| - |z.im| ≤ |w.im - z.im| := abs_sub_abs_le_abs_sub w.im z.im
    linarith
  have hw_rad : ‖w - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ)‖ ≤
      |β (floquetWaveNumber T μ k)| * qNorm :=
    (mem_generalGershgorinDisk_iff γ β T μ qNorm k w).mp hwD
  have hrad_le : |β (floquetWaveNumber T μ k)| * qNorm ≤
      (1 + |γ (floquetWaveNumber T μ k)|) / 2 := by
    have h1 : |β (floquetWaveNumber T μ k)| * qNorm ≤ |β (floquetWaveNumber T μ k)| * (q + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_max_right 0 qNorm]) (abs_nonneg _)
    have hden : 0 < 1 + |γ (floquetWaveNumber T μ k)| := by positivity
    rw [div_lt_iff₀ hden] at hrat
    have h2 : |β (floquetWaveNumber T μ k)| * (q + 1) <
        ((2 * (q + 1))⁻¹ * (1 + |γ (floquetWaveNumber T μ k)|)) * (q + 1) :=
      mul_lt_mul_of_pos_right hrat (by positivity)
    have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * (q + 1))⁻¹ * (1 + |γ (floquetWaveNumber T μ k)|)) * (q + 1) =
        (1 + |γ (floquetWaveNumber T μ k)|) / 2 := by field_simp [hq1]
    linarith
  have hw_im_lb : |γ (floquetWaveNumber T μ k)| - (|z.im| + 1) ≤
      ‖w - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ)‖ := by
    have him : |w.im - γ (floquetWaveNumber T μ k)| ≤
        ‖w - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ)‖ := by
      simpa [Complex.sub_im, Complex.mul_im] using
        Complex.abs_im_le_norm (w - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ))
    have htri : |γ (floquetWaveNumber T μ k)| - |w.im| ≤
        |w.im - γ (floquetWaveNumber T μ k)| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  linarith

omit [Fact (0 < T)] in
/-- Every compact subset `K ⊆ ℂ` meets only finitely many unified Gershgorin disks under
`HasCompactDispersion`. -/
theorem finite_inter_generalGershgorinDisk_of_isCompact {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (qNorm : ℝ) {K : Set ℂ} (hK : IsCompact K) :
    {k : ℤ | (K ∩ generalGershgorinDisk γ β T μ qNorm k).Nonempty}.Finite := by
  have hfin := (locallyFinite_generalGershgorinDisk hdisp qNorm).finite_nonempty_inter_compact hK
  refine hfin.subset fun k hk ↦ ?_
  simpa [Set.inter_comm] using hk

omit [Fact (0 < T)] in
/-- Any arbitrary union `⋃ k ∈ J, generalGershgorinDisk γ β T μ qNorm k` over `J : Set ℤ` is
closed in `ℂ` under `HasCompactDispersion`. -/
theorem isClosed_biUnion_generalGershgorinDisk {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (qNorm : ℝ) (J : Set ℤ) :
    _root_.IsClosed (⋃ k ∈ J, generalGershgorinDisk γ β T μ qNorm k) := by
  classical
  let f : ℤ → Set ℂ := fun k ↦ if k ∈ J then generalGershgorinDisk γ β T μ qNorm k else ∅
  have hloc : LocallyFinite f :=
    (locallyFinite_generalGershgorinDisk hdisp qNorm).subset fun k ↦ by
      dsimp [f]; split_ifs
      · exact Subset.rfl
      · exact empty_subset _
  have heq : (⋃ k ∈ J, generalGershgorinDisk γ β T μ qNorm k) = ⋃ k : ℤ, f k := by
    ext z; simp only [Set.mem_iUnion, exists_prop, f]
    constructor
    · rintro ⟨k, hk, hzk⟩; refine ⟨k, ?_⟩; rwa [ite_eq_left hk]
    · rintro ⟨k, hk⟩; by_cases hkJ : k ∈ J
      · refine ⟨k, hkJ, ?_⟩; simpa [hkJ] using hk
      · simp [hkJ] at hk
  rw [heq]
  refine hloc.isClosed_iUnion fun k ↦ ?_
  dsimp [f]; split_ifs
  · rw [generalGershgorinDisk_def]; exact Metric.isClosed_closedBall
  · exact isClosed_empty

/-- Any finite union of unified Gershgorin disks is compact. -/
theorem isCompact_biUnion_generalGershgorinDisk (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (S : Finset ℤ) :
    IsCompact (⋃ k ∈ S, generalGershgorinDisk γ β T μ qNorm k) :=
  S.isCompact_biUnion fun k _ ↦ by
    rw [generalGershgorinDisk_def]; exact isCompact_closedBall _ _

omit [Fact (0 < T)] in
/-- For a finite cluster `S : Finset ℤ` disjoint from all complementary disks (`k ∉ S`), the
open neighborhood `U = (⋃ k ∉ S, D_k)ᶜ` contains `⋃ k ∈ S, D_k` and avoids every outside disk. -/
theorem exists_isOpen_superset_generalGershgorinCluster {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (qNorm : ℝ) (S : Finset ℤ)
    (hdisj : ∀ k ∈ S, ∀ k' : ℤ, k' ∉ S →
      Disjoint (generalGershgorinDisk γ β T μ qNorm k)
        (generalGershgorinDisk γ β T μ qNorm k')) :
    ∃ U : Set ℂ, IsOpen U ∧
      (⋃ k ∈ S, generalGershgorinDisk γ β T μ qNorm k) ⊆ U ∧
      Disjoint U (⋃ k ∈ ({k : ℤ | k ∉ S} : Set ℤ), generalGershgorinDisk γ β T μ qNorm k) := by
  refine ⟨(⋃ k ∈ ({k : ℤ | k ∉ S} : Set ℤ), generalGershgorinDisk γ β T μ qNorm k)ᶜ,
    (isClosed_biUnion_generalGershgorinDisk hdisp qNorm {k : ℤ | k ∉ S}).isOpen_compl,
    fun z hz hznot ↦ ?_, disjoint_compl_left⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hz hznot
  obtain ⟨k, hkS, hzk⟩ := hz
  obtain ⟨k', hk'S, hzk'⟩ := hznot
  exact Set.disjoint_left.mp (hdisj k hkS k' hk'S) hzk hzk'

/-- **Isolating contour cycle for a finite Gershgorin cluster**: given `S : Finset ℤ` whose
unified Gershgorin disks (for `qNorm = potentialL1Norm Q`) are disjoint from all complementary
disks (`k' ∉ S`), there exists a single contour cycle `C` avoiding every Gershgorin disk,
null-homologous in `(⋃ k ∉ S, D_k)ᶜ`, winding `1` around every point in `⋃ k ∈ S, D_k`, and `0`
around every point in `⋃ k ∉ S, D_k`. -/
theorem exists_cycle_generalGershgorinCluster {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (S : Finset ℤ)
    (hdisj : ∀ k ∈ S, ∀ k' : ℤ, k' ∉ S →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k')) :
    ∃ C : Cycle,
      Disjoint (Cycle.trace C) (⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k) ∧
      (∀ z ∈ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
        Cycle.windingNumber z C = 1) ∧
      (∀ z ∈ ⋃ k ∈ ({k : ℤ | k ∉ S} : Set ℤ), generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
        Cycle.windingNumber z C = 0) := by
  set qNorm := potentialL1Norm Q
  set K := ⋃ k ∈ S, generalGershgorinDisk γ β T μ qNorm k
  obtain ⟨U, hU_open, hKU, hU_disj⟩ :=
    exists_isOpen_superset_generalGershgorinCluster hdisp qNorm S hdisj
  obtain ⟨C, hCin, hCnull, hCw1⟩ :=
    (isCompact_biUnion_generalGershgorinDisk γ β T μ qNorm S).exists_cycle_windingNumber_eq_one
      hU_open hKU
  refine ⟨C, ?_, hCw1, fun z hz ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro z hztr hziU
    have hzUK : z ∈ U \ K := Cycle.isIn_iff.mp hCin hztr
    obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hziU
    by_cases hk : k ∈ S
    · exact hzUK.2 (Set.mem_biUnion hk hzk)
    · exact Set.disjoint_left.mp hU_disj hzUK.1 (Set.mem_biUnion hk hzk)
  · apply Cycle.isNullHomologous_iff.mp hCnull z
    exact Set.disjoint_right.mp hU_disj hz

/-- Under the hypotheses of `exists_cycle_generalGershgorinCluster`, for every `τ ∈ [0, 1]`, the
isolating cycle `C` is a spectral cycle for `A_τ` isolating
`A_τ.spectrum ∩ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k`. -/
theorem isSpectralCycle_generalGershgorinCluster {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {S : Finset ℤ} {C : Cycle}
    (hCtr : Disjoint (Cycle.trace C)
      (⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k))
    (hw1 : ∀ z ∈ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
      Cycle.windingNumber z C = 1)
    (hw0 : ∀ z ∈ ⋃ k ∈ ({k : ℤ | k ∉ S} : Set ℤ),
        generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
      Cycle.windingNumber z C = 0)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (generalDispersiveHomotopy γ β Q μ τ).IsSpectralCycle
      ((generalDispersiveHomotopy γ β Q μ τ).spectrum ∩
        ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k) C := by
  set A := generalDispersiveHomotopy γ β Q μ τ
  set K := ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k
  set K_out := ⋃ k ∈ ({k : ℤ | k ∉ S} : Set ℤ), generalGershgorinDisk γ β T μ (potentialL1Norm Q) k
  have hA_closed := isClosed_generalDispersiveHomotopy hdisp hQ hτ
  have hspec_closed : _root_.IsClosed A.spectrum := A.isClosed_spectrum
  have hspec_sub : A.spectrum ⊆ ⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k :=
    subset_iUnion_generalGershgorinDisk_spectrum hdisp hQ hτ
  have hK_comp : IsCompact K := isCompact_biUnion_generalGershgorinDisk γ β T μ _ S
  have hKout_closed : _root_.IsClosed K_out :=
    isClosed_biUnion_generalGershgorinDisk hdisp (potentialL1Norm Q) {k : ℤ | k ∉ S}
  have hsdiff_eq : A.spectrum \ (A.spectrum ∩ K) = A.spectrum ∩ K_out := by
    ext z; constructor
    · rintro ⟨hzs, hzK⟩
      refine ⟨hzs, ?_⟩
      obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp (hspec_sub hzs)
      by_cases hk : k ∈ S
      · exact False.elim (hzK ⟨hzs, Set.mem_biUnion hk hzk⟩)
      · exact Set.mem_biUnion hk hzk
    · rintro ⟨hzs, hzout⟩
      refine ⟨hzs, fun ⟨_, hzK⟩ ↦ ?_⟩
      have h1 := hw1 z hzK
      have h0 := hw0 z hzout
      rw [h1] at h0
      exact one_ne_zero h0
  refine
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ (Set.disjoint_left.mp hCtr hz)
      subset_spectrum := inter_subset_left
      isCompact := hK_comp.inter_left hspec_closed
      isClosed_sdiff := hsdiff_eq ▸ hspec_closed.inter hKout_closed
      windingNumber_eq_one := fun z hz ↦ hw1 z hz.2
      windingNumber_eq_zero := fun z hz ↦ by
        rw [hsdiff_eq] at hz
        exact hw0 z hz.2 }

end LocalFinitenessAndContours

/-! ## Section 2: Homotopy Norm Continuity and Rank Invariance of Riesz Projections -/

section HomotopyRankInvariance

variable {T : ℝ} [Fact (0 < T)]

private def cycleLengthVal (C : Cycle) : ℝ :=
  ∑ γ ∈ FreeAbelianGroup.support C,
    |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖

private lemma cycleLengthVal_nonneg (C : Cycle) : 0 ≤ cycleLengthVal C :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)

private lemma norm_two_pi_I_inv' :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- **Norm continuity of `τ ↦ (generalDispersiveHomotopy γ β Q μ τ).rieszProjection C`** on
`[0, 1]` for any cycle `C` disjoint from all unified Gershgorin disks. -/
theorem continuousOn_rieszProjection_generalDispersiveHomotopy
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ} (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {C : Cycle}
    (hCtr : Disjoint (Cycle.trace C)
      (⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k)) :
    ContinuousOn (fun τ : ℝ ↦ (generalDispersiveHomotopy γ β Q μ τ).rieszProjection C)
      (Set.Icc (0 : ℝ) 1) := by
  set R : ℝ → ℂ → CircleL2 T →L[ℂ] CircleL2 T :=
    fun τ z ↦ (generalDispersiveHomotopy γ β Q μ τ).resolvent z
  have hR_cont : ContinuousOn (Function.uncurry R) (Set.Icc (0 : ℝ) 1 ×ˢ Cycle.trace C) :=
    continuousOn_resolvent_generalDispersiveHomotopy hdisp hQ (Cycle.isCompact_trace C) hCtr
  have hcomp_Icc : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hcomp_tr : IsCompact (Cycle.trace C) := Cycle.isCompact_trace C
  have huc : UniformContinuousOn (Function.uncurry R) (Set.Icc (0 : ℝ) 1 ×ˢ Cycle.trace C) :=
    (hcomp_Icc.prod hcomp_tr).uniformContinuousOn_of_continuous hR_cont
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  have hL0 : 0 ≤ cycleLengthVal C := cycleLengthVal_nonneg C
  set B : ℝ := (2 * Real.pi)⁻¹ * (cycleLengthVal C + 1)
  have hB_pos : 0 < B := mul_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos)) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / B) (div_pos hε hB_pos)
  refine ⟨δ, hδ_pos, fun τ hτ hdist ↦ ?_⟩
  rw [dist_eq_norm, LinearPMap.rieszProjection_def, LinearPMap.rieszProjection_def,
    LinearPMap.rieszIntegral_def, LinearPMap.rieszIntegral_def, ← smul_sub]
  have hres_τ : C.IsIn (generalDispersiveHomotopy γ β Q μ τ).resolventSet :=
    Cycle.isIn_iff.mpr fun z hz ↦
      mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ (Set.disjoint_left.mp hCtr hz)
  have hres_τ₀ : C.IsIn (generalDispersiveHomotopy γ β Q μ τ₀).resolventSet :=
    Cycle.isIn_iff.mpr fun z hz ↦
      mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ₀ (Set.disjoint_left.mp hCtr hz)
  have hcont_τ : ContinuousOn (fun s ↦ R τ s) (Cycle.trace C) :=
    (generalDispersiveHomotopy γ β Q μ τ).analyticOnNhd_resolvent.continuousOn.mono
      (Cycle.isIn_iff.mp hres_τ)
  have hcont_τ₀ : ContinuousOn (fun s ↦ R τ₀ s) (Cycle.trace C) :=
    (generalDispersiveHomotopy γ β Q μ τ₀).analyticOnNhd_resolvent.continuousOn.mono
      (Cycle.isIn_iff.mp hres_τ₀)
  have hcongr1 : Cycle.integral (fun s ↦ (1 : ℂ) • R τ s) C = Cycle.integral (fun s ↦ R τ s) C :=
    Cycle.integral_congr fun _ _ ↦ one_smul _ _
  have hcongr2 : Cycle.integral (fun s ↦ (1 : ℂ) • R τ₀ s) C = Cycle.integral (fun s ↦ R τ₀ s) C :=
    Cycle.integral_congr fun _ _ ↦ one_smul _ _
  rw [hcongr1, hcongr2, ← Cycle.integral_sub hcont_τ hcont_τ₀, norm_smul, norm_two_pi_I_inv']
  have hint : ‖Cycle.integral (fun s ↦ R τ s - R τ₀ s) C‖ ≤ cycleLengthVal C * (ε / B) := by
    refine Cycle.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hprod_dist : dist (τ, s) (τ₀, s) < δ := by
      simpa [Prod.dist_eq, dist_self] using hdist
    have hle := (hδ (τ, s) ⟨hτ, hs⟩ (τ₀, s) ⟨hτ₀, hs⟩ hprod_dist).le
    simpa [Function.uncurry, dist_eq_norm] using hle
  calc (2 * Real.pi)⁻¹ * ‖Cycle.integral (fun s ↦ R τ s - R τ₀ s) C‖
      ≤ (2 * Real.pi)⁻¹ * (cycleLengthVal C * (ε / B)) := by gcongr
    _ < (2 * Real.pi)⁻¹ * ((cycleLengthVal C + 1) * (ε / B)) := by
        gcongr; exact lt_add_one _
    _ = ε := by dsimp [B]; field_simp [hB_pos.ne']

/-- **Theorem 2.1 Homotopy Rank Invariance**: along `τ ∈ [0, 1]`, the range dimension of the Riesz
projection `(generalDispersiveHomotopy γ β Q μ τ).rieszProjection C` is constant whenever `C`
is a spectral cycle at every `τ ∈ [0, 1]` and avoids all unified Gershgorin disks. -/
theorem finrank_range_rieszProjection_generalDispersiveHomotopy_eq
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ} (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {C : Cycle}
    (hCtr : Disjoint (Cycle.trace C)
      (⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k))
    (hSC : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ W : Set ℂ,
      (generalDispersiveHomotopy γ β Q μ τ).IsSpectralCycle W C)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    Module.finrank ℂ
        (LinearMap.range
          ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap) =
      Module.finrank ℂ
        (LinearMap.range
          ((generalDispersiveHomotopy γ β Q μ 0).rieszProjection C).toLinearMap) := by
  let P : ℝ → CircleL2 T →L[ℂ] CircleL2 T :=
    fun t ↦ (generalDispersiveHomotopy γ β Q μ t).rieszProjection C
  have hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) 1) :=
    continuousOn_rieszProjection_generalDispersiveHomotopy hdisp hQ hCtr
  have hP_idem : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t * P t = P t := fun t ht ↦ by
    obtain ⟨W, hW⟩ := hSC t ht
    exact LinearPMap.rieszProjection_mul_self hW
  let f : Set.Icc (0 : ℝ) 1 → ℕ :=
    fun t ↦ Module.finrank ℂ (LinearMap.range (P t.1).toLinearMap)
  have hf_loc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hcont_sub : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ P t.1) :=
      continuousOn_iff_continuous_domRestrict.mp hP_cont
    have hM_pos : 0 < ‖(2 : ℂ) • P t₀.1 - 1‖ + 1 := by positivity
    have hev : ∀ᶠ t : Set.Icc (0 : ℝ) 1 in 𝓝 t₀, f t = f t₀ := by
      filter_upwards [(hcont_sub.continuousAt.tendsto).eventually
        (Metric.ball_mem_nhds (P t₀.1) (inv_pos.mpr hM_pos))] with t ht
      have hlt : ‖P t.1 - P t₀.1‖ < (‖(2 : ℂ) • P t₀.1 - 1‖ + 1)⁻¹ := by
        simpa [Metric.mem_ball, dist_eq_norm] using ht
      have hmul : ‖P t.1 - P t₀.1‖ * ‖(2 : ℂ) • P t₀.1 - 1‖ < 1 := by
        calc ‖P t.1 - P t₀.1‖ * ‖(2 : ℂ) • P t₀.1 - 1‖
            ≤ ‖P t.1 - P t₀.1‖ * (‖(2 : ℂ) • P t₀.1 - 1‖ + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          _ < (‖(2 : ℂ) • P t₀.1 - 1‖ + 1)⁻¹ * (‖(2 : ℂ) • P t₀.1 - 1‖ + 1) :=
              mul_lt_mul_of_pos_right hlt hM_pos
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      exact ContinuousLinearMap.finrank_range_eq_of_isIdempotent_norm_sub_lt
        (hP_idem t.1 t.2) (hP_idem t₀.1 t₀.2) hmul
    exact continuousAt_const.congr (EventuallyEq.symm hev)
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  exact Continuous.isConst_of_preconnectedSpace hf_loc (x := ⟨τ, hτ⟩)
    (y := ⟨0, ⟨le_rfl, zero_le_one⟩⟩)

/-- **Exact dimension of a cluster Riesz projection at `τ = 0`**: when `C` avoids all unified
Gershgorin disks and winds `1` on `S`-disks and `0` on complementary disks, `finrank (range P_0)`
equals `#S`. -/
theorem finrank_range_rieszProjection_zero_eq_card
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {S : Finset ℤ} {C : Cycle}
    (hCtr : Disjoint (Cycle.trace C)
      (⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k))
    (hw1 : ∀ z ∈ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
      Cycle.windingNumber z C = 1)
    (hw0 : ∀ z ∈ ⋃ k ∈ ({k : ℤ | k ∉ S} : Set ℤ),
        generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
      Cycle.windingNumber z C = 0) :
    Module.finrank ℂ
        (LinearMap.range ((generalDispersiveHomotopy γ β Q μ 0).rieszProjection C).toLinearMap) =
      S.card := by
  classical
  set A₀ := generalDispersiveHomotopy γ β Q μ 0
  set P₀ := A₀.rieszProjection C
  have hres : C.IsIn A₀.resolventSet :=
    Cycle.isIn_iff.mpr fun z hz ↦
      mem_resolventSet_generalDispersiveHomotopy hdisp hQ ⟨le_rfl, zero_le_one⟩
        (Set.disjoint_left.mp hCtr hz)
  have hP₀_fourier (k : ℤ) : P₀ (fourierBasis (T := T) k) =
      if k ∈ S then fourierBasis (T := T) k else 0 := by
    have heig := generalDispersiveHomotopy_zero_fourierBasis (T := T) γ β Q μ k
    set c_k := generalGershgorinCenter γ T μ k
    have hc_disk : c_k ∈ generalGershgorinDisk γ β T μ (potentialL1Norm Q) k := by
      rw [generalGershgorinDisk_def]
      exact Metric.mem_closedBall_self
        (generalGershgorinRadius_nonneg β T μ (potentialL1Norm_nonneg Q) k)
    have hc_not : c_k ∉ Cycle.trace C := fun hmem ↦
      Set.disjoint_left.mp hCtr hmem (Set.mem_iUnion.mpr ⟨k, hc_disk⟩)
    have hR_apply : ∀ s ∈ Cycle.trace C, A₀.resolvent s (fourierBasis (T := T) k) =
        (s - c_k)⁻¹ • fourierBasis (T := T) k := fun s hs ↦
      LinearPMap.resolvent_apply_of_apply_eq_smul (Cycle.isIn_iff.mp hres hs)
        ⟨fourierBasis (T := T) k,
          fourierBasis_mem_domain_generalDispersiveHomotopy_zero γ β Q μ k⟩ heig
    have hwind : Cycle.integral (fun s ↦ (s - c_k)⁻¹) C =
        (2 * (Real.pi : ℂ) * Complex.I) * Cycle.windingNumber c_k C := by
      have hw := Cycle.windingNumber_eq_integral_of_not_mem_trace C hc_not
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hw]; field_simp [h2pi]
    have hwind_val : Cycle.windingNumber c_k C = if k ∈ S then 1 else 0 := by
      by_cases hk : k ∈ S
      · rw [ite_eq_left hk]
        exact hw1 c_k (Set.mem_biUnion hk hc_disk)
      · rw [ite_eq_right hk]
        exact hw0 c_k (Set.mem_biUnion hk hc_disk)
    have hP₀_apply : P₀ (fourierBasis (T := T) k) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          Cycle.integral (fun s ↦ (s - c_k)⁻¹ • fourierBasis (T := T) k) C := by
      change A₀.rieszProjection C (fourierBasis (T := T) k) = _
      rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_apply hres continuousOn_const]
      congr 1
      refine Cycle.integral_congr fun s hs ↦ ?_
      rw [one_smul, hR_apply s hs]
    rw [hP₀_apply, Cycle.integral_smul_const, hwind, hwind_val, smul_smul]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    by_cases hk : k ∈ S
    · simp only [ite_eq_left hk, mul_one, inv_mul_cancel₀ h2pi, one_smul]
    · simp [hk]
  have hrange_eq : LinearMap.range P₀.toLinearMap =
      Submodule.span ℂ ((fun k : ℤ ↦ fourierBasis (T := T) k) '' (S : Set ℤ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hsum_L2 : HasSum (fun k : ℤ ↦ fourierCoeff u k • fourierBasis (T := T) k) u := by
        have h := (fourierBasis (T := T)).hasSum_repr u
        simpa [fourierBasis_repr] using h
      have hP_sum : HasSum (fun k : ℤ ↦ P₀ (fourierCoeff u k • fourierBasis (T := T) k))
          (P₀ u) :=
        hsum_L2.mapL P₀
      have hP_term (k : ℤ) : P₀ (fourierCoeff u k • fourierBasis (T := T) k) =
          if k ∈ S then fourierCoeff u k • fourierBasis (T := T) k else 0 := by
        rw [map_smul, hP₀_fourier k]
        split_ifs <;> simp
      have hP_fin : HasSum (fun k : ℤ ↦ P₀ (fourierCoeff u k • fourierBasis (T := T) k))
          (∑ k ∈ S, fourierCoeff u k • fourierBasis (T := T) k) := by
        have hsum_s : HasSum (fun k : S ↦ fourierCoeff u k.1 • fourierBasis (T := T) k.1)
            (∑ k ∈ S, fourierCoeff u k • fourierBasis (T := T) k) := by
          convert (hasSum_fintype (fun k : S ↦ fourierCoeff u k.1 • fourierBasis (T := T) k.1))
            using 1
          exact (Finset.sum_attach S (fun k ↦ fourierCoeff u k • fourierBasis (T := T) k)).symm
        have hinj : Function.Injective (Subtype.val : S → ℤ) := Subtype.coe_injective
        refine (hinj.hasSum_iff (a := ∑ k ∈ S, fourierCoeff u k • fourierBasis (T := T) k)
          (f := fun k : ℤ ↦ P₀ (fourierCoeff u k • fourierBasis (T := T) k))
          (fun k hk ↦ by
            have hkS : k ∉ S := fun hkS ↦ hk ⟨⟨k, hkS⟩, rfl⟩
            rw [hP_term k, ite_eq_right hkS])).mp ?_
        refine hsum_s.congr_fun fun ⟨k, hk⟩ ↦ ?_
        dsimp only [Function.comp_def]
        rw [hP_term k, ite_eq_left hk]
      have hPu_eq : P₀ u = ∑ k ∈ S, fourierCoeff u k • fourierBasis (T := T) k :=
        hP_sum.unique hP_fin
      change P₀ u ∈ Submodule.span ℂ ((fun k : ℤ ↦ fourierBasis (T := T) k) '' (S : Set ℤ))
      rw [hPu_eq]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      refine ⟨fourierBasis (T := T) k, ?_⟩
      change P₀ (fourierBasis (T := T) k) = fourierBasis (T := T) k
      rw [hP₀_fourier k]
      exact ite_eq_left hk
  rw [hrange_eq]
  have hli : LinearIndependent ℂ (fun k : S ↦ fourierBasis (T := T) k.1) :=
    (fourierBasis (T := T)).orthonormal.linearIndependent.comp _ Subtype.coe_injective
  have himg : (fun k : ℤ ↦ fourierBasis (T := T) k) '' (S : Set ℤ) =
      Set.range (fun k : S ↦ fourierBasis (T := T) k.1) := by
    ext x; simp
  rw [himg, finrank_span_eq_card hli, Fintype.card_coe]

/-- **Theorem 2.1 Parts 2–3 (Cluster Multiplicity Theorem)**: for any finite cluster `S : Finset ℤ`
whose unified Gershgorin disks (at `qNorm = potentialL1Norm Q`) are disjoint from all complementary
disks (`k' ∉ S`), and for any isolating cycle `C` avoiding all disks and winding `1` on `S`-disks
and `0` on complementary disks, the total algebraic multiplicity
`Module.finrank ℂ (range ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C))` equals
`#S` for every `τ ∈ [0, 1]`. -/
theorem finrank_range_rieszProjection_eq_card_of_cluster
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {S : Finset ℤ} {C : Cycle}
    (hCtr : Disjoint (Cycle.trace C)
      (⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k))
    (hw1 : ∀ z ∈ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
      Cycle.windingNumber z C = 1)
    (hw0 : ∀ z ∈ ⋃ k ∈ ({k : ℤ | k ∉ S} : Set ℤ),
        generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
      Cycle.windingNumber z C = 0)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    Module.finrank ℂ
        (LinearMap.range
          ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap) =
      S.card := by
  have hSC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ W : Set ℂ,
      (generalDispersiveHomotopy γ β Q μ t).IsSpectralCycle W C := fun t ht ↦
    ⟨_, isSpectralCycle_generalGershgorinCluster hdisp hQ hCtr hw1 hw0 ht⟩
  rw [finrank_range_rieszProjection_generalDispersiveHomotopy_eq hdisp hQ hCtr hSC τ hτ]
  exact finrank_range_rieszProjection_zero_eq_card hdisp hQ hCtr hw1 hw0

/-- **Finite-rank spectral decomposition of `A_τ.rieszProjection C`**: for a spectral cycle `C`
isolating `W ⊆ A_τ.spectrum` where `P = A_τ.rieszProjection C` has finite rank, `W` is finite,
every `z ∈ W` is an isolated spectral point of `A_τ` with positive point Riesz projection rank,
and `finrank (range P) = ∑ z ∈ Λ, finrank (range (A_τ.pointRieszProjection z))`. -/
theorem finrank_range_rieszProjection_eq_sum_pointRieszProjection
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {W : Set ℂ} {C : Cycle}
    (hC : (generalDispersiveHomotopy γ β Q μ τ).IsSpectralCycle W C)
    (hfd : FiniteDimensional ℂ
      (LinearMap.range
        ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap)) :
    W.Finite ∧
      (∀ z ∈ W, (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint z ∧
        0 < Module.finrank ℂ
          (LinearMap.range
            ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection z).toLinearMap)) ∧
      ∃ Λ : Finset ℂ, (Λ : Set ℂ) = W ∧
        Module.finrank ℂ
            (LinearMap.range
              ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap) =
          ∑ z ∈ Λ, Module.finrank ℂ
            (LinearMap.range
              ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection z).toLinearMap) := by
  classical
  let _ := hdisp; let _ := hQ; let _ := hτ
  set A := generalDispersiveHomotopy γ β Q μ τ
  set P := A.rieszProjection C
  set M := LinearMap.range P.toLinearMap
  let A_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
  have hspec_AM : _root_.spectrum ℂ A_M = W := LinearPMap.spectrum_spectralPartOnRange hC
  have hW_fin : W.Finite := by
    have hfin : (_root_.spectrum ℂ A_M.toLinearMap).Finite :=
      Module.End.finite_spectrum A_M.toLinearMap
    rw [← ContinuousLinearMap.spectrum_eq, hspec_AM] at hfin
    exact hfin
  obtain ⟨r, hr, hU, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := hW_fin.toFinset) (U := fun _ ↦ (A.spectrum \ W)ᶜ)
    (fun z hz ↦ hC.isClosed_sdiff.isOpen_compl.mem_nhds fun h ↦ h.2 (hW_fin.mem_toFinset.mp hz))
  have hW_iso : ∀ z ∈ W, A.IsIsolatedSpectralPoint z := fun z hz ↦ by
    refine LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwb, hws⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_contra hne
      have hwW : w ∈ W := by
        by_contra hnot
        exact (hU z (hW_fin.mem_toFinset.mpr hz) (Metric.ball_subset_closedBall hwb)) ⟨hws, hnot⟩
      have hlt := hsep w (hW_fin.mem_toFinset.mpr hwW) z (hW_fin.mem_toFinset.mpr hz) hne
      have hlt' : dist w z < r := hwb
      linarith [hr]
    · subst h; exact ⟨Metric.mem_ball_self hr, hC.subset_spectrum hz⟩
  have hpt_pos : ∀ z ∈ W, 0 < Module.finrank ℂ
      (LinearMap.range (A.pointRieszProjection z).toLinearMap) := fun z hz ↦ by
    obtain ⟨C_z, hC_z⟩ := (hW_iso z hz).exists_isSpectralCycle
    have hne : A.rieszProjection C_z ≠ 0 :=
      LinearPMap.rieszProjection_ne_zero_of_nonempty hC_z ⟨z, rfl⟩
    rw [LinearPMap.pointRieszProjection_eq_rieszProjection (hW_iso z hz) hC_z]
    have hle : (LinearMap.range (A.rieszProjection C_z).toLinearMap) ≤ M := by
      rintro x ⟨u, rfl⟩
      have hmul : P * A.rieszProjection C_z = A.rieszProjection C_z := by
        have hW_sub : W = {z} ∪ (W \ {z}) := by
          ext w; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
          refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
          · by_cases h : w = z
            · exact Or.inl h
            · exact Or.inr ⟨hw, h⟩
          · rcases h with rfl | hw
            · exact hz
            · exact hw.1
        have hdisj_Wz : Disjoint ({z} : Set ℂ) (W \ {z}) :=
          Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl
        have hcomp : IsCompact (W \ {z}) := (hW_fin.subset Set.sdiff_subset).isCompact
        have hsdiff_Wz : _root_.IsClosed (A.spectrum \ (W \ {z})) := by
          have heq : A.spectrum \ (W \ {z}) = (A.spectrum \ W) ∪ {z} := by
            ext w; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hws, hnot⟩
              by_cases hwz : w = z
              · exact Or.inr hwz
              · exact Or.inl ⟨hws, fun hwW ↦ hnot ⟨hwW, hwz⟩⟩
            · rintro (⟨hws, hwW⟩ | rfl)
              · exact ⟨hws, fun h ↦ hwW h.1⟩
              · exact ⟨hC.subset_spectrum hz, fun h ↦ h.2 rfl⟩
          rw [heq]; exact hC.isClosed_sdiff.union isClosed_singleton
        obtain ⟨U₁', U₂', hU₁'o, hU₂'o, hWU₁', hsU₂', hU'disj⟩ :=
          SeparatedNhds.of_isCompact_isClosed hcomp hsdiff_Wz
            (Set.disjoint_left.mpr fun w hw1 hw2 ↦ hw2.2 hw1)
        let G_rem := U₁' \ (A.spectrum \ (W \ {z}))
        have hG_rem : IsOpen G_rem := hU₁'o.sdiff hsdiff_Wz
        have hWG_rem : W \ {z} ⊆ G_rem := fun w hw ↦ ⟨hWU₁' hw, fun h ↦ h.2 hw⟩
        obtain ⟨C_rem, hC_rem_in, hC_rem_null, hC_rem_w1⟩ :=
          hcomp.exists_cycle_windingNumber_eq_one hG_rem hWG_rem
        have hsc_rem : A.IsSpectralCycle (W \ {z}) C_rem :=
          { isIn_resolventSet := Cycle.isIn_iff.mpr fun w hw ↦ by
              have hw' := Cycle.isIn_iff.mp hC_rem_in hw
              exact not_not.mp ((LinearPMap.mem_spectrum_iff A w).not.mp fun hAs ↦
                hw'.1.2 ⟨hAs, hw'.2⟩)
            subset_spectrum := Set.sdiff_subset.trans hC.subset_spectrum
            isCompact := hcomp
            isClosed_sdiff := hsdiff_Wz
            windingNumber_eq_one := hC_rem_w1
            windingNumber_eq_zero := fun w hw ↦
              Cycle.isNullHomologous_iff.mp hC_rem_null w fun h ↦ h.2 hw }
        have hP_add : P = A.rieszProjection C_z + A.rieszProjection C_rem :=
          LinearPMap.rieszProjection_union (hW_sub ▸ hC) hC_z hsc_rem hdisj_Wz
        have hmul0 : A.rieszProjection C_rem * A.rieszProjection C_z = 0 :=
          LinearPMap.rieszProjection_mul_eq_zero hsc_rem hC_z hdisj_Wz.symm
        rw [hP_add, add_mul, LinearPMap.rieszProjection_mul_self hC_z, hmul0, add_zero]
      exact ⟨A.rieszProjection C_z u, DFunLike.congr_fun hmul u⟩
    have : FiniteDimensional ℂ (LinearMap.range (A.rieszProjection C_z).toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    refine Module.finrank_pos_iff.mpr ?_
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    apply hne; ext x
    have hx : (⟨A.rieszProjection C_z x, ⟨x, rfl⟩⟩ :
        LinearMap.range (A.rieszProjection C_z).toLinearMap) = 0 :=
      Subsingleton.elim _ _
    have hx0 : A.rieszProjection C_z x = 0 := congrArg Subtype.val hx
    rw [hx0]; rfl
  refine ⟨hW_fin, fun z hz ↦ ⟨hW_iso z hz, hpt_pos z hz⟩, hW_fin.toFinset,
    hW_fin.coe_toFinset, ?_⟩
  let P_pt : ℂ → CircleL2 T →L[ℂ] CircleL2 T := fun z ↦ A.pointRieszProjection z
  have hsum_P : ∀ S : Finset ℂ, S ⊆ hW_fin.toFinset →
      ∃ C_S : Cycle, A.IsSpectralCycle (S : Set ℂ) C_S ∧
        A.rieszProjection C_S = ∑ z ∈ S, P_pt z := fun S hSW ↦ by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simpa using LinearPMap.isSpectralCycle_empty_zero A, by simp⟩
    | @insert z S hzS ih =>
      obtain ⟨C_S, hC_S, hP_S⟩ := ih (Finset.Subset.trans (Finset.subset_insert z S) hSW)
      have hzW : z ∈ W := hW_fin.mem_toFinset.mp (hSW (Finset.mem_insert_self z S))
      obtain ⟨C_z, hC_z⟩ := (hW_iso z hzW).exists_isSpectralCycle
      refine ⟨C_z + C_S, by simpa using hC_z.add hC_S (Set.disjoint_singleton_left.mpr hzS), ?_⟩
      dsimp only [P_pt] at hP_S ⊢
      rw [LinearPMap.rieszProjection_add_cycle, hP_S, Finset.sum_insert hzS,
        LinearPMap.pointRieszProjection_eq_rieszProjection (hW_iso z hzW) hC_z]
  obtain ⟨C_W, hC_W, hP_W⟩ := hsum_P hW_fin.toFinset Finset.Subset.rfl
  have hC_W' : A.IsSpectralCycle W C_W := by simpa [hW_fin.coe_toFinset] using hC_W
  have hP_eq : P = ∑ z ∈ hW_fin.toFinset, P_pt z :=
    (LinearPMap.rieszProjection_eq_of_isSpectralCycle hC hC_W').trans hP_W
  have hidem : ∀ z ∈ hW_fin.toFinset, IsIdempotentElem (P_pt z) := fun z hz ↦
    LinearPMap.pointRieszProjection_mul_self (hW_iso z (hW_fin.mem_toFinset.mp hz))
  have horth : ∀ z ∈ hW_fin.toFinset, ∀ w ∈ hW_fin.toFinset, z ≠ w → P_pt z * P_pt w = 0 :=
    fun z hz w hw hne ↦ by
      have hzW := hW_fin.mem_toFinset.mp hz
      have hwW := hW_fin.mem_toFinset.mp hw
      obtain ⟨C_z, hC_z⟩ := (hW_iso z hzW).exists_isSpectralCycle
      obtain ⟨C_w, hC_w⟩ := (hW_iso w hwW).exists_isSpectralCycle
      dsimp only [P_pt]
      rw [LinearPMap.pointRieszProjection_eq_rieszProjection (hW_iso z hzW) hC_z,
        LinearPMap.pointRieszProjection_eq_rieszProjection (hW_iso w hwW) hC_w]
      exact LinearPMap.rieszProjection_mul_eq_zero hC_z hC_w (Set.disjoint_singleton.mpr hne)
  suffices ∀ S : Finset ℂ, S ⊆ hW_fin.toFinset →
      IsIdempotentElem (∑ z ∈ S, P_pt z) ∧
      (LinearMap.range (∑ z ∈ S, P_pt z).toLinearMap ≤ M) ∧
      Module.finrank ℂ (LinearMap.range (∑ z ∈ S, P_pt z).toLinearMap) =
        ∑ z ∈ S, Module.finrank ℂ (LinearMap.range (P_pt z).toLinearMap) by
    have hres := (this hW_fin.toFinset Finset.Subset.rfl).2.2
    rw [← hP_eq] at hres
    exact hres
  intro S hSW
  induction S using Finset.induction_on with
  | empty =>
    have hbot : LinearMap.range (∑ z ∈ (∅ : Finset ℂ), P_pt z).toLinearMap = ⊥ := by simp
    exact ⟨by simp [IsIdempotentElem], hbot ▸ bot_le, by rw [hbot]; simp⟩
  | @insert z S hzS ih =>
    obtain ⟨hS_idem, hS_le, hS_fin⟩ := ih (Finset.Subset.trans (Finset.subset_insert z S) hSW)
    have hzW := hSW (Finset.mem_insert_self z S)
    set Q₁ : CircleL2 T →L[ℂ] CircleL2 T := P_pt z
    set Q₂ : CircleL2 T →L[ℂ] CircleL2 T := ∑ w ∈ S, P_pt w
    have h12 : Q₁ * Q₂ = 0 := by
      simp only [Q₁, Q₂, Finset.mul_sum]
      exact Finset.sum_eq_zero fun w hw ↦
        horth z hzW w (hSW (Finset.mem_insert_of_mem hw)) (fun h ↦ hzS (h ▸ hw))
    have h21 : Q₂ * Q₁ = 0 := by
      simp only [Q₁, Q₂, Finset.sum_mul]
      exact Finset.sum_eq_zero fun w hw ↦
        horth w (hSW (Finset.mem_insert_of_mem hw)) z hzW (fun h ↦ hzS (h.symm ▸ hw))
    have h11 : Q₁ * Q₁ = Q₁ := (hidem z hzW).eq
    have hsum_idem : IsIdempotentElem (Q₁ + Q₂) := by
      rw [IsIdempotentElem, add_mul, mul_add, mul_add, h11, h12, h21, hS_idem.eq]; simp
    have hrange_eq : LinearMap.range (Q₁ + Q₂).toLinearMap =
        LinearMap.range Q₁.toLinearMap ⊔ LinearMap.range Q₂.toLinearMap := by
      refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)
        (sup_le ?_ ?_)
      · rintro _ ⟨x, rfl⟩; refine ⟨Q₁ x, ?_⟩
        change Q₁ (Q₁ x) + Q₂ (Q₁ x) = Q₁ x
        rw [← mul_apply_eq_comp, h11, ← mul_apply_eq_comp, h21, zero_apply, add_zero]
      · rintro _ ⟨x, rfl⟩; refine ⟨Q₂ x, ?_⟩
        change Q₁ (Q₂ x) + Q₂ (Q₂ x) = Q₂ x
        rw [← mul_apply_eq_comp, h12, zero_apply, zero_add, ← mul_apply_eq_comp, hS_idem.eq]
    have hdisj : Disjoint (LinearMap.range Q₁.toLinearMap) (LinearMap.range Q₂.toLinearMap) := by
      rw [Submodule.disjoint_def]
      rintro x ⟨u, rfl⟩ ⟨v, hv⟩
      have hQ1v : Q₁ (Q₂ v) = 0 := by rw [← mul_apply_eq_comp, h12, zero_apply]
      have hQ1u : Q₁ (Q₁ u) = Q₁ u := by rw [← mul_apply_eq_comp, h11]
      have heq : Q₁ (Q₁ u) = Q₁ (Q₂ v) := congrArg Q₁ hv.symm
      rwa [hQ1u, hQ1v] at heq
    have hQ1_le : LinearMap.range Q₁.toLinearMap ≤ M := by
      rintro x ⟨u, rfl⟩
      have hPQ₁ : P * Q₁ = Q₁ := by
        rw [hP_eq, Finset.sum_mul, Finset.sum_eq_single z]
        · exact h11
        · intro w hw hne; exact horth w hw z hzW hne
        · intro hnot; exact False.elim (hnot hzW)
      exact ⟨Q₁ u, by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hPQ₁ u⟩
    have hsum_le : LinearMap.range (Q₁ + Q₂).toLinearMap ≤ M :=
      hrange_eq ▸ sup_le hQ1_le hS_le
    have : FiniteDimensional ℂ (LinearMap.range Q₁.toLinearMap) :=
      Submodule.finiteDimensional_of_le hQ1_le
    have : FiniteDimensional ℂ (LinearMap.range Q₂.toLinearMap) :=
      Submodule.finiteDimensional_of_le hS_le
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range Q₁.toLinearMap) (LinearMap.range Q₂.toLinearMap)
    rw [hdisj.eq_bot, finrank_bot, add_zero, ← hrange_eq] at hdim
    have hsum_eq : (∑ w ∈ insert z S, P_pt w) = Q₁ + Q₂ := Finset.sum_insert hzS
    rw [hsum_eq]
    refine ⟨hsum_idem, hsum_le, ?_⟩
    rw [Finset.sum_insert hzS, ← hS_fin, hdim]

/-- **Single disjoint Gershgorin disk contains a unique eigenvalue (of rank `1`)**: if disk `k₀`
is disjoint from every other disk `k' ≠ k₀`, then for every `τ ∈ [0, 1]`, `A_τ` has a unique
spectral point `z₀ ∈ D_{k₀}`. -/
theorem existsUnique_eigenvalue_in_disjoint_generalGershgorinDisk
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {k₀ : ℤ}
    (hdisj : ∀ k' : ℤ, k' ≠ k₀ →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k'))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∃! z₀ : ℂ, z₀ ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum ∩
      generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀ := by
  classical
  set A := generalDispersiveHomotopy γ β Q μ τ
  obtain ⟨C, hCtr, hw1, hw0⟩ := exists_cycle_generalGershgorinCluster hdisp {k₀}
    fun k hk k' hk' ↦ by
      rw [Finset.mem_singleton] at hk hk'
      subst hk; exact hdisj k' hk'
  have hW_eq : A.spectrum ∩ ⋃ k ∈ ({k₀} : Finset ℤ),
        generalGershgorinDisk γ β T μ (potentialL1Norm Q) k =
      A.spectrum ∩ generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀ := by
    simp
  have hC := isSpectralCycle_generalGershgorinCluster hdisp hQ hCtr hw1 hw0 hτ
  rw [hW_eq] at hC
  have hrank : Module.finrank ℂ (LinearMap.range (A.rieszProjection C).toLinearMap) = 1 := by
    simpa using finrank_range_rieszProjection_eq_card_of_cluster hdisp hQ hCtr hw1 hw0 hτ
  have hfd : FiniteDimensional ℂ (LinearMap.range (A.rieszProjection C).toLinearMap) :=
    Module.finite_of_finrank_pos (hrank ▸ zero_lt_one)
  obtain ⟨-, hpos, Λ, hΛ_eq, hsum⟩ :=
    finrank_range_rieszProjection_eq_sum_pointRieszProjection hdisp hQ hτ hC hfd
  have hΛ_ne : Λ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    rw [hrank] at hsum; exact one_ne_zero hsum
  obtain ⟨z₀, hz₀⟩ := hΛ_ne
  have hΛ_card : Λ.card = 1 := by
    have h1 : ∑ _ ∈ Λ, 1 ≤ ∑ z ∈ Λ, Module.finrank ℂ
        (LinearMap.range (A.pointRieszProjection z).toLinearMap) :=
      Finset.sum_le_sum fun z hz ↦ hpos z (hΛ_eq ▸ hz) |>.2
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← hsum, hrank] at h1
    exact le_antisymm h1 (Finset.card_pos.mpr ⟨z₀, hz₀⟩)
  obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hΛ_card
  refine ⟨w₀, hΛ_eq ▸ hw₀ ▸ Finset.mem_singleton_self w₀, fun z hz ↦ ?_⟩
  have hzΛ : z ∈ Λ := by rw [← Finset.mem_coe, hΛ_eq]; exact hz
  rw [hw₀, Finset.mem_singleton] at hzΛ
  exact hzΛ

/-- For a single disjoint Gershgorin disk `D_{k₀}`, its unique eigenvalue `z₀` is an isolated
simple spectral pole of `A_τ` with `finrank (range (A_τ.pointRieszProjection z₀)) = 1`. -/
theorem isSimpleSpectralPole_in_disjoint_generalGershgorinDisk
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {k₀ : ℤ}
    (hdisj : ∀ k' : ℤ, k' ≠ k₀ →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k'))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum ∩
      generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀) :
    (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint z₀ ∧
      (generalDispersiveHomotopy γ β Q μ τ).IsSimpleSpectralPole z₀ ∧
      Module.finrank ℂ
        (LinearMap.range
          ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection z₀).toLinearMap) = 1 := by
  classical
  set A := generalDispersiveHomotopy γ β Q μ τ
  obtain ⟨z₁, hz₁, huniq⟩ :=
    existsUnique_eigenvalue_in_disjoint_generalGershgorinDisk hdisp hQ hdisj hτ
  have hzz : z₀ = z₁ := huniq z₀ hz₀
  subst hzz
  obtain ⟨C, hCtr, hw1, hw0⟩ := exists_cycle_generalGershgorinCluster hdisp {k₀}
    fun k hk k' hk' ↦ by
      rw [Finset.mem_singleton] at hk hk'
      subst hk; exact hdisj k' hk'
  have hW_eq : A.spectrum ∩ ⋃ k ∈ ({k₀} : Finset ℤ),
        generalGershgorinDisk γ β T μ (potentialL1Norm Q) k =
      A.spectrum ∩ generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀ := by
    simp
  have hC_base := isSpectralCycle_generalGershgorinCluster hdisp hQ hCtr hw1 hw0 hτ
  have hW_sing : A.spectrum ∩ generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀ = {z₀} := by
    ext w; exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hz₀⟩
  have hC : A.IsSpectralCycle {z₀} C := (hW_eq.trans hW_sing) ▸ hC_base
  have hrank : Module.finrank ℂ (LinearMap.range (A.rieszProjection C).toLinearMap) = 1 := by
    simpa using finrank_range_rieszProjection_eq_card_of_cluster hdisp hQ hCtr hw1 hw0 hτ
  have hfd : FiniteDimensional ℂ (LinearMap.range (A.rieszProjection C).toLinearMap) :=
    Module.finite_of_finrank_pos (hrank ▸ zero_lt_one)
  obtain ⟨-, hpos, Λ, hΛ_eq, hsum⟩ :=
    finrank_range_rieszProjection_eq_sum_pointRieszProjection hdisp hQ hτ hC hfd
  have hΛ_sing : Λ = {z₀} := Finset.coe_injective (by simpa using hΛ_eq)
  rw [hΛ_sing, Finset.sum_singleton] at hsum
  have hiso := (hpos z₀ (Set.mem_singleton z₀)).1
  have hpt_rank : Module.finrank ℂ
      (LinearMap.range (A.pointRieszProjection z₀).toLinearMap) = 1 := by
    linarith
  have hsimple : A.IsSimpleSpectralPole z₀ := by
    let P := A.rieszProjection C
    let M := LinearMap.range P.toLinearMap
    let A_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
    have hdim_M : Module.finrank ℂ M = 1 := hrank
    have hsp_M : _root_.spectrum ℂ A_M = {z₀} := LinearPMap.spectrum_spectralPartOnRange hC
    have : Module.Finite ℂ M := hfd
    have : Nontrivial M := Module.nontrivial_of_finrank_pos (hdim_M ▸ zero_lt_one)
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hspan : Submodule.span ℂ ({v} : Set M) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hdim_M])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : A_M v ∈ _)
    have hAM_eq : LinearPMap.spectralPartOnRange hC = c • (1 : M →L[ℂ] M) := by
      ext1 x
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
      change A_M (a • v) = (c • (1 : M →L[ℂ] M)) (a • v)
      rw [map_smul, ← hc, smul_apply, one_apply_eq_self, smul_comm]
    have hc_spec : _root_.spectrum ℂ A_M = {c} := by
      ext w
      change w ∈ _root_.spectrum ℂ (LinearPMap.spectralPartOnRange hC) ↔ _
      rw [hAM_eq, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul,
        Set.mem_singleton_iff]
      refine ⟨fun hnot ↦ by_contra fun hne ↦ hnot ⟨⟨(w - c) • 1, (w - c)⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul, one_smul],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul, one_smul]⟩,
        rfl⟩, fun h ⟨u, hu⟩ ↦ hv ?_⟩
      subst h; rw [sub_self, zero_smul] at hu
      simpa [mul_apply_eq_comp, hu] using
        (congrArg (fun f : M →L[ℂ] M ↦ f v) u.inv_mul).symm
    have hcz : c = z₀ := Set.singleton_eq_singleton_iff.mp (hc_spec.symm.trans hsp_M)
    exact (LinearPMap.isSimpleSpectralPole_iff_spectralPartOnRange_eq_smul hiso hC).mpr
      (hcz ▸ hAM_eq)
  exact ⟨hiso, hsimple, hpt_rank⟩

end HomotopyRankInvariance

end Papers.arxiv_2410_19113
