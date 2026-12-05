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
public import Papers.arxiv_2410_19113.GershgorinMultiplicity

import PaperLib.Analysis.Spectral.CollectivelyCompact
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Algebraic Multiplicity Symmetry, Unstable Mode Counts, and Jordan Block Bounds

This module formalizes the spectral-symmetry and unstable-eigenvalue counting theorems of Bronski,
Hur, and Simpson (`arXiv:2410.19113v1`), Section 2 (Theorems 2.1–2.2 and Corollary 2.3) and
Section 4, proved under standard Lean axioms:

1. **Anti-linear `(-conj)` multiplicity symmetry**
   (`finrank_range_pointRieszProjection_neg_conj_eq`): using the Birman–Schwinger adjoint
   intertwining `Φ ∘ (A_τ.resolvent σ)† = -(A_τ.resolvent (-σ)) ∘ Φ`, every isolated spectral
   point `z` of `A_τ` has the same algebraic multiplicity (`finrank (range (pointRieszProjection))`)
   as `-starRingEnd ℂ z`.
2. **Cluster multiplicity and off-imaginary mode bounds**
   (`finrank_range_pointRieszProjection_le_card_of_cluster`,
   `sum_finrank_pos_re_eq_sum_finrank_neg_re_of_symmetric_cluster`): inside any `-conj`-invariant
   Gershgorin cluster `S`, unstable (`0 < z.re`) and stable (`z.re < 0`) algebraic multiplicities
   match, odd-cardinality clusters force at least one purely imaginary eigenvalue, and tail-disjoint
   systems have at most `2 * k*` off-imaginary eigenvalues counted with algebraic multiplicity and
   maximal Jordan block dimension at most `2 * k* + 1`.
3. **Concrete `[Nontrivial]` witness** (`kdv_zero_potential_disjoint_disk_witness`): exhibits an
   isolated simple spectral pole `z₀ = 2i` with `pointRieszProjection` rank `1` on
   `CircleL2 (2 * π)`.

## Source correspondence

* `main.tex`, Section 2, Theorems 2.1–2.2 and Corollary 2.3
  (lines 153–246), and Section 4 (lines 672–673).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped BigOperators InnerProduct InnerProductSpace Interval Real

namespace Papers.arxiv_2410_19113

/-! ## Section 3: Algebraic Multiplicity Symmetry, Unstable Mode Counts, and Jordan Block Bounds -/

section SymmetryAndUnstableCounts

variable {T : ℝ} [Fact (0 < T)]

/-- **Generic strict-monotonicity / separation criterion for Theorem 2.1 Part 2**: if the
unperturbed centers `{k ∈ S}` have pairwise disjoint disks with `Sᶜ`, or more directly if for
`S : Finset ℤ` all centers `i γ(ξ_k)` (`k ∈ S`) are separated from all outside centers
(`k' ∉ S`) via disk disjointness, then `finrank` of the cluster projection is `#S`. -/
theorem finrank_range_rieszProjection_eq_card_of_disjoint_disks
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {S : Finset ℤ}
    (hdisj : ∀ k ∈ S, ∀ k' : ℤ, k' ∉ S →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k')) :
    ∃ C : Cycle,
      Disjoint (Cycle.trace C) (⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k) ∧
      (∀ z ∈ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
        Cycle.windingNumber z C = 1) ∧
      (∀ z ∈ ⋃ k ∈ ({k : ℤ | k ∉ S} : Set ℤ),
          generalGershgorinDisk γ β T μ (potentialL1Norm Q) k,
        Cycle.windingNumber z C = 0) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        Module.finrank ℂ
            (LinearMap.range
              ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap) =
          S.card) := by
  obtain ⟨C, hCtr, hw1, hw0⟩ := exists_cycle_generalGershgorinCluster hdisp S hdisj
  exact ⟨C, hCtr, hw1, hw0, fun τ hτ ↦
    finrank_range_rieszProjection_eq_card_of_cluster hdisp hQ hCtr hw1 hw0 hτ⟩

private theorem isSpectralCycle_resolvent_of_point {A : CircleL2 T →ₗ.[ℂ] CircleL2 T}
    {σ : ℝ} {z : ℂ} (hσ_res : (σ : ℂ) ∈ A.resolventSet)
    (hz : A.IsIsolatedSpectralPoint z) (hσ_ne : (σ : ℂ) ≠ z) :
    let R := A.resolvent (σ : ℂ)
    let ν := ((σ : ℂ) - z)⁻¹
    ∃ r_ν : ℝ, 0 < r_ν ∧
      Metric.ball ν r_ν ∩ _root_.spectrum ℂ R = {ν} ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ < r_ν →
        (R.toLinearMap.toPMap ⊤).IsSpectralCycle {ν} (circleCycle ν r₀) := by
  intro R ν
  obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hz
  have hν_ne : ν ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hσ_ne)
  have hν_spec : ν ∈ _root_.spectrum ℂ R := by
    by_contra hnot
    have hw := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hσ_res hν_ne).mp hnot
    have hsub : (σ : ℂ) - ν⁻¹ = z := by simp [ν]
    rw [hsub] at hw
    exact (LinearPMap.mem_spectrum_iff A z).mp hz.mem_spectrum hw
  have hcont : ContinuousAt (fun w : ℂ ↦ (σ : ℂ) - w⁻¹) ν :=
    continuousAt_const.sub (continuousAt_inv₀ hν_ne)
  obtain ⟨δ, hδ0, hδ_ball⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto r hr
  set r_ν := min δ (‖ν‖ / 2)
  have hr_ν : 0 < r_ν := lt_min hδ0 (half_pos (norm_pos_iff.mpr hν_ne))
  have hball_R : Metric.ball ν r_ν ∩ _root_.spectrum ℂ R = {ν} := by
    ext w; simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwb, hws⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr_ν, hν_spec⟩⟩
    have hw_ne : w ≠ 0 := by
      intro hw0; subst hw0; rw [dist_zero_left] at hwb
      linarith [min_le_right δ (‖ν‖ / 2), norm_pos_iff.mpr hν_ne]
    have hw_sub : (σ : ℂ) - w⁻¹ ∈ Metric.ball z r := by
      simpa [ν, dist_eq_norm] using hδ_ball (lt_of_lt_of_le hwb (min_le_left _ _))
    have hw_spec : (σ : ℂ) - w⁻¹ ∈ A.spectrum := by
      rw [LinearPMap.mem_spectrum_iff]
      intro hres
      exact hws (spectrum.notMem_iff.mp
        ((TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hσ_res hw_ne).mpr hres))
    have hmem : (σ : ℂ) - w⁻¹ ∈ Metric.ball z r ∩ A.spectrum := ⟨hw_sub, hw_spec⟩
    rw [hball, Set.mem_singleton_iff] at hmem
    have hinv_eq : w⁻¹ = (σ : ℂ) - z := by linear_combination -hmem
    rw [← inv_inv w, hinv_eq]
  refine ⟨r_ν, hr_ν, hball_R, fun r₀ hr₀ hr₀_lt ↦ ?_⟩
  have hball_pmap : Metric.ball ν r_ν ∩ (R.toLinearMap.toPMap ⊤).spectrum = {ν} := by
    rwa [ContinuousLinearMap.spectrum_toPMap_top]
  exact LinearPMap.isSpectralCycle_circleCycle hball_pmap hr₀ hr₀_lt

private theorem pointRieszProjection_eq_pointRieszProjection_resolvent
    {A : CircleL2 T →ₗ.[ℂ] CircleL2 T} {σ : ℝ} {z : ℂ}
    (hσ_res : (σ : ℂ) ∈ A.resolventSet) (hz : A.IsIsolatedSpectralPoint z)
    (hσ_ne : (σ : ℂ) ≠ z) :
    let R := A.resolvent (σ : ℂ)
    let ν := ((σ : ℂ) - z)⁻¹
    (R.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint ν ∧
      A.pointRieszProjection z = (R.toLinearMap.toPMap ⊤).pointRieszProjection ν := by
  classical
  intro R ν
  obtain ⟨r_ν, hr_ν, -, hcyc_R⟩ := isSpectralCycle_resolvent_of_point hσ_res hz hσ_ne
  have hiso_R : (R.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint ν := by
    obtain ⟨r_ν', hr_ν', hball_R', -⟩ := isSpectralCycle_resolvent_of_point hσ_res hz hσ_ne
    exact LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r_ν', hr_ν', by
      rwa [ContinuousLinearMap.spectrum_toPMap_top]⟩
  refine ⟨hiso_R, ?_⟩
  obtain ⟨r, hr, hball_A⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hz
  set C_A := circleCycle z (r / 2)
  have hC_A : A.IsSpectralCycle {z} C_A :=
    LinearPMap.isSpectralCycle_circleCycle hball_A (half_pos hr) (half_lt_self hr)
  set P_A := A.pointRieszProjection z
  have hPA_eq : P_A = A.rieszProjection C_A :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hz hC_A
  set M0 := LinearMap.range (A.rieszProjection C_A).toLinearMap
  set N0 := LinearMap.ker (A.rieszProjection C_A).toLinearMap
  have : CompleteSpace M0 := (LinearPMap.isClosed_range_rieszProjection hC_A).completeSpace_coe
  have : CompleteSpace N0 := (LinearPMap.isClosed_ker_rieszProjection A C_A).completeSpace_coe
  have hPA_idem : IsIdempotentElem P_A := LinearPMap.pointRieszProjection_mul_self hz
  have hC_A_res : C_A.IsIn A.resolventSet := hC_A.isIn_resolventSet
  set ρ_R := r_ν / 2
  have hρR0 : 0 < ρ_R := half_pos hr_ν
  set C_R := circleCycle ν ρ_R
  have hC_R : (R.toLinearMap.toPMap ⊤).IsSpectralCycle {ν} C_R :=
    hcyc_R ρ_R hρR0 (half_lt_self hr_ν)
  set P_R := (R.toLinearMap.toPMap ⊤).pointRieszProjection ν
  have hPR_eq : P_R = (R.toLinearMap.toPMap ⊤).rieszProjection C_R :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso_R hC_R
  let A_M : M0 →L[ℂ] M0 := LinearPMap.spectralPartOnRange hC_A
  have hAM_spec : _root_.spectrum ℂ A_M = {z} := LinearPMap.spectrum_spectralPartOnRange hC_A
  have hR_maps_M0 : ∀ y : M0, R (y : CircleL2 T) ∈ M0 := fun y ↦ by
    obtain ⟨u, hu⟩ := y.2
    refine ⟨R u, ?_⟩
    change (A.rieszProjection C_A * R) u = R (y : CircleL2 T)
    rw [LinearPMap.rieszProjection_comm_resolvent hC_A_res hσ_res]
    exact congrArg R hu
  let R_M : M0 →L[ℂ] M0 := (R.comp M0.subtypeL).codRestrict M0 hR_maps_M0
  have hσ_AM : (σ : ℂ) ∈ _root_.resolventSet ℂ A_M := by
    rw [spectrum.mem_resolventSet_iff, ← spectrum.notMem_iff, hAM_spec, Set.mem_singleton_iff]
    exact hσ_ne
  have hRM_eq : R_M = _root_.resolvent A_M (σ : ℂ) := by
    have hprod : (algebraMap ℂ (M0 →L[ℂ] M0) (σ : ℂ) - A_M) * R_M = 1 := by
      ext1 y
      refine Subtype.ext ?_
      change (σ : ℂ) • R (y : CircleL2 T) - (A_M (R_M y) : CircleL2 T) = (y : CircleL2 T)
      rw [LinearPMap.coe_spectralPartOnRange_apply]
      exact LinearPMap.smul_sub_apply_resolvent hσ_res (y : CircleL2 T)
    rw [spectrum.resolvent_eq hσ_AM]
    have h1 := congrArg (fun T ↦ (hσ_AM.unit⁻¹ : (M0 →L[ℂ] M0)ˣ).val * T) hprod
    rw [← mul_assoc] at h1
    change ((hσ_AM.unit⁻¹ * hσ_AM.unit : (M0 →L[ℂ] M0)ˣ).val) * R_M =
        (hσ_AM.unit⁻¹ : (M0 →L[ℂ] M0)ˣ).val * 1 at h1
    rw [inv_mul_cancel, Units.val_one, one_mul, mul_one] at h1
    exact h1
  have hRM_spec_sub : _root_.spectrum ℂ R_M ⊆ {ν} := by
    intro s hs; by_contra hs_ne
    have hs_unit : IsUnit (algebraMap ℂ (M0 →L[ℂ] M0) s - R_M) := by
      by_cases hs0 : s = 0
      · subst hs0; rw [map_zero, zero_sub, IsUnit.neg_iff, hRM_eq, spectrum.resolvent_eq hσ_AM]
        exact hσ_AM.unit⁻¹.isUnit
      · have htarget : IsUnit (algebraMap ℂ (M0 →L[ℂ] M0) ((σ : ℂ) - s⁻¹) - A_M) := by
          change (σ : ℂ) - s⁻¹ ∈ _root_.resolventSet ℂ A_M
          rw [spectrum.mem_resolventSet_iff, ← spectrum.notMem_iff, hAM_spec, Set.mem_singleton_iff]
          intro heq; apply hs_ne; rw [Set.mem_singleton_iff]
          have hinv : s⁻¹ = (σ : ℂ) - z := by linear_combination -heq
          rw [← inv_inv s, hinv]
        have hid' : _root_.resolvent A_M (σ : ℂ) * ((σ : ℂ) • (1 : M0 →L[ℂ] M0) - A_M) = 1 := by
          rw [spectrum.resolvent_eq hσ_AM, ← Algebra.algebraMap_eq_smul_one]
          exact hσ_AM.val_inv_mul
        have hfac : algebraMap ℂ (M0 →L[ℂ] M0) s - R_M =
            (s • R_M) * (algebraMap ℂ (M0 →L[ℂ] M0) ((σ : ℂ) - s⁻¹) - A_M) := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hRM_eq]
          set RA := _root_.resolvent A_M (σ : ℂ)
          have hinv : s • (RA * (s⁻¹ • (1 : M0 →L[ℂ] M0))) = RA := by
            rw [mul_smul_comm, ← smul_assoc, mul_one, smul_eq_mul,
              mul_inv_cancel₀ hs0, one_smul]
          calc s • (1 : M0 →L[ℂ] M0) - RA
              = s • (RA * ((σ : ℂ) • 1 - A_M)) - RA := by rw [hid']
            _ = (s • RA) * (((σ : ℂ) - s⁻¹) • 1 - A_M) := by
                have hsub1 : s • (RA * ((σ : ℂ) • 1 - A_M)) =
                    s • (RA * ((σ : ℂ) • 1)) - s • (RA * A_M) := by
                  rw [mul_sub, smul_sub]
                have hsub2 : (s • RA) * (((σ : ℂ) - s⁻¹) • 1 - A_M) =
                    s • (RA * ((σ : ℂ) • 1)) - RA - s • (RA * A_M) := by
                  rw [sub_smul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc,
                    smul_mul_assoc, hinv]
                rw [hsub1, hsub2, sub_right_comm]
        rw [hfac]
        have hRu : IsUnit R_M := by
          rw [hRM_eq, spectrum.resolvent_eq hσ_AM]; exact hσ_AM.unit⁻¹.isUnit
        have hsRu : IsUnit (s • R_M) := by
          have hsu : IsUnit (algebraMap ℂ (M0 →L[ℂ] M0) s * R_M) :=
            ((IsUnit.mk0 s hs0).map (algebraMap ℂ (M0 →L[ℂ] M0))).mul hRu
          rwa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hsu
        exact hsRu.mul htarget
    exact hs hs_unit
  have hres_M0 : ∀ s ∈ _root_.resolventSet ℂ R, ∀ y : M0,
      _root_.resolvent R s (y : CircleL2 T) =
        ((_root_.resolvent R_M s y : M0) : CircleL2 T) := by
    intro s hs y
    have hsM : s ∈ _root_.resolventSet ℂ R_M := by
      by_contra hnot
      have hs_sp : s ∈ _root_.spectrum ℂ R_M := hnot
      have hsν : s = ν := Set.mem_singleton_iff.mp (hRM_spec_sub hs_sp)
      subst hsν
      exact (spectrum.notMem_iff.mpr hs)
        (by rw [← ContinuousLinearMap.spectrum_toPMap_top]; exact hiso_R.mem_spectrum)
    have hact : (algebraMap ℂ (CircleL2 T →L[ℂ] CircleL2 T) s - R)
        ((_root_.resolvent R_M s y : M0) : CircleL2 T) = (y : CircleL2 T) := by
      have h1 := DFunLike.congr_fun
        (show (algebraMap ℂ (M0 →L[ℂ] M0) s - R_M) * _root_.resolvent R_M s = 1 from by
          rw [spectrum.resolvent_eq hsM]; exact hsM.mul_val_inv) y
      rw [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.algebraMap_apply,
        one_apply_eq_self] at h1
      have h2 := congrArg Subtype.val h1
      exact h2
    calc _root_.resolvent R s (y : CircleL2 T)
        = _root_.resolvent R s
            ((algebraMap ℂ (CircleL2 T →L[ℂ] CircleL2 T) s - R)
              ((_root_.resolvent R_M s y : M0) : CircleL2 T)) := by rw [hact]
      _ = ((_root_.resolvent R s *
            (algebraMap ℂ (CircleL2 T →L[ℂ] CircleL2 T) s - R))
              ((_root_.resolvent R_M s y : M0) : CircleL2 T)) := rfl
      _ = ((_root_.resolvent R_M s y : M0) : CircleL2 T) := by
          rw [spectrum.resolvent_eq hs, hs.val_inv_mul, one_apply_eq_self]
  have hPR_on_M0 : ∀ y : M0, P_R (y : CircleL2 T) = (y : CircleL2 T) := by
    intro y
    have htr_R : C_R.IsIn (_root_.resolventSet ℂ R) := Cycle.isIn_iff.mpr fun s hs ↦
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff R s).mp
        (Cycle.isIn_iff.mp hC_R.isIn_resolventSet hs)
    have htr_RM : C_R.IsIn (_root_.resolventSet ℂ R_M) := Cycle.isIn_iff.mpr fun s hs ↦ by
      by_contra hnot
      have hs_sp : s ∈ _root_.spectrum ℂ R_M := hnot
      have hν_eq : s = ν := Set.mem_singleton_iff.mp (hRM_spec_sub hs_sp)
      exact (LinearPMap.mem_spectrum_iff _ _).mp hiso_R.mem_spectrum
        (hν_eq ▸ Cycle.isIn_iff.mp hC_R.isIn_resolventSet hs)
    have hSC_RM : (R_M.toLinearMap.toPMap ⊤).IsSpectralCycle (_root_.spectrum ℂ R_M) C_R :=
      { isIn_resolventSet := Cycle.isIn_iff.mpr fun s hs ↦
          (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff R_M s).mpr
            (Cycle.isIn_iff.mp htr_RM hs)
        subset_spectrum := by rw [ContinuousLinearMap.spectrum_toPMap_top]
        isCompact := isCompact_singleton.of_isClosed_subset (spectrum.isClosed R_M)
          hRM_spec_sub
        isClosed_sdiff := by
          rw [ContinuousLinearMap.spectrum_toPMap_top, Set.sdiff_self]; exact isClosed_empty
        windingNumber_eq_one := fun s hs ↦ by
          rw [Set.mem_singleton_iff.mp (hRM_spec_sub hs)]
          exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hρR0)
        windingNumber_eq_zero := fun s hs ↦ by
          exfalso; rw [ContinuousLinearMap.spectrum_toPMap_top, Set.sdiff_self] at hs; exact hs }
    have hPR_eq_RM : P_R (y : CircleL2 T) =
        (((R_M.toLinearMap.toPMap ⊤).rieszProjection C_R y : M0) : CircleL2 T) := by
      rw [hPR_eq, LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_apply
          hC_R.isIn_resolventSet continuousOn_const (y : CircleL2 T),
        LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_apply
          hSC_RM.isIn_resolventSet continuousOn_const y]
      have hmap : (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          Cycle.integral (fun s ↦ (1 : ℂ) • (R_M.toLinearMap.toPMap ⊤).resolvent s y) C_R : M0) :
            CircleL2 T) =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            Cycle.integral (fun s ↦ (1 : ℂ) • (R.toLinearMap.toPMap ⊤).resolvent s (y : CircleL2 T))
              C_R := by
        rw [SetLike.val_smul]; congr 1
        have hcontM : ContinuousOn (fun s ↦ (1 : ℂ) • ((R_M.toLinearMap.toPMap ⊤).resolvent s y))
            (Cycle.trace C_R) :=
          (continuousOn_const (c := (1 : ℂ))).smul
            ((ContinuousLinearMap.apply ℂ M0 y).continuous.comp_continuousOn
              ((R_M.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
                (Cycle.isIn_iff.mp hSC_RM.isIn_resolventSet)))
        have hcomm := Cycle.integral_comp_comm
          (f := fun s ↦ (1 : ℂ) • (R_M.toLinearMap.toPMap ⊤).resolvent s y)
          (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontM hγ) M0.subtypeL
        have hcomm' : ((Cycle.integral (fun s ↦
            (1 : ℂ) • ((R_M.toLinearMap.toPMap ⊤).resolvent s y)) C_R : M0) : CircleL2 T) =
            Cycle.integral (fun s ↦
              M0.subtypeL ((1 : ℂ) • ((R_M.toLinearMap.toPMap ⊤).resolvent s y))) C_R :=
          hcomm.symm
        rw [hcomm']
        refine Cycle.integral_congr fun s hs ↦ ?_
        have hs_R := Cycle.isIn_iff.mp htr_R hs
        have hs_RM := Cycle.isIn_iff.mp htr_RM hs
        change ((((1 : ℂ) • (R_M.toLinearMap.toPMap ⊤).resolvent s y : M0) : CircleL2 T)) =
          (1 : ℂ) • (R.toLinearMap.toPMap ⊤).resolvent s (y : CircleL2 T)
        rw [one_smul, one_smul, ContinuousLinearMap.resolvent_toPMap_top R_M hs_RM,
          ContinuousLinearMap.resolvent_toPMap_top R hs_R, hres_M0 s hs_R y]
      exact hmap.symm
    let P_RM := (R_M.toLinearMap.toPMap ⊤).rieszProjection C_R
    let N_RM := LinearMap.ker P_RM.toLinearMap
    have : CompleteSpace N_RM :=
      (LinearPMap.isClosed_ker_rieszProjection (R_M.toLinearMap.toPMap ⊤) C_R).completeSpace_coe
    have hinv_NRM := LinearPMap.isInvariant_ker_rieszProjection hSC_RM.isIn_resolventSet
    let R_MN : N_RM →L[ℂ] N_RM := (R_M.comp N_RM.subtypeL).codRestrict N_RM fun v ↦
      hinv_NRM.apply_mem ⟨(v : M0), Submodule.mem_top⟩ v.2
    have hRMN_eq : R_MN.toLinearMap.toPMap ⊤ =
        LinearPMap.spectralPartOnKer hSC_RM.isIn_resolventSet := by
      refine LinearPMap.ext (by
          ext v
          rw [LinearMap.toPMap_domain, LinearPMap.mem_spectralPartOnKer_domain]
          simp only [Submodule.mem_top, true_iff]; exact Submodule.mem_top)
        fun v _ hv ↦ Subtype.ext <| by
          change (R_MN v : M0) =
            ((LinearPMap.spectralPartOnKer hSC_RM.isIn_resolventSet ⟨v, hv⟩ : N_RM) : M0)
          rw [LinearPMap.coe_spectralPartOnKer_apply]; rfl
    have hsp_empty : _root_.spectrum ℂ R_MN = ∅ := by
      rw [← ContinuousLinearMap.spectrum_toPMap_top, hRMN_eq,
        LinearPMap.spectrum_spectralPartOnKer hSC_RM, ContinuousLinearMap.spectrum_toPMap_top,
        Set.sdiff_self]
    have hsub_NRM : Subsingleton N_RM := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      obtain ⟨w, hw⟩ := spectrum.nonempty R_MN
      rw [hsp_empty] at hw; exact hw
    have hP_RM_eq_one : P_RM y = y := by
      have hyN : y - P_RM y ∈ N_RM := by
        change P_RM (y - P_RM y) = 0
        rw [P_RM.map_sub, LinearPMap.rieszProjection_apply_idem hSC_RM, sub_self]
      have h0 : (⟨y - P_RM y, hyN⟩ : N_RM) = 0 := Subsingleton.elim _ _
      exact (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
    rw [hPR_eq_RM, hP_RM_eq_one]
  let R_N : N0 →L[ℂ] N0 := (R.comp N0.subtypeL).codRestrict N0 fun v ↦ by
    change (A.rieszProjection C_A * R) (v : CircleL2 T) = 0
    rw [LinearPMap.rieszProjection_comm_resolvent hC_A_res hσ_res]
    change R (A.rieszProjection C_A (v : CircleL2 T)) = 0
    rw [show A.rieszProjection C_A (v : CircleL2 T) = 0 from v.2, R.map_zero]
  have hRN_eq : R_N = (LinearPMap.spectralPartOnKer hC_A_res).resolvent (σ : ℂ) := by
    ext1 v
    exact Subtype.ext (LinearPMap.coe_resolvent_spectralPartOnKer_apply hC_A_res hσ_res v).symm
  have hν_not_RN : ν ∉ _root_.spectrum ℂ R_N := by
    have hz_N0 : z ∈ (LinearPMap.spectralPartOnKer hC_A_res).resolventSet := by
      by_contra hnot
      have hsp := (LinearPMap.mem_spectrum_iff _ _).mpr hnot
      rw [LinearPMap.spectrum_spectralPartOnKer hC_A] at hsp
      exact hsp.2 (Set.mem_singleton z)
    have hσ_N0 : (σ : ℂ) ∈ (LinearPMap.spectralPartOnKer hC_A_res).resolventSet :=
      (LinearPMap.isResolventAt_spectralPartOnKer_of_mem hC_A_res hσ_res).mem_resolventSet
    have hν_ne : ν ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hσ_ne)
    rw [hRN_eq]
    exact (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hσ_N0 hν_ne).mpr <| by
      simpa [ν] using hz_N0
  have hNHDS_RN : _root_.resolventSet ℂ R_N ∈ 𝓝 ν :=
    (spectrum.isOpen_resolventSet R_N).mem_nhds
      ((spectrum.notMem_iff).mp hν_not_RN)
  obtain ⟨r_RN, hr_RN, hr_RN_sub⟩ := Metric.mem_nhds_iff.mp hNHDS_RN
  set ρ' := min (r_ν / 2) (r_RN / 2)
  have hρ'0 : 0 < ρ' := lt_min (half_pos hr_ν) (half_pos hr_RN)
  have hρ'lt : ρ' < r_ν := (min_le_left _ _).trans_lt (half_lt_self hr_ν)
  have hρ'lt_RN : ρ' < r_RN := (min_le_right _ _).trans_lt (half_lt_self hr_RN)
  set C_R' := circleCycle ν ρ'
  have hC_R' : (R.toLinearMap.toPMap ⊤).IsSpectralCycle {ν} C_R' := hcyc_R ρ' hρ'0 hρ'lt
  have hPR_eq' : P_R = (R.toLinearMap.toPMap ⊤).rieszProjection C_R' :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso_R hC_R'
  have hres_N0 : ∀ s ∈ _root_.resolventSet ℂ R, ∀ v : N0, s ∈ _root_.resolventSet ℂ R_N →
      _root_.resolvent R s (v : CircleL2 T) = ((_root_.resolvent R_N s v : N0) : CircleL2 T) := by
    intro s hs v hsN
    have hact : (algebraMap ℂ (CircleL2 T →L[ℂ] CircleL2 T) s - R)
        ((_root_.resolvent R_N s v : N0) : CircleL2 T) = (v : CircleL2 T) := by
      have h1 := DFunLike.congr_fun
        (show (algebraMap ℂ (N0 →L[ℂ] N0) s - R_N) * _root_.resolvent R_N s = 1 from by
          rw [spectrum.resolvent_eq hsN]; exact hsN.mul_val_inv) v
      rw [mul_apply_eq_comp, sub_apply, ContinuousLinearMap.algebraMap_apply,
        one_apply_eq_self] at h1
      have h2 := congrArg Subtype.val h1
      exact h2
    calc _root_.resolvent R s (v : CircleL2 T)
        = _root_.resolvent R s
            ((algebraMap ℂ (CircleL2 T →L[ℂ] CircleL2 T) s - R)
              ((_root_.resolvent R_N s v : N0) : CircleL2 T)) := by rw [hact]
      _ = ((_root_.resolvent R s *
            (algebraMap ℂ (CircleL2 T →L[ℂ] CircleL2 T) s - R))
              ((_root_.resolvent R_N s v : N0) : CircleL2 T)) := rfl
      _ = ((_root_.resolvent R_N s v : N0) : CircleL2 T) := by
          rw [spectrum.resolvent_eq hs, hs.val_inv_mul, one_apply_eq_self]
  have hPR_on_N0 : ∀ v : N0, P_R (v : CircleL2 T) = 0 := by
    intro v
    have htr_R : C_R'.IsIn (_root_.resolventSet ℂ R) := Cycle.isIn_iff.mpr fun s hs ↦
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff R s).mp
        (Cycle.isIn_iff.mp hC_R'.isIn_resolventSet hs)
    have hball_in_RN : Metric.ball ν r_RN ⊆ _root_.resolventSet ℂ R_N := hr_RN_sub
    have htr_RN : C_R'.IsIn (Metric.ball ν r_RN) := Cycle.isIn_iff.mpr fun s hs ↦ by
      rw [Cycle.trace_circleCycle, abs_of_pos hρ'0, Metric.mem_sphere] at hs
      rw [Metric.mem_ball, hs]; exact hρ'lt_RN
    have hnull_RN : C_R'.IsNullHomologous (Metric.ball ν r_RN) := by
      rw [Cycle.isNullHomologous_iff]; intro s hs
      rw [Metric.mem_ball, not_lt] at hs
      exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ'0.le (hρ'lt_RN.trans_le hs)
    have hdiff_RN : DifferentiableOn ℂ (fun s ↦ (1 : ℂ) • _root_.resolvent R_N s v)
        (Metric.ball ν r_RN) := by
      refine (differentiableOn_const (1 : ℂ)).smul ?_
      have hana : AnalyticOnNhd ℂ (fun s ↦ _root_.resolvent R_N s v) (Metric.ball ν r_RN) := by
        intro s hs
        have hopen : _root_.resolventSet ℂ R_N ∈ 𝓝 s :=
          (spectrum.isOpen_resolventSet R_N).mem_nhds (hball_in_RN hs)
        have hcongr : ∀ᶠ t in 𝓝 s, (R_N.toLinearMap.toPMap ⊤).resolvent t v =
            _root_.resolvent R_N t v := by
          filter_upwards [hopen] with t ht
          exact congrArg (fun T : N0 →L[ℂ] N0 ↦ T v)
            (ContinuousLinearMap.resolvent_toPMap_top R_N ht)
        have hana_pmap : AnalyticAt ℂ (fun t ↦ (R_N.toLinearMap.toPMap ⊤).resolvent t v) s :=
          ((ContinuousLinearMap.apply ℂ N0 v).analyticAt _).comp
            ((R_N.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent s
              ((ContinuousLinearMap.mem_resolventSet_toPMap_top_iff R_N s).mpr
                (hball_in_RN hs)))
        exact hana_pmap.congr hcongr
      exact hana.differentiableOn
    have hcauchy_RN : Cycle.integral (fun s ↦ (1 : ℂ) • _root_.resolvent R_N s v) C_R' = 0 :=
      Cycle.homologyCauchyTheorem Metric.isOpen_ball htr_RN hdiff_RN hnull_RN
    rw [hPR_eq', LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_apply
      hC_R'.isIn_resolventSet continuousOn_const (v : CircleL2 T)]
    have hcontN : ContinuousOn (fun s ↦ (1 : ℂ) • _root_.resolvent R_N s v)
        (Cycle.trace C_R') := hdiff_RN.continuousOn.mono (Cycle.isIn_iff.mp htr_RN)
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ (1 : ℂ) • _root_.resolvent R_N s v)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontN hγ) N0.subtypeL
    have heq_int : Cycle.integral (fun s ↦ (1 : ℂ) • (R.toLinearMap.toPMap ⊤).resolvent s
        (v : CircleL2 T)) C_R' =
        N0.subtypeL (Cycle.integral (fun s ↦ (1 : ℂ) • _root_.resolvent R_N s v) C_R') := by
      rw [← hcomm]
      refine Cycle.integral_congr fun s hs ↦ ?_
      have hsR := Cycle.isIn_iff.mp htr_R hs
      have hsRN := hball_in_RN (Cycle.isIn_iff.mp htr_RN hs)
      change (1 : ℂ) • (R.toLinearMap.toPMap ⊤).resolvent s (v : CircleL2 T) =
        ((1 : ℂ) • _root_.resolvent R_N s v : CircleL2 T)
      rw [one_smul, one_smul, ContinuousLinearMap.resolvent_toPMap_top R hsR,
        hres_N0 s hsR v hsRN]
    rw [heq_int, hcauchy_RN, map_zero, smul_zero]
  ext1 x
  have hx_split : x = P_A x + (x - P_A x) := by abel
  have hPAx_M0 : P_A x ∈ M0 := by
    change P_A x ∈ LinearMap.range (A.rieszProjection C_A).toLinearMap
    rw [← hPA_eq]; exact ⟨x, rfl⟩
  have hxPA_N0 : x - P_A x ∈ N0 := by
    change A.rieszProjection C_A (x - P_A x) = 0
    rw [← hPA_eq, P_A.map_sub, ← mul_apply_eq_comp, hPA_idem.eq, sub_self]
  change P_A x = P_R x
  calc P_A x
      = P_A x + 0 := (add_zero _).symm
    _ = P_R (⟨P_A x, hPAx_M0⟩ : M0) + P_R (⟨x - P_A x, hxPA_N0⟩ : N0) := by
        rw [hPR_on_M0 ⟨P_A x, hPAx_M0⟩, hPR_on_N0 ⟨x - P_A x, hxPA_N0⟩]
    _ = P_R (P_A x + (x - P_A x)) := (P_R.map_add _ _).symm
    _ = P_R x := by rw [← hx_split]

private theorem finrank_iteratedKernel_adjoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsCompactOperator R)
    {ν : ℂ} (hν : ν ≠ 0) (k : ℕ) :
    Module.finrank ℂ (ContinuousLinearMap.iteratedKernel (R†) (starRingEnd ℂ ν) k) =
      Module.finrank ℂ (ContinuousLinearMap.iteratedKernel R ν k) := by
  classical
  have hν_star : starRingEnd ℂ ν ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hν
  let A : H →L[ℂ] H := 1 - ν⁻¹ • R
  let Kk : H →L[ℂ] H := 1 - A ^ k
  have hKk : IsCompactOperator Kk := (hR.smul ν⁻¹).isCompactOperator_one_sub_pow k
  have hA_eq : A ^ k = 1 - Kk := by simp [Kk]
  have hshift_eq : ContinuousLinearMap.shiftedCLM R ν ^ k = (ν ^ k) • (A ^ k) := by
    rw [show ContinuousLinearMap.shiftedCLM R ν = ν • A by
        ext x; simp [ContinuousLinearMap.shiftedCLM_apply, A, smul_sub, smul_smul, hν],
      smul_pow]
  have hνk : ν ^ k ≠ 0 := pow_ne_zero k hν
  have hFredA : ContinuousLinearMap.IsFredholm (A ^ k) := hA_eq ▸ TauCeti.isFredholm_one_sub hKk
  have hSk_range : (ContinuousLinearMap.shiftedCLM R ν ^ k).range = (A ^ k).range :=
    hshift_eq ▸ LinearMap.range_smul _ _ hνk
  have hSk_closed : IsClosed ((ContinuousLinearMap.shiftedCLM R ν ^ k).range : Set H) :=
    hSk_range ▸ hFredA.isClosed_range
  have _ : FiniteDimensional ℂ (H ⧸ (ContinuousLinearMap.shiftedCLM R ν ^ k).range) :=
    hSk_range ▸ hFredA.finite_coker
  have hidx_Sk : (ContinuousLinearMap.shiftedCLM R ν ^ k).index = 0 := by
    rw [hshift_eq, ContinuousLinearMap.index_smul _ hνk,
      show (A ^ k).index = 0 from hA_eq ▸ ContinuousLinearMap.index_one_sub_eq_zero hKk]
  have hsub := ContinuousLinearMap.index_eq_finrank_sub (ContinuousLinearMap.shiftedCLM R ν ^ k)
  rw [hidx_Sk] at hsub
  have hker_coker : Module.finrank ℂ (ContinuousLinearMap.shiftedCLM R ν ^ k).ker =
      Module.finrank ℂ (H ⧸ (ContinuousLinearMap.shiftedCLM R ν ^ k).range) := by omega
  have hadj_shift : ContinuousLinearMap.shiftedCLM (R†) (starRingEnd ℂ ν) ^ k =
      (ContinuousLinearMap.shiftedCLM R ν ^ k)† :=
    (ContinuousLinearMap.adjoint_shiftedCLM_pow R ν k).symm
  have hker_orth : ContinuousLinearMap.iteratedKernel (R†) (starRingEnd ℂ ν) k =
      ((ContinuousLinearMap.shiftedCLM R ν ^ k).range)ᗮ := by
    rw [ContinuousLinearMap.iteratedKernel_def, hadj_shift, ← ContinuousLinearMap.orthogonal_range]
  rw [hker_orth, ContinuousLinearMap.iteratedKernel_def, hker_coker]
  have hcompl : IsCompl ((ContinuousLinearMap.shiftedCLM R ν ^ k).range)
      (((ContinuousLinearMap.shiftedCLM R ν ^ k).range)ᗮ) :=
    have : CompleteSpace ((ContinuousLinearMap.shiftedCLM R ν ^ k).range) :=
      hSk_closed.completeSpace_coe
    Submodule.isCompl_orthogonal _
  exact (Submodule.quotientEquivOfIsCompl _ _ hcompl).finrank_eq.symm

private theorem finrank_range_pointRieszProjection_adjoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsCompactOperator R)
    {ν : ℂ} (hν : ν ≠ 0) (hν_spec : ν ∈ _root_.spectrum ℂ R) :
    let ν' := starRingEnd ℂ ν
    have _hν'_spec : ν' ∈ _root_.spectrum ℂ (R†) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, spectrum.mem_iff]
      intro hu; apply spectrum.mem_iff.mp hν_spec
      have hst := hu.star
      rwa [Algebra.algebraMap_eq_smul_one, star_sub, star_smul, star_one, star_star,
        RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
        ← Algebra.algebraMap_eq_smul_one] at hst
    Module.finrank ℂ (LinearMap.range
        (((R†).toLinearMap.toPMap ⊤).pointRieszProjection ν').toLinearMap) =
      Module.finrank ℂ (LinearMap.range
        ((R.toLinearMap.toPMap ⊤).pointRieszProjection ν).toLinearMap) := by
  intro ν' hν'_spec
  obtain ⟨α, hα⟩ := ContinuousLinearMap.exists_hasAscent_of_isCompactOperator hR hν
  have _ := hR.adjoint
  have hν'_ne : ν' ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hν
  have hα' : ContinuousLinearMap.HasAscent (R†) ν' α := by
    have heq_iff (k : ℕ) :
        ContinuousLinearMap.iteratedKernel (R†) ν' (k + 1) =
          ContinuousLinearMap.iteratedKernel (R†) ν' k ↔
          ContinuousLinearMap.iteratedKernel R ν (k + 1) =
            ContinuousLinearMap.iteratedKernel R ν k := by
      have _ := ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator hR hν
        (k + 1)
      have _ := ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator
        hR.adjoint hν'_ne (k + 1)
      exact ⟨fun h ↦ (Submodule.eq_of_le_of_finrank_eq
          (ContinuousLinearMap.iteratedKernel_mono R ν (Nat.le_succ k))
          (by rw [← finrank_iteratedKernel_adjoint_eq hR hν k,
                ← finrank_iteratedKernel_adjoint_eq hR hν (k + 1), h])).symm,
        fun h ↦ (Submodule.eq_of_le_of_finrank_eq
          (ContinuousLinearMap.iteratedKernel_mono (R†) ν' (Nat.le_succ k))
          (by rw [finrank_iteratedKernel_adjoint_eq hR hν k,
                finrank_iteratedKernel_adjoint_eq hR hν (k + 1), h])).symm⟩
    rw [ContinuousLinearMap.hasAscent_iff] at hα ⊢
    exact ⟨(heq_iff α).mpr hα.1, fun k hk ↦ mt (heq_iff k).mp (hα.2 k hk)⟩
  rw [ContinuousLinearMap.finrank_range_pointRieszProjection_eq_algebraicMultiplicity
      hR.adjoint hν'_ne hν'_spec hα',
    ContinuousLinearMap.finrank_range_pointRieszProjection_eq_algebraicMultiplicity
      hR hν hν_spec hα,
    ContinuousLinearMap.algebraicMultiplicity_def,
    ContinuousLinearMap.algebraicMultiplicity_def,
    finrank_iteratedKernel_adjoint_eq hR hν α]

private theorem finrank_range_pointRieszProjection_le_neg_conj
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : γ 0 = 0) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    {w : ℂ} (hw0 : w ≠ 0)
    (hw : (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint w)
    (hw_c : (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint (-starRingEnd ℂ w)) :
    Module.finrank ℂ
        (LinearMap.range
          ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection w).toLinearMap) ≤
      Module.finrank ℂ
        (LinearMap.range
          ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection
            (-starRingEnd ℂ w)).toLinearMap) := by
  classical
  set A := generalDispersiveHomotopy γ β Q μ τ
  obtain ⟨σ, hσ_gt, hσ_not, hnegσ_not⟩ :=
    exists_real_pos_notMem_iUnion_generalGershgorinDisk (T := T) hdisp (potentialL1Norm Q) ‖w‖
  have hσ_pos : 0 < σ := lt_of_le_of_lt (le_max_left 0 ‖w‖) hσ_gt
  have hσ_gt_w : ‖w‖ < σ := lt_of_le_of_lt (le_max_right 0 ‖w‖) hσ_gt
  have hσ_res : (σ : ℂ) ∈ A.resolventSet :=
    mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ hσ_not
  have hnegσ_res : (-(σ : ℂ)) ∈ A.resolventSet :=
    mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ hnegσ_not
  have hRσ_comp : IsCompactOperator (A.resolvent (σ : ℂ)) :=
    isCompactOperator_resolvent_generalDispersiveHomotopy hdisp hQ hτ hσ_res
  have hRneg_comp : IsCompactOperator (A.resolvent (-(σ : ℂ))) :=
    isCompactOperator_resolvent_generalDispersiveHomotopy hdisp hQ hτ hnegσ_res
  set R_pos := A.resolvent (σ : ℂ)
  set R_neg := A.resolvent (-(σ : ℂ))
  have hσ_ne_w : (σ : ℂ) ≠ w := fun h ↦ by
    have hnorm : ‖(σ : ℂ)‖ = ‖w‖ := by rw [h]
    rw [Complex.norm_real, Real.norm_of_nonneg hσ_pos.le] at hnorm
    linarith
  have hnegσ_ne_wc : (-(σ : ℂ)) ≠ -starRingEnd ℂ w := fun h ↦ by
    have hnorm : ‖(-(σ : ℂ))‖ = ‖-starRingEnd ℂ w‖ := by rw [h]
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le,
      norm_neg, Complex.norm_conj] at hnorm
    linarith
  set ν := ((σ : ℂ) - w)⁻¹
  set ν_neg := (-(σ : ℂ) - (-starRingEnd ℂ w))⁻¹
  have hν_ne : ν ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hσ_ne_w)
  have hν_star_eq : starRingEnd ℂ ν = -ν_neg := by
    dsimp only [ν_neg, ν]
    rw [map_inv₀, map_sub, Complex.conj_ofReal]
    have hden : (σ : ℂ) - starRingEnd ℂ w = -(-(σ : ℂ) - (-starRingEnd ℂ w)) := by ring
    rw [hden, inv_neg]
  have hν_neg_ne : ν_neg ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hnegσ_ne_wc)
  have hν_spec : ν ∈ _root_.spectrum ℂ R_pos := by
    by_contra hnot
    have hw' := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hσ_res hν_ne).mp hnot
    have hsub : (σ : ℂ) - ν⁻¹ = w := by simp [ν]
    rw [hsub] at hw'
    exact (LinearPMap.mem_spectrum_iff A w).mp hw.mem_spectrum hw'
  have hν_neg_spec : ν_neg ∈ _root_.spectrum ℂ R_neg := by
    by_contra hnot
    have hw' := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hnegσ_res hν_neg_ne).mp hnot
    have hsub : -(σ : ℂ) - ν_neg⁻¹ = -starRingEnd ℂ w := by simp [ν_neg]
    rw [hsub] at hw'
    exact (LinearPMap.mem_spectrum_iff A (-starRingEnd ℂ w)).mp hw_c.mem_spectrum hw'
  have hPR_w := (pointRieszProjection_eq_pointRieszProjection_resolvent hσ_res hw hσ_ne_w).2
  have hPR_wc : A.pointRieszProjection (-starRingEnd ℂ w) =
      (R_neg.toLinearMap.toPMap ⊤).pointRieszProjection ν_neg := by
    have h1 := (pointRieszProjection_eq_pointRieszProjection_resolvent (σ := -σ)
      (by simpa using hnegσ_res) hw_c (by simpa using hnegσ_ne_wc)).2
    simpa [R_neg, ν_neg] using h1
  rw [hPR_w, hPR_wc]
  have hadj_rank := finrank_range_pointRieszProjection_adjoint_eq hRσ_comp hν_ne hν_spec
  rw [← hadj_rank]
  set K_pos := birmanSchwingerCLM γ β Q μ τ (σ : ℂ)
  set MQ := potentialMulCLM Q
  set S_neg := diagDerivResolventCLM γ β T μ (-(σ : ℂ))
  set D_neg := diagResolventCLM γ β T μ (-(σ : ℂ))
  set L_neg : CircleL2 T →L[ℂ] CircleL2 T := (τ : ℂ) • MQ.comp S_neg
  have hunit_pos := isUnit_one_sub_birmanSchwingerCLM hdisp hQ hτ hσ_not
  have hconj_σ : -starRingEnd ℂ (σ : ℂ) = -(σ : ℂ) := by simp
  have hadj_K : K_pos† = L_neg := by
    rw [show K_pos = birmanSchwingerCLM γ β Q μ τ (σ : ℂ) from rfl, birmanSchwingerCLM_def,
      map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp, adjoint_potentialMulCLM,
      adjoint_diagDerivResolventCLM hdisp, hconj_σ]
  have hadj_one_sub : (1 - K_pos)† = 1 - L_neg := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hadj_K]
  have hunit_L : IsUnit (1 - L_neg) := by
    rw [← hadj_one_sub, ← ContinuousLinearMap.star_eq_adjoint]; exact hunit_pos.star
  have hadj_inv : (Ring.inverse (1 - K_pos))† = Ring.inverse (1 - L_neg) := by
    have h2 : (Ring.inverse (1 - K_pos))† * (1 - L_neg) = 1 := by
      rw [← hadj_one_sub, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ hunit_pos,
        ContinuousLinearMap.adjoint_one]
    calc (Ring.inverse (1 - K_pos))†
        = (Ring.inverse (1 - K_pos))† * ((1 - L_neg) * Ring.inverse (1 - L_neg)) := by
          rw [Ring.mul_inverse_cancel _ hunit_L, mul_one]
      _ = ((Ring.inverse (1 - K_pos))† * (1 - L_neg)) * Ring.inverse (1 - L_neg) := by
          rw [mul_assoc]
      _ = Ring.inverse (1 - L_neg) := by rw [h2, one_mul]
  have hadj_R : R_pos† = -D_neg * Ring.inverse (1 - L_neg) := by
    dsimp only [R_pos]
    rw [resolvent_generalDispersiveHomotopy_eq hdisp hQ hτ hσ_not,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      adjoint_diagResolventCLM hdisp, hconj_σ, hadj_inv, ← ContinuousLinearMap.mul_def]
  set Φ : CircleL2 T →L[ℂ] CircleL2 T := S_neg * Ring.inverse (1 - L_neg)
  have hne_negσ := ne_generalGershgorinCenter_of_notMem_iUnion (potentialL1Norm_nonneg Q) hnegσ_not
  have hΦ_intertwine : Φ * (R_pos†) = (-R_neg) * Φ := by
    ext1 u
    change Φ ((R_pos†) u) = (-R_neg) (Φ u)
    set y := (Ring.inverse (1 - L_neg)) ((R_pos†) u)
    have hy_eq : (1 - L_neg) y = (R_pos†) u := by
      simpa [y] using congrArg (fun S : CircleL2 T →L[ℂ] CircleL2 T ↦ S ((R_pos†) u))
        (Ring.mul_inverse_cancel _ hunit_L)
    set x := (Ring.inverse (1 - L_neg)) u
    have hRx_eq : (R_pos†) u = -D_neg x := by
      rw [hadj_R]; rfl
    have hPhi_u : Φ u = S_neg x := rfl
    have hPhi_Ru : Φ ((R_pos†) u) = S_neg y := rfl
    have hmodal_S : ∀ k : ℤ,
        (-(σ : ℂ)) * fourierCoeff (S_neg y) k - generalModalCoeff γ β Q μ τ (S_neg y) k =
          -fourierCoeff (Φ u) k := by
      intro k
      have hzk : -(σ : ℂ) - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hne_negσ k)
      have h1 := congrArg (fun w : CircleL2 T ↦ fourierCoeff w k) hy_eq
      rw [← fourierCoeffCLM_apply k ((1 - L_neg) y), sub_apply, map_sub,
        one_apply_eq_self, fourierCoeffCLM_apply, fourierCoeffCLM_apply, hRx_eq,
        ← fourierCoeffCLM_apply k (-D_neg x), map_neg,
        fourierCoeffCLM_apply, fourierCoeff_diagResolventCLM hdisp] at h1
      have hLc : fourierCoeff (L_neg y) k = (τ : ℂ) * fourierCoeff (MQ (S_neg y)) k := by
        simp only [L_neg, smul_apply, ContinuousLinearMap.comp_apply,
          ← fourierCoeffCLM_apply k (_ • _), map_smul, smul_eq_mul, fourierCoeffCLM_apply]
      rw [hLc] at h1
      have hSyk := fourierCoeff_diagDerivResolventCLM hdisp (-(σ : ℂ)) y k
      have hSxk := fourierCoeff_diagDerivResolventCLM hdisp (-(σ : ℂ)) x k
      rw [generalModalCoeff_def, hSyk, hPhi_u, hSxk]
      have hfac : (-(σ : ℂ) - generalGershgorinCenter γ T μ k) *
            (Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
              (-(σ : ℂ) - generalGershgorinCenter γ T μ k)⁻¹ * fourierCoeff y k) =
          Complex.I * (β (floquetWaveNumber T μ k) : ℂ) * fourierCoeff y k := by
        field_simp [hzk]
      rw [generalGershgorinCenter_def] at hzk hfac h1 ⊢
      have hsum : fourierCoeff y k - (τ : ℂ) * fourierCoeff (MQ (S_neg y)) k =
          -((-(σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ))⁻¹ *
            fourierCoeff x k) := h1
      calc (-(σ : ℂ)) * (Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
            (-(σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ))⁻¹ * fourierCoeff y k) -
          (Complex.I * (γ (floquetWaveNumber T μ k) : ℂ) *
            (Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
              (-(σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ))⁻¹ * fourierCoeff y k) +
            (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
              fourierCoeff ((potentialMulCLM Q) (S_neg y)) k)
          = (-(σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ)) *
              (Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
                (-(σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ))⁻¹ *
                  fourierCoeff y k) -
              (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
                fourierCoeff ((potentialMulCLM Q) (S_neg y)) k := by ring
        _ = Complex.I * (β (floquetWaveNumber T μ k) : ℂ) * fourierCoeff y k -
              (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
                fourierCoeff ((potentialMulCLM Q) (S_neg y)) k := by rw [hfac]
        _ = -(Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
              (-(σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ))⁻¹ *
                fourierCoeff x k) := by
              linear_combination Complex.I * (β (floquetWaveNumber T μ k) : ℂ) * hsum
    have hdom : Φ ((R_pos†) u) ∈ A.domain := by
      rw [hPhi_Ru, mem_domain_generalDispersiveHomotopy_iff]
      have hrew : generalModalCoeff γ β Q μ τ (S_neg y) =
          fun k ↦ (-(σ : ℂ)) * fourierCoeff (S_neg y) k + fourierCoeff (Φ u) k := by
        ext k; linear_combination -(hmodal_S k)
      rw [hrew]
      have h1 : Memℓp (fourierBasis.repr (S_neg y)) 2 := lp.memℓp _
      have h2 : Memℓp (fourierBasis.repr (Φ u)) 2 := lp.memℓp _
      convert (h1.const_smul (-(σ : ℂ))).add h2 using 1; ext k; simp [fourierBasis_repr]
    have hA_eq : (-(σ : ℂ)) • Φ ((R_pos†) u) - A ⟨Φ ((R_pos†) u), hdom⟩ = -(Φ u) := by
      apply circleL2_ext_fourierCoeff; intro k
      rw [← fourierCoeffCLM_apply k (_ - _), map_sub, map_smul, smul_eq_mul,
        fourierCoeffCLM_apply, fourierCoeffCLM_apply,
        fourierCoeff_generalDispersiveHomotopy γ β Q μ τ ⟨Φ ((R_pos†) u), hdom⟩ k]
      dsimp only
      rw [hPhi_Ru, ← fourierCoeffCLM_apply k (-(Φ u)), map_neg, fourierCoeffCLM_apply]
      exact hmodal_S k
    have happ := LinearPMap.resolvent_smul_sub_apply hnegσ_res ⟨Φ ((R_pos†) u), hdom⟩
    rw [hA_eq, R_neg.map_neg] at happ
    exact happ.symm
  have hker_Φ : ∀ v : CircleL2 T, Φ v = 0 → (R_pos†) v = (σ : ℂ)⁻¹ • v := by
    intro v hv
    set x := (Ring.inverse (1 - L_neg)) v
    have hx_eq : (1 - L_neg) x = v := by
      simpa [x] using congrArg (fun S : CircleL2 T →L[ℂ] CircleL2 T ↦ S v)
        (Ring.mul_inverse_cancel _ hunit_L)
    have hSx0 : S_neg x = 0 := hv
    have hLx0 : L_neg x = 0 := by
      simp only [L_neg, smul_apply, ContinuousLinearMap.comp_apply,
        hSx0, map_zero, smul_zero]
    have hxv : x = v := by
      have h1 := hx_eq
      rw [sub_apply, one_apply_eq_self, hLx0, sub_zero] at h1
      exact h1
    have hRx : (R_pos†) v = -D_neg x := by
      rw [hadj_R]; rfl
    rw [hRx, ← hxv]
    apply circleL2_ext_fourierCoeff; intro k
    rw [← fourierCoeffCLM_apply k (-D_neg x), map_neg, fourierCoeffCLM_apply,
      fourierCoeff_diagResolventCLM hdisp, ← fourierCoeffCLM_apply k (_ • x), map_smul,
      smul_eq_mul, fourierCoeffCLM_apply]
    have hk_zero : fourierCoeff (S_neg x) k = 0 := by
      rw [hSx0, ← fourierCoeffCLM_apply, map_zero]
    rw [fourierCoeff_diagDerivResolventCLM hdisp] at hk_zero
    by_cases hβk : β (floquetWaveNumber T μ k) = 0
    · have hξ0 : floquetWaveNumber T μ k = 0 := (hβ0 _).mp hβk
      have hγk : generalGershgorinCenter γ T μ k = 0 := by
        simp [generalGershgorinCenter_def, hξ0, hγ0]
      rw [hγk, sub_zero, inv_neg, neg_mul, neg_neg]
    · have hzk : -(σ : ℂ) - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hne_negσ k)
      have hxk : fourierCoeff x k = 0 := by
        refine (mul_eq_zero.mp hk_zero).resolve_left ?_
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβk))
          (inv_ne_zero hzk)
      rw [hxk, mul_zero, mul_zero, neg_zero]
  have hΦ_pow (k : ℕ) :
      Φ * (ContinuousLinearMap.shiftedCLM (R_pos†) (starRingEnd ℂ ν) ^ k) =
        (ContinuousLinearMap.shiftedCLM (-R_neg) (starRingEnd ℂ ν) ^ k) * Φ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Φ * ContinuousLinearMap.shiftedCLM (R_pos†) (starRingEnd ℂ ν) =
          ContinuousLinearMap.shiftedCLM (-R_neg) (starRingEnd ℂ ν) * Φ := by
        ext1 v
        simp only [mul_apply_eq_comp,
          ContinuousLinearMap.shiftedCLM_apply, neg_apply, map_sub, map_smul]
        have hPhiR : Φ ((R_pos†) v) = -R_neg (Φ v) := by
          have := DFunLike.congr_fun hΦ_intertwine v
          simpa [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, neg_apply] using this
        rw [hPhiR]
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, h1, ← mul_assoc, ← pow_succ]
  have hΦ_inj (k : ℕ) :
      ∀ v ∈ ContinuousLinearMap.iteratedKernel (R_pos†) (starRingEnd ℂ ν) k,
        Φ v = 0 → v = 0 := by
    intro v hv hΦv
    have hRv : (R_pos†) v = (σ : ℂ)⁻¹ • v := hker_Φ v hΦv
    have hshift_v : ContinuousLinearMap.shiftedCLM (R_pos†) (starRingEnd ℂ ν) v =
        (starRingEnd ℂ ν - (σ : ℂ)⁻¹) • v := by
      rw [ContinuousLinearMap.shiftedCLM_apply, hRv, sub_smul]
    have hshift_pow (j : ℕ) :
        (ContinuousLinearMap.shiftedCLM (R_pos†) (starRingEnd ℂ ν) ^ j) v =
          (starRingEnd ℂ ν - (σ : ℂ)⁻¹) ^ j • v := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hshift_v, smul_smul,
          mul_comm, ← pow_succ']
    have hne_eig : starRingEnd ℂ ν - (σ : ℂ)⁻¹ ≠ 0 := by
      intro h
      have h1 : starRingEnd ℂ ν = (σ : ℂ)⁻¹ := sub_eq_zero.mp h
      have h2 : ν = (σ : ℂ)⁻¹ := by
        have := congrArg (starRingEnd ℂ) h1; simpa using this
      have h3 : (σ : ℂ) - w = (σ : ℂ) := by
        have := congrArg Inv.inv h2; simpa [ν] using this
      exact hw0 (by linear_combination -h3)
    have h0 : (starRingEnd ℂ ν - (σ : ℂ)⁻¹) ^ k • v = 0 := by
      rw [← hshift_pow k]; exact ContinuousLinearMap.mem_iteratedKernel_iff.mp hv
    exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero k hne_eig)
  have hdim_le (k : ℕ) :
      Module.finrank ℂ (ContinuousLinearMap.iteratedKernel (R_pos†) (starRingEnd ℂ ν) k) ≤
        Module.finrank ℂ (ContinuousLinearMap.iteratedKernel (-R_neg) (starRingEnd ℂ ν) k) := by
    have _ := ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator
      hRσ_comp.adjoint ((map_ne_zero (starRingEnd ℂ)).mpr hν_ne) k
    have _ := ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator
      (T := -R_neg) (μ := starRingEnd ℂ ν) hRneg_comp.neg
      (by rw [hν_star_eq, neg_ne_zero]; exact hν_neg_ne) k
    refine LinearMap.finrank_le_finrank_of_injective (f :=
      { toFun := fun v ↦ ⟨Φ v.1, by
          rw [ContinuousLinearMap.mem_iteratedKernel_iff]
          have h1 := DFunLike.congr_fun (hΦ_pow k) v.1
          rw [mul_apply_eq_comp, mul_apply_eq_comp,
            ContinuousLinearMap.mem_iteratedKernel_iff.mp v.2, map_zero, map_zero] at h1
          exact h1.symm⟩
        map_add' := fun u v ↦ Subtype.ext (Φ.map_add u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (Φ.map_smul c u.1) }) fun v₁ v₂ h12 ↦
      Subtype.ext (sub_eq_zero.mp (hΦ_inj k (v₁.1 - v₂.1) (Submodule.sub_mem _ v₁.2 v₂.2)
        (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h12)))
  have hker_neg_eq (k : ℕ) :
      ContinuousLinearMap.iteratedKernel (-R_neg) (starRingEnd ℂ ν) k =
        ContinuousLinearMap.iteratedKernel R_neg ν_neg k := by
    ext v; simp only [ContinuousLinearMap.mem_iteratedKernel_iff]
    have hsh : ContinuousLinearMap.shiftedCLM (-R_neg) (starRingEnd ℂ ν) =
        -(ContinuousLinearMap.shiftedCLM R_neg ν_neg) := by
      ext1 x
      simp only [ContinuousLinearMap.shiftedCLM_apply, neg_apply,
        hν_star_eq, neg_smul, sub_eq_add_neg]
      abel
    have hneg1 (x : CircleL2 T) :
        ((-1 : CircleL2 T →L[ℂ] CircleL2 T) ^ k) x = (-1 : ℂ) ^ k • x := by
      induction k generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, ih ((-1 : CircleL2 T →L[ℂ] CircleL2 T) x),
          neg_apply, one_apply_eq_self, pow_succ, mul_smul, neg_one_smul]
    rw [hsh, neg_pow, mul_apply_eq_comp, hneg1, smul_eq_zero]
    simp [pow_eq_zero_iff']
  obtain ⟨α_pos, hα_pos⟩ :=
    ContinuousLinearMap.exists_hasAscent_of_isCompactOperator hRσ_comp hν_ne
  obtain ⟨α_neg, hα_neg⟩ :=
    ContinuousLinearMap.exists_hasAscent_of_isCompactOperator hRneg_comp hν_neg_ne
  let m := max α_pos α_neg
  have hα_pos_adj : ContinuousLinearMap.HasAscent (R_pos†) (starRingEnd ℂ ν) α_pos := by
    have hν_star_ne : starRingEnd ℂ ν ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hν_ne
    have heq_iff (k : ℕ) :
        ContinuousLinearMap.iteratedKernel (R_pos†) (starRingEnd ℂ ν) (k + 1) =
          ContinuousLinearMap.iteratedKernel (R_pos†) (starRingEnd ℂ ν) k ↔
          ContinuousLinearMap.iteratedKernel R_pos ν (k + 1) =
            ContinuousLinearMap.iteratedKernel R_pos ν k := by
      have _ := ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator
        hRσ_comp hν_ne (k + 1)
      have _ := ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator
        hRσ_comp.adjoint hν_star_ne (k + 1)
      exact ⟨fun h ↦ (Submodule.eq_of_le_of_finrank_eq
          (ContinuousLinearMap.iteratedKernel_mono R_pos ν (Nat.le_succ k))
          (by rw [← finrank_iteratedKernel_adjoint_eq hRσ_comp hν_ne k,
                ← finrank_iteratedKernel_adjoint_eq hRσ_comp hν_ne (k + 1), h])).symm,
        fun h ↦ (Submodule.eq_of_le_of_finrank_eq
          (ContinuousLinearMap.iteratedKernel_mono (R_pos†) (starRingEnd ℂ ν) (Nat.le_succ k))
          (by rw [finrank_iteratedKernel_adjoint_eq hRσ_comp hν_ne k,
                finrank_iteratedKernel_adjoint_eq hRσ_comp hν_ne (k + 1), h])).symm⟩
    rw [ContinuousLinearMap.hasAscent_iff] at hα_pos ⊢
    exact ⟨(heq_iff α_pos).mpr hα_pos.1, fun k hk ↦ mt (heq_iff k).mp (hα_pos.2 k hk)⟩
  have hm_pos : ContinuousLinearMap.iteratedKernel (R_pos†) (starRingEnd ℂ ν) m =
      ContinuousLinearMap.iteratedKernel (R_pos†) (starRingEnd ℂ ν) α_pos :=
    hα_pos_adj.iteratedKernel_eq_of_le (le_max_left α_pos α_neg)
  have hrank_pos :
      Module.finrank ℂ
          (LinearMap.range
            ((R_pos.toLinearMap.toPMap ⊤).pointRieszProjection ν).toLinearMap) =
        ContinuousLinearMap.algebraicMultiplicity R_pos ν α_pos :=
    ContinuousLinearMap.finrank_range_pointRieszProjection_eq_algebraicMultiplicity
      hRσ_comp hν_ne hν_spec hα_pos
  have hrank_neg :
      Module.finrank ℂ
          (LinearMap.range
            ((R_neg.toLinearMap.toPMap ⊤).pointRieszProjection ν_neg).toLinearMap) =
        ContinuousLinearMap.algebraicMultiplicity R_neg ν_neg α_neg :=
    ContinuousLinearMap.finrank_range_pointRieszProjection_eq_algebraicMultiplicity
      hRneg_comp hν_neg_ne hν_neg_spec hα_neg
  rw [hadj_rank, hrank_pos, hrank_neg, ContinuousLinearMap.algebraicMultiplicity_def,
    ContinuousLinearMap.algebraicMultiplicity_def,
    ← finrank_iteratedKernel_adjoint_eq hRσ_comp hν_ne α_pos, ← hm_pos,
    ← hα_neg.iteratedKernel_eq_of_le (le_max_right α_pos α_neg), ← hker_neg_eq m]
  exact hdim_le m

/-- **Anti-linear intertwining of `pointRieszProjection` under Hamiltonian `-conj` symmetry**:
for every isolated spectral point `z` of `A_τ` (`τ ∈ [0, 1]`, `γ 0 = 0`, `β ξ = 0 ↔ ξ = 0`),
`-starRingEnd ℂ z` is also an isolated spectral point of `A_τ` with equal algebraic multiplicity
(rank of `pointRieszProjection`). -/
theorem finrank_range_pointRieszProjection_neg_conj_eq
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : γ 0 = 0) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    {z : ℂ} (hz : (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint z) :
    (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint (-starRingEnd ℂ z) ∧
      Module.finrank ℂ
          (LinearMap.range
            ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection
              (-starRingEnd ℂ z)).toLinearMap) =
        Module.finrank ℂ
          (LinearMap.range
            ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection z).toLinearMap) := by
  classical
  set A := generalDispersiveHomotopy γ β Q μ τ
  have hspec_neg_conj : ∀ w : ℂ, -starRingEnd ℂ w ∈ A.spectrum ↔ w ∈ A.spectrum := by
    intro w
    rw [mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ,
      mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ,
      hasModalEigenvalue_neg_conj_iff hdisp hQ hγ0 hβ0 hτ]
  have hzc : A.IsIsolatedSpectralPoint (-starRingEnd ℂ z) := by
    obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hz
    refine LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwb, hws⟩
      have hwb' : dist (-starRingEnd ℂ w) z < r := by
        have heq : -starRingEnd ℂ w - z = -(starRingEnd ℂ (w - (-starRingEnd ℂ z))) := by
          simp only [map_sub, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        rw [dist_eq_norm] at hwb ⊢
        rw [heq, norm_neg, Complex.norm_conj]
        exact hwb
      have hws' : -starRingEnd ℂ w ∈ A.spectrum := (hspec_neg_conj w).mpr hws
      have hmem : -starRingEnd ℂ w ∈ Metric.ball z r ∩ A.spectrum := ⟨hwb', hws'⟩
      rw [hball, Set.mem_singleton_iff] at hmem
      have h1 := congrArg (fun x : ℂ ↦ -starRingEnd ℂ x) hmem
      simpa using h1
    · rintro rfl
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      simpa using (hspec_neg_conj z).mpr hz.mem_spectrum
  refine ⟨hzc, ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; rw [map_zero, neg_zero]
  have hwc0 : -starRingEnd ℂ z ≠ 0 := fun h ↦
    hz0 (by simpa using congrArg (fun x : ℂ ↦ -starRingEnd ℂ x) h)
  have hzz : -starRingEnd ℂ (-starRingEnd ℂ z) = z := by simp
  have h1 := finrank_range_pointRieszProjection_le_neg_conj hdisp hQ hτ hγ0 hβ0 hz0 hz hzc
  have h2 := finrank_range_pointRieszProjection_le_neg_conj hdisp hQ hτ hγ0 hβ0 hwc0 hzc
    (by rw [hzz]; exact hz)
  rw [hzz] at h2
  exact le_antisymm h2 h1

/-- **Theorem 2.1 Part 5 (Jordan block / algebraic multiplicity bound inside a cluster)**: for any
isolated spectral point `z` contained in a Gershgorin cluster `⋃ k ∈ S, D_k` separated from `Sᶜ`,
the algebraic multiplicity `finrank (range (A_τ.pointRieszProjection z))` is bounded above by
`S.card`, and hence every generalized eigenvector satisfies `(z • I - A_τ) ^ S.card` vanishing
(Jordan block dimension at most `S.card`). -/
theorem finrank_range_pointRieszProjection_le_card_of_cluster
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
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
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum ∩
      ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k) :
    (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint z ∧
      Module.finrank ℂ
          (LinearMap.range
            ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection z).toLinearMap) ≤
        S.card := by
  classical
  have hC := isSpectralCycle_generalGershgorinCluster hdisp hQ hCtr hw1 hw0 hτ
  have hrank : Module.finrank ℂ (LinearMap.range
      ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap) = S.card :=
    finrank_range_rieszProjection_eq_card_of_cluster hdisp hQ hCtr hw1 hw0 hτ
  have hfd : FiniteDimensional ℂ (LinearMap.range
      ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap) := by
    by_cases hS0 : S.card = 0
    · have hbot : LinearMap.range
          ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap = ⊥ := by
        have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
        exfalso; subst hSe; simp at hz
      rw [hbot]; infer_instance
    · exact Module.finite_of_finrank_pos (hrank ▸ Nat.pos_of_ne_zero hS0)
  obtain ⟨hfin, hpos, Λ, hΛ_eq, hsum⟩ :=
    finrank_range_rieszProjection_eq_sum_pointRieszProjection hdisp hQ hτ hC hfd
  have hzW : z ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum ∩
      ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k := hz
  refine ⟨(hpos z hzW).1, ?_⟩
  have hzΛ : z ∈ Λ := by rw [← Finset.mem_coe, hΛ_eq]; exact hzW
  have hle : Module.finrank ℂ (LinearMap.range
      ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection z).toLinearMap) ≤
      ∑ w ∈ Λ, Module.finrank ℂ (LinearMap.range
        ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection w).toLinearMap) :=
    Finset.single_le_sum (f := fun w ↦ Module.finrank ℂ (LinearMap.range
      ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection w).toLinearMap))
      (fun _ _ ↦ Nat.zero_le _) hzΛ
  linarith

/-- **Theorem 2.1 Part 4 (Unstable spectrum counting & parity in open right half-plane)**:
if a compact cluster `W = A_τ.spectrum ∩ ⋃ k ∈ S, D_k` is symmetric under `-conj`, contains all
spectral points with positive real part inside the cluster (actually for any finite set of isolated
spectral points in a `-conj`-symmetric cluster `C`), then the total algebraic multiplicity of
unstable eigenvalues (`0 < z.re`) in the cluster equals the total algebraic multiplicity of stable
eigenvalues (`z.re < 0`) in the cluster, and for any `-conj`-invariant cluster of odd total
multiplicity at least one purely imaginary eigenvalue (`z.re = 0`) must exist inside the cluster. -/
theorem sum_finrank_pos_re_eq_sum_finrank_neg_re_of_symmetric_cluster
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : γ 0 = 0) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    {W : Set ℂ} {C : Cycle}
    (hC : (generalDispersiveHomotopy γ β Q μ τ).IsSpectralCycle W C)
    (hfd : FiniteDimensional ℂ
      (LinearMap.range ((generalDispersiveHomotopy γ β Q μ τ).rieszProjection C).toLinearMap))
    (hW_symm : ∀ z ∈ W, -starRingEnd ℂ z ∈ W) :
    let A := generalDispersiveHomotopy γ β Q μ τ
    ∃ Λ : Finset ℂ, (Λ : Set ℂ) = W ∧
      (∑ z ∈ Λ.filter fun z : ℂ ↦ 0 < z.re,
          Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) =
        ∑ z ∈ Λ.filter fun z : ℂ ↦ z.re < 0,
          Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap)) ∧
      (Odd (Module.finrank ℂ (LinearMap.range (A.rieszProjection C).toLinearMap)) →
        ∃ z ∈ Λ, z.re = 0) := by
  classical
  set A := generalDispersiveHomotopy γ β Q μ τ
  obtain ⟨-, hpos, Λ, hΛ_eq, hsum⟩ :=
    finrank_range_rieszProjection_eq_sum_pointRieszProjection hdisp hQ hτ hC hfd
  refine ⟨Λ, hΛ_eq, ?_, ?_⟩
  · have hbij :
        ∑ z ∈ Λ.filter (fun z : ℂ ↦ 0 < z.re),
          Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) =
        ∑ z ∈ Λ.filter (fun z : ℂ ↦ z.re < 0),
          Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) := by
      refine Finset.sum_bij (fun z _ ↦ -starRingEnd ℂ z) ?_ ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        have hzW : z ∈ W := hΛ_eq ▸ hz.1
        refine ⟨by rw [← Finset.mem_coe, hΛ_eq]; exact hW_symm z hzW, ?_⟩
        simpa [Complex.neg_re, Complex.conj_re] using hz.2
      · intro z₁ _ z₂ _ h
        have h1 := congrArg (fun x : ℂ ↦ -starRingEnd ℂ x) h
        simpa using h1
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hwW : w ∈ W := hΛ_eq ▸ hw.1
        refine ⟨-starRingEnd ℂ w, ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨by rw [← Finset.mem_coe, hΛ_eq]; exact hW_symm w hwW, ?_⟩
        simpa [Complex.neg_re, Complex.conj_re] using hw.2
      · intro z hz
        rw [Finset.mem_filter] at hz
        have hzW : z ∈ W := hΛ_eq ▸ hz.1
        exact (finrank_range_pointRieszProjection_neg_conj_eq hdisp hQ hτ hγ0 hβ0
          (hpos z hzW).1).2.symm
    exact hbij
  · intro hodd
    by_contra hno
    push Not at hno
    have hsplit : Λ = Λ.filter (fun z : ℂ ↦ 0 < z.re) ∪ Λ.filter (fun z : ℂ ↦ z.re < 0) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with h | h <;> exact h.1⟩
      rcases lt_trichotomy z.re 0 with hlt | heq | hgt
      · exact Or.inr ⟨hz, hlt⟩
      · exact False.elim (hno z hz heq)
      · exact Or.inl ⟨hz, hgt⟩
    have hdisj_pn : Disjoint (Λ.filter fun z : ℂ ↦ 0 < z.re)
        (Λ.filter fun z : ℂ ↦ z.re < 0) := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; linarith
    have hsum_even :
        Module.finrank ℂ (LinearMap.range (A.rieszProjection C).toLinearMap) =
          2 * ∑ z ∈ Λ.filter (fun z : ℂ ↦ 0 < z.re),
            Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) := by
      rw [hsum]; conv_lhs => rw [hsplit]
      rw [Finset.sum_union hdisj_pn]
      have hbij :
          ∑ z ∈ Λ.filter (fun z : ℂ ↦ z.re < 0),
            Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) =
          ∑ z ∈ Λ.filter (fun z : ℂ ↦ 0 < z.re),
            Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) := by
        symm
        refine Finset.sum_bij (fun z _ ↦ -starRingEnd ℂ z) ?_ ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          refine ⟨by rw [← Finset.mem_coe, hΛ_eq]; exact hW_symm z (hΛ_eq ▸ hz.1), ?_⟩
          simpa [Complex.neg_re, Complex.conj_re] using hz.2
        · intro z₁ _ z₂ _ h
          have h1 := congrArg (fun x : ℂ ↦ -starRingEnd ℂ x) h
          simpa using h1
        · intro w hw
          rw [Finset.mem_filter] at hw
          refine ⟨-starRingEnd ℂ w, ?_, by simp⟩
          rw [Finset.mem_filter]
          refine ⟨by rw [← Finset.mem_coe, hΛ_eq]; exact hW_symm w (hΛ_eq ▸ hw.1), ?_⟩
          simpa [Complex.neg_re, Complex.conj_re] using hw.2
        · intro z hz
          rw [Finset.mem_filter] at hz
          exact (finrank_range_pointRieszProjection_neg_conj_eq hdisp hQ hτ hγ0 hβ0
            (hpos z (hΛ_eq ▸ hz.1)).1).2.symm
      rw [hbij, two_mul]
    rw [hsum_even] at hodd
    exact Nat.not_odd_iff_even.mpr ⟨_, two_mul _⟩ hodd

/-- **Concrete `[Nontrivial]` witness** for Theorem 2.1 on `CircleL2 (2 * π)` (`c = 1`, `μ = 0`,
`Q = 0`): the `k = 1` disk `D_1 = {2i}` is disjoint from all other disks `D_{k'}` (`k' ≠ 1`), so
`generalDispersiveHomotopy (fun ξ ↦ ξ ^ 3 + ξ) id 0 0 1` has a unique isolated simple spectral pole
`z₀ = 2i` in `D_1` with `pointRieszProjection` rank `1`. -/
theorem kdv_zero_potential_disjoint_disk_witness :
    let T : ℝ := 2 * Real.pi
    let _ : Fact (0 < T) := ⟨by positivity⟩
    let Q : C(AddCircle T, ℝ) := 0
    let A := generalDispersiveHomotopy (fun ξ : ℝ ↦ ξ ^ 3 + 1 * ξ) id Q 0 1
    A.IsIsolatedSpectralPoint (2 * Complex.I) ∧
      A.IsSimpleSpectralPole (2 * Complex.I) ∧
      Module.finrank ℂ
          (LinearMap.range (A.pointRieszProjection (2 * Complex.I)).toLinearMap) = 1 := by
  dsimp only
  set T : ℝ := 2 * Real.pi
  let _ : Fact (0 < T) := ⟨by positivity⟩
  set Q : C(AddCircle T, ℝ) := 0
  set A := generalDispersiveHomotopy (fun ξ : ℝ ↦ ξ ^ 3 + 1 * ξ) id Q 0 1
  have hdisp :
      HasCompactDispersion (fun ξ : ℝ ↦ ξ ^ 3 + 1 * ξ) id T 0 := by
    refine hasCompactDispersion_of_superlinear (Fact.out : 0 < T) 1 0 ?_
    rw [Filter.tendsto_atTop]
    intro M
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨Metric.closedBall 0 (max 1 M), isCompact_closedBall _ _, fun ξ hξ ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      not_le] at hξ
    have hξ1 : 1 < |ξ| := lt_of_le_of_lt (le_max_left 1 M) hξ
    have hξM : M < |ξ| := lt_of_le_of_lt (le_max_right 1 M) hξ
    have hpow : |ξ ^ 3| / |ξ| = |ξ| ^ 2 := by
      rw [abs_pow, pow_succ, mul_div_cancel_right₀ _ (by linarith)]
    rw [Set.mem_ofPred_eq, hpow]
    have hsq : |ξ| ≤ |ξ| ^ 2 := le_self_pow₀ hξ1.le (by omega)
    linarith
  have hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ) := by
    rw [AddCircle.hasAbsSummableFourier_iff]
    refine (summable_zero : Summable fun _ : ℤ ↦ (0 : ℝ)).congr fun n ↦ ?_
    have hfc : fourierCoeff (fun _ : AddCircle T ↦ (0 : ℂ)) = Pi.single 0 (0 : ℂ) :=
      fourierCoeff_const (0 : ℂ)
    have hQ0 : (potentialComplex Q : AddCircle T → ℂ) = fun _ ↦ (0 : ℂ) := by
      ext x; simp [Q, potentialComplex_zero]
    rw [hQ0, hfc]
    simp
  have hdisj : ∀ k' : ℤ, k' ≠ 1 →
      Disjoint (generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + 1 * ξ) id T 0 (potentialL1Norm Q) 1)
        (generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + 1 * ξ) id T 0 (potentialL1Norm Q) k') := by
    intro k' hk'
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Q, potentialL1Norm_zero, mem_generalGershgorinDisk_iff, mul_zero,
      norm_le_zero_iff, sub_eq_zero] at hz1 hz2
    have him : ((1 : ℝ) ^ 3 + 1 * 1 : ℝ) = ((k' : ℝ) ^ 3 + 1 * (k' : ℝ)) := by
      have h1 := congrArg Complex.im hz1
      have h2 := congrArg Complex.im hz2
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, one_mul] at h1 h2
      have hξ1 : floquetWaveNumber T 0 1 = 1 := by simp [floquetWaveNumber_def, T]
      have hξk : floquetWaveNumber T 0 k' = k' := by simp [floquetWaveNumber_def, T]
      rw [hξ1] at h1; rw [hξk] at h2
      linarith
    have hdiff : ((1 : ℝ) - k') * ((1 : ℝ) ^ 2 + k' + k' ^ 2 + 1) = 0 := by linarith
    have hpos : 0 < (1 : ℝ) ^ 2 + k' + k' ^ 2 + 1 := by nlinarith [sq_nonneg ((k' : ℝ) + 1 / 2)]
    have h1k : ((1 : ℤ) : ℝ) = (k' : ℝ) := by
      simpa using (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne'))
    exact hk' (Int.cast_injective h1k.symm)
  have hmem : (2 * Complex.I) ∈ A.spectrum ∩
      generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + 1 * ξ) id T 0 (potentialL1Norm Q) 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ
          ⟨zero_le_one, le_rfl⟩, hasModalEigenvalue_iff]
      refine ⟨⟨fourierBasis (T := T) 1,
          fourierBasis_mem_domain_generalDispersiveHomotopy_zero_potential _ _ 0 1 1⟩,
        (fourierBasis (T := T)).orthonormal.ne_zero 1, ?_⟩
      rw [generalDispersiveHomotopy_zero_potential_fourierBasis]
      congr 1; simp [generalGershgorinCenter_def, floquetWaveNumber_def, T]
      field_simp [Real.pi_ne_zero]; ring
    · simp only [Q, potentialL1Norm_zero, mem_generalGershgorinDisk_iff, mul_zero,
        norm_le_zero_iff, sub_eq_zero]
      have hξ1 : floquetWaveNumber T 0 1 = 1 := by simp [floquetWaveNumber_def, T]
      rw [hξ1]; norm_num; ring
  exact isSimpleSpectralPole_in_disjoint_generalGershgorinDisk hdisp hQ hdisj
    ⟨zero_le_one, le_rfl⟩ hmem

end SymmetryAndUnstableCounts

end Papers.arxiv_2410_19113
