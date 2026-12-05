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

public import Papers.arxiv_2410_19113.ClusterSymmetryBounds
public import Papers.arxiv_2410_19113.PDEGershgorinCriteria

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spectral Stability and Unstable Mode Bounds for Dispersive Hamiltonian PDEs

This module synthesizes the Gershgorin cluster multiplicity and `-conj` symmetry machinery
(`ClusterSymmetryBounds`) with the explicit disk separation criteria (`PDEGershgorinCriteria`) to
formalize all main theorems, corollaries, PDE specializations, and Section 4 Jordan-block and
strip bounds of Bronski, Hur, and Simpson (`arXiv:2410.19113v1`) under standard Lean axioms:

1. **Single-disk imaginary-axis confinement & tail-disjoint multiplicity/Jordan bounds**
   (`re_eq_zero_of_disjoint_generalGershgorinDisk`,
   `re_eq_zero_of_all_disjoint_generalGershgorinDisk`,
   `tail_disjoint_unstable_count_and_jordan_bound`): Theorems 2.1–2.2, Corollary 2.3 eq. `(2.12)`,
   and Section 4 Jordan-block bound `N ≤ 2 * k* + 1`.
2. **Monotone superlinear group velocity stability**
   (`monotone_superlinear_group_velocity_all_imag`): Section 2 Remark (lines 215–218).
3. **Power-law dispersion (`d > 2`)** (`powerDispersion_re_eq_zero_and_count`): Corollary 2.3.
4. **gKdV equation** (`gKdV_asymptotic_eigenvalues_imag_and_count`,
   `gKdV_all_eigenvalues_imag_periodic`, `gKdV_all_eigenvalues_imag_floquet`,
   `gKdV_off_imag_im_bound`): Section 3.1 Lemma 3.1, eqs. `(3.2)`–`(3.4)`, and Section 4 `O(‖Q̂‖₁³)`
   imaginary-strip bound.
5. **Kawahara equation** (`kawahara_asymptotic_eigenvalues_imag`): Section 3.2 Lemma 3.2.
6. **Benjamin–Ono traveling waves** (`benjaminOno_travelingWave_localization_and_overlap`):
   Section 3.2 Remark, eqs. `(3.10)`–`(3.12)`.
7. **BBM equation** (`bbm_all_eigenvalues_imag_of_lt`, `bbm_asymptotic_eigenvalues_imag`):
   Section 3.3 Lemma 3.3, eqs. `(3.11)`–`(3.13)`.

## Source correspondence

* `main.tex`, Section 2, Theorems 2.1–2.2, Remark, & Corollary 2.3
  (lines 153–266).
* `main.tex`, Section 3.1–3.3 (lines 272–611).
* `main.tex`, Section 4 (lines 660–674).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped BigOperators InnerProduct InnerProductSpace Interval Real

namespace Papers.arxiv_2410_19113

/-! ## Section 1: Single-Disk Reality and Tail-Disjoint Unstable Mode / Jordan Bounds -/

section TailDisjointSpectralBounds

variable {T : ℝ} [Fact (0 < T)]

/-- **Theorem 2.1 Part 3 & Theorem 2.2 core (single disjoint disk forces imaginary eigenvalue)**:
if `D_{k₀}` is disjoint from `D_{k'}` for all `k' ≠ k₀`, then every eigenvalue `z` of `A_τ`
(`τ ∈ [0, 1]`, `γ 0 = 0`, `β ξ = 0 ↔ ξ = 0`) in `D_{k₀}` satisfies `z.re = 0`, is an isolated
simple spectral pole, and has `pointRieszProjection` rank `1`. -/
theorem re_eq_zero_of_disjoint_generalGershgorinDisk
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : γ 0 = 0) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    {k₀ : ℤ}
    (hdisj : ∀ k' : ℤ, k' ≠ k₀ →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k'))
    {z : ℂ} (hz_spec : z ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum)
    (hz_disk : z ∈ generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀) :
    z.re = 0 ∧
      (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint z ∧
      (generalDispersiveHomotopy γ β Q μ τ).IsSimpleSpectralPole z ∧
      Module.finrank ℂ
          (LinearMap.range
            ((generalDispersiveHomotopy γ β Q μ τ).pointRieszProjection z).toLinearMap) = 1 := by
  set A := generalDispersiveHomotopy γ β Q μ τ
  obtain ⟨hiso, hsimple, hrank⟩ :=
    isSimpleSpectralPole_in_disjoint_generalGershgorinDisk hdisp hQ hdisj hτ ⟨hz_spec, hz_disk⟩
  obtain ⟨w, -, huniq⟩ :=
    existsUnique_eigenvalue_in_disjoint_generalGershgorinDisk hdisp hQ hdisj hτ
  have hmod : HasModalEigenvalue A z :=
    (mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ z).mp hz_spec
  have hmod_c : HasModalEigenvalue A (-starRingEnd ℂ z) :=
    (hasModalEigenvalue_neg_conj_iff hdisp hQ hγ0 hβ0 hτ z).mpr hmod
  have hspec_c : -starRingEnd ℂ z ∈ A.spectrum :=
    (mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ
      (-starRingEnd ℂ z)).mpr hmod_c
  have hdisk_c : -starRingEnd ℂ z ∈ generalGershgorinDisk γ β T μ (potentialL1Norm Q) k₀ := by
    rw [generalGershgorinDisk_def, generalGershgorinCenter_def] at hz_disk ⊢
    exact (neg_conj_mem_closedBall_imag_iff _ _ _).mpr hz_disk
  have heq_c : -starRingEnd ℂ z = z :=
    (huniq (-starRingEnd ℂ z) ⟨hspec_c, hdisk_c⟩).trans (huniq z ⟨hz_spec, hz_disk⟩).symm
  have hre : z.re = 0 := by
    have h1 := congrArg Complex.re heq_c
    simp only [Complex.neg_re, Complex.conj_re] at h1
    linarith
  exact ⟨hre, hiso, hsimple, hrank⟩

/-- **Global all-disjoint imaginary-axis confinement**: if all Gershgorin disks `D_k` (`k : ℤ`)
are mutually disjoint, then every spectral point of `A_τ` lies on the imaginary axis (`z.re = 0`)
and is an isolated simple spectral pole. -/
theorem re_eq_zero_of_all_disjoint_generalGershgorinDisk
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : γ 0 = 0) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (hall : ∀ k k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k'))
    {z : ℂ} (hz : z ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum) :
    z.re = 0 ∧
      (generalDispersiveHomotopy γ β Q μ τ).IsIsolatedSpectralPoint z ∧
      (generalDispersiveHomotopy γ β Q μ τ).IsSimpleSpectralPole z := by
  have hmod : HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z :=
    (mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ z).mp hz
  obtain ⟨k₀, hk₀⟩ :=
    Set.mem_iUnion.mp (mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue hQ hτ hmod)
  obtain ⟨hre, hiso, hsimple, -⟩ :=
    re_eq_zero_of_disjoint_generalGershgorinDisk hdisp hQ hτ hγ0 hβ0 (hall k₀) hz hk₀
  exact ⟨hre, hiso, hsimple⟩

/-- **Tail-disjoint unstable spectrum package (`Theorem 2.2`, `Corollary 2.3`, & `Section 4`)**:
for an operator `A` on `CircleL2 T`, a family of Gershgorin disks `disk : ℤ → Set ℂ`, and a
cutoff `K : ℕ`, `TailBoundedUnstableSpectrum A disk K` asserts that:
1. every spectral point `z ∈ A.spectrum` outside `⋃ k ∈ Finset.Icc (-K) K, disk k` lies on the
   imaginary axis (`z.re = 0`) and is an isolated simple spectral pole;
2. all off-imaginary spectral points (`z.re ≠ 0`) lie inside a finite isolated set `Λ` with total
   algebraic multiplicity
   `∑ z ∈ Λ.filter (z.re ≠ 0), finrank (range (A.pointRieszProjection z)) ≤ 2 * K`;
3. every spectral point `z ∈ A.spectrum` is isolated with generalized eigenspace dimension (maximal
   Jordan block size) at most `2 * K + 1`. -/
@[expose] def TailBoundedUnstableSpectrum
    (A : LinearPMap (RingHom.id ℂ) (CircleL2 T) (CircleL2 T))
    (disk : ℤ → Set ℂ) (K : ℕ) : Prop :=
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  (∀ z ∈ A.spectrum, z ∉ ⋃ k ∈ S, disk k →
    z.re = 0 ∧ A.IsIsolatedSpectralPoint z ∧ A.IsSimpleSpectralPole z) ∧
  (∃ Λ : Finset ℂ,
    (Λ : Set ℂ) = A.spectrum ∩ ⋃ k ∈ S, disk k ∧
    (∀ z ∈ A.spectrum, z.re ≠ 0 → z ∈ Λ) ∧
    (∑ z ∈ Λ.filter fun z : ℂ ↦ z.re ≠ 0,
      Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) ≤ 2 * K)) ∧
  (∀ z ∈ A.spectrum, A.IsIsolatedSpectralPoint z ∧
    Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) ≤ 2 * K + 1)

theorem tailBoundedUnstableSpectrum_def
    (A : LinearPMap (RingHom.id ℂ) (CircleL2 T) (CircleL2 T))
    (disk : ℤ → Set ℂ) (K : ℕ) :
    TailBoundedUnstableSpectrum A disk K =
      let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
      (∀ z ∈ A.spectrum, z ∉ ⋃ k ∈ S, disk k →
        z.re = 0 ∧ A.IsIsolatedSpectralPoint z ∧ A.IsSimpleSpectralPole z) ∧
      (∃ Λ : Finset ℂ,
        (Λ : Set ℂ) = A.spectrum ∩ ⋃ k ∈ S, disk k ∧
        (∀ z ∈ A.spectrum, z.re ≠ 0 → z ∈ Λ) ∧
        (∑ z ∈ Λ.filter fun z : ℂ ↦ z.re ≠ 0,
          Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) ≤ 2 * K)) ∧
      (∀ z ∈ A.spectrum, A.IsIsolatedSpectralPoint z ∧
        Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) ≤ 2 * K + 1) :=
  rfl

theorem TailBoundedUnstableSpectrum.congr
    {A₁ A₂ : LinearPMap (RingHom.id ℂ) (CircleL2 T) (CircleL2 T)}
    {d₁ d₂ : ℤ → Set ℂ} {K : ℕ}
    (hA : A₁ = A₂) (hd : d₁ = d₂)
    (h : TailBoundedUnstableSpectrum A₁ d₁ K) :
    TailBoundedUnstableSpectrum A₂ d₂ K := by
  subst hA; subst hd; exact h

/-- **Theorem 2.2, Corollary 2.3 eq. (2.12), & Section 4 (`N ≤ 2k* + 1`)**: if every disk `D_k`
with `k > K` or `k < -K` (`K : ℕ`) is disjoint from `D_{k'}` for all `k' ≠ k`, then
`TailBoundedUnstableSpectrum (generalDispersiveHomotopy γ β Q μ τ)`
`(generalGershgorinDisk γ β T μ ‖Q̂‖₁) K` holds. -/
theorem tail_disjoint_unstable_count_and_jordan_bound
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : γ 0 = 0) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (K : ℕ)
    (htail : ∀ k : ℤ, ((K : ℤ) < k ∨ k < -(K : ℤ)) → ∀ k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k')) :
    TailBoundedUnstableSpectrum (generalDispersiveHomotopy γ β Q μ τ)
      (generalGershgorinDisk γ β T μ (potentialL1Norm Q)) K := by
  classical
  rw [tailBoundedUnstableSpectrum_def]
  dsimp only
  set A := generalDispersiveHomotopy γ β Q μ τ
  set S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hS_card : S.card = 2 * K + 1 := by
    dsimp [S]
    rw [Int.card_Icc]
    omega
  have hout_disj : ∀ k : ℤ, k ∉ S → ∀ k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k') := by
    intro k hk k' hne
    have hk_tail : (K : ℤ) < k ∨ k < -(K : ℤ) := by
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
      exact hk.symm
    exact htail k hk_tail k' hne
  have hout : ∀ z ∈ A.spectrum,
      z ∉ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k →
      z.re = 0 ∧ A.IsIsolatedSpectralPoint z ∧ A.IsSimpleSpectralPole z := by
    intro z hz hnotS
    have hmod : HasModalEigenvalue A z :=
      (mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ z).mp hz
    obtain ⟨k₀, hk₀⟩ :=
      Set.mem_iUnion.mp (mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue hQ hτ hmod)
    have hk₀_notS : k₀ ∉ S := fun hkS ↦
      hnotS (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨hkS, hk₀⟩⟩)
    obtain ⟨hre, hiso, hsimple, -⟩ :=
      re_eq_zero_of_disjoint_generalGershgorinDisk hdisp hQ hτ hγ0 hβ0
        (hout_disj k₀ hk₀_notS) hz hk₀
    exact ⟨hre, hiso, hsimple⟩
  have hS_sep : ∀ k ∈ S, ∀ k' : ℤ, k' ∉ S →
      Disjoint (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk γ β T μ (potentialL1Norm Q) k') := by
    intro k hk k' hk'
    exact (hout_disj k' hk' k (fun h ↦ hk' (h ▸ hk))).symm
  obtain ⟨C, hCtr, hw1, hw0⟩ := exists_cycle_generalGershgorinCluster hdisp S hS_sep
  have hC := isSpectralCycle_generalGershgorinCluster hdisp hQ hCtr hw1 hw0 hτ
  have hrank_C : Module.finrank ℂ (LinearMap.range (A.rieszProjection C).toLinearMap) =
      2 * K + 1 := by
    rw [finrank_range_rieszProjection_eq_card_of_cluster hdisp hQ hCtr hw1 hw0 hτ, hS_card]
  have hfd_C : FiniteDimensional ℂ (LinearMap.range (A.rieszProjection C).toLinearMap) :=
    Module.finite_of_finrank_pos (hrank_C ▸ Nat.succ_pos _)
  set W : Set ℂ := A.spectrum ∩ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k
  have hW_symm : ∀ z ∈ W, -starRingEnd ℂ z ∈ W := by
    intro z hzW
    have hmod : HasModalEigenvalue A z :=
      (mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ z).mp hzW.1
    have hmod_c : HasModalEigenvalue A (-starRingEnd ℂ z) :=
      (hasModalEigenvalue_neg_conj_iff hdisp hQ hγ0 hβ0 hτ z).mpr hmod
    have hspec_c : -starRingEnd ℂ z ∈ A.spectrum :=
      (mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ
        (-starRingEnd ℂ z)).mpr hmod_c
    refine ⟨hspec_c, ?_⟩
    by_contra hnotS
    have hre0 := (hout (-starRingEnd ℂ z) hspec_c hnotS).1
    have hz_re0 : z.re = 0 := by
      simp only [Complex.neg_re, Complex.conj_re, neg_eq_zero] at hre0
      exact hre0
    have hfix : -starRingEnd ℂ z = z := by
      rw [Complex.ext_iff]
      simp [hz_re0]
    exact hnotS (hfix.symm ▸ hzW.2)
  obtain ⟨Λ, hΛ_eq, hpos_neg_eq, himag_ex⟩ :=
    sum_finrank_pos_re_eq_sum_finrank_neg_re_of_symmetric_cluster
      hdisp hQ hτ hγ0 hβ0 hC hfd_C hW_symm
  obtain ⟨-, hpos, Λ', hΛ'_eq, hsum_Λ'⟩ :=
    finrank_range_rieszProjection_eq_sum_pointRieszProjection hdisp hQ hτ hC hfd_C
  have hΛ_eq_Λ' : Λ = Λ' := Finset.coe_injective (hΛ_eq.trans hΛ'_eq.symm)
  subst hΛ_eq_Λ'
  obtain ⟨z₀, hz₀Λ, hz₀_re⟩ := himag_ex ⟨K, hrank_C⟩
  have h1_le_z₀ : 1 ≤ Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z₀).toLinearMap) :=
    (hpos z₀ (hΛ_eq ▸ hz₀Λ)).2
  have hsub_imag : Λ.filter (fun z : ℂ ↦ z.re ≠ 0) ⊆ Λ.erase z₀ := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_erase]
    exact ⟨fun h ↦ hz.2 (h ▸ hz₀_re), hz.1⟩
  have hsum_off :
      ∑ z ∈ Λ.filter (fun z : ℂ ↦ z.re ≠ 0),
        Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap) ≤ 2 * K := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun z : ℂ ↦ Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap))
      hsub_imag (fun _ _ _ ↦ Nat.zero_le _)
    have h2 := Finset.add_sum_erase Λ
      (fun z : ℂ ↦ Module.finrank ℂ (LinearMap.range (A.pointRieszProjection z).toLinearMap)) hz₀Λ
    dsimp only [A] at h1_le_z₀ h1 h2 ⊢
    rw [← hsum_Λ', hrank_C] at h2
    omega
  refine ⟨hout, ⟨Λ, hΛ_eq, fun z hz hre ↦ ?_, hsum_off⟩, fun z hz ↦ ?_⟩
  · have hzS : z ∈ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k := by
      by_contra hnot
      exact hre (hout z hz hnot).1
    rw [← Finset.mem_coe, hΛ_eq]
    exact ⟨hz, hzS⟩
  · by_cases hzS : z ∈ ⋃ k ∈ S, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k
    · obtain ⟨hiso, hle⟩ :=
        finrank_range_pointRieszProjection_le_card_of_cluster hdisp hQ hCtr hw1 hw0 hτ ⟨hz, hzS⟩
      rw [hS_card] at hle
      exact ⟨hiso, hle⟩
    · obtain ⟨-, hiso, -⟩ := hout z hz hzS
      have hmod : HasModalEigenvalue A z :=
        (mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ z).mp hz
      obtain ⟨k₀, hk₀⟩ :=
        Set.mem_iUnion.mp (mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue hQ hτ hmod)
      have hk₀_notS : k₀ ∉ S := fun hkS ↦
        hzS (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨hkS, hk₀⟩⟩)
      obtain ⟨-, -, -, hrank1⟩ := re_eq_zero_of_disjoint_generalGershgorinDisk hdisp hQ hτ hγ0 hβ0
        (hout_disj k₀ hk₀_notS) hz hk₀
      dsimp only [A]
      exact ⟨hiso, by omega⟩

end TailDisjointSpectralBounds

/-! ## Section 2: Monotone Group Velocity and Power-Law Dispersion Corollaries -/

section MonotoneAndPowerLawCorollaries

variable {T : ℝ} [Fact (0 < T)]

/-- **Section 2 Remark (lines 215–218): Monotone superlinear group velocity stability**:
if `ω : ℝ → ℝ` is differentiable everywhere with `ω 0 = 0`, `ω'(ξ) + c ≥ ω₀ > 0` for all `ξ : ℝ`,
`|ω ξ| / |ξ| → +∞`, and `|ω' ξ| / |ξ| → +∞` as `|ξ| → ∞`, then there exists `ε > 0` such that
whenever `potentialL1Norm Q < ε`, all Gershgorin disks
`gershgorinDisk ω c T μ (potentialL1Norm Q) k` are mutually disjoint for every `μ ∈ (-1/2, 1/2]`
and every eigenvalue of `dispersiveHamiltonianOp ω c Q μ` lies on the imaginary axis (`z.re = 0`)
and is a simple spectral pole. -/
theorem monotone_superlinear_group_velocity_all_imag
    {ω ω' : ℝ → ℝ} {c ω₀ : ℝ}
    (hω0 : ω 0 = 0)
    (hderiv : ∀ ξ : ℝ, HasDerivAt ω (ω' ξ) ξ)
    (hmono : ∀ ξ : ℝ, ω₀ ≤ ω' ξ + c) (hω₀ : 0 < ω₀)
    (hsuper_ω : Tendsto (fun ξ : ℝ ↦ |ω ξ| / |ξ|) (cocompact ℝ) atTop)
    (hsuper_ω' : Tendsto (fun ξ : ℝ ↦ |ω' ξ| / |ξ|) (cocompact ℝ) atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Q : C(AddCircle T, ℝ),
      AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ) →
      potentialL1Norm Q < ε →
      ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        (∀ k k' : ℤ, k' ≠ k →
          Disjoint (gershgorinDisk ω c T μ (potentialL1Norm Q) k)
            (gershgorinDisk ω c T μ (potentialL1Norm Q) k')) ∧
        (∀ z ∈ (dispersiveHamiltonianOp ω c Q μ).spectrum,
          z.re = 0 ∧ (dispersiveHamiltonianOp ω c Q μ).IsSimpleSpectralPole z) := by
  have hT_pos : 0 < T := Fact.out
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  have hpos_vel : ∀ ξ : ℝ, 0 < ω' ξ + c := fun ξ ↦ lt_of_lt_of_le hω₀ (hmono ξ)
  have hev := hsuper_ω'.eventually_gt_atTop (|c| + 4 * (1 / Δ))
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
  obtain ⟨Kset, hK_comp, hK_sub⟩ := hev
  obtain ⟨R, hR_sub⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
  let R₀ := max (max 1 (max Δ (1 / Δ)) + Δ) (R + Δ)
  let K₀ : ℕ := Nat.ceil ((T / (2 * Real.pi)) * R₀ + 1 / 2) + 1
  let ε : ℝ := min 1 (ω₀ / (2 * (K₀ : ℝ) + 2))
  have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hω₀ (by positivity))
  refine ⟨ε, hε0, fun Q hQ hQ_lt μ hμ ↦ ?_⟩
  have hq_nonneg : 0 ≤ potentialL1Norm Q := potentialL1Norm_nonneg Q
  have hq_lt1 : potentialL1Norm Q < 1 := lt_of_lt_of_le hQ_lt (min_le_left _ _)
  have hq_lt2 : potentialL1Norm Q < ω₀ / (2 * (K₀ : ℝ) + 2) :=
    lt_of_lt_of_le hQ_lt (min_le_right _ _)
  have hall_disj : ∀ k k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk ω c T μ (potentialL1Norm Q) k)
        (gershgorinDisk ω c T μ (potentialL1Norm Q) k') := by
    intro k k' hne
    simp only [gershgorinDisk_eq_generalGershgorinDisk]
    refine disjoint_generalGershgorinDisk_of_forall_succ _ id T μ hq_nonneg (fun m ↦ ?_) k k' hne
    rw [generalDiskUpper_def, generalDiskLower_def, generalGershgorinRadius_def,
      generalGershgorinRadius_def, id_eq, id_eq]
    have hξ_lt : floquetWaveNumber T μ m < floquetWaveNumber T μ (m + 1) :=
      floquetWaveNumber_strictMono hT_pos μ (by omega : m < m + 1)
    have hξ_diff : floquetWaveNumber T μ (m + 1) - floquetWaveNumber T μ m = Δ := by
      rw [floquetWaveNumber_succ]; dsimp [Δ]; ring
    have hderiv_all : ∀ ξ : ℝ, HasDerivAt (fun x ↦ ω x + c * x) (ω' ξ + c) ξ := by
      intro ξ
      have h1 := (hderiv ξ).add ((hasDerivAt_id ξ).const_mul c)
      rw [mul_one] at h1
      exact h1
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := exists_hasDerivAt_eq_slope
      (fun ξ ↦ ω ξ + c * ξ) (fun ξ ↦ ω' ξ + c) hξ_lt
      (fun ξ _ ↦ (hderiv_all ξ).continuousAt.continuousWithinAt)
      (fun ξ _ ↦ hderiv_all ξ)
    have hslope : (ω (floquetWaveNumber T μ (m + 1)) + c * floquetWaveNumber T μ (m + 1)) -
        (ω (floquetWaveNumber T μ m) + c * floquetWaveNumber T μ m) = (ω' ξ₀ + c) * Δ := by
      have hξ₀_eq' := hξ₀_eq.symm
      rw [div_eq_iff (sub_ne_zero.mpr hξ_lt.ne'), hξ_diff] at hξ₀_eq'
      exact hξ₀_eq'
    by_cases hm_big : (K₀ : ℝ) ≤ |(m : ℝ)|
    · have hm_gt : (T / (2 * Real.pi)) * R₀ + 1 / 2 < |(m : ℝ)| := by
        have hceil := Nat.le_ceil ((T / (2 * Real.pi)) * R₀ + 1 / 2)
        have hK₀ : (Nat.ceil ((T / (2 * Real.pi)) * R₀ + 1 / 2) : ℝ) < (K₀ : ℝ) := by
          dsimp [K₀]; push_cast; linarith
        linarith
      have hξm_gt := floquet_gt_threshold_of_kStar hT_pos hμ hm_gt
      have hR₀_1 : max 1 (max Δ (1 / Δ)) + Δ ≤ R₀ := le_max_left _ _
      have hR₀_2 : R + Δ ≤ R₀ := le_max_right _ _
      have hξ₀_big : max 1 (max Δ (1 / Δ)) < |ξ₀| ∧ R < |ξ₀| := by
        rcases le_or_gt 0 m with hm0 | hm0
        · have hm0' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
          have hK₀_ge1 : (1 : ℝ) ≤ (K₀ : ℝ) := by
            dsimp [K₀]; push_cast
            linarith [Nat.zero_le (Nat.ceil ((T / (2 * Real.pi)) * R₀ + 1 / 2))]
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
            rw [abs_of_nonneg hm0'] at hm_big; linarith
          have hξm_pos : 0 < floquetWaveNumber T μ m := by
            rw [floquetWaveNumber_def]; exact mul_pos hΔ (by linarith [hμ.1])
          rw [abs_of_pos hξm_pos] at hξm_gt
          have hξ₀_pos : 0 < ξ₀ := hξm_pos.trans hξ₀_mem.1
          rw [abs_of_pos hξ₀_pos]
          exact ⟨by linarith [hξ₀_mem.1], by linarith [hξ₀_mem.1]⟩
        · have hm_neg' : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm0
          rw [abs_of_neg hm_neg'] at hm_gt
          have hΔ_mul : R₀ + Δ / 2 < Δ * -(m : ℝ) := by
            have h1 := mul_lt_mul_of_pos_left hm_gt hΔ
            have h2 : Δ * ((T / (2 * Real.pi)) * R₀ + 1 / 2) = R₀ + Δ / 2 := by
              dsimp [Δ]; field_simp [hT_pos.ne']
            linarith
          have hξm1_lt : floquetWaveNumber T μ (m + 1) < -R₀ + Δ := by
            rw [floquetWaveNumber_def]; push_cast
            have h1 : Δ * ((m : ℝ) + 1 + μ) ≤ Δ * ((m : ℝ) + 3 / 2) :=
              mul_le_mul_of_nonneg_left (by linarith [hμ.2]) hΔ.le
            linarith [show Δ * ((m : ℝ) + 3 / 2) = -(Δ * -(m : ℝ)) + 3 * (Δ / 2) by ring]
          have hξ₀_lt1 : ξ₀ < -(max 1 (max Δ (1 / Δ))) := by linarith [hξ₀_mem.2]
          have hξ₀_ltR : ξ₀ < -R := by linarith [hξ₀_mem.2]
          have hξ₀_neg : ξ₀ < 0 := by
            have : (0 : ℝ) < max 1 (max Δ (1 / Δ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            linarith
          rw [abs_of_neg hξ₀_neg]
          exact ⟨by linarith, by linarith⟩
      have hξ₀_notK : ξ₀ ∉ Kset := fun hmem ↦ by
        have hb := hR_sub hmem
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
        linarith [hξ₀_big.2]
      have h1_le_ξ₀ : 1 ≤ |ξ₀| := (le_max_left 1 _).trans hξ₀_big.1.le
      have hξ₀_pos_abs : 0 < |ξ₀| := lt_of_lt_of_le zero_lt_one h1_le_ξ₀
      have hω'_gt : |c| + 4 * (1 / Δ) < |ω' ξ₀| / |ξ₀| := by
        have := hK_sub hξ₀_notK
        simpa using this
      have hmul_gt : (|c| + 4 * (1 / Δ)) * |ξ₀| < |ω' ξ₀| :=
        (lt_div_iff₀ hξ₀_pos_abs).mp hω'_gt
      have hvel_ge : 4 * (1 / Δ) * |ξ₀| < ω' ξ₀ + c := by
        have hpos := hpos_vel ξ₀
        have hc_mul := le_mul_of_one_le_right (abs_nonneg c) h1_le_ξ₀
        have h4_le : |c| + 4 * (1 / Δ) * |ξ₀| ≤ (|c| + 4 * (1 / Δ)) * |ξ₀| := by
          linarith [show (|c| + 4 * (1 / Δ)) * |ξ₀| = |c| * |ξ₀| + 4 * (1 / Δ) * |ξ₀| by ring]
        rcases le_or_gt 0 (ω' ξ₀) with h1 | h1
        · rw [abs_of_nonneg h1] at hmul_gt; linarith [neg_abs_le c]
        · rw [abs_of_neg h1] at hmul_gt
          have : |c| + 4 * (1 / Δ) ≤ (|c| + 4 * (1 / Δ)) * |ξ₀| :=
            le_mul_of_one_le_right (by positivity) h1_le_ξ₀
          linarith [le_abs_self c]
      have hΔ_le_ξ₀ : Δ ≤ |ξ₀| :=
        ((le_max_left Δ (1 / Δ)).trans (le_max_right 1 _)).trans hξ₀_big.1.le
      have hr_le : |floquetWaveNumber T μ m| + |floquetWaveNumber T μ (m + 1)| ≤ 4 * |ξ₀| := by
        have h1 : |floquetWaveNumber T μ m| ≤ |ξ₀| + Δ := by
          have := abs_sub_abs_le_abs_sub (floquetWaveNumber T μ m) ξ₀
          have hd : |floquetWaveNumber T μ m - ξ₀| ≤ Δ := by
            rw [abs_of_neg (sub_neg.mpr hξ₀_mem.1)]; linarith [hξ₀_mem.2, hξ_diff]
          linarith
        have h2 : |floquetWaveNumber T μ (m + 1)| ≤ |ξ₀| + Δ := by
          have := abs_sub_abs_le_abs_sub (floquetWaveNumber T μ (m + 1)) ξ₀
          have hd : |floquetWaveNumber T μ (m + 1) - ξ₀| ≤ Δ := by
            rw [abs_of_pos (sub_pos.mpr hξ₀_mem.2)]; linarith [hξ₀_mem.1, hξ_diff]
          linarith
        linarith
      have hq_prod : (|floquetWaveNumber T μ m| + |floquetWaveNumber T μ (m + 1)|) *
          potentialL1Norm Q < (ω' ξ₀ + c) * Δ := by
        have hstep1 : (|floquetWaveNumber T μ m| + |floquetWaveNumber T μ (m + 1)|) *
            potentialL1Norm Q ≤ 4 * |ξ₀| * 1 :=
          mul_le_mul hr_le hq_lt1.le hq_nonneg (by positivity)
        have hstep2 : 4 * |ξ₀| * 1 = (4 * (1 / Δ) * |ξ₀|) * Δ := by
          field_simp [hΔ.ne']
        have hstep3 : (4 * (1 / Δ) * |ξ₀|) * Δ < (ω' ξ₀ + c) * Δ :=
          mul_lt_mul_of_pos_right hvel_ge hΔ
        linarith
      linarith
    · have hm_lt : |(m : ℝ)| < (K₀ : ℝ) := not_le.mp hm_big
      have hsum_m : |(m : ℝ) + μ| + |(m : ℝ) + 1 + μ| ≤ 2 * (K₀ : ℝ) + 2 := by
        have h1 : |(m : ℝ) + μ| ≤ |(m : ℝ)| + |μ| := abs_add_le _ _
        have h2 : |(m : ℝ) + 1 + μ| ≤ |(m : ℝ)| + 1 + |μ| := by
          calc |(m : ℝ) + 1 + μ| ≤ |(m : ℝ) + 1| + |μ| := abs_add_le _ _
            _ ≤ |(m : ℝ)| + 1 + |μ| := by
                linarith [abs_add_le (m : ℝ) 1, (abs_one : |(1 : ℝ)| = 1)]
        have hμ_abs : |μ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩
        linarith
      have hξ_sum : |floquetWaveNumber T μ m| + |floquetWaveNumber T μ (m + 1)| ≤
          Δ * (2 * (K₀ : ℝ) + 2) := by
        rw [floquetWaveNumber_def, floquetWaveNumber_def, abs_mul, abs_mul, abs_of_pos hΔ,
          show ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        nlinarith [mul_le_mul_of_nonneg_left hsum_m hΔ.le]
      have hq_prod : (|floquetWaveNumber T μ m| + |floquetWaveNumber T μ (m + 1)|) *
          potentialL1Norm Q < (ω' ξ₀ + c) * Δ := by
        have h1 : (|floquetWaveNumber T μ m| + |floquetWaveNumber T μ (m + 1)|) *
            potentialL1Norm Q < (Δ * (2 * (K₀ : ℝ) + 2)) * (ω₀ / (2 * (K₀ : ℝ) + 2)) := by
          refine lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right hξ_sum hq_nonneg)
            (mul_lt_mul_of_pos_left hq_lt2 (by positivity))
        have heq : (Δ * (2 * (K₀ : ℝ) + 2)) * (ω₀ / (2 * (K₀ : ℝ) + 2)) = ω₀ * Δ := by
          field_simp [show (2 * (K₀ : ℝ) + 2) ≠ 0 by positivity]
        have h2 : ω₀ * Δ ≤ (ω' ξ₀ + c) * Δ :=
          mul_le_mul_of_nonneg_right (hmono ξ₀) hΔ.le
        linarith
      linarith
  refine ⟨hall_disj, fun z hz ↦ ?_⟩
  have hdisp := hasCompactDispersion_of_superlinear hT_pos c μ hsuper_ω
  have hall' : ∀ k k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk (fun ξ ↦ ω ξ + c * ξ) id T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk (fun ξ ↦ ω ξ + c * ξ) id T μ (potentialL1Norm Q) k') := by
    intro k k' hne
    simpa only [gershgorinDisk_eq_generalGershgorinDisk] using hall_disj k k' hne
  simp only [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def] at hz ⊢
  obtain ⟨hre, -, hsimple⟩ := re_eq_zero_of_all_disjoint_generalGershgorinDisk hdisp hQ
    ⟨zero_le_one, le_rfl⟩ (by simp [hω0]) (fun _ ↦ by simp) hall' hz
  exact ⟨hre, hsimple⟩

/-- **Corollary 2.3 (Power-law dispersion `d > 2`)**: for `ω(ξ) = Real.sign ξ * |ξ| ^ d` (`2 < d`),
`c : ℝ`, `μ ∈ (-1/2, 1/2]`, and `K := Nat.floor (powerDispersionKStar d c T (potentialL1Norm Q))`,
every eigenvalue of `dispersiveHamiltonianOp ω c Q μ` outside `⋃ k ∈ Finset.Icc (-K) K, D_k(μ)`
lies on the imaginary axis (`z.re = 0`) and is a simple spectral pole, and the off-imaginary
algebraic multiplicity is at most `2 * K`. -/
theorem powerDispersion_re_eq_zero_and_count
    {d c : ℝ} (hd : 2 < d) {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    let ω : ℝ → ℝ := fun ξ ↦ Real.sign ξ * |ξ| ^ d
    TailBoundedUnstableSpectrum (dispersiveHamiltonianOp ω c Q μ)
      (gershgorinDisk ω c T μ (potentialL1Norm Q))
      (Nat.floor (powerDispersionKStar d c T (potentialL1Norm Q))) := by
  have hT_pos : 0 < T := Fact.out
  have hq : 0 ≤ potentialL1Norm Q := potentialL1Norm_nonneg Q
  have hdisp : HasCompactDispersion (fun ξ ↦ (Real.sign ξ * |ξ| ^ d) + c * ξ) id T μ := by
    refine hasCompactDispersion_of_superlinear hT_pos c μ ?_
    rw [Filter.tendsto_atTop]; intro M
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨Metric.closedBall 0 (max 2 (|M| + 1)), isCompact_closedBall _ _, fun ξ hξ ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hξ
    have hξ2 : 2 < |ξ| := lt_of_le_of_lt (le_max_left _ _) hξ
    have hξM : |M| + 1 < |ξ| := lt_of_le_of_lt (le_max_right _ _) hξ
    have hnum : |Real.sign ξ * |ξ| ^ d| = |ξ| ^ d := by
      rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
      · rw [Real.sign_of_neg hlt, neg_one_mul, abs_neg,
          abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hlt.ne) d)]
      · rw [abs_zero] at hξ2; linarith
      · rw [Real.sign_of_pos hgt, one_mul,
          abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hgt.ne') d)]
    have hdiv : |ξ| ^ d / |ξ| = |ξ| ^ (d - 1) := by
      rw [Real.rpow_sub (by linarith : 0 < |ξ|), Real.rpow_one]
    have hpow : |ξ| ≤ |ξ| ^ (d - 1) := by
      calc |ξ| = |ξ| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |ξ| ^ (d - 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Set.mem_ofPred_eq, hnum, hdiv]
    linarith [le_abs_self M]
  have htail : ∀ k : ℤ,
      ((Nat.floor (powerDispersionKStar d c T (potentialL1Norm Q)) : ℤ) < k ∨
        k < -(Nat.floor (powerDispersionKStar d c T (potentialL1Norm Q)) : ℤ)) →
      ∀ k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk (fun ξ ↦ (Real.sign ξ * |ξ| ^ d) + c * ξ) id T μ
          (potentialL1Norm Q) k)
        (generalGershgorinDisk (fun ξ ↦ (Real.sign ξ * |ξ| ^ d) + c * ξ) id T μ
          (potentialL1Norm Q) k') := by
    intro k hk k' hne
    have hk_gt : powerDispersionKStar d c T (potentialL1Norm Q) < |(k : ℝ)| := by
      rcases hk with hgt | hlt
      · have hk_pos : 0 ≤ k := by omega
        have hfl := Nat.lt_of_floor_lt
          (by omega : Nat.floor (powerDispersionKStar d c T (potentialL1Norm Q)) < k.toNat)
        rw [abs_of_nonneg (by exact_mod_cast hk_pos)]
        convert hfl using 1
        exact_mod_cast (Int.toNat_of_nonneg hk_pos).symm
      · have hk_neg : k < 0 := by omega
        have hfl := Nat.lt_of_floor_lt
          (by omega : Nat.floor (powerDispersionKStar d c T (potentialL1Norm Q)) < (-k).toNat)
        rw [abs_of_neg (Int.cast_lt_zero.mpr hk_neg)]
        convert hfl using 1
        have hkn : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hkn.symm
    simp only [← gershgorinDisk_eq_generalGershgorinDisk]
    exact disjoint_gershgorinDisk_powerDispersion hd hT_pos hq μ hμ k hk_gt k' hne
  refine (tail_disjoint_unstable_count_and_jordan_bound hdisp hQ ⟨zero_le_one, le_rfl⟩
    (by simp) (fun _ ↦ by simp)
    (Nat.floor (powerDispersionKStar d c T (potentialL1Norm Q))) htail).congr ?_ ?_
  · rw [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def]
  · funext k; exact (gershgorinDisk_eq_generalGershgorinDisk _ _ _ _ _ k).symm

end MonotoneAndPowerLawCorollaries

/-! ## Section 3: Concrete PDE Applications (gKdV, Kawahara, Benjamin–Ono, BBM) -/

section ConcretePDEApplications

variable {T : ℝ} [Fact (0 < T)]

private theorem hasCompactDispersion_gKdV (c μ : ℝ) :
    HasCompactDispersion (fun ξ : ℝ ↦ ξ ^ 3 + c * ξ) id T μ := by
  have hT_pos : 0 < T := Fact.out
  refine hasCompactDispersion_of_superlinear hT_pos c μ ?_
  rw [Filter.tendsto_atTop]; intro M
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Metric.closedBall 0 (max 1 M), isCompact_closedBall _ _, fun ξ hξ ↦ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hξ
  have hξ1 : 1 < |ξ| := lt_of_le_of_lt (le_max_left 1 M) hξ
  have hξM : M < |ξ| := lt_of_le_of_lt (le_max_right 1 M) hξ
  have hpow : |ξ ^ 3| / |ξ| = |ξ| ^ 2 := by
    rw [abs_pow, pow_succ, mul_div_cancel_right₀ _ (by linarith)]
  rw [Set.mem_ofPred_eq, hpow]
  have hsq : |ξ| ≤ |ξ| ^ 2 := le_self_pow₀ hξ1.le (by omega)
  linarith

/-- **Section 3.1 Lemma 3.1, eqs. (3.2)–(3.4), & Section 4 (`N ≤ 2k* + 1`) for gKdV**:
for any zero-mean Wiener-class potential `Q`, wave speed `c : ℝ`, and `μ ∈ (-1/2, 1/2]`, with
`K := Nat.floor (gKdVKStar c T (reducedPotentialL1Norm Q))`:
1. every eigenvalue of `dispersiveHamiltonianOp (fun ξ ↦ ξ ^ 3) c Q μ` outside
   `⋃ k ∈ Finset.Icc (-K) K, gershgorinDisk (fun ξ ↦ ξ ^ 3) c T μ (reducedPotentialL1Norm Q) k`
   lies on the imaginary axis (`z.re = 0`) and is an isolated simple spectral pole;
2. all off-imaginary eigenvalues (`z.re ≠ 0`) have total algebraic multiplicity `≤ 2 * K`;
3. every eigenvalue has generalized eigenspace dimension (maximal Jordan block size)
   `≤ 2 * K + 1`. -/
theorem gKdV_asymptotic_eigenvalues_imag_and_count
    {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hmean : ∫ x, Q x ∂AddCircle.haarAddCircle = 0)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    let qNorm := reducedPotentialL1Norm Q
    TailBoundedUnstableSpectrum (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 3) c Q μ)
      (gershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3) c T μ qNorm)
      (Nat.floor (gKdVKStar c T qNorm)) := by
  have hT_pos : 0 < T := Fact.out
  have hq_eq : reducedPotentialL1Norm Q = potentialL1Norm Q :=
    reducedPotentialL1Norm_eq_potentialL1Norm_of_zero_mean Q hmean
  have hq : 0 ≤ potentialL1Norm Q := potentialL1Norm_nonneg Q
  have htail : ∀ k : ℤ,
      ((Nat.floor (gKdVKStar c T (potentialL1Norm Q)) : ℤ) < k ∨
        k < -(Nat.floor (gKdVKStar c T (potentialL1Norm Q)) : ℤ)) →
      ∀ k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + c * ξ) id T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + c * ξ) id T μ (potentialL1Norm Q) k') := by
    intro k hk k' hne
    have hk_gt : gKdVKStar c T (potentialL1Norm Q) < |(k : ℝ)| := by
      rcases hk with hgt | hlt
      · have hk_pos : 0 ≤ k := by omega
        have hfl := Nat.lt_of_floor_lt
          (by omega : Nat.floor (gKdVKStar c T (potentialL1Norm Q)) < k.toNat)
        rw [abs_of_nonneg (by exact_mod_cast hk_pos)]
        convert hfl using 1
        exact_mod_cast (Int.toNat_of_nonneg hk_pos).symm
      · have hk_neg : k < 0 := by omega
        have hfl := Nat.lt_of_floor_lt
          (by omega : Nat.floor (gKdVKStar c T (potentialL1Norm Q)) < (-k).toNat)
        rw [abs_of_neg (Int.cast_lt_zero.mpr hk_neg)]
        convert hfl using 1
        have hkn : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hkn.symm
    simp only [← gershgorinDisk_eq_generalGershgorinDisk]
    exact disjoint_gershgorinDisk_gKdV hT_pos hq μ hμ k hk_gt k' hne
  dsimp only
  rw [hq_eq]
  refine (tail_disjoint_unstable_count_and_jordan_bound (hasCompactDispersion_gKdV c μ) hQ
    ⟨zero_le_one, le_rfl⟩ (by simp) (fun _ ↦ by simp)
    (Nat.floor (gKdVKStar c T (potentialL1Norm Q))) htail).congr ?_ ?_
  · rw [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def]
  · funext k; exact (gershgorinDisk_eq_generalGershgorinDisk _ _ _ _ _ k).symm

/-- **Section 4 Imaginary-Strip Bound for gKdV (eq. (4.1)–(4.2), line 668)**: every off-imaginary
eigenvalue `z` (`z.re ≠ 0`) of `dispersiveHamiltonianOp (fun ξ ↦ ξ ^ 3) c Q μ` (`μ ∈ (-1/2, 1/2]`)
lies in some central disk `D_k(μ)` with `|k| ≤ ⌊gKdVKStar c T ‖Q̂‖₁⌋₊` and therefore satisfies the
explicit strip bound `|z.im| ≤ Ξ* ^ 3 + (|c| + ‖Q̂‖₁) * Ξ*` where
`Ξ* = (2π / T) * (⌊gKdVKStar c T ‖Q̂‖₁⌋₊ + 1 / 2)` (`O(‖Q̂‖₁³)`). -/
theorem gKdV_off_imag_im_bound
    {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hmean : ∫ x, Q x ∂AddCircle.haarAddCircle = 0)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2))
    {z : ℂ} (hz : z ∈ (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 3) c Q μ).spectrum)
    (hre : z.re ≠ 0) :
    let qNorm := reducedPotentialL1Norm Q
    let ΞStar := (2 * Real.pi / T) * ((Nat.floor (gKdVKStar c T qNorm) : ℝ) + 1 / 2)
    |z.im| ≤ ΞStar ^ 3 + (|c| + qNorm) * ΞStar := by
  dsimp only
  have hT_pos : 0 < T := Fact.out
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  set qNorm := reducedPotentialL1Norm Q
  set K : ℕ := Nat.floor (gKdVKStar c T qNorm)
  have hq_nonneg : 0 ≤ qNorm := by
    dsimp [qNorm]
    rw [reducedPotentialL1Norm_eq_potentialL1Norm_of_zero_mean Q hmean]
    exact potentialL1Norm_nonneg Q
  have hspec := gKdV_asymptotic_eigenvalues_imag_and_count (c := c) hQ hmean hμ
  rw [tailBoundedUnstableSpectrum_def] at hspec
  obtain ⟨hout, -⟩ := hspec
  have hzS : z ∈ ⋃ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      gershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3) c T μ qNorm k := by
    by_contra hnot
    exact hre (hout z hz hnot).1
  rcases Set.mem_iUnion₂.mp hzS with ⟨k, hkS, hzk⟩
  rw [Finset.mem_Icc] at hkS
  rw [mem_gershgorinDisk_iff, gershgorinCenter_def] at hzk
  have hξ_abs : |floquetWaveNumber T μ k| ≤ Δ * ((K : ℝ) + 1 / 2) := by
    rw [floquetWaveNumber_def, abs_mul, abs_of_pos hΔ]
    have hk_abs : |(k : ℝ) + μ| ≤ (K : ℝ) + 1 / 2 := by
      have hk1 : |(k : ℝ)| ≤ (K : ℝ) := abs_le.mpr
        ⟨by exact_mod_cast hkS.1, by exact_mod_cast hkS.2⟩
      have hμ1 : |μ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩
      linarith [abs_add_le (k : ℝ) μ]
    exact mul_le_mul_of_nonneg_left hk_abs hΔ.le
  set ΞStar := Δ * ((K : ℝ) + 1 / 2)
  have hΞ_nonneg : 0 ≤ ΞStar := by positivity
  have him_diff : |z.im - (floquetWaveNumber T μ k ^ 3 + c * floquetWaveNumber T μ k)| ≤
      |floquetWaveNumber T μ k| * qNorm := by
    have h1 := Complex.abs_im_le_norm
      (z - (Complex.I * ((floquetWaveNumber T μ k ^ 3 : ℝ) : ℂ) +
        Complex.I * (c : ℂ) * (floquetWaveNumber T μ k : ℂ)))
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul] at h1
    convert h1.trans hzk using 2
    ring
  have htri : |z.im| ≤ |floquetWaveNumber T μ k ^ 3 + c * floquetWaveNumber T μ k| +
      |floquetWaveNumber T μ k| * qNorm := by
    have := abs_sub_abs_le_abs_sub z.im
      (floquetWaveNumber T μ k ^ 3 + c * floquetWaveNumber T μ k)
    linarith
  have hcube : |floquetWaveNumber T μ k| ^ 3 ≤ ΞStar ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) hξ_abs 3
  have hc_term : |c| * |floquetWaveNumber T μ k| ≤ |c| * ΞStar :=
    mul_le_mul_of_nonneg_left hξ_abs (abs_nonneg c)
  have hq_term : |floquetWaveNumber T μ k| * qNorm ≤ ΞStar * qNorm :=
    mul_le_mul_of_nonneg_right hξ_abs hq_nonneg
  have hcenter_bd : |floquetWaveNumber T μ k ^ 3 + c * floquetWaveNumber T μ k| ≤
      ΞStar ^ 3 + |c| * ΞStar := by
    calc |floquetWaveNumber T μ k ^ 3 + c * floquetWaveNumber T μ k|
        ≤ |floquetWaveNumber T μ k ^ 3| + |c * floquetWaveNumber T μ k| := abs_add_le _ _
      _ = |floquetWaveNumber T μ k| ^ 3 + |c| * |floquetWaveNumber T μ k| := by
          rw [abs_pow, abs_mul]
      _ ≤ ΞStar ^ 3 + |c| * ΞStar := add_le_add hcube hc_term
  linarith [show ΞStar ^ 3 + (|c| + qNorm) * ΞStar =
    (ΞStar ^ 3 + |c| * ΞStar) + ΞStar * qNorm by ring]

/-- **Section 3.1 Lemma 3.1 eq. (3.3) (Periodic `μ = 0` global gKdV stability)**:
when `reducedPotentialL1Norm Q ^ 2 < 3 * c * (2 * Real.pi / T) ^ 2` (`∫ Q = 0`), every eigenvalue
of `dispersiveHamiltonianOp (fun ξ ↦ ξ ^ 3) c Q 0` lies on the imaginary axis (`z.re = 0`) and is
an isolated simple spectral pole. -/
theorem gKdV_all_eigenvalues_imag_periodic
    {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hmean : ∫ x, Q x ∂AddCircle.haarAddCircle = 0)
    (hcond : reducedPotentialL1Norm Q ^ 2 < 3 * c * (2 * Real.pi / T) ^ 2)
    {z : ℂ} (hz : z ∈ (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 3) c Q 0).spectrum) :
    z.re = 0 ∧
      (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 3) c Q 0).IsIsolatedSpectralPoint z ∧
      (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 3) c Q 0).IsSimpleSpectralPole z := by
  have hT_pos : 0 < T := Fact.out
  have hq_eq : reducedPotentialL1Norm Q = potentialL1Norm Q :=
    reducedPotentialL1Norm_eq_potentialL1Norm_of_zero_mean Q hmean
  rw [hq_eq] at hcond
  have hall := gKdV_periodic_all_disjoint hT_pos (potentialL1Norm_nonneg Q) hcond
  have hall' : ∀ k k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + c * ξ) id T 0 (potentialL1Norm Q) k)
        (generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + c * ξ) id T 0 (potentialL1Norm Q) k') := by
    intro k k' hne
    simpa only [gershgorinDisk_eq_generalGershgorinDisk] using hall k k' hne
  simp only [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def] at hz ⊢
  exact re_eq_zero_of_all_disjoint_generalGershgorinDisk (hasCompactDispersion_gKdV c 0) hQ
    ⟨zero_le_one, le_rfl⟩ (by simp) (fun _ ↦ by simp) hall' hz

/-- **Section 3.1 Lemma 3.1 eq. (3.3) repaired for all `μ ∈ (-1/2, 1/2]`**:
when `reducedPotentialL1Norm Q ^ 2 < 3 * c * (2 * Real.pi / T) ^ 2` and
`reducedPotentialL1Norm Q < c + (Real.pi / T) ^ 2`, every eigenvalue of
`dispersiveHamiltonianOp (fun ξ ↦ ξ ^ 3) c Q μ` lies on the imaginary axis (`z.re = 0`) and is an
isolated simple spectral pole for every `μ ∈ (-1/2, 1/2]`. -/
theorem gKdV_all_eigenvalues_imag_floquet
    {c : ℝ} {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hmean : ∫ x, Q x ∂AddCircle.haarAddCircle = 0)
    (hcond : reducedPotentialL1Norm Q ^ 2 < 3 * c * (2 * Real.pi / T) ^ 2)
    (hguard : reducedPotentialL1Norm Q < c + (Real.pi / T) ^ 2)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2))
    {z : ℂ} (hz : z ∈ (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 3) c Q μ).spectrum) :
    z.re = 0 ∧
      (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 3) c Q μ).IsIsolatedSpectralPoint z ∧
      (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 3) c Q μ).IsSimpleSpectralPole z := by
  have hT_pos : 0 < T := Fact.out
  have hq_eq : reducedPotentialL1Norm Q = potentialL1Norm Q :=
    reducedPotentialL1Norm_eq_potentialL1Norm_of_zero_mean Q hmean
  rw [hq_eq] at hcond hguard
  have hall := gKdV_floquet_all_disjoint hT_pos (potentialL1Norm_nonneg Q) hcond hguard μ hμ
  have hall' : ∀ k k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + c * ξ) id T μ (potentialL1Norm Q) k)
        (generalGershgorinDisk (fun ξ : ℝ ↦ ξ ^ 3 + c * ξ) id T μ (potentialL1Norm Q) k') := by
    intro k k' hne
    simpa only [gershgorinDisk_eq_generalGershgorinDisk] using hall k k' hne
  simp only [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def] at hz ⊢
  exact re_eq_zero_of_all_disjoint_generalGershgorinDisk (hasCompactDispersion_gKdV c μ) hQ
    ⟨zero_le_one, le_rfl⟩ (by simp) (fun _ ↦ by simp) hall' hz

/-- **Section 3.2 Lemma 3.2 (Kawahara asymptotic reality and unstable mode bound)**:
for any `α : ℝ` and Wiener-class `Q : C(AddCircle T, ℝ)`, there exists `K : ℕ` such that for all
`μ ∈ (-1/2, 1/2]`:
1. every eigenvalue of `dispersiveHamiltonianOp (fun ξ ↦ ξ ^ 5 - α * ξ ^ 3) 0 Q μ` outside
   `⋃ k ∈ Finset.Icc (-K) K, gershgorinDisk (fun ξ ↦ ξ ^ 5 - α * ξ ^ 3) 0 T μ (potentialL1Norm Q) k`
   lies on the imaginary axis (`z.re = 0`) and is an isolated simple spectral pole;
2. all off-imaginary eigenvalues have total algebraic multiplicity `≤ 2 * K`;
3. every eigenvalue has generalized eigenspace dimension (maximal Jordan block size)
   `≤ 2 * K + 1`. -/
theorem kawahara_asymptotic_eigenvalues_imag
    (α : ℝ) {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ)) :
    ∃ K : ℕ, ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      TailBoundedUnstableSpectrum
        (dispersiveHamiltonianOp (fun ξ : ℝ ↦ ξ ^ 5 - α * ξ ^ 3) 0 Q μ)
        (gershgorinDisk (fun ξ : ℝ ↦ ξ ^ 5 - α * ξ ^ 3) 0 T μ (potentialL1Norm Q)) K := by
  have hT_pos : 0 < T := Fact.out
  obtain ⟨kStar, kSub, hkSub0, hkStar0, hdisj_as⟩ :=
    kawahara_asymptotic_disjoint (α := α) (q₀ := 0) hT_pos (potentialL1Norm_nonneg Q)
  let K : ℕ := max kStar.toNat (-kSub).toNat
  refine ⟨K, fun μ hμ ↦ ?_⟩
  have hdisp : HasCompactDispersion (fun ξ : ℝ ↦ (ξ ^ 5 - α * ξ ^ 3) + 0 * ξ) id T μ := by
    refine hasCompactDispersion_of_superlinear hT_pos 0 μ ?_
    rw [Filter.tendsto_atTop]; intro M
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨Metric.closedBall 0 (max 2 (|α| + |M| + 1)), isCompact_closedBall _ _, fun ξ hξ ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hξ
    have hξ2 : 2 < |ξ| := lt_of_le_of_lt (le_max_left _ _) hξ
    have hξM : |α| + |M| + 1 < |ξ| := lt_of_le_of_lt (le_max_right _ _) hξ
    have hξ1 : 1 ≤ |ξ| := by linarith
    have hpow : |ξ ^ 5 - α * ξ ^ 3| / |ξ| = |ξ ^ 4 - α * ξ ^ 2| := by
      have hfac : ξ ^ 5 - α * ξ ^ 3 = (ξ ^ 4 - α * ξ ^ 2) * ξ := by ring
      rw [hfac, abs_mul, mul_div_cancel_right₀ _ (by linarith)]
    rw [Set.mem_ofPred_eq, hpow]
    have htri : |ξ| ^ 4 - |α| * |ξ| ^ 2 ≤ |ξ ^ 4 - α * ξ ^ 2| := by
      have h1 := abs_sub_abs_le_abs_sub (ξ ^ 4) (α * ξ ^ 2)
      rw [abs_pow, abs_mul, abs_pow] at h1
      exact h1
    have hsq1 : 1 ≤ |ξ| ^ 2 := one_le_pow₀ hξ1
    have hle3 : |ξ| ≤ |ξ| ^ 3 := by
      have hm := le_mul_of_one_le_right (abs_nonneg ξ) hsq1
      linarith [show |ξ| * |ξ| ^ 2 = |ξ| ^ 3 by ring]
    have hα_bd : |α| * |ξ| ^ 2 ≤ |ξ| ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M] : |α| ≤ |ξ|)
        (sq_nonneg |ξ|)
      linarith [show |ξ| * |ξ| ^ 2 = |ξ| ^ 3 by ring]
    have h4_bd : |ξ| ^ 3 + |ξ| ≤ |ξ| ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ |ξ|) (pow_nonneg (abs_nonneg ξ) 3)
      linarith [show |ξ| * |ξ| ^ 3 = |ξ| ^ 4 by ring]
    linarith [le_abs_self M, abs_nonneg α]
  have htail : ∀ k : ℤ, ((K : ℤ) < k ∨ k < -(K : ℤ)) → ∀ k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk (fun ξ : ℝ ↦ (ξ ^ 5 - α * ξ ^ 3) + 0 * ξ) id T μ
          (potentialL1Norm Q) k)
        (generalGershgorinDisk (fun ξ : ℝ ↦ (ξ ^ 5 - α * ξ ^ 3) + 0 * ξ) id T μ
          (potentialL1Norm Q) k') := by
    intro k hk k' hne
    have hk_out : k > kStar ∨ k < kSub := by
      dsimp [K] at hk
      omega
    simp only [← gershgorinDisk_eq_generalGershgorinDisk]
    exact hdisj_as μ hμ k hk_out k' hne
  refine (tail_disjoint_unstable_count_and_jordan_bound hdisp hQ ⟨zero_le_one, le_rfl⟩
    (by simp) (fun _ ↦ by simp) K htail).congr ?_ ?_
  · rw [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def]
  · funext k; exact (gershgorinDisk_eq_generalGershgorinDisk _ _ _ _ _ k).symm

/-- **Section 3.2 Remark (Benjamin–Ono periodic traveling wave localization & disk overlap)**:
for `0 < c` and `2 * Real.pi < c * T`, the explicit Benjamin–Ono periodic traveling wave
`Q := benjaminOnoPotential c T` belongs to the Wiener algebra, every eigenvalue of the linearized
Benjamin–Ono operator `dispersiveHamiltonianOp (fun ξ ↦ Real.sign ξ * ξ ^ 2) c Q μ` lies in
`⋃ k : ℤ, gershgorinDisk (fun ξ ↦ Real.sign ξ * ξ ^ 2) c T μ (potentialL1Norm Q) k`, and all
sufficiently large adjacent Gershgorin disks overlap (`(D_k(μ) ∩ D_{k+1}(μ)).Nonempty`). -/
theorem benjaminOno_travelingWave_localization_and_overlap
    {c : ℝ} (hc : 0 < c) (hcT : 2 * Real.pi < c * T) (μ : ℝ) :
    let Q := benjaminOnoPotential c T
    let A := dispersiveHamiltonianOp (fun ξ : ℝ ↦ Real.sign ξ * ξ ^ 2) c Q μ
    AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ) ∧
    (∀ z : ℂ, HasModalEigenvalue A z →
      z ∈ ⋃ k : ℤ, gershgorinDisk (fun ξ : ℝ ↦ Real.sign ξ * ξ ^ 2) c T μ (potentialL1Norm Q) k) ∧
    (∃ K₀ : ℕ, ∀ k : ℤ, (K₀ : ℝ) ≤ |(k : ℝ)| →
      (gershgorinDisk (fun ξ : ℝ ↦ Real.sign ξ * ξ ^ 2) c T μ (potentialL1Norm Q) k ∩
        gershgorinDisk (fun ξ : ℝ ↦ Real.sign ξ * ξ ^ 2) c T μ
          (potentialL1Norm Q) (k + 1)).Nonempty) := by
  dsimp only
  have hQ_raw := hasAbsSummableFourier_benjaminOnoPotential (T := T) hc hcT
  have hfn : (potentialComplex (benjaminOnoPotential c T) : AddCircle T → ℂ) =
      fun x ↦ ((benjaminOnoPotential c T) x : ℂ) := funext (potentialComplex_apply _)
  have hQ : AddCircle.HasAbsSummableFourier
      (potentialComplex (benjaminOnoPotential c T) : AddCircle T → ℂ) := by
    rw [hfn]; exact hQ_raw
  exact ⟨hQ, fun z hz ↦ mem_iUnion_gershgorinDisk_of_hasModalEigenvalue hQ hz,
    benjaminOno_disks_overlap_eventually hc hcT μ⟩

/-- **Section 3.3 Lemma 3.3 eq. (3.12) (BBM small-potential global stability)**:
when `c ≠ 0` and `potentialL1Norm Q < 2 * Real.pi * |c| / T`, every eigenvalue of
`bbmOperator c Q μ` (`μ ∈ (-1/2, 1/2]`) lies on the imaginary axis (`z.re = 0`) and is an isolated
simple spectral pole. -/
theorem bbm_all_eigenvalues_imag_of_lt
    {c : ℝ} (hc : c ≠ 0) {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hcond : potentialL1Norm Q < 2 * Real.pi * |c| / T)
    {μ : ℝ} (_hμ : μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2))
    {z : ℂ} (hz : z ∈ (bbmOperator c Q μ).spectrum) :
    z.re = 0 ∧
      (bbmOperator c Q μ).IsIsolatedSpectralPoint z ∧
      (bbmOperator c Q μ).IsSimpleSpectralPole z := by
  have hT_pos : 0 < T := Fact.out
  have hall := bbm_all_disjoint_of_lt hT_pos (potentialL1Norm_nonneg Q) hcond μ
  have hall' : ∀ k k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) T μ
          (potentialL1Norm Q) k)
        (generalGershgorinDisk (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) T μ
          (potentialL1Norm Q) k') := by
    intro k k' hne
    simpa only [bbmGershgorinDisk_eq_generalGershgorinDisk] using hall k k' hne
  have hβ0 : ∀ ξ : ℝ, ξ / (1 + ξ ^ 2) = 0 ↔ ξ = 0 := fun ξ ↦ by
    rw [div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right (by positivity), fun h ↦ Or.inl h⟩
  simp only [bbmOperator_def, bbmHomotopy_def] at hz ⊢
  exact re_eq_zero_of_all_disjoint_generalGershgorinDisk (hasCompactDispersion_bbm hc hT_pos μ) hQ
    ⟨zero_le_one, le_rfl⟩ (by simp) hβ0 hall' hz

/-- **Section 3.3 Lemma 3.3 eq. (3.13) & Section 4 (`N ≤ 2k* + 1`) for BBM**:
for any `c ≠ 0` and Wiener-class `Q : C(AddCircle T, ℝ)`, there exists `K : ℕ` such that for all
`μ ∈ (-1/2, 1/2]`:
1. every eigenvalue of `bbmOperator c Q μ` outside
   `⋃ k ∈ Finset.Icc (-K) K, bbmGershgorinDisk c T μ (potentialL1Norm Q) k` lies on the imaginary
   axis (`z.re = 0`) and is an isolated simple spectral pole;
2. all off-imaginary eigenvalues have total algebraic multiplicity `≤ 2 * K`;
3. every eigenvalue has generalized eigenspace dimension (maximal Jordan block size)
   `≤ 2 * K + 1`. -/
theorem bbm_asymptotic_eigenvalues_imag
    {c : ℝ} (hc : c ≠ 0) {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ)) :
    ∃ K : ℕ, ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      TailBoundedUnstableSpectrum (bbmOperator c Q μ)
        (bbmGershgorinDisk c T μ (potentialL1Norm Q)) K := by
  have hT_pos : 0 < T := Fact.out
  obtain ⟨kStar, kSub, hkSub0, hkStar0, hdisj_as⟩ :=
    bbm_asymptotic_disjoint hT_pos hc (potentialL1Norm_nonneg Q)
  let K : ℕ := max kStar.toNat (-kSub).toNat
  refine ⟨K, fun μ hμ ↦ ?_⟩
  have hβ0 : ∀ ξ : ℝ, ξ / (1 + ξ ^ 2) = 0 ↔ ξ = 0 := fun ξ ↦ by
    rw [div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right (by positivity), fun h ↦ Or.inl h⟩
  have htail : ∀ k : ℤ, ((K : ℤ) < k ∨ k < -(K : ℤ)) → ∀ k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) T μ
          (potentialL1Norm Q) k)
        (generalGershgorinDisk (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) T μ
          (potentialL1Norm Q) k') := by
    intro k hk k' hne
    have hk_out : k > kStar ∨ k < kSub := by
      dsimp [K] at hk
      omega
    simp only [← bbmGershgorinDisk_eq_generalGershgorinDisk]
    exact hdisj_as μ hμ k hk_out k' hne
  refine (tail_disjoint_unstable_count_and_jordan_bound
    (hasCompactDispersion_bbm hc hT_pos μ) hQ ⟨zero_le_one, le_rfl⟩ (by simp) hβ0 K htail).congr
    ?_ ?_
  · rw [bbmOperator_def, bbmHomotopy_def]
  · funext k; exact (bbmGershgorinDisk_eq_generalGershgorinDisk _ _ _ _ k).symm

end ConcretePDEApplications

end Papers.arxiv_2410_19113
