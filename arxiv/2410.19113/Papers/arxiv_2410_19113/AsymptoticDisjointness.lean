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

public import Papers.arxiv_2410_19113.QuasiperiodicOperator
public import Papers.arxiv_2410_19113.FourierPotentials
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Disjointness of Gershgorin Disks (Imaginary-Axis Separation & Convex Criteria)

This module develops the geometric imaginary-axis Gershgorin disk separation engine, midpoint
Jensen inequalities, repaired convex-derivative tail disjointness criteria, the scaling
counterexample showing necessity of the `T / (2π)` interval-width factor, and explicit power-law
dispersion thresholds (`d > 2`) for `arXiv:2410.19113v1` (Bronski, Hur, and Simpson), proved in
standard Lean axioms.

## Main declarations

* `disjoint_closedBall_imag_iff`, `disjoint_generalGershgorinDisk_iff`,
  `disjoint_gershgorinDisk_succ_of_lt`, `generalDiskLower`, `generalDiskUpper`,
  `disjoint_generalGershgorinDisk_of_forall_succ`,
  `disjoint_generalGershgorinDisk_of_tail_ordered`,
  `disjoint_generalGershgorinDisk_of_tail_antitone`: imaginary-axis disk separation and ordered
  tail-separation criteria.
* `mul_le_integral_midpoint_of_convexOn`, `mul_lt_integral_midpoint_of_strictConvexOn`,
  `disjoint_gershgorinDisk_of_convex_deriv`, `disjoint_gershgorinDisk_of_strictConvex_deriv`,
  `counterexample_unscaled_corollary23_part1`: midpoint Jensen inequalities, repaired
  convex-derivative tail disjointness criteria, and unscaled-threshold counterexample.
* `powerDispersionKStar`, `disjoint_gershgorinDisk_powerDispersion`,
  `disjoint_gershgorinDisk_of_odd_deriv_rpow`, `floquet_gt_threshold_of_kStar`,
  `floquet_sep_ge_delta`: explicit power-law dispersion thresholds (`d > 2`) for arbitrary
  wave-speed sign `c`.

## Source correspondence

* `main.tex`, Section 2, Theorem `Thm: General disjoint disc
  condition` & eq. `(2.6)` (lines 196–211): `disjoint_gershgorinDisk_succ_of_lt`,
  `disjoint_generalGershgorinDisk_of_tail_ordered`,
  `disjoint_generalGershgorinDisk_of_tail_antitone`.
* `main.tex`, Section 2, Corollary `cor: General disjoint disc
  condition` & eqs. `(2.7)`–`(2.8)` (lines 227–266): `mul_le_integral_midpoint_of_convexOn`,
  `mul_lt_integral_midpoint_of_strictConvexOn`, `disjoint_gershgorinDisk_of_convex_deriv`,
  `disjoint_gershgorinDisk_of_strictConvex_deriv`, `counterexample_unscaled_corollary23_part1`,
  `powerDispersionKStar`, `disjoint_gershgorinDisk_powerDispersion`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2410_19113

/-! ## Section 1: Imaginary-Axis Disk Disjointness and Ordered Tail Separation -/

section ImaginaryDiskDisjointness

/-- Sufficient separation condition `r₁ + r₂ < |a - b|` for two closed disks centered on the
imaginary axis to be disjoint. -/
theorem disjoint_closedBall_imag_of_add_lt {a b r₁ r₂ : ℝ} (h : r₁ + r₂ < |a - b|) :
    Disjoint (Metric.closedBall (Complex.I * (a : ℂ)) r₁)
      (Metric.closedBall (Complex.I * (b : ℂ)) r₂) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  rw [Metric.mem_closedBall, dist_eq_norm] at hz1 hz2
  have hdist : ‖Complex.I * (a : ℂ) - Complex.I * (b : ℂ)‖ = |a - b| := by
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have htri : ‖Complex.I * (a : ℂ) - Complex.I * (b : ℂ)‖ ≤
      ‖z - Complex.I * (a : ℂ)‖ + ‖z - Complex.I * (b : ℂ)‖ := by
    calc ‖Complex.I * (a : ℂ) - Complex.I * (b : ℂ)‖
        = ‖(Complex.I * (a : ℂ) - z) + (z - Complex.I * (b : ℂ))‖ := by congr 1; ring
      _ ≤ ‖Complex.I * (a : ℂ) - z‖ + ‖z - Complex.I * (b : ℂ)‖ := norm_add_le _ _
      _ = ‖z - Complex.I * (a : ℂ)‖ + ‖z - Complex.I * (b : ℂ)‖ := by rw [norm_sub_rev]
  linarith

/-- Exact characterization of disjointness of two closed disks centered on the imaginary axis with
nonnegative radii: `Disjoint B(i a, r₁) B(i b, r₂) ↔ r₁ + r₂ < |a - b|`. -/
theorem disjoint_closedBall_imag_iff {a b r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Disjoint (Metric.closedBall (Complex.I * (a : ℂ)) r₁)
      (Metric.closedBall (Complex.I * (b : ℂ)) r₂) ↔ r₁ + r₂ < |a - b| := by
  refine ⟨fun hdisj ↦ ?_, disjoint_closedBall_imag_of_add_lt⟩
  by_contra hle; push Not at hle
  let t : ℝ := max (a - r₁) (b - r₂); have hab := abs_le.mp hle
  have hmem (c r : ℝ) (hlo : c - r ≤ t) (hhi : t ≤ c + r) :
      Complex.I * (t : ℂ) ∈ Metric.closedBall (Complex.I * (c : ℂ)) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp hdisj
    (hmem a r₁ (le_max_left _ _) (max_le (by linarith) (by linarith)))
    (hmem b r₂ (le_max_right _ _) (max_le (by linarith) (by linarith)))

/-- Interval-separation characterization of disjointness of two closed disks centered on the
imaginary axis with nonnegative radii. -/
theorem disjoint_closedBall_imag_iff_interval {a b r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Disjoint (Metric.closedBall (Complex.I * (a : ℂ)) r₁)
      (Metric.closedBall (Complex.I * (b : ℂ)) r₂) ↔ a + r₁ < b - r₂ ∨ b + r₂ < a - r₁ := by
  rw [disjoint_closedBall_imag_iff hr₁ hr₂, lt_abs]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith))⟩

/-- Exact disjointness criterion for two unified Gershgorin disks (`0 ≤ qNorm`). -/
theorem disjoint_generalGershgorinDisk_iff (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ} (hq : 0 ≤ qNorm)
    (j k : ℤ) :
    Disjoint (generalGershgorinDisk γ β T μ qNorm j)
      (generalGershgorinDisk γ β T μ qNorm k) ↔
        generalGershgorinRadius β T μ qNorm j + generalGershgorinRadius β T μ qNorm k <
          |γ (floquetWaveNumber T μ j) - γ (floquetWaveNumber T μ k)| := by
  rw [generalGershgorinDisk_def, generalGershgorinDisk_def, generalGershgorinCenter_def,
    generalGershgorinCenter_def]
  exact disjoint_closedBall_imag_iff (generalGershgorinRadius_nonneg β T μ hq j)
    (generalGershgorinRadius_nonneg β T μ hq k)

/-- Exact interval-separation criterion for two unified Gershgorin disks (`0 ≤ qNorm`). -/
theorem disjoint_generalGershgorinDisk_iff_interval (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ}
    (hq : 0 ≤ qNorm) (j k : ℤ) :
    Disjoint (generalGershgorinDisk γ β T μ qNorm j)
      (generalGershgorinDisk γ β T μ qNorm k) ↔
        γ (floquetWaveNumber T μ j) + generalGershgorinRadius β T μ qNorm j <
            γ (floquetWaveNumber T μ k) - generalGershgorinRadius β T μ qNorm k ∨
          γ (floquetWaveNumber T μ k) + generalGershgorinRadius β T μ qNorm k <
            γ (floquetWaveNumber T μ j) - generalGershgorinRadius β T μ qNorm j := by
  rw [generalGershgorinDisk_def, generalGershgorinDisk_def, generalGershgorinCenter_def,
    generalGershgorinCenter_def]
  exact disjoint_closedBall_imag_iff_interval (generalGershgorinRadius_nonneg β T μ hq j)
    (generalGershgorinRadius_nonneg β T μ hq k)

/-- Exact disjointness criterion for two dispersive Gershgorin disks `gershgorinDisk`. -/
theorem disjoint_gershgorinDisk_iff (ω : ℝ → ℝ) (c T μ : ℝ) {qNorm : ℝ} (hq : 0 ≤ qNorm)
    (j k : ℤ) :
    Disjoint (gershgorinDisk ω c T μ qNorm j) (gershgorinDisk ω c T μ qNorm k) ↔
      (|floquetWaveNumber T μ j| + |floquetWaveNumber T μ k|) * qNorm <
        |(ω (floquetWaveNumber T μ j) + c * floquetWaveNumber T μ j) -
          (ω (floquetWaveNumber T μ k) + c * floquetWaveNumber T μ k)| := by
  simp only [gershgorinDisk_eq_generalGershgorinDisk]
  rw [disjoint_generalGershgorinDisk_iff _ _ T μ hq j k, generalGershgorinRadius_def,
    generalGershgorinRadius_def, id_eq, id_eq, add_mul]

/-- **Adjacent disk disjointness condition**: if the center separation between modes `k + 1` and
`k` strictly exceeds the sum of their radii (`0 ≤ qNorm`), then `D_k(μ)` and `D_{k+1}(μ)` are
disjoint. -/
theorem disjoint_gershgorinDisk_succ_of_lt (ω : ℝ → ℝ) (c T μ : ℝ) {qNorm : ℝ} (hq : 0 ≤ qNorm)
    (k : ℤ)
    (hsep : (|floquetWaveNumber T μ (k + 1)| + |floquetWaveNumber T μ k|) * qNorm <
      |ω (floquetWaveNumber T μ (k + 1)) + c * floquetWaveNumber T μ (k + 1) -
        ω (floquetWaveNumber T μ k) - c * floquetWaveNumber T μ k|) :
    Disjoint (gershgorinDisk ω c T μ qNorm k) (gershgorinDisk ω c T μ qNorm (k + 1)) := by
  rw [disjoint_gershgorinDisk_iff ω c T μ hq k (k + 1), abs_sub_comm,
    add_comm |floquetWaveNumber T μ k|]
  convert hsep using 2; ring

/-- Lower imaginary-axis interval endpoint `γ(ξ_m) - r_m` of the `m`-th unified Gershgorin disk.
-/
def generalDiskLower (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (m : ℤ) : ℝ :=
  γ (floquetWaveNumber T μ m) - generalGershgorinRadius β T μ qNorm m

/-- Definitional formula for `generalDiskLower`. -/
theorem generalDiskLower_def (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (m : ℤ) :
    generalDiskLower γ β T μ qNorm m =
      γ (floquetWaveNumber T μ m) - generalGershgorinRadius β T μ qNorm m := by rfl

/-- Upper imaginary-axis interval endpoint `γ(ξ_m) + r_m` of the `m`-th unified Gershgorin disk.
-/
def generalDiskUpper (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (m : ℤ) : ℝ :=
  γ (floquetWaveNumber T μ m) + generalGershgorinRadius β T μ qNorm m

/-- Definitional formula for `generalDiskUpper`. -/
theorem generalDiskUpper_def (γ β : ℝ → ℝ) (T μ qNorm : ℝ) (m : ℤ) :
    generalDiskUpper γ β T μ qNorm m =
      γ (floquetWaveNumber T μ m) + generalGershgorinRadius β T μ qNorm m := by rfl

private theorem generalDiskLower_le_generalDiskUpper (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ}
    (hq : 0 ≤ qNorm) (m : ℤ) :
    generalDiskLower γ β T μ qNorm m ≤ generalDiskUpper γ β T μ qNorm m := by
  rw [generalDiskLower_def, generalDiskUpper_def]
  linarith [generalGershgorinRadius_nonneg β T μ hq m]

private theorem upper_lt_lower_of_tail_step (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ} (hq : 0 ≤ qNorm)
    {a : ℤ} (hstep : ∀ m : ℤ, a ≤ m →
      generalDiskUpper γ β T μ qNorm m < generalDiskLower γ β T μ qNorm (m + 1))
    {m₁ m₂ : ℤ} (hm₁ : a ≤ m₁) (hlt : m₁ < m₂) :
    generalDiskUpper γ β T μ qNorm m₁ < generalDiskLower γ β T μ qNorm m₂ := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m₂ = m₁ + (d + 1 : ℕ) := ⟨(m₂ - m₁ - 1).toNat, by omega⟩
  induction d with
  | zero => simpa using hstep m₁ hm₁
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := generalDiskLower_le_generalDiskUpper γ β T μ hq (m₁ + (d + 1 : ℕ))
    have h3 := hstep (m₁ + (d + 1 : ℕ)) (by omega)
    rw [show (m₁ + (d + 1 + 1 : ℕ) : ℤ) = m₁ + (d + 1 : ℕ) + 1 by omega]; linarith

private theorem upper_lt_lower_of_tail_step_le (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ}
    (hq : 0 ≤ qNorm) {b : ℤ} (hstep : ∀ m : ℤ, m ≤ b - 1 →
      generalDiskUpper γ β T μ qNorm m < generalDiskLower γ β T μ qNorm (m + 1))
    {m₁ m₂ : ℤ} (hm₂ : m₂ ≤ b) (hlt : m₁ < m₂) :
    generalDiskUpper γ β T μ qNorm m₁ < generalDiskLower γ β T μ qNorm m₂ := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m₁ = m₂ - (d + 1 : ℕ) := ⟨(m₂ - m₁ - 1).toNat, by omega⟩
  induction d with
  | zero =>
    rw [show m₂ - (0 + 1 : ℕ) = m₂ - 1 by omega]
    simpa [sub_add_cancel] using hstep (m₂ - 1) (by omega)
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := generalDiskLower_le_generalDiskUpper γ β T μ hq (m₂ - (d + 1 : ℕ))
    have h3 := hstep (m₂ - (d + 1 + 1 : ℕ)) (by omega)
    rw [show m₂ - (d + 1 + 1 : ℕ) + 1 = m₂ - (d + 1 : ℕ) by omega] at h3; linarith

private theorem disjoint_of_generalDiskUpper_lt_lower (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ}
    (hq : 0 ≤ qNorm) {j k : ℤ}
    (h : generalDiskUpper γ β T μ qNorm j < generalDiskLower γ β T μ qNorm k ∨
      generalDiskUpper γ β T μ qNorm k < generalDiskLower γ β T μ qNorm j) :
    Disjoint (generalGershgorinDisk γ β T μ qNorm j)
      (generalGershgorinDisk γ β T μ qNorm k) := by
  rw [disjoint_generalGershgorinDisk_iff_interval γ β T μ hq j k]
  simpa only [generalDiskUpper_def, generalDiskLower_def] using h

/-- **Global ordered-chain disjointness**: if `U(m) < L(m + 1)` for every `m : ℤ`, then all
unified Gershgorin disks are pairwise disjoint. -/
theorem disjoint_generalGershgorinDisk_of_forall_succ (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ}
    (hq : 0 ≤ qNorm)
    (hstep : ∀ m : ℤ,
      generalDiskUpper γ β T μ qNorm m < generalDiskLower γ β T μ qNorm (m + 1)) :
    ∀ k k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk γ β T μ qNorm k)
        (generalGershgorinDisk γ β T μ qNorm k') := by
  intro k k' hne
  apply disjoint_of_generalDiskUpper_lt_lower γ β T μ hq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right; exact upper_lt_lower_of_tail_step γ β T μ hq (fun m _ ↦ hstep m) (le_refl k') hlt
  · left; exact upper_lt_lower_of_tail_step γ β T μ hq (fun m _ ↦ hstep m) (le_refl k) hgt

/-- **Ordered tail separation criterion (increasing dispersion)**: given `kSub ≤ kStar` such that
`U(m) < L(m + 1)` on the upper tail `m ≥ kStar` and lower tail `m ≤ kSub - 1`, and every central
disk `j ∈ [kSub, kStar]` satisfies `U(j) < L(kStar + 1)` and `U(kSub - 1) < L(j)`, every tail
disk `k > kStar` or `k < kSub` is disjoint from all other disks. -/
theorem disjoint_generalGershgorinDisk_of_tail_ordered (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ}
    (hq : 0 ≤ qNorm) {kSub kStar : ℤ} (hk_le : kSub ≤ kStar)
    (hUpper : ∀ m : ℤ, kStar ≤ m →
      generalDiskUpper γ β T μ qNorm m < generalDiskLower γ β T μ qNorm (m + 1))
    (hLower : ∀ m : ℤ, m ≤ kSub - 1 →
      generalDiskUpper γ β T μ qNorm m < generalDiskLower γ β T μ qNorm (m + 1))
    (hMid : ∀ j ∈ Finset.Icc kSub kStar,
      generalDiskUpper γ β T μ qNorm j < generalDiskLower γ β T μ qNorm (kStar + 1) ∧
      generalDiskUpper γ β T μ qNorm (kSub - 1) < generalDiskLower γ β T μ qNorm j) :
    ∀ k : ℤ, (k > kStar ∨ k < kSub) → ∀ k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk γ β T μ qNorm k)
        (generalGershgorinDisk γ β T μ qNorm k') := by
  have hTailCross :
      generalDiskUpper γ β T μ qNorm (kSub - 1) < generalDiskLower γ β T μ qNorm (kStar + 1) := by
    have hm := hMid kSub (Finset.mem_Icc.mpr ⟨le_rfl, hk_le⟩)
    have h2 := generalDiskLower_le_generalDiskUpper γ β T μ hq kSub; linarith
  have hLo_ge : ∀ m : ℤ, kStar + 1 ≤ m →
      generalDiskLower γ β T μ qNorm (kStar + 1) ≤ generalDiskLower γ β T μ qNorm m := fun m hm ↦
    eq_or_lt_of_le hm |>.elim (fun h ↦ h ▸ le_rfl) fun hgt ↦
      (generalDiskLower_le_generalDiskUpper γ β T μ hq (kStar + 1)).trans
        (upper_lt_lower_of_tail_step γ β T μ hq hUpper (by omega) hgt).le
  have hUp_le : ∀ m : ℤ, m ≤ kSub - 1 →
      generalDiskUpper γ β T μ qNorm m ≤ generalDiskUpper γ β T μ qNorm (kSub - 1) := fun m hm ↦
    eq_or_lt_of_le hm |>.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (upper_lt_lower_of_tail_step_le γ β T μ hq hLower (by omega : kSub - 1 ≤ kSub) hlt).le.trans
        (generalDiskLower_le_generalDiskUpper γ β T μ hq (kSub - 1))
  intro k hk k' hne
  apply disjoint_of_generalDiskUpper_lt_lower γ β T μ hq
  rcases hk with hk_hi | hk_lo
  · by_cases hk'1 : k < k'
    · exact Or.inl (upper_lt_lower_of_tail_step γ β T μ hq hUpper (by omega) hk'1)
    · have hk'_lt : k' < k := lt_of_le_of_ne (not_lt.mp hk'1) hne
      refine Or.inr ?_
      by_cases hk'2 : kStar ≤ k'
      · exact upper_lt_lower_of_tail_step γ β T μ hq hUpper hk'2 hk'_lt
      · by_cases hk'3 : kSub ≤ k'
        · linarith [(hMid k' (Finset.mem_Icc.mpr ⟨hk'3, by omega⟩)).1, hLo_ge k (by omega)]
        · linarith [hUp_le k' (by omega), hLo_ge k (by omega)]
  · by_cases hk'1 : k' < k
    · exact Or.inr (upper_lt_lower_of_tail_step_le γ β T μ hq hLower (by omega) hk'1)
    · have hk_lt' : k < k' := lt_of_le_of_ne (not_lt.mp hk'1) hne.symm
      refine Or.inl ?_
      by_cases hk'2 : k' ≤ kSub
      · exact upper_lt_lower_of_tail_step_le γ β T μ hq hLower hk'2 hk_lt'
      · by_cases hk'3 : k' ≤ kStar
        · linarith [(hMid k' (Finset.mem_Icc.mpr ⟨by omega, hk'3⟩)).2, hUp_le k (by omega)]
        · linarith [hUp_le k (by omega), hLo_ge k' (by omega)]

/-- **Fold-overlap counterexample to Theorem 2.2 (`Thm: General disjoint disc condition`)**:
for `ω(ξ) = ξ³`, `c = -13`, `T = 2π`, `μ = 0`, `qNorm = 1`, `kSub = -2`, and `kStar = 2`,
adjacent tail disks `D_k(0)` and `D_{k+1}(0)` are disjoint for every `k > 2` and every `k < -2`,
yet the interior disk `D_{-2}(0) = closedBall (18i) 2` (`-2 ∈ [-2, 2]`) and the upper-tail disk
`D_4(0) = closedBall (12i) 4` (`4 > 2`) overlap at `16i`. -/
theorem counterexample_theorem22_fold_overlap :
    let ω : ℝ → ℝ := fun ξ ↦ ξ ^ 3
    let T : ℝ := 2 * Real.pi
    let c : ℝ := -13
    let qNorm : ℝ := 1
    let kSub : ℤ := -2
    let kStar : ℤ := 2
    (∀ k : ℤ, kStar < k →
      Disjoint (gershgorinDisk ω c T 0 qNorm k) (gershgorinDisk ω c T 0 qNorm (k + 1))) ∧
    (∀ k : ℤ, k < kSub →
      Disjoint (gershgorinDisk ω c T 0 qNorm k) (gershgorinDisk ω c T 0 qNorm (k + 1))) ∧
    (Complex.I * 16 ∈ gershgorinDisk ω c T 0 qNorm (-2) ∩ gershgorinDisk ω c T 0 qNorm 4) := by
  dsimp only
  have hxi (m : ℤ) : floquetWaveNumber (2 * Real.pi) 0 m = (m : ℝ) := by
    rw [floquetWaveNumber_def]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_⟩
  · refine disjoint_gershgorinDisk_succ_of_lt _ (-13) (2 * Real.pi) 0 zero_le_one k ?_
    rw [hxi, hxi]; push_cast
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by nlinarith)]
    nlinarith
  · refine disjoint_gershgorinDisk_succ_of_lt _ (-13) (2 * Real.pi) 0 zero_le_one k ?_
    rw [hxi, hxi]; push_cast
    have hk3 : (k : ℝ) ≤ -3 := by exact_mod_cast (by omega : k ≤ -3)
    have hsq : 0 ≤ ((k : ℝ) + 3) ^ 2 := sq_nonneg _
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_pos (by nlinarith)]
    nlinarith
  · rw [mem_gershgorinDisk_iff, gershgorinCenter_def, hxi (-2)]
    have hdiff : Complex.I * 16 - (Complex.I * ((((-2 : ℤ) : ℝ) ^ 3 : ℝ) : ℂ) +
        Complex.I * ((-13 : ℝ) : ℂ) * (((-2 : ℤ) : ℝ) : ℂ)) = Complex.I * ((-2 : ℝ) : ℂ) := by
      push_cast; norm_num; ring
    rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; norm_num
  · rw [mem_gershgorinDisk_iff, gershgorinCenter_def, hxi 4]
    have hdiff : Complex.I * 16 - (Complex.I * ((((4 : ℤ) : ℝ) ^ 3 : ℝ) : ℂ) +
        Complex.I * ((-13 : ℝ) : ℂ) * (((4 : ℤ) : ℝ) : ℂ)) = Complex.I * ((4 : ℝ) : ℂ) := by
      push_cast; norm_num; ring
    rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; norm_num

/-- **Ordered tail separation criterion (decreasing dispersion, e.g. BBM with `c < 0`)**:
mirror image of `disjoint_generalGershgorinDisk_of_tail_ordered` under reversed imaginary-axis
ordering `U(m + 1) < L(m)`. -/
theorem disjoint_generalGershgorinDisk_of_tail_antitone (γ β : ℝ → ℝ) (T μ : ℝ) {qNorm : ℝ}
    (hq : 0 ≤ qNorm) {kSub kStar : ℤ} (hk_le : kSub ≤ kStar)
    (hUpper : ∀ m : ℤ, kStar ≤ m →
      generalDiskUpper γ β T μ qNorm (m + 1) < generalDiskLower γ β T μ qNorm m)
    (hLower : ∀ m : ℤ, m ≤ kSub - 1 →
      generalDiskUpper γ β T μ qNorm (m + 1) < generalDiskLower γ β T μ qNorm m)
    (hMid : ∀ j ∈ Finset.Icc kSub kStar,
      generalDiskUpper γ β T μ qNorm (kStar + 1) < generalDiskLower γ β T μ qNorm j ∧
      generalDiskUpper γ β T μ qNorm j < generalDiskLower γ β T μ qNorm (kSub - 1)) :
    ∀ k : ℤ, (k > kStar ∨ k < kSub) → ∀ k' : ℤ, k' ≠ k →
      Disjoint (generalGershgorinDisk γ β T μ qNorm k)
        (generalGershgorinDisk γ β T μ qNorm k') := by
  have hneg := disjoint_generalGershgorinDisk_of_tail_ordered (-γ) β T μ hq hk_le
    (fun m hm ↦ by
      simp only [generalDiskUpper_def, generalDiskLower_def, Pi.neg_apply]
      have := hUpper m hm; simp only [generalDiskUpper_def, generalDiskLower_def] at this; linarith)
    (fun m hm ↦ by
      simp only [generalDiskUpper_def, generalDiskLower_def, Pi.neg_apply]
      have := hLower m hm; simp only [generalDiskUpper_def, generalDiskLower_def] at this; linarith)
    (fun j hj ↦ by
      obtain ⟨h1, h2⟩ := hMid j hj
      simp only [generalDiskUpper_def, generalDiskLower_def, Pi.neg_apply] at h1 h2 ⊢
      exact ⟨by linarith, by linarith⟩)
  intro k hk k' hne
  have hd := hneg k hk k' hne
  rw [disjoint_generalGershgorinDisk_iff (-γ) β T μ hq k k'] at hd
  rw [disjoint_generalGershgorinDisk_iff γ β T μ hq k k']
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hd

end ImaginaryDiskDisjointness

/-! ## Section 2: Midpoint Jensen Inequality and Convex-Derivative Criteria -/

section MidpointJensenAndConvexDeriv

/-- **Midpoint Jensen inequality**: if `g` is convex and continuous on `[a, b]` (`a < b`), then
`(b - a) * g ((a + b) / 2) ≤ ∫ x in a..b, g x`. -/
theorem mul_le_integral_midpoint_of_convexOn {g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} (hab : a < b)
    (hs : Set.Icc a b ⊆ s) (hg : ConvexOn ℝ s g) (hcont : ContinuousOn g (Set.Icc a b)) :
    (b - a) * g ((a + b) / 2) ≤ ∫ x in a..b, g x := by
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hrefl : (∫ x in a..b, g (a + b - x)) = ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_comp_sub_left g (a + b)]; simp
  have hrefl_int : IntervalIntegrable (fun x ↦ g (a + b - x)) volume a b :=
    (hcont.comp (continuous_const.sub continuous_id).continuousOn fun x hx ↦
      ⟨by dsimp; linarith [hx.1, hx.2], by dsimp; linarith [hx.1, hx.2]⟩).intervalIntegrable_of_Icc
        (μ := volume) hab.le
  have himono := intervalIntegral.integral_mono_on hab.le
    (intervalIntegrable_const (μ := (volume : Measure ℝ)) (a := a) (b := b)
      (c := 2 * g ((a + b) / 2)))
    (hint.add hrefl_int) fun x hx ↦ by
      have hx' : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have hconv := hg.2 (hs hx) (hs hx') (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 by
        simp only [smul_eq_mul]; ring, smul_eq_mul, smul_eq_mul] at hconv
      linarith
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint hrefl_int, hrefl,
    smul_eq_mul] at himono
  linarith

/-- **Strict midpoint Jensen inequality**: if `g` is strictly convex and continuous on `[a, b]`
(`a < b`), then `(b - a) * g ((a + b) / 2) < ∫ x in a..b, g x`. -/
theorem mul_lt_integral_midpoint_of_strictConvexOn {g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} (hab : a < b)
    (hs : Set.Icc a b ⊆ s) (hg : StrictConvexOn ℝ s g) (hcont : ContinuousOn g (Set.Icc a b)) :
    (b - a) * g ((a + b) / 2) < ∫ x in a..b, g x := by
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hrefl : (∫ x in a..b, g (a + b - x)) = ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_comp_sub_left g (a + b)]; simp
  have hrefl_int : IntervalIntegrable (fun x ↦ g (a + b - x)) volume a b :=
    (hcont.comp (continuous_const.sub continuous_id).continuousOn fun x hx ↦
      ⟨by dsimp; linarith [hx.1, hx.2], by dsimp; linarith [hx.1, hx.2]⟩).intervalIntegrable_of_Icc
        (μ := volume) hab.le
  let h : ℝ → ℝ := fun x ↦ g x + g (a + b - x) - 2 * g ((a + b) / 2)
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    (hcont.add (hcont.comp (continuous_const.sub continuous_id).continuousOn fun x hx ↦
      ⟨by dsimp; linarith [hx.1, hx.2],
       by dsimp; linarith [hx.1, hx.2]⟩)).sub continuousOn_const
  have hh_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ h x := fun x hx ↦ by
    have hx' : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    have hconv := hg.convexOn.2 (hs hx) (hs hx') (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 by
      simp only [smul_eq_mul]; ring, smul_eq_mul, smul_eq_mul] at hconv
    simp only [h]; linarith
  have hha_pos : 0 < h a := by
    have hconv := hg.2 (hs ⟨le_rfl, hab.le⟩) (hs ⟨by linarith, by linarith⟩)
      (by linarith : a ≠ a + b - a) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (a + b - a) = (a + b) / 2 by
      simp only [smul_eq_mul]; ring, smul_eq_mul, smul_eq_mul] at hconv
    simp only [h]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hh_cont a ⟨le_rfl, hab.le⟩))
    (h a / 2) (half_pos hha_pos)
  let c' : ℝ := min b (a + δ / 2)
  have hac' : a < c' := lt_min hab (by linarith); have hc'b : c' ≤ b := min_le_left _ _
  have hh_int1 :=
    (hh_cont.mono (Set.Icc_subset_Icc_right hc'b)).intervalIntegrable_of_Icc (μ := volume) hac'.le
  have hh_int2 :=
    (hh_cont.mono (Set.Icc_subset_Icc_left hac'.le)).intervalIntegrable_of_Icc (μ := volume) hc'b
  have h1 : (c' - a) * (h a / 2) ≤ ∫ x in a..c', h x := by
    have hm := intervalIntegral.integral_mono_on hac'.le
      (intervalIntegrable_const (μ := (volume : Measure ℝ)) (a := a) (b := c') (c := h a / 2))
      hh_int1 fun x hx ↦ by
        have hdist : dist x a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          linarith [hx.2, min_le_right b (a + δ / 2)]
        have hball := hδ ⟨hx.1, hx.2.trans hc'b⟩ hdist; rw [Real.dist_eq] at hball
        linarith [(abs_lt.mp hball).1]
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
  have h2 : 0 ≤ ∫ x in c'..b, h x := by
    simpa using intervalIntegral.integral_mono_on hc'b
      (intervalIntegrable_const (μ := (volume : Measure ℝ)) (a := c') (b := b) (c := (0 : ℝ)))
      hh_int2 fun x hx ↦ hh_nonneg x ⟨hac'.le.trans hx.1, hx.2⟩
  have h_pos_int : 0 < ∫ x in a..b, h x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hh_int1 hh_int2]
    linarith [mul_pos (sub_pos.mpr hac') (half_pos hha_pos)]
  have hh_eq : (∫ x in a..b, h x) =
      (∫ x in a..b, g x) + (∫ x in a..b, g (a + b - x)) - (b - a) * (2 * g ((a + b) / 2)) := by
    simp only [h]
    rw [intervalIntegral.integral_sub (hint.add hrefl_int)
        (intervalIntegrable_const (μ := (volume : Measure ℝ))),
      intervalIntegral.integral_add hint hrefl_int, intervalIntegral.integral_const, smul_eq_mul]
  rw [hh_eq, hrefl] at h_pos_int; linarith

private theorem continuousOn_Ici_zero_of_monotoneOn_convexOn {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) g) :
    ContinuousOn g (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
  · rw [ContinuousWithinAt]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t : ℝ ↦ g 0 + t * (g 1 - g 0)) (𝓝[Set.Ici 0] 0) (𝓝 (g 0)) by
        have h : Tendsto (fun t : ℝ ↦ g 0 + t * (g 1 - g 0)) (𝓝 0) (𝓝 (g 0 + 0 * (g 1 - g 0))) :=
          tendsto_const_nhds.add (continuousAt_id.mul tendsto_const_nhds)
        simpa using h.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hmono (by simp) ht ht)
      (by
        filter_upwards [Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with t ht
        have hcv := hconv.2 (by simp : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
          (sub_nonneg.mpr ht.2) ht.1 (by ring)
        rw [show (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t by simp [smul_eq_mul],
          smul_eq_mul, smul_eq_mul] at hcv
        linarith)
  · have hcont_int := hconv.continuousOn_interior; rw [interior_Ici] at hcont_int
    exact ((hcont_int x hx_pos).continuousAt (Ioi_mem_nhds hx_pos)).continuousWithinAt

private theorem even_deriv_of_odd {ω : ℝ → ℝ} (hω : Function.Odd ω) (hdiff : Differentiable ℝ ω)
    (x : ℝ) : deriv ω (-x) = deriv ω x := by
  have hc := ((hdiff (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
  have h1 : HasDerivAt (fun t ↦ -ω (-t)) (deriv ω (-x)) x := by
    convert hc using 1
    · ext t; simp
    · simp
  have heq : (fun t ↦ -ω (-t)) = ω := funext fun t ↦ by rw [hω t]; ring
  rw [heq] at h1; exact h1.deriv.symm

private theorem continuous_deriv_of_odd_monotone_convex {ω : ℝ → ℝ} (hω : Function.Odd ω)
    (hdiff : Differentiable ℝ ω) {c : ℝ}
    (hmono : MonotoneOn (fun ξ ↦ deriv ω ξ + c) (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun ξ ↦ deriv ω ξ + c)) :
    Continuous (deriv ω) := by
  have hd_nonneg : ContinuousOn (deriv ω) (Set.Ici 0) := by
    rw [show deriv ω = fun ξ ↦ (deriv ω ξ + c) - c from funext fun _ ↦ by ring]
    exact (continuousOn_Ici_zero_of_monotoneOn_convexOn hmono hconv).sub continuousOn_const
  have hd_nonpos : ContinuousOn (deriv ω) (Set.Iic 0) := by
    rw [show deriv ω = fun ξ ↦ deriv ω (-ξ) from funext fun ξ ↦ (even_deriv_of_odd hω hdiff ξ).symm]
    exact hd_nonneg.comp continuous_neg.continuousOn fun _ hξ ↦ neg_nonneg.mpr hξ
  rw [← continuousOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ici 0 := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
    exact le_total x 0
  rw [huniv]
  exact hd_nonpos.union_of_isClosed hd_nonneg isClosed_Iic isClosed_Ici

private theorem integral_add_const_eq_sub {ω : ℝ → ℝ} (hcont : Continuous (deriv ω))
    (hdiff : Differentiable ℝ ω) (c a b : ℝ) :
    (∫ x in a..b, (deriv ω x + c)) = (ω b + c * b) - (ω a + c * a) := by
  have hint : IntervalIntegrable (fun x ↦ deriv ω x + c) volume a b :=
    (hcont.add continuous_const).intervalIntegrable (μ := volume) a b
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ ω t + c * t) (deriv ω x + c) x :=
    fun x _ ↦ by
      have h := (hdiff x).hasDerivAt.add ((hasDerivAt_id x).const_mul c)
      convert h using 1
      · ext t; simp
      · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

private theorem exists_support_slope_convexOn_Ici {g : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) g)
    (hmono : MonotoneOn g (Set.Ici 0)) {p : ℝ} (hp : 0 < p) :
    ∃ s : ℝ, 0 ≤ s ∧ (∀ ξ : ℝ, 0 ≤ ξ → g p + s * (ξ - p) ≤ g ξ) := by
  let S : Set ℝ := {r : ℝ | ∃ u : ℝ, 0 ≤ u ∧ u < p ∧ r = (g p - g u) / (p - u)}
  have hS_ne : S.Nonempty := ⟨(g p - g 0) / (p - 0), 0, le_rfl, hp, rfl⟩
  have hS_bdd : BddAbove S := ⟨(g (p + 1) - g p) / ((p + 1) - p), by
    rintro r ⟨u, hu0, hup, rfl⟩
    exact hconv.slope_mono_adjacent hu0 (by linarith : (0 : ℝ) ≤ p + 1) hup (by linarith)⟩
  refine ⟨sSup S, (div_nonneg (sub_nonneg.mpr (hmono (by simp) hp.le hp.le))
      (sub_nonneg.mpr hp.le)).trans (le_csSup hS_bdd ⟨0, le_rfl, hp, rfl⟩), fun ξ hξ ↦ ?_⟩
  rcases lt_trichotomy ξ p with hlt | rfl | hgt
  · have hmul := mul_le_mul_of_nonneg_right (le_csSup hS_bdd ⟨ξ, hξ, hlt, rfl⟩)
      (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp
  · have hle := csSup_le hS_ne fun r ⟨u, hu0, hup, heq⟩ ↦
      heq ▸ hconv.slope_mono_adjacent hu0 hξ hup hgt
    have hmul := mul_le_mul_of_nonneg_left hle (sub_pos.mpr hgt).le
    rw [mul_div_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

private theorem exists_support_slope_strictConvexOn_Ici {g : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Set.Ici 0) g) (hmono : MonotoneOn g (Set.Ici 0)) {p : ℝ}
    (hp : 0 < p) :
    ∃ s : ℝ, 0 ≤ s ∧ (∀ ξ : ℝ, 0 ≤ ξ → g p + s * (ξ - p) ≤ g ξ) ∧
      (∀ ξ : ℝ, p < ξ → g p + s * (ξ - p) < g ξ) := by
  let S : Set ℝ := {r : ℝ | ∃ u : ℝ, 0 ≤ u ∧ u < p ∧ r = (g p - g u) / (p - u)}
  have hS_ne : S.Nonempty := ⟨(g p - g 0) / (p - 0), 0, le_rfl, hp, rfl⟩
  have hS_bdd : BddAbove S := ⟨(g (p + 1) - g p) / ((p + 1) - p), by
    rintro r ⟨u, hu0, hup, rfl⟩
    exact hconv.convexOn.slope_mono_adjacent hu0 (by linarith : (0 : ℝ) ≤ p + 1) hup (by linarith)⟩
  refine ⟨sSup S, (div_nonneg (sub_nonneg.mpr (hmono (by simp) hp.le hp.le))
      (sub_nonneg.mpr hp.le)).trans (le_csSup hS_bdd ⟨0, le_rfl, hp, rfl⟩),
    fun ξ hξ ↦ ?_, fun ξ hgt ↦ ?_⟩
  · rcases lt_trichotomy ξ p with hlt | rfl | hgt
    · have hmul := mul_le_mul_of_nonneg_right (le_csSup hS_bdd ⟨ξ, hξ, hlt, rfl⟩)
        (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
    · simp
    · have hle := csSup_le hS_ne fun r ⟨u, hu0, hup, heq⟩ ↦
        heq ▸ hconv.convexOn.slope_mono_adjacent hu0 hξ hup hgt
      have hmul := mul_le_mul_of_nonneg_left hle (sub_pos.mpr hgt).le
      rw [mul_div_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith
  · let w : ℝ := (p + ξ) / 2
    have hpw : p < w := by dsimp [w]; linarith
    have hs_le_w := csSup_le hS_ne fun r ⟨u, hu0, hup, heq⟩ ↦
      heq ▸ hconv.convexOn.slope_mono_adjacent hu0 (hp.trans hpw).le hup hpw
    have hw_lt_ξ : (g w - g p) / (w - p) < (g ξ - g p) / (ξ - p) := by
      have hsc := hconv.2 (hp.le : p ∈ Set.Ici 0) (hp.le.trans hgt.le : ξ ∈ Set.Ici 0)
        hgt.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • ξ = w by simp only [smul_eq_mul, w]; ring,
        smul_eq_mul, smul_eq_mul] at hsc
      rw [show w - p = (ξ - p) / 2 by dsimp [w]; ring, div_div_eq_mul_div,
        mul_comm (g w - g p) 2, div_lt_div_iff_of_pos_right (by linarith)]
      linarith
    have hmul := mul_lt_mul_of_pos_left (hs_le_w.trans_lt hw_lt_ξ) (sub_pos.mpr hgt)
    rw [mul_div_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

private noncomputable def tangentLowerModel (g_p s p w : ℝ) : ℝ :=
  if g_p - s * p ≥ 0 then (g_p - s * p) * w + s / 2 * w ^ 2
  else if w ≤ p - g_p / s then 0 else s / 2 * (w - (p - g_p / s)) ^ 2

private lemma hasDerivAt_quad_linear (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t + b / 2 * t ^ 2) (a + b * x) x := by
  have h := ((hasDerivAt_id x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul (b / 2))
  convert h using 1
  · ext t; simp
  · norm_num; ring

private lemma hasDerivAt_quad_shift (s x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ s / 2 * (t - x₀) ^ 2) (s * (x - x₀)) x := by
  have h := (((hasDerivAt_id x).sub_const x₀).pow 2).const_mul (s / 2)
  convert h using 1
  · ext t; simp
  · norm_num; ring

private theorem tangentLowerModel_le_integral {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg0 : ∀ ξ : ℝ, 0 ≤ ξ → 0 ≤ g ξ) {p s : ℝ} (hp : 0 ≤ p) (_hs : 0 ≤ s)
    (hsupp : ∀ ξ : ℝ, 0 ≤ ξ → g p + s * (ξ - p) ≤ g ξ) {w : ℝ} (hw : 0 ≤ w) :
    tangentLowerModel (g p) s p w ≤ ∫ ξ in 0..w, g ξ := by
  have hint := hg_cont.intervalIntegrable (μ := volume) 0 w
  have hlin_int (a b : ℝ) : IntervalIntegrable (fun ξ ↦ g p + s * (ξ - p)) volume a b :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable
        (μ := volume) a b
  rw [tangentLowerModel]
  split_ifs with hsub hwx
  · have him := intervalIntegral.integral_mono_on hw (hlin_int 0 w) hint fun ξ hξ ↦ hsupp ξ hξ.1
    have hderiv : ∀ ξ ∈ Set.uIcc 0 w,
        HasDerivAt (fun t ↦ (g p - s * p) * t + s / 2 * t ^ 2) (g p + s * (ξ - p)) ξ :=
      fun ξ _ ↦ by
        convert hasDerivAt_quad_linear (g p - s * p) s ξ using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hlin_int 0 w)] at him
    simpa using him
  · simpa using intervalIntegral.integral_mono_on hw
      (intervalIntegrable_const (μ := (volume : Measure ℝ)) (a := 0) (b := w) (c := (0 : ℝ))) hint
      fun ξ hξ ↦ hg0 ξ hξ.1
  · have hsub_lt : g p - s * p < 0 := not_le.mp hsub
    have hs_pos : 0 < s := by nlinarith [hg0 p hp]
    set x₀ : ℝ := p - g p / s
    have hx₀_nonneg : 0 ≤ x₀ := by
      have h1 : g p / s < p := (div_lt_iff₀ hs_pos).mpr (by linarith)
      linarith [div_nonneg (hg0 p hp) hs_pos.le]
    have h1 : 0 ≤ ∫ ξ in 0..x₀, g ξ := by
      simpa using intervalIntegral.integral_mono_on hx₀_nonneg
        (intervalIntegrable_const (μ := (volume : Measure ℝ)) (a := 0) (b := x₀) (c := (0 : ℝ)))
        (hg_cont.intervalIntegrable (μ := volume) 0 x₀) fun ξ hξ ↦ hg0 ξ hξ.1
    have h2 : s / 2 * (w - x₀) ^ 2 ≤ ∫ ξ in x₀..w, g ξ := by
      have him := intervalIntegral.integral_mono_on (not_le.mp hwx).le (hlin_int x₀ w)
        (hg_cont.intervalIntegrable (μ := volume) x₀ w) fun ξ hξ ↦ hsupp ξ (hx₀_nonneg.trans hξ.1)
      have hderiv : ∀ ξ ∈ Set.uIcc x₀ w,
          HasDerivAt (fun t ↦ s / 2 * (t - x₀) ^ 2) (g p + s * (ξ - p)) ξ := fun ξ _ ↦ by
        convert hasDerivAt_quad_shift s x₀ ξ using 1
        dsimp [x₀]; field_simp [hs_pos.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hlin_int x₀ w)] at him
      simpa using him
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 x₀)
      (hg_cont.intervalIntegrable (μ := volume) x₀ w)]
    linarith

private theorem tangentLowerModel_lt_integral_of_strict {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg0 : ∀ ξ : ℝ, 0 ≤ ξ → 0 ≤ g ξ) {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hsupp : ∀ ξ : ℝ, 0 ≤ ξ → g p + s * (ξ - p) ≤ g ξ)
    (hstrict : ∀ ξ : ℝ, p < ξ → g p + s * (ξ - p) < g ξ) {Y : ℝ} (hpY : p < Y) :
    tangentLowerModel (g p) s p Y < ∫ ξ in 0..Y, g ξ := by
  have hint1 := hg_cont.intervalIntegrable (μ := volume) 0 p
  have hint2 := hg_cont.intervalIntegrable (μ := volume) p Y
  have hlin2 : IntervalIntegrable (fun ξ ↦ g p + s * (ξ - p)) volume p Y :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable
        (μ := volume) p Y
  have h_gap : 0 < (∫ ξ in p..Y, g ξ) - ∫ ξ in p..Y, (g p + s * (ξ - p)) := by
    rw [← intervalIntegral.integral_sub hint2 hlin2]
    let φ : ℝ → ℝ := fun ξ ↦ g ξ - (g p + s * (ξ - p))
    have hφ_cont : Continuous φ :=
      hg_cont.sub (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    have hφ_pos : 0 < φ Y := sub_pos.mpr (hstrict Y hpY)
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp hφ_cont.continuousAt) (φ Y / 2)
      (half_pos hφ_pos)
    let c' : ℝ := max p (Y - δ / 2)
    have h1 : 0 ≤ ∫ ξ in p..c', φ ξ := by
      simpa using intervalIntegral.integral_mono_on (le_max_left p (Y - δ / 2))
        (intervalIntegrable_const (μ := (volume : Measure ℝ)) (a := p) (b := c') (c := (0 : ℝ)))
        (hφ_cont.intervalIntegrable (μ := volume) p c') fun ξ hξ ↦
          sub_nonneg.mpr (hsupp ξ (hp.trans hξ.1))
    have hc'Y : c' < Y := max_lt hpY (by linarith)
    have h2 : (Y - c') * (φ Y / 2) ≤ ∫ ξ in c'..Y, φ ξ := by
      have hm := intervalIntegral.integral_mono_on hc'Y.le
        (intervalIntegrable_const (μ := (volume : Measure ℝ)) (a := c') (b := Y) (c := φ Y / 2))
        (hφ_cont.intervalIntegrable (μ := volume) c' Y) fun ξ hξ ↦ by
          have hdist : dist ξ Y < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hξ.2)]
            linarith [hξ.1, le_max_right p (Y - δ / 2)]
          have hball := hδ hdist; rw [Real.dist_eq] at hball
          linarith [(abs_lt.mp hball).1]
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) p c')
      (hφ_cont.intervalIntegrable (μ := volume) c' Y)]
    linarith [mul_pos (sub_pos.mpr hc'Y) (half_pos hφ_pos)]
  have hp_le := tangentLowerModel_le_integral hg_cont hg0 hp hs hsupp hp
  rw [tangentLowerModel] at hp_le ⊢
  split_ifs with hsub hYx₀
  · have hderiv : ∀ ξ ∈ Set.uIcc p Y,
        HasDerivAt (fun t ↦ (g p - s * p) * t + s / 2 * t ^ 2) (g p + s * (ξ - p)) ξ :=
      fun ξ _ ↦ by convert hasDerivAt_quad_linear (g p - s * p) s ξ using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin2] at h_gap
    rw [ite_eq_left hsub] at hp_le
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; linarith
  · have hsub_lt : g p - s * p < 0 := not_le.mp hsub
    have hs_pos : 0 < s := by nlinarith [hg0 p hp]
    exfalso; linarith [div_nonneg (hg0 p hp) hs_pos.le]
  · have hsub_lt : g p - s * p < 0 := not_le.mp hsub
    have hs_pos : 0 < s := by nlinarith [hg0 p hp]
    have hderiv : ∀ ξ ∈ Set.uIcc p Y,
        HasDerivAt (fun t ↦ s / 2 * (t - (p - g p / s)) ^ 2) (g p + s * (ξ - p)) ξ :=
      fun ξ _ ↦ by
        convert hasDerivAt_quad_shift s (p - g p / s) ξ using 1
        field_simp [hs_pos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin2] at h_gap
    split_ifs at hp_le with hpx₀
    · have hx₀_eq : p - g p / s = p := by linarith [div_nonneg (hg0 p hp) hs_pos.le]
      rw [hx₀_eq] at h_gap ⊢
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero] at h_gap
      have h0p : 0 ≤ ∫ ξ in 0..p, g ξ := by
        simpa using intervalIntegral.integral_mono_on hp
          (intervalIntegrable_const (μ := (volume : Measure ℝ)) (a := 0) (b := p) (c := (0 : ℝ)))
          hint1 fun ξ hξ ↦ hg0 ξ hξ.1
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; linarith

private theorem tangentLowerModel_cross_ineq {g_p s p Δ qNorm x Y : ℝ}
    (hs0 : 0 ≤ s) (hΔ : 0 < Δ) (hp : Δ ≤ p) (hq : 0 ≤ qNorm) (hgp : 2 * p / Δ * qNorm ≤ g_p)
    (hx : 0 ≤ x) (hY : 3 / 2 * Δ ≤ Y)
    (hgeom : (x + Y ≤ 2 * p ∧ Δ / 2 ≤ Y - p) ∨ (x + Y = 2 * p + Δ ∧ Δ ≤ Y - p) ∨
      (x + Y = 2 * p + Δ ∧ p < x ∧ p < Y ∧ x - p + (Y - p) = Δ)) :
    qNorm * (x + Y) ≤ tangentLowerModel g_p s p x + tangentLowerModel g_p s p Y ∧
      (2 * p / Δ * qNorm < g_p →
        qNorm * (x + Y) < tangentLowerModel g_p s p x + tangentLowerModel g_p s p Y) := by
  have hp_pos : 0 < p := hΔ.trans_le hp
  have hg_nonneg : 0 ≤ g_p := (by positivity : 0 ≤ 2 * p / Δ * qNorm).trans hgp
  by_cases hsub : g_p - s * p ≥ 0
  · rw [tangentLowerModel, tangentLowerModel, ite_eq_left hsub, ite_eq_left hsub]
    have hxy_sq : Δ * (x + Y) < x ^ 2 + Y ^ 2 := by
      nlinarith [sq_nonneg (x - Δ / 2), sq_nonneg (Y - Δ / 2)]
    have h1 : s / 2 * (Δ * (x + Y)) ≤ s / 2 * (x ^ 2 + Y ^ 2) :=
      mul_le_mul_of_nonneg_left hxy_sq.le (by positivity)
    have h2 : s * (p - Δ / 2) ≤ g_p - g_p * (Δ / (2 * p)) := by
      have hsp : s ≤ g_p / p := (le_div_iff₀ hp_pos).mpr (by linarith)
      have hm := mul_le_mul_of_nonneg_right hsp (by linarith : 0 ≤ p - Δ / 2)
      have heq : g_p / p * (p - Δ / 2) = g_p - g_p * (Δ / (2 * p)) := by
        field_simp [hp_pos.ne']
      linarith
    have h4 : (g_p - s * (p - Δ / 2)) * (x + Y) =
        (g_p - s * p) * (x + Y) + s / 2 * (Δ * (x + Y)) := by ring
    have hfac : (2 * p / Δ * qNorm) * (Δ / (2 * p)) = qNorm := by
      field_simp [hΔ.ne', hp_pos.ne']
    have hdiv_nonneg : 0 ≤ Δ / (2 * p) := by positivity
    have hdiv_pos : 0 < Δ / (2 * p) := by positivity
    refine ⟨?_, fun hstrict ↦ ?_⟩
    · have hm := mul_le_mul_of_nonneg_right hgp hdiv_nonneg
      rw [hfac] at hm
      have h5 := mul_le_mul_of_nonneg_right (by linarith : qNorm ≤ g_p - s * (p - Δ / 2))
        (by linarith : 0 ≤ x + Y)
      linarith
    · have hm := mul_lt_mul_of_pos_right hstrict hdiv_pos
      rw [hfac] at hm
      have h5 := mul_lt_mul_of_pos_right (by linarith : qNorm < g_p - s * (p - Δ / 2))
        (by linarith : 0 < x + Y)
      linarith
  · rw [tangentLowerModel, tangentLowerModel, ite_eq_right hsub, ite_eq_right hsub]
    have hsub_lt : g_p - s * p < 0 := not_le.mp hsub
    have hs_pos : 0 < s := by nlinarith
    have h_amgm (w : ℝ) : 2 * (w - p) * g_p ≤ s / 2 * (w - (p - g_p / s)) ^ 2 := by
      have hdiff_eq : s / 2 * (w - (p - g_p / s)) ^ 2 - 2 * (w - p) * g_p =
          s / 2 * ((w - p) - g_p / s) ^ 2 := by field_simp [hs_pos.ne']; ring
      linarith [show 0 ≤ s / 2 * ((w - p) - g_p / s) ^ 2 by positivity]
    have h_nonneg_piece (w : ℝ) :
        0 ≤ if w ≤ p - g_p / s then 0 else s / 2 * (w - (p - g_p / s)) ^ 2 := by
      split_ifs <;> positivity
    rcases eq_or_lt_of_le hg_nonneg with h0 | hg_pos
    · have hq0 : qNorm = 0 := by
        have hpos : 0 < 2 * p / Δ := by positivity
        nlinarith [mul_nonneg hpos.le hq]
      refine ⟨?_, fun hstrict ↦ by exfalso; linarith [show 0 ≤ 2 * p / Δ * qNorm by positivity]⟩
      rw [hq0, zero_mul]; linarith [h_nonneg_piece x, h_nonneg_piece Y]
    · have hx₀_lt_p : p - g_p / s < p := by linarith [div_pos hg_pos hs_pos]
      rcases hgeom with ⟨hxy, hYp⟩ | ⟨hxy, hYp⟩ | ⟨hxy, hxp, hYp, hsum⟩
      · have hYx₀ : ¬ (Y ≤ p - g_p / s) := not_le.mpr (hx₀_lt_p.trans (by linarith))
        rw [ite_eq_right hYx₀]
        have hY_low := h_amgm Y
        have hsimp : 2 * (Δ / 2) * (2 * p / Δ * qNorm) = 2 * p * qNorm := by field_simp [hΔ.ne']
        have hbound : qNorm * (x + Y) ≤ 2 * p * qNorm := by nlinarith
        refine ⟨?_, fun hstrict ↦ ?_⟩
        · have hle := mul_le_mul_of_nonneg_left hgp (by linarith : 0 ≤ 2 * (Δ / 2))
          have hYp' : 2 * (Δ / 2) * g_p ≤ 2 * (Y - p) * g_p := by nlinarith
          linarith [h_nonneg_piece x]
        · have hlt := mul_lt_mul_of_pos_left hstrict (by linarith : 0 < 2 * (Δ / 2))
          have hYp' : 2 * (Δ / 2) * g_p ≤ 2 * (Y - p) * g_p := by nlinarith
          linarith [h_nonneg_piece x]
      · have hYx₀ : ¬ (Y ≤ p - g_p / s) := not_le.mpr (hx₀_lt_p.trans (by linarith))
        rw [ite_eq_right hYx₀]
        have hY_low := h_amgm Y
        have hsimp : 2 * Δ * (2 * p / Δ * qNorm) = 4 * p * qNorm := by
          field_simp [hΔ.ne']; ring
        have hbound : qNorm * (x + Y) ≤ 4 * p * qNorm := by nlinarith
        refine ⟨?_, fun hstrict ↦ ?_⟩
        · have hle := mul_le_mul_of_nonneg_left hgp (by positivity : 0 ≤ 2 * Δ)
          have hYp' : 2 * Δ * g_p ≤ 2 * (Y - p) * g_p := by nlinarith
          linarith [h_nonneg_piece x]
        · have hlt := mul_lt_mul_of_pos_left hstrict (by positivity : 0 < 2 * Δ)
          have hYp' : 2 * Δ * g_p ≤ 2 * (Y - p) * g_p := by nlinarith
          linarith [h_nonneg_piece x]
      · have hxx₀ : ¬ (x ≤ p - g_p / s) := not_le.mpr (hx₀_lt_p.trans hxp)
        have hYx₀ : ¬ (Y ≤ p - g_p / s) := not_le.mpr (hx₀_lt_p.trans hYp)
        rw [ite_eq_right hxx₀, ite_eq_right hYx₀]
        have hx_low := h_amgm x; have hY_low := h_amgm Y
        have hsimp : 2 * Δ * (2 * p / Δ * qNorm) = 4 * p * qNorm := by
          field_simp [hΔ.ne']; ring
        have hadd : 2 * (x - p) * g_p + 2 * (Y - p) * g_p = 2 * Δ * g_p := by
          linear_combination 2 * g_p * hsum
        have hbound : qNorm * (x + Y) ≤ 4 * p * qNorm := by nlinarith
        refine ⟨?_, fun hstrict ↦ ?_⟩
        · have hle := mul_le_mul_of_nonneg_left hgp (by positivity : 0 ≤ 2 * Δ)
          linarith
        · have hlt := mul_lt_mul_of_pos_left hstrict (by positivity : 0 < 2 * Δ)
          linarith

private theorem odd_integral_eq_sum_pos {ω : ℝ → ℝ} (hω : Function.Odd ω)
    (hcont : Continuous (deriv ω)) (hdiff : Differentiable ℝ ω) (c : ℝ) {x Y : ℝ} :
    (ω Y + c * Y) - (ω (-x) + c * (-x)) =
      (∫ ξ in 0..Y, (deriv ω ξ + c)) + (∫ ξ in 0..x, (deriv ω ξ + c)) := by
  have h0 : ω 0 = 0 := by have := hω 0; simp only [neg_zero] at this; linarith
  have hY := integral_add_const_eq_sub hcont hdiff c 0 Y
  have hx := integral_add_const_eq_sub hcont hdiff c 0 x
  rw [h0, mul_zero, add_zero, sub_zero] at hY hx; rw [hY, hx, hω x]; ring

private theorem convex_deriv_tail_and_central_step {T qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm)
    {ω : ℝ → ℝ} (hω : Function.Odd ω) (hdiff : Differentiable ℝ ω) (c : ℝ)
    (hg0 : 0 ≤ deriv ω 0 + c)
    (hmono : MonotoneOn (fun ξ ↦ deriv ω ξ + c) (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun ξ ↦ deriv ω ξ + c))
    {kStar : ℤ} (hkStar : 0 < kStar)
    (h_mid_step : ∀ a b : ℝ, 0 ≤ a → a < b → b - a = 2 * Real.pi / T →
      2 * Real.pi * (kStar : ℝ) / T ≤ (a + b) / 2 →
      (b + a) * qNorm < ∫ ξ in a..b, (deriv ω ξ + c))
    (h_cross_ineq : ∀ x Y : ℝ, 0 ≤ x →
      let Δ := 2 * Real.pi / T; let p := Δ * (kStar : ℝ)
      3 / 2 * Δ ≤ Y → p < Y →
      ((x + Y ≤ 2 * p ∧ Δ / 2 ≤ Y - p) ∨ (x + Y = 2 * p + Δ ∧ Δ ≤ Y - p) ∨
        (x + Y = 2 * p + Δ ∧ p < x ∧ p < Y ∧ x - p + (Y - p) = Δ)) →
      qNorm * (x + Y) < (∫ ξ in 0..x, (deriv ω ξ + c)) + (∫ ξ in 0..Y, (deriv ω ξ + c))) :
    ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k : ℤ, kStar + 1 ≤ |k| → ∀ k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk ω c T μ qNorm k) (gershgorinDisk ω c T μ qNorm k') := by
  let γ : ℝ → ℝ := fun ξ ↦ ω ξ + c * ξ
  let Δ : ℝ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  have hkStar1 : (1 : ℝ) ≤ (kStar : ℝ) := by exact_mod_cast hkStar
  have hcont := continuous_deriv_of_odd_monotone_convex hω hdiff hmono hconv
  have hγ_mono : Monotone γ := fun a b hab ↦ by
    rw [← sub_nonneg]
    change (ω b + c * b) - (ω a + c * a) ≥ 0
    rw [← integral_add_const_eq_sub hcont hdiff c a b]
    exact intervalIntegral.integral_nonneg hab fun x _ ↦ by
      have hx_eq : deriv ω x + c = deriv ω |x| + c := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
        · rw [abs_of_nonpos hx, even_deriv_of_odd hω hdiff x]
      rw [hx_eq]; exact hg0.trans (hmono (by simp) (abs_nonneg x) (abs_nonneg x))
  have h_tail_pos : ∀ m : ℤ, kStar ≤ m → ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      generalDiskUpper γ id T μ qNorm m < generalDiskLower γ id T μ qNorm (m + 1) := by
    intro m hm μ hμ
    have ha : 0 ≤ floquetWaveNumber T μ m := by
      rw [floquetWaveNumber_def]
      have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hkStar.trans_le hm
      exact mul_nonneg hΔ.le (by linarith [hμ.1])
    have hab := floquetWaveNumber_strictMono hT μ (by omega : m < m + 1)
    have hmid : 2 * Real.pi * (kStar : ℝ) / T ≤
        (floquetWaveNumber T μ m + floquetWaveNumber T μ (m + 1)) / 2 := by
      rw [floquetWaveNumber_def, floquetWaveNumber_def]
      have hm' : (kStar : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : (kStar : ℝ) ≤ ((m : ℝ) + μ + ((m + 1 : ℤ) : ℝ) + μ) / 2 := by
        push_cast; linarith [hμ.1]
      rw [show 2 * Real.pi * (kStar : ℝ) / T = 2 * Real.pi / T * (kStar : ℝ) by ring]
      convert mul_le_mul_of_nonneg_left h1 hΔ.le using 1; ring
    have hsep := h_mid_step _ _ ha hab (by rw [floquetWaveNumber_succ]; ring) hmid
    have hint := integral_add_const_eq_sub hcont hdiff c (floquetWaveNumber T μ m)
      (floquetWaveNumber T μ (m + 1))
    rw [generalDiskUpper_def, generalDiskLower_def, generalGershgorinRadius_def,
      generalGershgorinRadius_def, id_eq, id_eq, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab.le)]
    linarith
  have h_tail_neg : ∀ m : ℤ, m ≤ -kStar - 1 → ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      generalDiskUpper γ id T μ qNorm m < generalDiskLower γ id T μ qNorm (m + 1) := by
    intro m hm μ hμ
    have hb_neg : floquetWaveNumber T μ (m + 1) < 0 := by
      rw [floquetWaveNumber_def]
      have hm' : (m : ℝ) ≤ -(kStar : ℝ) - 1 := by exact_mod_cast hm
      exact mul_neg_of_pos_of_neg hΔ (by push_cast; linarith [hμ.2, hkStar1])
    have hab := floquetWaveNumber_strictMono hT μ (by omega : m < m + 1)
    have hmid : 2 * Real.pi * (kStar : ℝ) / T ≤
        (-floquetWaveNumber T μ (m + 1) + -floquetWaveNumber T μ m) / 2 := by
      rw [floquetWaveNumber_def, floquetWaveNumber_def]
      have hm' : (m : ℝ) ≤ -(kStar : ℝ) - 1 := by exact_mod_cast hm
      have h1 : (kStar : ℝ) ≤ (-(((m + 1 : ℤ) : ℝ) + μ) + -((m : ℝ) + μ)) / 2 := by
        push_cast; linarith [hμ.2]
      rw [show 2 * Real.pi * (kStar : ℝ) / T = 2 * Real.pi / T * (kStar : ℝ) by ring]
      convert mul_le_mul_of_nonneg_left h1 hΔ.le using 1; ring
    have hsep := h_mid_step (-floquetWaveNumber T μ (m + 1)) (-floquetWaveNumber T μ m)
      (neg_pos.mpr hb_neg).le (neg_lt_neg hab) (by rw [floquetWaveNumber_succ]; ring) hmid
    have hint := integral_add_const_eq_sub hcont hdiff c (-floquetWaveNumber T μ (m + 1))
      (-floquetWaveNumber T μ m)
    rw [hω (floquetWaveNumber T μ m), hω (floquetWaveNumber T μ (m + 1))] at hint
    rw [generalDiskUpper_def, generalDiskLower_def, generalGershgorinRadius_def,
      generalGershgorinRadius_def, id_eq, id_eq, abs_of_neg hb_neg, abs_of_neg (hab.trans hb_neg)]
    linarith
  intro μ hμ k hk k' hne
  rw [gershgorinDisk_eq_generalGershgorinDisk, gershgorinDisk_eq_generalGershgorinDisk]
  refine disjoint_generalGershgorinDisk_of_tail_ordered γ id T μ hq (by omega : -kStar ≤ kStar)
    (fun m hm ↦ h_tail_pos m hm μ hμ) (fun m hm ↦ h_tail_neg m hm μ hμ) (fun j hj ↦ ?_)
    k (by rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) k' hne
  have hj_bounds := Finset.mem_Icc.mp hj
  have hξ_kStar_pos : 0 < floquetWaveNumber T μ kStar := by
    rw [floquetWaveNumber_def]; exact mul_pos hΔ (by linarith [hμ.1, hkStar1])
  have hξ_neg_kStar : floquetWaveNumber T μ (-kStar) < 0 := by
    rw [floquetWaveNumber_def]; push_cast
    exact mul_neg_of_pos_of_neg hΔ (by linarith [hμ.2, hkStar1])
  have h_pos_tail := h_tail_pos kStar le_rfl μ hμ
  have h_neg_tail := h_tail_neg (-kStar - 1) le_rfl μ hμ
  rw [show (-kStar - 1 : ℤ) + 1 = -kStar by omega] at h_neg_tail
  refine ⟨?_, ?_⟩
  · by_cases hj0 : floquetWaveNumber T μ j < 0
    · have hY_ge : 3 / 2 * Δ ≤ floquetWaveNumber T μ (kStar + 1) := by
        rw [floquetWaveNumber_def]; push_cast; nlinarith [hμ.1, hkStar1]
      have hpY : Δ * (kStar : ℝ) < floquetWaveNumber T μ (kStar + 1) := by
        rw [floquetWaveNumber_def]; push_cast; nlinarith [hμ.1]
      have hgeom : (let x := -floquetWaveNumber T μ j; let Y := floquetWaveNumber T μ (kStar + 1);
          (x + Y ≤ 2 * (Δ * kStar) ∧ Δ / 2 ≤ Y - Δ * kStar) ∨
          (x + Y = 2 * (Δ * kStar) + Δ ∧ Δ ≤ Y - Δ * kStar) ∨
          (x + Y = 2 * (Δ * kStar) + Δ ∧ Δ * kStar < x ∧ Δ * kStar < Y ∧
            x - Δ * kStar + (Y - Δ * kStar) = Δ)) := by
        dsimp only
        have hx_eq : -floquetWaveNumber T μ j = Δ * (-(j : ℝ) - μ) := by
          rw [floquetWaveNumber_def]; ring
        have hY_eq : floquetWaveNumber T μ (kStar + 1) = Δ * ((kStar : ℝ) + 1 + μ) := by
          rw [floquetWaveNumber_def]; push_cast; ring
        have hYp_eq : floquetWaveNumber T μ (kStar + 1) - Δ * (kStar : ℝ) = Δ * (1 + μ) := by
          rw [hY_eq]; ring
        by_cases hj_lo : -kStar + 1 ≤ j
        · refine Or.inl ⟨?_, by rw [hYp_eq]; nlinarith [hμ.1]⟩
          rw [hx_eq, hY_eq]
          have : -(j : ℝ) + (kStar : ℝ) + 1 ≤ 2 * (kStar : ℝ) := by
            exact_mod_cast (by omega : -j + kStar + 1 ≤ 2 * kStar)
          nlinarith
        · have hj_eq : j = -kStar := by omega
          subst hj_eq
          by_cases hμ0 : 0 ≤ μ
          · exact Or.inr (Or.inl ⟨by rw [hx_eq, hY_eq, Int.cast_neg]; ring,
              by rw [hYp_eq]; nlinarith⟩)
          · have hμ_neg : μ < 0 := not_le.mp hμ0
            exact Or.inr (Or.inr ⟨by rw [hx_eq, hY_eq, Int.cast_neg]; ring,
              by rw [hx_eq, Int.cast_neg]; nlinarith, by rw [hY_eq]; nlinarith [hμ.1],
              by rw [hx_eq, hY_eq, Int.cast_neg]; ring⟩)
      have hc := h_cross_ineq (-floquetWaveNumber T μ j) (floquetWaveNumber T μ (kStar + 1))
        (neg_pos.mpr hj0).le hY_ge hpY hgeom
      have hint := odd_integral_eq_sum_pos hω hcont hdiff c
        (x := -floquetWaveNumber T μ j) (Y := floquetWaveNumber T μ (kStar + 1))
      rw [neg_neg] at hint
      have hξ_succ_pos : 0 < floquetWaveNumber T μ (kStar + 1) :=
        hξ_kStar_pos.trans (floquetWaveNumber_strictMono hT μ (by omega : kStar < kStar + 1))
      rw [generalDiskUpper_def, generalDiskLower_def, generalGershgorinRadius_def,
        generalGershgorinRadius_def, id_eq, id_eq, abs_of_neg hj0, abs_of_pos hξ_succ_pos]
      change γ (floquetWaveNumber T μ j) + -floquetWaveNumber T μ j * qNorm <
        γ (floquetWaveNumber T μ (kStar + 1)) - floquetWaveNumber T μ (kStar + 1) * qNorm
      linarith
    · have hj_le : floquetWaveNumber T μ j ≤ floquetWaveNumber T μ kStar :=
        eq_or_lt_of_le hj_bounds.2 |>.elim (fun h ↦ h ▸ le_rfl)
          fun h ↦ (floquetWaveNumber_strictMono hT μ h).le
      have hU_le : generalDiskUpper γ id T μ qNorm j ≤ generalDiskUpper γ id T μ qNorm kStar := by
        rw [generalDiskUpper_def, generalDiskUpper_def, generalGershgorinRadius_def,
          generalGershgorinRadius_def, id_eq, id_eq, abs_of_nonneg (not_lt.mp hj0),
          abs_of_pos hξ_kStar_pos]
        nlinarith [hγ_mono hj_le]
      exact hU_le.trans_lt h_pos_tail
  · by_cases hj0 : 0 ≤ floquetWaveNumber T μ j
    · have hY_ge : 3 / 2 * Δ ≤ -floquetWaveNumber T μ (-kStar - 1) := by
        rw [floquetWaveNumber_def]; push_cast; nlinarith [hμ.2, hkStar1]
      have hpY : Δ * (kStar : ℝ) < -floquetWaveNumber T μ (-kStar - 1) := by
        rw [floquetWaveNumber_def]; push_cast; nlinarith [hμ.2]
      have hgeom : (let x := floquetWaveNumber T μ j; let Y := -floquetWaveNumber T μ (-kStar - 1);
          (x + Y ≤ 2 * (Δ * kStar) ∧ Δ / 2 ≤ Y - Δ * kStar) ∨
          (x + Y = 2 * (Δ * kStar) + Δ ∧ Δ ≤ Y - Δ * kStar) ∨
          (x + Y = 2 * (Δ * kStar) + Δ ∧ Δ * kStar < x ∧ Δ * kStar < Y ∧
            x - Δ * kStar + (Y - Δ * kStar) = Δ)) := by
        dsimp only
        have hx_eq : floquetWaveNumber T μ j = Δ * ((j : ℝ) + μ) := floquetWaveNumber_def T μ j
        have hY_eq : -floquetWaveNumber T μ (-kStar - 1) = Δ * ((kStar : ℝ) + 1 - μ) := by
          rw [floquetWaveNumber_def]; push_cast; ring
        have hYp_eq : -floquetWaveNumber T μ (-kStar - 1) - Δ * (kStar : ℝ) = Δ * (1 - μ) := by
          rw [hY_eq]; ring
        by_cases hj_hi : j ≤ kStar - 1
        · refine Or.inl ⟨?_, by rw [hYp_eq]; nlinarith [hμ.2]⟩
          rw [hx_eq, hY_eq]
          have : (j : ℝ) + (kStar : ℝ) + 1 ≤ 2 * (kStar : ℝ) := by
            exact_mod_cast (by omega : j + kStar + 1 ≤ 2 * kStar)
          nlinarith
        · have hj_eq : j = kStar := by omega
          subst hj_eq
          by_cases hμ0 : μ ≤ 0
          · exact Or.inr (Or.inl ⟨by rw [hx_eq, hY_eq]; ring, by rw [hYp_eq]; nlinarith⟩)
          · have hμ_pos : 0 < μ := not_le.mp hμ0
            exact Or.inr (Or.inr ⟨by rw [hx_eq, hY_eq]; ring, by rw [hx_eq]; nlinarith,
              by rw [hY_eq]; nlinarith [hμ.2], by rw [hx_eq, hY_eq]; ring⟩)
      have hc := h_cross_ineq (floquetWaveNumber T μ j) (-floquetWaveNumber T μ (-kStar - 1))
        hj0 hY_ge hpY hgeom
      have hint := odd_integral_eq_sum_pos hω hcont hdiff c
        (x := -floquetWaveNumber T μ (-kStar - 1)) (Y := floquetWaveNumber T μ j)
      rw [neg_neg] at hint
      have hξ_kSub_neg : floquetWaveNumber T μ (-kStar - 1) < 0 :=
        (floquetWaveNumber_strictMono hT μ (by omega : (-kStar - 1 : ℤ) < -kStar)).trans
          hξ_neg_kStar
      rw [generalDiskUpper_def, generalDiskLower_def, generalGershgorinRadius_def,
        generalGershgorinRadius_def, id_eq, id_eq, abs_of_neg hξ_kSub_neg, abs_of_nonneg hj0]
      change γ (floquetWaveNumber T μ (-kStar - 1)) + -floquetWaveNumber T μ (-kStar - 1) * qNorm <
        γ (floquetWaveNumber T μ j) - floquetWaveNumber T μ j * qNorm
      linarith
    · have hkSub_le : floquetWaveNumber T μ (-kStar) ≤ floquetWaveNumber T μ j :=
        eq_or_lt_of_le hj_bounds.1 |>.elim (fun h ↦ h ▸ le_rfl)
          fun h ↦ (floquetWaveNumber_strictMono hT μ h).le
      have hL_le : generalDiskLower γ id T μ qNorm (-kStar) ≤
          generalDiskLower γ id T μ qNorm j := by
        rw [generalDiskLower_def, generalDiskLower_def, generalGershgorinRadius_def,
          generalGershgorinRadius_def, id_eq, id_eq, abs_of_neg hξ_neg_kStar,
          abs_of_neg (not_le.mp hj0)]
        nlinarith [hγ_mono hkSub_le]
      exact h_neg_tail.trans_le hL_le

/-- **Repaired convex-derivative tail disjointness criterion (strict dominance)**:
if `0 < T`, `0 ≤ qNorm`, `ω : ℝ → ℝ` is odd and differentiable with `g(ξ) = deriv ω ξ + c`
satisfying `0 ≤ g(0)`, monotonicity and convexity on `[0, ∞)`, and strict midpoint dominance
`(T / π) * κ * qNorm < deriv ω κ + c` for all `κ ≥ 2π kStar / T` (`kStar > 0`), then for every
`μ ∈ (-1/2, 1/2]` and every `k : ℤ` with `kStar + 1 ≤ |k|`, `D_k(μ)` is disjoint from `D_{k'}(μ)`
for all `k' ≠ k`. -/
theorem disjoint_gershgorinDisk_of_convex_deriv {T qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm)
    {ω : ℝ → ℝ} (hω : Function.Odd ω) (hdiff : Differentiable ℝ ω) (c : ℝ)
    (hg0 : 0 ≤ deriv ω 0 + c)
    (hmono : MonotoneOn (fun ξ ↦ deriv ω ξ + c) (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun ξ ↦ deriv ω ξ + c))
    {kStar : ℤ} (hkStar : 0 < kStar)
    (hdom : ∀ κ : ℝ, 2 * Real.pi * (kStar : ℝ) / T ≤ κ →
      (T / Real.pi) * κ * qNorm < deriv ω κ + c) :
    ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k : ℤ, kStar + 1 ≤ |k| → ∀ k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk ω c T μ qNorm k) (gershgorinDisk ω c T μ qNorm k') := by
  let g : ℝ → ℝ := fun ξ ↦ deriv ω ξ + c
  have hcont_g : Continuous g :=
    (continuous_deriv_of_odd_monotone_convex hω hdiff hmono hconv).add continuous_const
  have hg_nonneg : ∀ ξ : ℝ, 0 ≤ ξ → 0 ≤ g ξ := fun ξ hξ ↦ hg0.trans (hmono (by simp) hξ hξ)
  let Δ : ℝ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  let p : ℝ := Δ * (kStar : ℝ)
  have hp_ge_Δ : Δ ≤ p := le_mul_of_one_le_right hΔ.le (by exact_mod_cast hkStar)
  have hp_pos : 0 < p := hΔ.trans_le hp_ge_Δ
  have hgp_strict : 2 * p / Δ * qNorm < g p := by
    have hp_eq : p = 2 * Real.pi * (kStar : ℝ) / T := by dsimp [p, Δ]; ring
    have hcoeff : 2 * p / Δ * qNorm = (T / Real.pi) * p * qNorm := by
      dsimp [Δ]; field_simp [hT.ne', Real.pi_ne_zero]
    rw [hcoeff]; exact hdom p hp_eq.symm.le
  obtain ⟨s, hs0, hsupp⟩ := exists_support_slope_convexOn_Ici hconv hmono hp_pos
  refine convex_deriv_tail_and_central_step hT hq hω hdiff c hg0 hmono hconv hkStar
    (fun a b ha hab hlen hmid ↦ ?_) (fun x Y hx hY _ hgeom ↦ ?_)
  · have hjensen := mul_le_integral_midpoint_of_convexOn hab
      (fun ξ hξ ↦ ha.trans hξ.1) hconv hcont_g.continuousOn
    have hlen_mul : (b - a) * ((T / Real.pi) * ((a + b) / 2) * qNorm) = (b + a) * qNorm := by
      rw [hlen]; field_simp [hT.ne', Real.pi_ne_zero]; ring
    have hlt := mul_lt_mul_of_pos_left (hdom ((a + b) / 2) hmid) (sub_pos.mpr hab)
    rw [hlen_mul] at hlt; exact hlt.trans_le hjensen
  · have hpx := tangentLowerModel_le_integral hcont_g hg_nonneg hp_pos.le hs0 hsupp hx
    have hpY := tangentLowerModel_le_integral hcont_g hg_nonneg hp_pos.le hs0 hsupp
      (by linarith : 0 ≤ Y)
    have htan := (tangentLowerModel_cross_ineq hs0 hΔ hp_ge_Δ hq hgp_strict.le hx hY hgeom).2
      hgp_strict
    linarith

/-- **Repaired convex-derivative tail disjointness criterion (strict convexity + non-strict
dominance)**: replaces strict midpoint dominance by `(T / π) * κ * qNorm ≤ deriv ω κ + c` when
`ξ ↦ deriv ω ξ + c` is strictly convex on `[0, ∞)`. -/
theorem disjoint_gershgorinDisk_of_strictConvex_deriv {T qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm)
    {ω : ℝ → ℝ} (hω : Function.Odd ω) (hdiff : Differentiable ℝ ω) (c : ℝ)
    (hg0 : 0 ≤ deriv ω 0 + c)
    (hmono : MonotoneOn (fun ξ ↦ deriv ω ξ + c) (Set.Ici 0))
    (hsconv : StrictConvexOn ℝ (Set.Ici 0) (fun ξ ↦ deriv ω ξ + c))
    {kStar : ℤ} (hkStar : 0 < kStar)
    (hdom : ∀ κ : ℝ, 2 * Real.pi * (kStar : ℝ) / T ≤ κ →
      (T / Real.pi) * κ * qNorm ≤ deriv ω κ + c) :
    ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k : ℤ, kStar + 1 ≤ |k| → ∀ k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk ω c T μ qNorm k) (gershgorinDisk ω c T μ qNorm k') := by
  let g : ℝ → ℝ := fun ξ ↦ deriv ω ξ + c
  have hconv := hsconv.convexOn
  have hcont_g : Continuous g :=
    (continuous_deriv_of_odd_monotone_convex hω hdiff hmono hconv).add continuous_const
  have hg_nonneg : ∀ ξ : ℝ, 0 ≤ ξ → 0 ≤ g ξ := fun ξ hξ ↦ hg0.trans (hmono (by simp) hξ hξ)
  let Δ : ℝ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  let p : ℝ := Δ * (kStar : ℝ)
  have hp_ge_Δ : Δ ≤ p := le_mul_of_one_le_right hΔ.le (by exact_mod_cast hkStar)
  have hp_pos : 0 < p := hΔ.trans_le hp_ge_Δ
  have hgp_le : 2 * p / Δ * qNorm ≤ g p := by
    have hp_eq : p = 2 * Real.pi * (kStar : ℝ) / T := by dsimp [p, Δ]; ring
    have hcoeff : 2 * p / Δ * qNorm = (T / Real.pi) * p * qNorm := by
      dsimp [Δ]; field_simp [hT.ne', Real.pi_ne_zero]
    rw [hcoeff]; exact hdom p hp_eq.symm.le
  obtain ⟨s, hs0, hsupp, hstrict⟩ := exists_support_slope_strictConvexOn_Ici hsconv hmono hp_pos
  refine convex_deriv_tail_and_central_step hT hq hω hdiff c hg0 hmono hconv hkStar
    (fun a b ha hab hlen hmid ↦ ?_) (fun x Y hx hY hpY hgeom ↦ ?_)
  · have hjensen := mul_lt_integral_midpoint_of_strictConvexOn hab
      (fun ξ hξ ↦ ha.trans hξ.1) hsconv hcont_g.continuousOn
    have hlen_mul : (b - a) * ((T / Real.pi) * ((a + b) / 2) * qNorm) = (b + a) * qNorm := by
      rw [hlen]; field_simp [hT.ne', Real.pi_ne_zero]; ring
    have hle := mul_le_mul_of_nonneg_left (hdom ((a + b) / 2) hmid) (sub_pos.mpr hab).le
    rw [hlen_mul] at hle; exact hle.trans_lt hjensen
  · have hpx := tangentLowerModel_le_integral hcont_g hg_nonneg hp_pos.le hs0 hsupp hx
    have hpY_gt := tangentLowerModel_lt_integral_of_strict hcont_g hg_nonneg hp_pos.le hs0 hsupp
      hstrict hpY
    have htan := (tangentLowerModel_cross_ineq hs0 hΔ hp_ge_Δ hq hgp_le hx hY hgeom).1
    linarith

/-- **Scaling counterexample to the unscaled midpoint condition**: at `T = 20π`, `ω(ξ) = ξ³`,
`c = 1/100`, `kStar = 1`, and `qNorm = 3/20`, the unscaled inequality `2 κ qNorm < deriv ω κ + c`
holds for all `κ ≥ 2π kStar / T = 1/10`, yet `(0 : ℂ)` belongs to both `D₂(0)` and `D₀(0)`
(with `|2| ≥ kStar + 1`). -/
theorem counterexample_unscaled_corollary23_part1 :
    let ω : ℝ → ℝ := fun ξ ↦ ξ ^ 3
    let T : ℝ := 20 * Real.pi
    let c : ℝ := 1 / 100
    let kStar : ℤ := 1
    let qNorm : ℝ := 3 / 20
    (∀ κ : ℝ, 2 * Real.pi * (kStar : ℝ) / T ≤ κ → 2 * κ * qNorm < deriv ω κ + c) ∧
      (0 : ℂ) ∈ gershgorinDisk ω c T 0 qNorm 2 ∩ gershgorinDisk ω c T 0 qNorm 0 := by
  dsimp only; refine ⟨fun κ _ ↦ ?_, ?_, ?_⟩
  · rw [show deriv (fun ξ : ℝ ↦ ξ ^ 3) κ = 3 * κ ^ 2 by simp]
    nlinarith [sq_nonneg (κ - 1 / 20)]
  · rw [mem_gershgorinDisk_iff, gershgorinCenter_def, floquetWaveNumber_def]
    have hxi : 2 * Real.pi / (20 * Real.pi) * ((2 : ℝ) + 0) = 1 / 5 := by
      field_simp [Real.pi_ne_zero]; norm_num
    rw [Int.cast_ofNat, hxi, zero_sub, norm_neg]
    have hcenter : ‖Complex.I * (((1 / 5 : ℝ) ^ 3 : ℝ) : ℂ) +
        Complex.I * ((1 / 100 : ℝ) : ℂ) * ((1 / 5 : ℝ) : ℂ)‖ = 1 / 100 := by
      rw [show Complex.I * (((1 / 5 : ℝ) ^ 3 : ℝ) : ℂ) +
          Complex.I * ((1 / 100 : ℝ) : ℂ) * ((1 / 5 : ℝ) : ℂ) =
          Complex.I * ((1 / 100 : ℝ) : ℂ) by push_cast; norm_num; ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      norm_num
    rw [hcenter]; norm_num
  · rw [mem_gershgorinDisk_iff, gershgorinCenter_def, floquetWaveNumber_zero_zero]; simp

/-- Explicit asymptotic disjointness threshold `k*` for power-law dispersion `ω(ξ) = sign(ξ)|ξ|^d`
(`d > 2`), incorporating the Floquet straddling margin `+ 1/2` and fold-clearing guard for `c < 0`.
-/
def powerDispersionKStar (d c T qNorm : ℝ) : ℝ :=
  (T / (2 * Real.pi)) *
    max (2 * Real.pi / T)
      (max (2 * max 1 (qNorm - c))
        (2 * ((4 * (2 * qNorm + max (-c) 0)) / (d * (2 * Real.pi / T))) ^ (1 / (d - 2)))) +
    1 / 2

/-- Definitional formula for `powerDispersionKStar`. -/
theorem powerDispersionKStar_def (d c T qNorm : ℝ) :
    powerDispersionKStar d c T qNorm =
      (T / (2 * Real.pi)) *
        max (2 * Real.pi / T)
          (max (2 * max 1 (qNorm - c))
            (2 * ((4 * (2 * qNorm + max (-c) 0)) /
              (d * (2 * Real.pi / T))) ^ (1 / (d - 2)))) + 1 / 2 := by rfl

private theorem rpow_sub_rpow_ge_of_le {d Δ x y : ℝ} (hd : 2 < d) (hΔ : 0 < Δ) (hx : Δ < x)
    (hy0 : 0 ≤ y) (hyx : y ≤ x - Δ) :
    (Δ / 2) * d * (x / 2) ^ (d - 1) ≤ x ^ d - y ^ d := by
  have hd1 : 0 < d - 1 := by linarith
  have hd0 : 0 < d := by linarith
  have hd_ge1 : (1 : ℝ) ≤ d := by linarith
  have hx2 : 0 < x / 2 := by linarith
  have hxΔ : x / 2 < x - Δ / 2 := by linarith
  have hy_pow : y ^ d ≤ (x - Δ / 2) ^ d := Real.rpow_le_rpow hy0 (by linarith) hd0.le
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ d)
    (fun t ↦ d * t ^ (d - 1)) (by linarith : x - Δ / 2 < x)
    (continuous_id.rpow_const fun _ ↦ Or.inr hd0.le).continuousOn
    fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hd_ge1)
  have hξ_pow : (x / 2) ^ (d - 1) ≤ ξ ^ (d - 1) :=
    Real.rpow_le_rpow hx2.le (hxΔ.trans hξ_mem.1).le hd1.le
  have hdiff_eq : x ^ d - (x - Δ / 2) ^ d = (Δ / 2) * (d * ξ ^ (d - 1)) := by
    have hmul := congrArg (· * (x - (x - Δ / 2))) hξ_eq.symm
    rw [div_mul_cancel₀ _ (by linarith : x - (x - Δ / 2) ≠ 0),
      show x - (x - Δ / 2) = Δ / 2 by ring] at hmul
    linarith
  have hmono : (Δ / 2) * d * (x / 2) ^ (d - 1) ≤ (Δ / 2) * (d * ξ ^ (d - 1)) := by
    rw [mul_assoc (Δ / 2) d]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_pow hd0.le) (by positivity)
  linarith

private theorem power_base_sep_oriented {d c T qNorm x y : ℝ} (hd : 2 < d) (hT : 0 < T)
    (hq : 0 ≤ qNorm)
    (hx_gt : max (2 * Real.pi / T)
      (max (2 * max 1 (qNorm - c))
        (2 * ((4 * (2 * qNorm + max (-c) 0)) / (d * (2 * Real.pi / T))) ^ (1 / (d - 2)))) < x) :
    (0 ≤ y ∧ y ≤ x - 2 * Real.pi / T →
        (x + y) * qNorm < (x ^ d + c * x) - (y ^ d + c * y)) ∧
      (x + 2 * Real.pi / T ≤ y →
        (x + y) * qNorm < (y ^ d + c * y) - (x ^ d + c * x)) ∧
      (y < 0 →
        (x + (-y)) * qNorm < (x ^ d + c * x) + ((-y) ^ d + c * (-y))) := by
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  have hd2 : 0 < d - 2 := by linarith
  have hd0 : 0 < d := by linarith
  have hxΔ : Δ < x := (le_max_left _ _).trans_lt hx_gt
  have hxB : 2 * max 1 (qNorm - c) < x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx_gt
  have hx0 : 0 < x := hΔ.trans hxΔ
  have hx_ge1 : 1 ≤ x := by have : (1 : ℝ) ≤ max 1 (qNorm - c) := le_max_left _ _; linarith
  have hpair_pos : ∀ a b : ℝ,
      max (2 * Real.pi / T) (max (2 * max 1 (qNorm - c))
        (2 * ((4 * (2 * qNorm + max (-c) 0)) / (d * Δ)) ^ (1 / (d - 2)))) < a →
      0 ≤ b → b ≤ a - Δ →
      (a + b) * qNorm < (a ^ d + c * a) - (b ^ d + c * b) := by
    intro a b ha_gt hb0 hba
    have haΔ : Δ < a := (le_max_left _ _).trans_lt ha_gt
    have haR : 2 * ((4 * (2 * qNorm + max (-c) 0)) / (d * Δ)) ^ (1 / (d - 2)) < a :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ha_gt
    have ha0 : 0 < a := hΔ.trans haΔ
    have hdiff := rpow_sub_rpow_ge_of_le hd hΔ haΔ hb0 hba
    have ha2_pow : (4 * (2 * qNorm + max (-c) 0)) / (d * Δ) < (a / 2) ^ (d - 2) := by
      have harg_nonneg : 0 ≤ (4 * (2 * qNorm + max (-c) 0)) / (d * Δ) := by positivity
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg harg_nonneg _)
        (by linarith : ((4 * (2 * qNorm + max (-c) 0)) / (d * Δ)) ^ (1 / (d - 2)) < a / 2) hd2
      rwa [← Real.rpow_mul harg_nonneg, one_div_mul_cancel hd2.ne', Real.rpow_one] at hpow
    have hsplit : (a / 2) ^ (d - 1) = (a / 2) * (a / 2) ^ (d - 2) := by
      rw [show d - 1 = 1 + (d - 2) by ring, Real.rpow_add (by linarith), Real.rpow_one]
    have hmain : (2 * qNorm + max (-c) 0) * a < (Δ / 2) * d * (a / 2) ^ (d - 1) := by
      rw [hsplit]
      have hlt := mul_lt_mul_of_pos_left ha2_pow (by positivity : 0 < (Δ / 2) * d * (a / 2))
      have hsimp1 : (Δ / 2) * d * (a / 2) * ((4 * (2 * qNorm + max (-c) 0)) / (d * Δ)) =
          (2 * qNorm + max (-c) 0) * a := by field_simp [hΔ.ne', hd0.ne']; ring
      linarith
    have hc_bound : -(max (-c) 0 * a) ≤ c * (a - b) := by
      rcases le_or_gt 0 c with hc0 | hc0
      · have h1 : 0 ≤ c * (a - b) := mul_nonneg hc0 (by linarith)
        have h2 : 0 ≤ max (-c) 0 * a := mul_nonneg (le_max_right _ _) ha0.le; linarith
      · rw [max_eq_left (by linarith : -c ≥ 0)]; nlinarith
    have hq_bound : (a + b) * qNorm ≤ 2 * a * qNorm := by nlinarith
    linarith
  refine ⟨fun ⟨hy0, hyx⟩ ↦ hpair_pos x y hx_gt hy0 hyx, fun hxy ↦ ?_, fun hy_neg ↦ ?_⟩
  · rw [add_comm x y]; exact hpair_pos y x (hx_gt.trans (by linarith)) hx0.le (by linarith)
  · let z := -y; have hz_pos : 0 < z := neg_pos.mpr hy_neg
    let B := max 1 (qNorm - c); have hB1 : 1 ≤ B := le_max_left _ _
    have hx_pow2 : x ^ 2 ≤ x ^ d := by
      rw [← Real.rpow_two x]; exact Real.rpow_le_rpow_of_exponent_le hx_ge1 hd.le
    have hx_low : B ^ 2 < x ^ d + c * x - x * qNorm := by
      have h1 : 2 * B * x < x ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (qNorm - c)) hx0.le
      have h3 : B ^ 2 < B * x := by nlinarith
      linarith
    have hz_high : -z ^ d + (qNorm - c) * z ≤ B ^ 2 := by
      rcases le_or_gt B z with hBz | hzB
      · have hz_pow2 : z ^ 2 ≤ z ^ d := by
          rw [← Real.rpow_two z]; exact Real.rpow_le_rpow_of_exponent_le (hB1.trans hBz) hd.le
        have h1 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (qNorm - c)) hz_pos.le
        nlinarith [sq_nonneg B]
      · have h1 : 0 ≤ z ^ d := Real.rpow_nonneg hz_pos.le d
        have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (qNorm - c)) hz_pos.le
        nlinarith
    linarith

/-- Lower bound on `|floquetWaveNumber T μ k|` from `|(k : ℝ)| > (T / (2π)) * Ξ + 1 / 2` for
`μ ∈ (-1/2, 1/2]` and `0 < T`. -/
theorem floquet_gt_threshold_of_kStar {Ξ T μ : ℝ} (hT : 0 < T)
    (hμ : μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) {k : ℤ}
    (hk : (T / (2 * Real.pi)) * Ξ + 1 / 2 < |(k : ℝ)|) :
    Ξ < |floquetWaveNumber T μ k| := by
  have hΔ : 0 < 2 * Real.pi / T := by positivity
  have hμ_abs : |μ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩
  have htri : |(k : ℝ)| - |μ| ≤ |(k : ℝ) + μ| := by
    simpa using abs_sub_abs_le_abs_sub (k : ℝ) (-μ)
  rw [floquetWaveNumber_def, abs_mul, abs_of_pos hΔ]
  have hmul := mul_lt_mul_of_pos_left (by linarith : (T / (2 * Real.pi)) * Ξ < |(k : ℝ) + μ|) hΔ
  have heq : (2 * Real.pi / T) * ((T / (2 * Real.pi)) * Ξ) = Ξ := by
    field_simp [hT.ne', Real.pi_ne_zero]
  linarith

/-- Minimum separation `2π / T ≤ |ξ_k(μ) - ξ_{k'}(μ)|` between distinct Floquet modes `k ≠ k'`
(`0 < T`). -/
theorem floquet_sep_ge_delta {T μ : ℝ} (hT : 0 < T) {k k' : ℤ} (hne : k' ≠ k) :
    2 * Real.pi / T ≤ |floquetWaveNumber T μ k - floquetWaveNumber T μ k'| := by
  have hΔ : 0 < 2 * Real.pi / T := by positivity
  rw [show floquetWaveNumber T μ k - floquetWaveNumber T μ k' = (2 * Real.pi / T) * ((k : ℝ) - k')
    by rw [floquetWaveNumber_def, floquetWaveNumber_def]; ring, abs_mul, abs_of_pos hΔ]
  have h1 : (1 : ℝ) ≤ |(k : ℝ) - k'| := by
    rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne.symm)
  exact le_mul_of_one_le_right hΔ.le h1

/-- **Repaired power-law dispersion tail disjointness (`d > 2`)**: for `ω(ξ) = sign(ξ) |ξ|^d`
(`2 < d`), `0 < T`, `0 ≤ qNorm`, `μ ∈ (-1/2, 1/2]`, and every `k : ℤ` with
`powerDispersionKStar d c T qNorm < |k|`, `D_k(μ)` is disjoint from `D_{k'}(μ)` for all `k' ≠ k`.
-/
theorem disjoint_gershgorinDisk_powerDispersion {d c T qNorm : ℝ} (hd : 2 < d) (hT : 0 < T)
    (hq : 0 ≤ qNorm) :
    ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k : ℤ,
      powerDispersionKStar d c T qNorm < |(k : ℝ)| → ∀ k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk (fun ξ ↦ Real.sign ξ * |ξ| ^ d) c T μ qNorm k)
        (gershgorinDisk (fun ξ ↦ Real.sign ξ * |ξ| ^ d) c T μ qNorm k') := by
  intro μ hμ k hk k' hne
  rw [disjoint_gershgorinDisk_iff _ c T μ hq k k']
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  have hd0 : 0 < d := by linarith
  rw [powerDispersionKStar_def] at hk
  have hkΞ := floquet_gt_threshold_of_kStar hT hμ hk
  have hsep := floquet_sep_ge_delta hT (μ := μ) hne
  have h_pos_case : ∀ x y : ℝ,
      max (2 * Real.pi / T) (max (2 * max 1 (qNorm - c))
        (2 * ((4 * (2 * qNorm + max (-c) 0)) / (d * (2 * Real.pi / T))) ^ (1 / (d - 2)))) < x →
      Δ ≤ |x - y| →
      (|x| + |y|) * qNorm <
        |(Real.sign x * |x| ^ d + c * x) - (Real.sign y * |y| ^ d + c * y)| := by
    intro x y hx hxy_sep
    have hx0 : 0 < x := hΔ.trans ((le_max_left _ _).trans_lt hx)
    obtain ⟨h1, h2, h3⟩ := power_base_sep_oriented hd hT hq hx (y := y)
    rcases le_or_gt 0 y with hy0 | hy_neg
    · have h_alt : y ≤ x - Δ ∨ x + Δ ≤ y := by
        rw [le_abs] at hxy_sep
        rcases hxy_sep with h | h
        · left; linarith
        · right; linarith
      rcases h_alt with hyx | hxy
      · have hlt := h1 ⟨hy0, hyx⟩
        rw [abs_of_pos hx0, abs_of_nonneg hy0, Real.sign_of_pos hx0, one_mul]
        rcases eq_or_lt_of_le hy0 with rfl | hy_pos
        · simp only [Real.sign_zero, Real.zero_rpow hd0.ne', mul_zero, add_zero] at hlt ⊢
          exact hlt.trans_le (le_abs_self _)
        · rw [Real.sign_of_pos hy_pos, one_mul]; exact hlt.trans_le (le_abs_self _)
      · have hy_pos : 0 < y := hx0.trans (by linarith)
        rw [abs_of_pos hx0, abs_of_pos hy_pos, Real.sign_of_pos hx0, Real.sign_of_pos hy_pos,
          one_mul, one_mul, abs_sub_comm]
        exact (h2 hxy).trans_le (le_abs_self _)
    · rw [abs_of_pos hx0, abs_of_neg hy_neg, Real.sign_of_pos hx0, Real.sign_of_neg hy_neg,
        one_mul, neg_one_mul]
      have hlt := h3 hy_neg
      rw [show (x ^ d + c * x) - (-((-y) ^ d) + c * y) =
          (x ^ d + c * x) + ((-y) ^ d + c * (-y)) by ring]
      exact hlt.trans_le (le_abs_self _)
  rcases le_or_gt 0 (floquetWaveNumber T μ k) with hk_nonneg | hk_neg
  · exact h_pos_case _ _ (by rwa [abs_of_nonneg hk_nonneg] at hkΞ) hsep
  · have hb := h_pos_case (-floquetWaveNumber T μ k) (-floquetWaveNumber T μ k')
      (by rwa [abs_of_neg hk_neg] at hkΞ)
      (by simpa only [neg_sub_neg, abs_sub_comm] using hsep)
    have h_odd (ξ : ℝ) : Real.sign (-ξ) * |-ξ| ^ d + c * (-ξ) =
        -(Real.sign ξ * |ξ| ^ d + c * ξ) := by rw [Real.sign_neg, abs_neg]; ring
    rw [h_odd, h_odd, neg_sub_neg, abs_sub_comm, abs_neg, abs_neg] at hb; exact hb

/-- **General odd `C¹` power-law dispersion tail disjointness**: for any odd differentiable `ω`
satisfying `A * d * ξ ^ (d - 1) ≤ deriv ω ξ` for `ξ ≥ 0` (`0 < A`, `2 < d`), `D_k(μ)` is
disjoint from `D_{k'}(μ)` for all `k' ≠ k` whenever
`powerDispersionKStar d (c / A) T (qNorm / A) < |k|`. -/
theorem disjoint_gershgorinDisk_of_odd_deriv_rpow {A d c T qNorm : ℝ} (hA : 0 < A) (hd : 2 < d)
    (hT : 0 < T) (hq : 0 ≤ qNorm) {ω : ℝ → ℝ} (hω : Function.Odd ω) (hdiff : Differentiable ℝ ω)
    (hderiv : ∀ ξ : ℝ, 0 ≤ ξ → A * d * ξ ^ (d - 1) ≤ deriv ω ξ) :
    ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k : ℤ,
      powerDispersionKStar d (c / A) T (qNorm / A) < |(k : ℝ)| → ∀ k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk ω c T μ qNorm k) (gershgorinDisk ω c T μ qNorm k') := by
  have hd0 : 0 < d := by linarith
  have hd1 : 1 ≤ d := by linarith
  have hmono_diff : MonotoneOn (fun ξ : ℝ ↦ ω ξ - A * ξ ^ d) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (hdiff.continuous.sub
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hd0.le))).continuousOn
    · exact (hdiff.sub ((Real.differentiable_rpow_const hd1).const_mul A)).differentiableOn
    · intro ξ hξ
      have hξ_ge : 0 ≤ ξ := interior_subset hξ
      have hd_sub :=
        (hdiff ξ).hasDerivAt.sub ((Real.hasDerivAt_rpow_const (Or.inr hd1)).const_mul A)
      change 0 ≤ deriv (fun ξ : ℝ ↦ ω ξ - A * ξ ^ d) ξ
      have heq : (fun ξ : ℝ ↦ ω ξ - A * ξ ^ d) = ω - fun y : ℝ ↦ A * y ^ d := rfl
      rw [heq, hd_sub.deriv]; linarith [hderiv ξ hξ_ge]
  have h0 : ω 0 = 0 := by have := hω 0; simp only [neg_zero] at this; linarith
  have hω_sub_ge : ∀ x y : ℝ, 0 ≤ y → y ≤ x → A * (x ^ d - y ^ d) ≤ ω x - ω y := fun x y hy0 hyx ↦
    by have hm := hmono_diff hy0 (hy0.trans hyx) hyx; dsimp only at hm; linarith
  have hω_ge : ∀ z : ℝ, 0 ≤ z → A * z ^ d ≤ ω z := fun z hz ↦ by
    have h := hω_sub_ge z 0 le_rfl hz
    rwa [h0, Real.zero_rpow hd0.ne', sub_zero, sub_zero] at h
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  have h_pos_case : ∀ x y : ℝ,
      max (2 * Real.pi / T) (max (2 * max 1 (qNorm / A - c / A))
        (2 * ((4 * (2 * (qNorm / A) + max (-(c / A)) 0)) /
          (d * (2 * Real.pi / T))) ^ (1 / (d - 2)))) < x →
      Δ ≤ |x - y| → (|x| + |y|) * qNorm < |(ω x + c * x) - (ω y + c * y)| := by
    intro x y hx hxy_sep
    have hx0 : 0 < x := hΔ.trans ((le_max_left _ _).trans_lt hx)
    obtain ⟨h1, h2, h3⟩ := power_base_sep_oriented hd hT (div_nonneg hq hA.le) hx (y := y)
    have hA_mul : A * (c / A) = c := mul_div_cancel₀ c hA.ne'
    have hA_q : A * (qNorm / A) = qNorm := mul_div_cancel₀ qNorm hA.ne'
    rcases le_or_gt 0 y with hy0 | hy_neg
    · have h_alt : y ≤ x - Δ ∨ x + Δ ≤ y := by
        rw [le_abs] at hxy_sep
        rcases hxy_sep with h | h
        · left; linarith
        · right; linarith
      rcases h_alt with hyx | hxy
      · have hlt := mul_lt_mul_of_pos_left (h1 ⟨hy0, hyx⟩) hA
        have h_eq1 : A * ((x ^ d + c / A * x) - (y ^ d + c / A * y)) ≤
            (ω x + c * x) - (ω y + c * y) := by
          have := hω_sub_ge x y hy0 (by linarith : y ≤ x)
          have hlin : A * (c / A * x - c / A * y) = c * (x - y) := by
            calc A * (c / A * x - c / A * y) = (A * (c / A)) * (x - y) := by ring
              _ = c * (x - y) := by rw [hA_mul]
          linarith
        have h_eq2 : A * ((x + y) * (qNorm / A)) = (|x| + |y|) * qNorm := by
          rw [abs_of_pos hx0, abs_of_nonneg hy0, show A * ((x + y) * (qNorm / A)) =
            (x + y) * (A * (qNorm / A)) by ring, hA_q]
        linarith [(h_eq2 ▸ hlt).trans_le h_eq1, le_abs_self ((ω x + c * x) - (ω y + c * y))]
      · have hy_pos : 0 < y := hx0.trans (by linarith)
        have hlt := mul_lt_mul_of_pos_left (h2 hxy) hA
        have h_eq1 : A * ((y ^ d + c / A * y) - (x ^ d + c / A * x)) ≤
            (ω y + c * y) - (ω x + c * x) := by
          have := hω_sub_ge y x hx0.le (by linarith)
          have hlin : A * (c / A * y - c / A * x) = c * (y - x) := by
            calc A * (c / A * y - c / A * x) = (A * (c / A)) * (y - x) := by ring
              _ = c * (y - x) := by rw [hA_mul]
          linarith
        have h_eq2 : A * ((x + y) * (qNorm / A)) = (|x| + |y|) * qNorm := by
          rw [abs_of_pos hx0, abs_of_pos hy_pos, show A * ((x + y) * (qNorm / A)) =
            (x + y) * (A * (qNorm / A)) by ring, hA_q]
        rw [abs_sub_comm]; exact ((h_eq2 ▸ hlt).trans_le h_eq1).trans_le (le_abs_self _)
    · have hlt := mul_lt_mul_of_pos_left (h3 hy_neg) hA
      have h_eq1 : A * ((x ^ d + c / A * x) + ((-y) ^ d + c / A * (-y))) ≤
          (ω x + c * x) - (ω y + c * y) := by
        have h1' := hω_ge x hx0.le; have h2' := hω_ge (-y) (neg_pos.mpr hy_neg).le
        have h_odd_y : ω (-y) = -ω y := hω y
        have hlin : A * (c / A * x + c / A * (-y)) = c * x - c * y := by
          calc A * (c / A * x + c / A * (-y)) = (A * (c / A)) * (x - y) := by ring
            _ = c * (x - y) := by rw [hA_mul]
            _ = c * x - c * y := by ring
        linarith
      have h_eq2 : A * ((x + -y) * (qNorm / A)) = (|x| + |y|) * qNorm := by
        rw [abs_of_pos hx0, abs_of_neg hy_neg, show A * ((x + -y) * (qNorm / A)) =
          (x + -y) * (A * (qNorm / A)) by ring, hA_q]
      exact ((h_eq2 ▸ hlt).trans_le h_eq1).trans_le (le_abs_self _)
  intro μ hμ k hk k' hne
  rw [disjoint_gershgorinDisk_iff ω c T μ hq k k']
  rw [powerDispersionKStar_def] at hk
  have hkΞ := floquet_gt_threshold_of_kStar hT hμ hk
  have hsep := floquet_sep_ge_delta hT (μ := μ) hne
  rcases le_or_gt 0 (floquetWaveNumber T μ k) with hk_nonneg | hk_neg
  · exact h_pos_case _ _ (by rwa [abs_of_nonneg hk_nonneg] at hkΞ) hsep
  · have hb := h_pos_case (-floquetWaveNumber T μ k) (-floquetWaveNumber T μ k')
      (by rwa [abs_of_neg hk_neg] at hkΞ)
      (by simpa only [neg_sub_neg, abs_sub_comm] using hsep)
    have h_odd (ξ : ℝ) : ω (-ξ) + c * (-ξ) = -(ω ξ + c * ξ) := by rw [hω ξ]; ring
    rw [h_odd, h_odd, neg_sub_neg, abs_sub_comm, abs_neg, abs_neg] at hb; exact hb

end MidpointJensenAndConvexDeriv

end Papers.arxiv_2410_19113
