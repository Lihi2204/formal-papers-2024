module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Dunckley and Bryn Davies,
"Hierarchical band gaps in complex periodic systems", arXiv:2401.06689 (v1),
https://arxiv.org/abs/2401.06689. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06689.MassSpring

/-!
# Mechanical Examples II: Homogeneous and Modulated Coupled Pendulums

This module formalizes Section 4.2 (`\label{sec:pendvary}`, lines 357–446) of Lucas Dunckley and
Bryn Davies, *Hierarchical band gaps in complex periodic systems*, `arXiv:2401.06689v1`
(`hierarchical_ljd.tex`):

- signed transfer trace $2 - \omega^2 m_i / \kappa + \omega_{0,i}^2 m_i / \kappa$ (`pendulumTrace`),
  standard transfer parameter $(\omega^2 - \omega_{0,i}^2) m_i / \kappa - 2$ (`pendulumParam`,
  `pendulumParam_eq_neg_pendulumTrace`), linear transfer-matrix dynamics (`IsPendulumSolution`,
  `IsComplexPendulumSolution`, `\label{eq:pendulums_2}`, `\label{eq:pendulums_4}`), equivalence for
  $\kappa \ne 0$ with `-Matrix.symplecticTransfer` (`isPendulumSolution_iff_stateVec`,
  `isComplexPendulumSolution_iff_stateVec`), with the modulated difference equation
  (`isPendulumSolution_iff_modulated`, `isComplexPendulumSolution_iff_modulated`), and with Newton's
  force balance $(\omega_i^2 + 2\kappa / m_i - \omega^2) u_i = (\kappa u_{i-1} + \kappa u_{i+1}) /
  m_i$ (`isPendulumSolution_iff_forceBalance`), plus the physical counterexample refuting the
  literal parenthesization in `\label{eq:pendulums_1}` (`counterexample_pendulums_1_literal`);
- single-site two-gap criterion $\omega^2 < \omega_{0,i}^2$ or $4\kappa / m_i + \omega_{0,i}^2 <
  \omega^2$ (`pendulum_abs_trace_gt_two_iff`, `pendulum_abs_param_gt_two_iff`,
  `pendulum_mem_transferSubset_iff`, `\label{eq:pendulums_3}`, `\label{eq:pendulums_5}`);
- homogeneous-pendulum low-frequency hierarchical band gap $(0, \omega_0)$ and high-frequency
  hierarchical band gap $(\sqrt{\max_i (4\kappa / m_i) + \omega_0^2}, \infty)$
  (`pendulum_homogeneous_low_isHierarchicalBandGap`,
  `pendulum_homogeneous_high_isHierarchicalBandGapOn`), periodic stop-band exclusion
  (`IsPendulumBlochMode`, `pendulum_stop_band_of_isHierarchicalBandGapOn`), and the five-pendulum
  benchmark of Figure 4 (`\label{fig:pendulums_2}`, lines 396–404: `fig4Masses`, `fig4Kappa`,
  `fig4Omega0Sq`, boundary refutation `fig4_not_isHierarchicalBandGap` at literal $m_5 = 0$,
  $5$-site hyperbolic trace bounds `fig4_combined_abs_trace_gt_two_low` and
  `fig4_combined_abs_trace_gt_two_high`, periodic stop-band exclusion `fig4_periodic_stop_bands` on
  $(0, \sqrt{2}) \cup (\sqrt{7}, \infty)$, and positive-mass hierarchical band gaps
  `fig4Pos_low_isHierarchicalBandGap` and `fig4Pos_high_isHierarchicalBandGapOn` for $m_5 > 0$);
- modulated-pendulum threshold parameters $\Omega_1, \Omega_2, \Omega_3, \Omega_4$
  (`pendulumOmega1`–`pendulumOmega4`, `\label{eq:Omegai}`), unconditional low- and high-frequency
  hierarchical band gaps (`pendulum_modulated_low_isHierarchicalBandGap`,
  `pendulum_modulated_high_isHierarchicalBandGapOn`), the Figure 5 benchmark
  (`\label{fig:pendulums_3}`, lines 423–443: `fig5Gravity`, `fig5Lengths`, `fig5OmegaSq`,
  `fig5Kappa`, `fig5Masses`, and mid-frequency counterexample
  `fig5_mid_omega_mem_Omegai_interval_not_bandGap` at $\omega = 6/5$), and the sharp bipartition
  mid-frequency hierarchical band-gap theorem (`pendulumBipartitionOmega2`,
  `pendulumBipartitionOmega3`, `pendulum_bipartition_mid_isHierarchicalBandGap`,
  `fig5_low_isHierarchicalBandGap`, `fig5_repaired_mid_isHierarchicalBandGap`,
  `fig5_high_isHierarchicalBandGapOn`).

## Main declarations

- `Papers.«arxiv-2401.06689».pendulumTrace`, `Papers.«arxiv-2401.06689».pendulumParam`,
  `Papers.«arxiv-2401.06689».pendulumParam_eq_neg_pendulumTrace`,
  `Papers.«arxiv-2401.06689».IsPendulumSolution`,
  `Papers.«arxiv-2401.06689».IsComplexPendulumSolution`,
  `Papers.«arxiv-2401.06689».isPendulumSolution_iff_stateVec`,
  `Papers.«arxiv-2401.06689».isComplexPendulumSolution_iff_stateVec`,
  `Papers.«arxiv-2401.06689».isPendulumSolution_iff_modulated`,
  `Papers.«arxiv-2401.06689».isComplexPendulumSolution_iff_modulated`,
  `Papers.«arxiv-2401.06689».isPendulumSolution_iff_forceBalance`,
  `Papers.«arxiv-2401.06689».counterexample_pendulums_1_literal`,
  `Papers.«arxiv-2401.06689».pendulum_abs_trace_gt_two_iff`,
  `Papers.«arxiv-2401.06689».pendulum_abs_param_gt_two_iff`,
  `Papers.«arxiv-2401.06689».pendulum_mem_transferSubset_iff`: coupled-pendulum transfer dynamics,
  force-balance equivalence, `\label{eq:pendulums_1}` counterexample, and single-site band-gap
  criteria.
- `Papers.«arxiv-2401.06689».pendulum_homogeneous_low_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».pendulum_homogeneous_high_isHierarchicalBandGapOn`,
  `Papers.«arxiv-2401.06689».IsPendulumBlochMode`,
  `Papers.«arxiv-2401.06689».pendulum_stop_band_of_isHierarchicalBandGapOn`,
  `Papers.«arxiv-2401.06689».fig4Masses`, `Papers.«arxiv-2401.06689».fig4Kappa`,
  `Papers.«arxiv-2401.06689».fig4Omega0Sq`,
  `Papers.«arxiv-2401.06689».fig4_not_isHierarchicalBandGapOn`,
  `Papers.«arxiv-2401.06689».fig4_not_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».fig4_combined_abs_trace_gt_two_low`,
  `Papers.«arxiv-2401.06689».fig4_combined_abs_trace_gt_two_high`,
  `Papers.«arxiv-2401.06689».fig4_periodic_stop_bands`,
  `Papers.«arxiv-2401.06689».fig4PosMasses`,
  `Papers.«arxiv-2401.06689».fig4Pos_low_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».fig4Pos_high_isHierarchicalBandGapOn`: homogeneous hierarchical band
  gaps, periodic stop-band exclusion, and Figure 4 benchmark.
- `Papers.«arxiv-2401.06689».pendulumOmega1`–`pendulumOmega4`,
  `Papers.«arxiv-2401.06689».pendulum_modulated_low_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».pendulum_modulated_high_isHierarchicalBandGapOn`,
  `Papers.«arxiv-2401.06689».fig5Gravity`, `Papers.«arxiv-2401.06689».fig5Lengths`,
  `Papers.«arxiv-2401.06689».fig5OmegaSq`, `Papers.«arxiv-2401.06689».fig5Kappa`,
  `Papers.«arxiv-2401.06689».fig5Masses`,
  `Papers.«arxiv-2401.06689».fig5_mid_omega_mem_Omegai_interval_not_bandGap`,
  `Papers.«arxiv-2401.06689».pendulumBipartitionOmega2`,
  `Papers.«arxiv-2401.06689».pendulumBipartitionOmega3`,
  `Papers.«arxiv-2401.06689».pendulum_bipartition_mid_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».fig5_low_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».fig5_repaired_mid_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».fig5_high_isHierarchicalBandGapOn`: modulated-pendulum thresholds,
  Figure 5 benchmark and mid-frequency counterexample, and sharp bipartition mid-frequency
  hierarchical band gap.

## Source correspondence

- Section 4.2.1, equations `\label{eq:pendulums_1}`–`\label{eq:pendulums_3}` and Figure 4
  (`\label{fig:pendulums_2}`, lines 362–404): `pendulumTrace` through
  `fig4Pos_high_isHierarchicalBandGapOn`.
- Section 4.2.2 (`\label{sec:pendvary}`), equations `\label{eq:pendulums_4}`,
  `\label{eq:pendulums_5}`, `\label{eq:Omegai}`, and Figure 5 (`\label{fig:pendulums_3}`, lines
  407–446): `pendulumOmega1` through `fig5_high_isHierarchicalBandGapOn`.
-/

public section

namespace Papers.arxiv_2401_06689

/-! ### 1. Coupled Pendulum Transfer Dynamics and Force Balance (Section 4.2.1) -/

/-- Signed single-site transfer trace $2 - \omega^2 m_i / \kappa + \omega_{0,i}^2 m_i / \kappa$ for
a pendulum of mass $m_i$ and squared eigenfrequency $\omega_{0,i}^2$ coupled by springs of stiffness
$\kappa$ at wave frequency $\omega$. -/
noncomputable def pendulumTrace (m_i ω0_sq κ ω : ℝ) : ℝ :=
  2 - ω ^ 2 * m_i / κ + ω0_sq * m_i / κ
lemma pendulumTrace_def (m_i ω0_sq κ ω : ℝ) :
    pendulumTrace m_i ω0_sq κ ω = 2 - ω ^ 2 * m_i / κ + ω0_sq * m_i / κ := by rfl
@[simp, grind =] lemma pendulumTrace_apply (m_i ω0_sq κ ω : ℝ) :
    pendulumTrace m_i ω0_sq κ ω = 2 - ω ^ 2 * m_i / κ + ω0_sq * m_i / κ := by rfl

/-- Standard symplectic transfer parameter $(\omega^2 - \omega_{0,i}^2) m_i / \kappa - 2$ for a
coupled pendulum site, satisfying `pendulumParam = -pendulumTrace`. -/
noncomputable def pendulumParam (m_i ω0_sq κ ω : ℝ) : ℝ :=
  (ω ^ 2 - ω0_sq) * m_i / κ - 2
lemma pendulumParam_def (m_i ω0_sq κ ω : ℝ) :
    pendulumParam m_i ω0_sq κ ω = (ω ^ 2 - ω0_sq) * m_i / κ - 2 := by rfl
@[simp, grind =] lemma pendulumParam_apply (m_i ω0_sq κ ω : ℝ) :
    pendulumParam m_i ω0_sq κ ω = (ω ^ 2 - ω0_sq) * m_i / κ - 2 := by rfl

/-- Sign relation `pendulumParam m_i ω0_sq κ ω = -pendulumTrace m_i ω0_sq κ ω`. -/
theorem pendulumParam_eq_neg_pendulumTrace (m_i ω0_sq κ ω : ℝ) :
    pendulumParam m_i ω0_sq κ ω = -pendulumTrace m_i ω0_sq κ ω := by
  simp only [pendulumParam_apply, pendulumTrace_apply]; ring

/-- Matrix identity relating the signed pendulum transfer matrix $T_-(\mathrm{pendulumTrace})$ to
$-T(\mathrm{pendulumParam})$. -/
theorem pendulum_symplecticTransferNeg_eq (m_i ω0_sq κ ω : ℝ) :
    Matrix.symplecticTransferNeg (pendulumTrace m_i ω0_sq κ ω) =
      -Matrix.symplecticTransfer (pendulumParam m_i ω0_sq κ ω) := by
  rw [Matrix.symplecticTransferNeg_eq_neg_symplecticTransfer_neg,
    ← pendulumParam_eq_neg_pendulumTrace]

/-- A real displacement sequence $u \colon \mathbb{Z} \to \mathbb{R}$ solves the coupled-pendulum
transfer-matrix system with site masses $m \colon \mathbb{Z} \to \mathbb{R}$, pendulum
eigenfrequencies $\omega_0 \colon \mathbb{Z} \to \mathbb{R}$, spring stiffness $\kappa$, and wave
frequency $\omega$ if
$(u(i), u(i + 1))^\top = T_-(2 - \omega^2 m(i)/\kappa + \omega_0(i)^2 m(i)/\kappa)
(u(i - 1), u(i))^\top$ for all $i \in \mathbb{Z}$. -/
def IsPendulumSolution (m ω0 : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℝ) : Prop :=
  ∀ i : ℤ,
    JacobiOperator.unitStateVec u (i + 1) =
      (Matrix.symplecticTransferNeg (pendulumTrace (m i) (ω0 i ^ 2) κ ω)).mulVec
        (JacobiOperator.unitStateVec u i)
lemma isPendulumSolution_def (m ω0 : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℝ) :
    IsPendulumSolution m ω0 κ ω u =
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (Matrix.symplecticTransferNeg (pendulumTrace (m i) (ω0 i ^ 2) κ ω)).mulVec
            (JacobiOperator.unitStateVec u i) := by rfl
@[simp, grind =] lemma isPendulumSolution_iff (m ω0 : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℝ) :
    IsPendulumSolution m ω0 κ ω u ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (Matrix.symplecticTransferNeg (pendulumTrace (m i) (ω0 i ^ 2) κ ω)).mulVec
            (JacobiOperator.unitStateVec u i) := by rfl

/-- Complex displacement counterpart of `IsPendulumSolution`. -/
def IsComplexPendulumSolution (m ω0 : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ i : ℤ,
    JacobiOperator.unitStateVec u (i + 1) =
      (Matrix.symplecticTransferNeg (pendulumTrace (m i) (ω0 i ^ 2) κ ω : ℂ)).mulVec
        (JacobiOperator.unitStateVec u i)
lemma isComplexPendulumSolution_def (m ω0 : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℂ) :
    IsComplexPendulumSolution m ω0 κ ω u =
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (Matrix.symplecticTransferNeg (pendulumTrace (m i) (ω0 i ^ 2) κ ω : ℂ)).mulVec
            (JacobiOperator.unitStateVec u i) := by rfl
@[simp, grind =] lemma isComplexPendulumSolution_iff (m ω0 : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℂ) :
    IsComplexPendulumSolution m ω0 κ ω u ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (Matrix.symplecticTransferNeg (pendulumTrace (m i) (ω0 i ^ 2) κ ω : ℂ)).mulVec
            (JacobiOperator.unitStateVec u i) := by rfl

/-- Site transfer parameter of the modulated formulation of coupled pendulums equals
`pendulumParam (m i) (ω0 i ^ 2) κ ω`. -/
theorem pendulum_siteParam_eq (m ω0 : ℤ → ℝ) (κ ω : ℝ) (i : ℤ) :
    siteParam (fun _ ↦ -2) (fun j ω ↦ -((ω ^ 2 - ω0 j ^ 2) * m j / κ)) ω i =
      pendulumParam (m i) (ω0 i ^ 2) κ ω := by
  simp only [siteParam_apply, pendulumParam_apply]; ring

/-- Reformulation of `IsPendulumSolution` in terms of `-Matrix.symplecticTransfer` and
`pendulumParam` ($\kappa \ne 0$). -/
theorem isPendulumSolution_iff_stateVec (m ω0 : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (u : ℤ → ℝ) :
    IsPendulumSolution m ω0 κ ω u ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (-Matrix.symplecticTransfer (pendulumParam (m i) (ω0 i ^ 2) κ ω)).mulVec
            (JacobiOperator.unitStateVec u i) := by
  simp only [isPendulumSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hneg : -pendulumTrace (m i) (ω0 i ^ 2) κ ω = pendulumParam (m i) (ω0 i ^ 2) κ ω := by
    apply mul_right_cancel₀ hκ
    simp only [pendulumParam_apply, pendulumTrace_apply]
    field_simp [hκ]; ring
  rw [Matrix.symplecticTransferNeg_eq_neg_symplecticTransfer_neg, hneg]

/-- Complex displacement counterpart of `isPendulumSolution_iff_stateVec` ($\kappa \ne 0$). -/
theorem isComplexPendulumSolution_iff_stateVec (m ω0 : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (u : ℤ → ℂ) :
    IsComplexPendulumSolution m ω0 κ ω u ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (-Matrix.symplecticTransfer (pendulumParam (m i) (ω0 i ^ 2) κ ω : ℂ)).mulVec
            (JacobiOperator.unitStateVec u i) := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  simp only [isComplexPendulumSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hneg : -(pendulumTrace (m i) (ω0 i ^ 2) κ ω : ℂ) =
      (pendulumParam (m i) (ω0 i ^ 2) κ ω : ℂ) := by
    apply mul_right_cancel₀ hκC
    simp only [pendulumParam_apply, pendulumTrace_apply]
    push_cast; field_simp [hκC]; ring
  rw [Matrix.symplecticTransferNeg_eq_neg_symplecticTransfer_neg, hneg]

/-- Equivalence between `IsPendulumSolution m ω0 κ ω u` and the canonical modulated difference
equation `IsModulatedDiffSolution (fun _ ↦ -2) (fun i ω ↦ -((ω ^ 2 - ω0 i ^ 2) * m i / κ)) ω u`
for nonzero spring stiffness $\kappa \ne 0$. -/
theorem isPendulumSolution_iff_modulated (m ω0 : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (u : ℤ → ℝ) :
    IsPendulumSolution m ω0 κ ω u ↔
      IsModulatedDiffSolution (fun _ ↦ -2)
        (fun i ω ↦ -((ω ^ 2 - ω0 i ^ 2) * m i / κ)) ω u := by
  rw [isPendulumSolution_iff_stateVec m ω0 hκ ω u, isModulatedDiffSolution_iff_stateVec]
  simp only [pendulum_siteParam_eq]

/-- Equivalence between `IsComplexPendulumSolution` and `IsComplexModulatedDiffSolution` for
nonzero spring stiffness $\kappa \ne 0$. -/
theorem isComplexPendulumSolution_iff_modulated (m ω0 : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (u : ℤ → ℂ) :
    IsComplexPendulumSolution m ω0 κ ω u ↔
      IsComplexModulatedDiffSolution (fun _ ↦ -2)
        (fun i ω ↦ -((ω ^ 2 - ω0 i ^ 2) * m i / κ)) ω u := by
  rw [isComplexPendulumSolution_iff_stateVec m ω0 hκ ω u,
    isComplexModulatedDiffSolution_iff_stateVec]
  simp only [pendulum_siteParam_eq]

/-- **Equivalence with Newton's force balance**: when $m_i \ne 0$ for all $i \in \mathbb{Z}$ and
$\kappa \ne 0$, `IsPendulumSolution m ω0 κ ω u` holds if and only if
$(\omega_0(i)^2 + 2\kappa / m(i) - \omega^2) u(i) = (\kappa u(i - 1) + \kappa u(i + 1)) / m(i)$
for all $i \in \mathbb{Z}$. -/
theorem isPendulumSolution_iff_forceBalance {m : ℤ → ℝ} (ω0 : ℤ → ℝ) {κ : ℝ} (ω : ℝ)
    (hm : ∀ i : ℤ, m i ≠ 0) (hκ : κ ≠ 0) (u : ℤ → ℝ) :
    IsPendulumSolution m ω0 κ ω u ↔
      ∀ i : ℤ,
        (ω0 i ^ 2 + 2 * κ / m i - ω ^ 2) * u i =
          (κ * u (i - 1) + κ * u (i + 1)) / m i := by
  rw [isPendulumSolution_iff_modulated m ω0 hκ ω u, isModulatedDiffSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hmi : m i ≠ 0 := hm i
  constructor
  · intro h
    have hpoly : (ω0 i ^ 2 * m i + 2 * κ - ω ^ 2 * m i) * u i = κ * u (i - 1) + κ * u (i + 1) := by
      have hmul : κ * (u (i + 1) + u (i - 1) + -2 * u i) =
          κ * (-((ω ^ 2 - ω0 i ^ 2) * m i / κ) * u i) := congrArg (κ * ·) h
      have hcancel : κ * (-((ω ^ 2 - ω0 i ^ 2) * m i / κ) * u i) =
          -((ω ^ 2 - ω0 i ^ 2) * m i) * u i := by field_simp [hκ]
      rw [hcancel] at hmul; linarith
    rw [eq_div_iff hmi]
    calc (ω0 i ^ 2 + 2 * κ / m i - ω ^ 2) * u i * m i
        = (ω0 i ^ 2 * m i + 2 * κ / m i * m i - ω ^ 2 * m i) * u i := by ring
      _ = (ω0 i ^ 2 * m i + 2 * κ - ω ^ 2 * m i) * u i := by rw [div_mul_cancel₀ _ hmi]
      _ = κ * u (i - 1) + κ * u (i + 1) := hpoly
  · intro h
    have hpoly : (ω0 i ^ 2 * m i + 2 * κ - ω ^ 2 * m i) * u i = κ * u (i - 1) + κ * u (i + 1) := by
      have hmul := (eq_div_iff hmi).mp h
      calc (ω0 i ^ 2 * m i + 2 * κ - ω ^ 2 * m i) * u i
          = (ω0 i ^ 2 * m i + 2 * κ / m i * m i - ω ^ 2 * m i) * u i := by
            rw [div_mul_cancel₀ _ hmi]
        _ = (ω0 i ^ 2 + 2 * κ / m i - ω ^ 2) * u i * m i := by ring
        _ = κ * u (i - 1) + κ * u (i + 1) := hmul
    apply mul_left_cancel₀ hκ
    have hcancel : κ * (-((ω ^ 2 - ω0 i ^ 2) * m i / κ) * u i) =
        -((ω ^ 2 - ω0 i ^ 2) * m i) * u i := by field_simp [hκ]
    rw [hcancel]; linarith

/-! Note on `\label{eq:pendulums_1}` (`hierarchical_ljd.tex:376`): the literal display writes
$(\omega_i^2 + (2\kappa - \omega^2) / m_i) u_i = (\kappa u_{i-1} + \kappa u_{i+1}) / m_i$, which
disagrees with `\label{eq:pendulums_2}` (`IsPendulumSolution`) whenever $m_i \ne 1$, $\omega \ne 0$,
and $u_i \ne 0$ (`README.md#formalization-notes` #2). -/

/-- **Physical counterexample to the literal parenthesization in the scalar pendulum equation**:
there exist strictly positive masses $m_i > 0$, stiffness $\kappa > 0$, eigenfrequencies
$\omega_0(i) > 0$, wave frequency $\omega > 0$, and a nonzero displacement sequence $u$ solving
`IsPendulumSolution m ω0 κ ω u` while refuting
$(\omega_0(i)^2 + (2\kappa - \omega^2) / m(i)) u(i) = (\kappa u(i - 1) + \kappa u(i + 1)) / m(i)$.
-/
theorem counterexample_pendulums_1_literal :
    ∃ (m ω0 : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℝ),
      (∀ i : ℤ, 0 < m i) ∧ 0 < κ ∧ (∀ i : ℤ, 0 < ω0 i) ∧ 0 < ω ∧ (∃ i : ℤ, u i ≠ 0) ∧
        IsPendulumSolution m ω0 κ ω u ∧
        ¬∀ i : ℤ,
          (ω0 i ^ 2 + (2 * κ - ω ^ 2) / m i) * u i =
            (κ * u (i - 1) + κ * u (i + 1)) / m i := by
  refine ⟨fun _ ↦ 2, fun _ ↦ 1, 1, 1, fun _ ↦ 1,
    fun _ ↦ by norm_num, by norm_num, fun _ ↦ by norm_num, by norm_num, ⟨0, one_ne_zero⟩, ?_, ?_⟩
  · rw [isPendulumSolution_iff]
    intro i; ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · intro hall
    have h0 := hall 0
    norm_num at h0

/-- **Single-site band-gap criterion for coupled pendulums** ($m_i > 0$, $\kappa > 0$):
$2 < |2 - \omega^2 m_i / \kappa + \omega_{0,i}^2 m_i / \kappa|$ holds if and only if
$\omega^2 < \omega_{0,i}^2$ or $4\kappa / m_i + \omega_{0,i}^2 < \omega^2$. -/
theorem pendulum_abs_trace_gt_two_iff {m_i κ : ℝ} (hm : 0 < m_i) (hκ : 0 < κ)
    (ω0_sq ω : ℝ) :
    2 < |pendulumTrace m_i ω0_sq κ ω| ↔ ω ^ 2 < ω0_sq ∨ 4 * κ / m_i + ω0_sq < ω ^ 2 := by
  have hfac : pendulumTrace m_i ω0_sq κ ω = 2 - (ω ^ 2 - ω0_sq) * (m_i / κ) := by
    rw [pendulumTrace_apply]; ring
  have hr : 0 < m_i / κ := div_pos hm hκ
  rw [hfac, lt_abs]
  constructor
  · rintro (hlo | hhi)
    · left
      have hneg : (ω ^ 2 - ω0_sq) * (m_i / κ) < 0 := by linarith
      nlinarith
    · right
      have h4 : 4 < (ω ^ 2 - ω0_sq) * m_i / κ := by
        have : 4 < (ω ^ 2 - ω0_sq) * (m_i / κ) := by linarith
        rwa [mul_div_assoc]
      rw [lt_div_iff₀ hκ] at h4
      have hdiv : 4 * κ / m_i < ω ^ 2 - ω0_sq := (div_lt_iff₀ hm).mpr h4
      linarith
  · rintro (hlo | hhi)
    · left
      have hneg : (ω ^ 2 - ω0_sq) * (m_i / κ) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hr
      linarith
    · right
      have hdiv : 4 * κ / m_i < ω ^ 2 - ω0_sq := by linarith
      rw [div_lt_iff₀ hm] at hdiv
      have h4 : 4 < (ω ^ 2 - ω0_sq) * (m_i / κ) := by
        rw [← mul_div_assoc]; exact (lt_div_iff₀ hκ).mpr hdiv
      linarith

/-- Single-site band-gap criterion in terms of `pendulumParam`: for $m_i > 0$ and $\kappa > 0$,
$2 < |\mathrm{pendulumParam}(m_i, \omega_{0,i}^2, \kappa, \omega)|$ holds if and only if
$\omega^2 < \omega_{0,i}^2$ or $4\kappa / m_i + \omega_{0,i}^2 < \omega^2$. -/
theorem pendulum_abs_param_gt_two_iff {m_i κ : ℝ} (hm : 0 < m_i) (hκ : 0 < κ)
    (ω0_sq ω : ℝ) :
    2 < |pendulumParam m_i ω0_sq κ ω| ↔ ω ^ 2 < ω0_sq ∨ 4 * κ / m_i + ω0_sq < ω ^ 2 := by
  rw [pendulumParam_eq_neg_pendulumTrace, abs_neg, pendulum_abs_trace_gt_two_iff hm hκ]

/-- Single-site $\mathcal{T}$-membership criterion for coupled pendulums ($m_i > 0$,
$\kappa > 0$). -/
theorem pendulum_mem_transferSubset_iff {m_i κ : ℝ} (hm : 0 < m_i) (hκ : 0 < κ)
    (ω0_sq ω : ℝ) :
    Matrix.symplecticTransferSL (pendulumParam m_i ω0_sq κ ω) ∈ transferSubset ↔
      ω ^ 2 < ω0_sq ∨ 4 * κ / m_i + ω0_sq < ω ^ 2 := by
  rw [symplecticTransferSL_mem_transferSubset_iff, pendulum_abs_param_gt_two_iff hm hκ]

private lemma pendulum_sq_gt_of_gt_sqrt {a ω : ℝ} (ha : 0 ≤ a) (hω : Real.sqrt a < ω) :
    a < ω ^ 2 := by
  have hsqrt_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsq : (Real.sqrt a) ^ 2 < ω ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hsqrt_nn, abs_of_pos (hsqrt_nn.trans_lt hω)]; exact hω)
  rwa [Real.sq_sqrt ha] at hsq

private lemma pendulum_sq_lt_of_lt_sqrt {b ω : ℝ} (hω_nn : 0 ≤ ω) (hω : ω < Real.sqrt b) :
    ω ^ 2 < b :=
  (Real.lt_sqrt hω_nn).mp hω

/-! ### 2. Homogeneous Pendulums and Five-Element Benchmark (Section 4.2.1, Figure 4) -/

/-- **Low-frequency hierarchical band gap for homogeneous pendulums**: when $0 < n$, $0 < m_i$ for
all $i$, $0 < \kappa$, and $0 < \omega_0$, the interval $(0, \omega_0)$ is a hierarchical band gap
for the homogeneous pendulum array. -/
theorem pendulum_homogeneous_low_isHierarchicalBandGap {n : ℕ} (hn : 0 < n)
    {m : Fin n → ℝ} {κ ω0 : ℝ} (hm : ∀ i, 0 < m i) (hκ : 0 < κ) (hω0 : 0 < ω0) :
    IsHierarchicalBandGap (fun i ω ↦ pendulumParam (m i) (ω0 ^ 2) κ ω) 0 ω0 := by
  refine isHierarchicalBandGap_of_forall_abs_gt_two hn hω0 fun ω hω i ↦ ?_
  have hsq : ω ^ 2 < ω0 ^ 2 := by
    refine sq_lt_sq.mpr ?_
    rw [abs_of_pos hω.1, abs_of_pos hω0]; exact hω.2
  exact (pendulum_abs_param_gt_two_iff (hm i) hκ (ω0 ^ 2) ω).mpr (Or.inl hsq)

/-- **High-frequency hierarchical band gap for homogeneous pendulums**: when $0 < n$, $0 < m_i$ for
all $i$, and $0 < \kappa$, the open ray
$(\sqrt{\max_i (4\kappa / m_i) + \omega_0^2}, \infty)$ is a hierarchical band gap for the
homogeneous pendulum array. -/
theorem pendulum_homogeneous_high_isHierarchicalBandGapOn {n : ℕ} (hn : 0 < n)
    {m : Fin n → ℝ} {κ : ℝ} (hm : ∀ i, 0 < m i) (hκ : 0 < κ) (ω0 : ℝ) :
    IsHierarchicalBandGapOn (fun i ω ↦ pendulumParam (m i) (ω0 ^ 2) κ ω)
      (Set.Ioi (Real.sqrt (massSpringThreshold hn m κ + ω0 ^ 2))) := by
  refine isHierarchicalBandGapOn_of_forall_abs_gt_two hn isOpen_Ioi Set.nonempty_Ioi
    fun ω hω i ↦ ?_
  have hT_nn : 0 ≤ massSpringThreshold hn m κ + ω0 ^ 2 :=
    add_nonneg (massSpringThreshold_pos hn hm hκ).le (sq_nonneg ω0)
  have hsq : massSpringThreshold hn m κ + ω0 ^ 2 < ω ^ 2 := pendulum_sq_gt_of_gt_sqrt hT_nn hω
  have hle : 4 * κ / m i ≤ massSpringThreshold hn m κ := massSpring_div_le_threshold hn m κ i
  exact (pendulum_abs_param_gt_two_iff (hm i) hκ (ω0 ^ 2) ω).mpr (Or.inr (by linarith))

/-- A sequence $u \colon \mathbb{Z} \to \mathbb{C}$ is a *Floquet–Bloch mode* of an $n$-periodic
coupled-pendulum array at frequency $\omega$ and quasimomentum $k \in \mathbb{R}$ if $u$ is a
nonzero complex pendulum solution satisfying $u(i + n) = e^{\mathrm{i} n k} u(i)$ for all
$i \in \mathbb{Z}$. -/
def IsPendulumBlochMode (M ω0 : ℤ → ℝ) (κ ω : ℝ) (n : ℕ) (k : ℝ) (u : ℤ → ℂ) : Prop :=
  IsComplexPendulumSolution M ω0 κ ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
    ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i
lemma isPendulumBlochMode_def (M ω0 : ℤ → ℝ) (κ ω : ℝ) (n : ℕ) (k : ℝ) (u : ℤ → ℂ) :
    IsPendulumBlochMode M ω0 κ ω n k u =
      (IsComplexPendulumSolution M ω0 κ ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
        ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i) := by rfl
@[simp, grind =] lemma isPendulumBlochMode_iff (M ω0 : ℤ → ℝ) (κ ω : ℝ) (n : ℕ) (k : ℝ)
    (u : ℤ → ℂ) :
    IsPendulumBlochMode M ω0 κ ω n k u ↔
      IsComplexPendulumSolution M ω0 κ ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
        ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i := by rfl

/-- Equivalence between `IsPendulumBlochMode` and `IsModulatedBlochMode` ($\kappa \ne 0$). -/
theorem isPendulumBlochMode_iff_modulated (M ω0 : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (n : ℕ) (k : ℝ) (u : ℤ → ℂ) :
    IsPendulumBlochMode M ω0 κ ω n k u ↔
      IsModulatedBlochMode (fun _ ↦ -2)
        (fun i ω ↦ -((ω ^ 2 - ω0 i ^ 2) * M i / κ)) ω n k u := by
  rw [isPendulumBlochMode_iff, isModulatedBlochMode_iff,
    isComplexPendulumSolution_iff_modulated M ω0 hκ ω u]

/-- **Periodic stop-band consequences for coupled pendulums**: for $\kappa \ne 0$, on any
hierarchical band-gap set $I$ of the unit-cell pendulum parameters ($0 < n$), an $n$-periodic
pendulum array admits no Floquet–Bloch modes at real quasimomenta and every bounded real solution on
$\mathbb{Z}$ vanishes identically. -/
theorem pendulum_stop_band_of_isHierarchicalBandGapOn {n : ℕ} (hn : 0 < n) {M ω0 : ℤ → ℝ}
    {m ω_sq : Fin n → ℝ} {κ ω : ℝ} {I : Set ℝ} (hκ : κ ≠ 0)
    (hI : IsHierarchicalBandGapOn (fun i ω ↦ pendulumParam (m i) (ω_sq i) κ ω) I)
    (hω : ω ∈ I) (hM : Function.Periodic M (n : ℤ))
    (hω0 : Function.Periodic (fun i ↦ ω0 i ^ 2) (n : ℤ))
    (hcell_m : ∀ i : Fin n, M ((i : ℕ) + 1) = m i)
    (hcell_ω : ∀ i : Fin n, ω0 ((i : ℕ) + 1) ^ 2 = ω_sq i) :
    (¬∃ k : ℝ, ∃ u : ℤ → ℂ, IsPendulumBlochMode M ω0 κ ω n k u) ∧
      ∀ u : ℤ → ℝ, IsPendulumSolution M ω0 κ ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0 := by
  have hsite : (fun j : Fin n ↦ fun ω ↦
      siteParam (fun _ ↦ -2) (fun i ω ↦ -((ω ^ 2 - ω0 i ^ 2) * M i / κ)) ω ((j : ℕ) + 1)) =
      fun j ω ↦ pendulumParam (m j) (ω_sq j) κ ω := by
    ext j ν; rw [pendulum_siteParam_eq, hcell_m j, hcell_ω j]
  have hI' : IsHierarchicalBandGapOn
      (fun j : Fin n ↦ fun ω ↦
        siteParam (fun _ ↦ -2) (fun i ω ↦ -((ω ^ 2 - ω0 i ^ 2) * M i / κ)) ω ((j : ℕ) + 1)) I :=
    hsite.symm ▸ hI
  have hF : Function.Periodic (fun i ↦ -((ω ^ 2 - ω0 i ^ 2) * M i / κ)) (n : ℤ) := fun i ↦ by
    have hωi : ω0 (i + n) ^ 2 = ω0 i ^ 2 := hω0 i
    dsimp only; rw [hωi, hM i]
  refine ⟨?_, fun u hu hbdd i ↦ hI'.eq_zero_of_isModulatedDiffSolution_of_bdd hω (fun _ ↦ rfl) hF
    ((isPendulumSolution_iff_modulated M ω0 hκ ω u).mp hu) hbdd i⟩
  rintro ⟨k, u, hu⟩
  exact hI'.not_exists_isModulatedBlochMode hn hω (fun _ ↦ rfl) hF k
    ⟨u, (isPendulumBlochMode_iff_modulated M ω0 hκ ω n k u).mp hu⟩

/-! #### Five-Pendulum Homogeneous Benchmark (Section 4.2.1, Figure 4, `\label{fig:pendulums_2}`) -/

/-- Unit-cell mass tuple $(3/5, 2/5, 4/5, 7/10, 0)$ for the five-element homogeneous coupled
pendulum benchmark. -/
noncomputable def fig4Masses : Fin 5 → ℝ := ![3 / 5, 2 / 5, 4 / 5, 7 / 10, 0]
lemma fig4Masses_def : fig4Masses = ![3 / 5, 2 / 5, 4 / 5, 7 / 10, 0] := by rfl
@[simp, grind =] lemma fig4Masses_zero : fig4Masses 0 = 3 / 5 := by rfl
@[simp, grind =] lemma fig4Masses_one : fig4Masses 1 = 2 / 5 := by rfl
@[simp, grind =] lemma fig4Masses_two : fig4Masses 2 = 4 / 5 := by rfl
@[simp, grind =] lemma fig4Masses_three : fig4Masses 3 = 7 / 10 := by rfl
@[simp, grind =] lemma fig4Masses_four : fig4Masses 4 = 0 := by rfl

/-- Spring stiffness $\kappa = 1 / 2$ for the homogeneous five-pendulum benchmark. -/
noncomputable def fig4Kappa : ℝ := 1 / 2
lemma fig4Kappa_def : fig4Kappa = 1 / 2 := by rfl

/-- Strict positivity of `fig4Kappa`. -/
theorem fig4Kappa_pos : 0 < fig4Kappa := by rw [fig4Kappa_def]; norm_num

/-- Common squared pendulum eigenfrequency $\omega_0^2 = 2$ for the homogeneous five-pendulum
benchmark. -/
def fig4Omega0Sq : ℝ := 2
lemma fig4Omega0Sq_def : fig4Omega0Sq = 2 := by rfl

/-- Strict positivity of `fig4Omega0Sq`. -/
theorem fig4Omega0Sq_pos : 0 < fig4Omega0Sq := by rw [fig4Omega0Sq_def]; norm_num

/-- At literal $m_5 = 0$ (`4 : Fin 5`), the fifth site has constant transfer trace $2$. -/
@[grind =] theorem fig4_site_four_trace_eq_two (ω : ℝ) :
    pendulumTrace (fig4Masses 4) fig4Omega0Sq fig4Kappa ω = 2 := by
  rw [pendulumTrace_apply, fig4Masses_four]; norm_num

/-- At literal $m_5 = 0$ (`4 : Fin 5`), the fifth site has constant transfer parameter $-2$. -/
@[grind =] theorem fig4_site_four_param_eq_neg_two (ω : ℝ) :
    pendulumParam (fig4Masses 4) fig4Omega0Sq fig4Kappa ω = -2 := by
  rw [pendulumParam_apply, fig4Masses_four]; norm_num

/-- **Refutation of strict single-site `IsHierarchicalBandGapOn` at literal $m_5 = 0$**: because the
fifth site has constant trace magnitude $|-2| = 2 \le 2$, no set $I \subseteq \mathbb{R}$ satisfies
`IsHierarchicalBandGapOn` for `fig4Masses`. -/
theorem fig4_not_isHierarchicalBandGapOn (I : Set ℝ) :
    ¬IsHierarchicalBandGapOn
      (fun i ω ↦ pendulumParam (fig4Masses i) fig4Omega0Sq fig4Kappa ω) I := by
  rw [isHierarchicalBandGapOn_iff_abs_gt_two]
  rintro ⟨-, ⟨ω, hω⟩, hall⟩
  have h4 := (hall ω hω).1 4
  rw [fig4_site_four_param_eq_neg_two] at h4; norm_num at h4

/-- **Refutation of `IsHierarchicalBandGap` on every interval $(a, b)$ at literal $m_5 = 0$**. -/
theorem fig4_not_isHierarchicalBandGap (a b : ℝ) :
    ¬IsHierarchicalBandGap
      (fun i ω ↦ pendulumParam (fig4Masses i) fig4Omega0Sq fig4Kappa ω) a b :=
  fun h ↦ fig4_not_isHierarchicalBandGapOn (Set.Ioo a b)
    (IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo.mp h)

private lemma fig4_first_four_pos {i : Fin 5} (hi : i ≠ 4) : 0 < fig4Masses i := by
  fin_cases i <;> simp_all

private lemma fig4_combined_gt_two_of_first_four {ω : ℝ}
    (hgt : ∀ i : Fin 5, i ≠ 4 → 2 < |pendulumTrace (fig4Masses i) fig4Omega0Sq fig4Kappa ω|) :
    2 < |(Matrix.symplecticTransferNegProd
          (fun i ↦ pendulumTrace (fig4Masses i) fig4Omega0Sq fig4Kappa ω)).trace| ∧
      2 < |(Matrix.symplecticTransferProd
          (fun i ↦ pendulumParam (fig4Masses i) fig4Omega0Sq fig4Kappa ω)).trace| := by
  have hle_tr : ∀ i : Fin 5, 2 ≤ |pendulumTrace (fig4Masses i) fig4Omega0Sq fig4Kappa ω| := by
    intro i; by_cases hi : i = 4
    · subst hi; simp
    · exact (hgt i hi).le
  have hle_p : ∀ i : Fin 5, 2 ≤ |pendulumParam (fig4Masses i) fig4Omega0Sq fig4Kappa ω| := by
    intro i; rw [pendulumParam_eq_neg_pendulumTrace, abs_neg]; exact hle_tr i
  have h0_tr : 2 < |pendulumTrace (fig4Masses 0) fig4Omega0Sq fig4Kappa ω| :=
    hgt 0 (by decide)
  have h0_p : 2 < |pendulumParam (fig4Masses 0) fig4Omega0Sq fig4Kappa ω| := by
    rwa [pendulumParam_eq_neg_pendulumTrace, abs_neg]
  exact ⟨abs_trace_symplecticTransferNegProd_gt_two_of_exists (by decide) hle_tr ⟨0, h0_tr⟩,
    abs_trace_symplecticTransferProd_gt_two_of_exists (by decide) hle_p ⟨0, h0_p⟩⟩

/-- **Low-frequency $5$-site hyperbolic trace bound on $(0, \sqrt{2})$**: even at literal $m_5 = 0$,
sites $0, \dots, 3$ satisfy $2 < |t_i(\omega)|$ while site $4$ satisfies $|t_4(\omega)| = 2$, so the
five-site transfer product has $|\mathrm{tr}| > 2$ throughout $(0, \sqrt{2})$. -/
theorem fig4_combined_abs_trace_gt_two_low {ω : ℝ} (hω : ω ∈ Set.Ioo 0 (Real.sqrt 2)) :
    2 < |(Matrix.symplecticTransferNegProd
          (fun i ↦ pendulumTrace (fig4Masses i) fig4Omega0Sq fig4Kappa ω)).trace| ∧
      2 < |(Matrix.symplecticTransferProd
          (fun i ↦ pendulumParam (fig4Masses i) fig4Omega0Sq fig4Kappa ω)).trace| := by
  have hsq : ω ^ 2 < fig4Omega0Sq := by
    rw [fig4Omega0Sq_def]; exact pendulum_sq_lt_of_lt_sqrt hω.1.le hω.2
  refine fig4_combined_gt_two_of_first_four fun i hi ↦ ?_
  exact (pendulum_abs_trace_gt_two_iff (fig4_first_four_pos hi) fig4Kappa_pos
    fig4Omega0Sq ω).mpr (Or.inl hsq)

/-- **High-frequency $5$-site hyperbolic trace bound on $(\sqrt{7}, \infty)$**: since
$\max_{i < 4} (4\kappa / m_i + \omega_0^2) = 7$ (attained at $m_2 = 2/5$), the five-site transfer
product has $|\mathrm{tr}| > 2$ throughout $(\sqrt{7}, \infty)$. -/
theorem fig4_combined_abs_trace_gt_two_high {ω : ℝ} (hω : ω ∈ Set.Ioi (Real.sqrt 7)) :
    2 < |(Matrix.symplecticTransferNegProd
          (fun i ↦ pendulumTrace (fig4Masses i) fig4Omega0Sq fig4Kappa ω)).trace| ∧
      2 < |(Matrix.symplecticTransferProd
          (fun i ↦ pendulumParam (fig4Masses i) fig4Omega0Sq fig4Kappa ω)).trace| := by
  have hsq : (7 : ℝ) < ω ^ 2 := pendulum_sq_gt_of_gt_sqrt (by norm_num) hω
  refine fig4_combined_gt_two_of_first_four fun i hi ↦ ?_
  rw [pendulum_abs_trace_gt_two_iff (fig4_first_four_pos hi) fig4Kappa_pos]
  right
  have hle : 4 * fig4Kappa / fig4Masses i + fig4Omega0Sq ≤ 7 := by
    fin_cases i <;> simp_all [fig4Kappa_def, fig4Omega0Sq_def] <;> norm_num
  linarith

/-- Canonical $5$-periodic extension of `fig4Masses` to $\mathbb{Z}$, mapping `(j : ℕ) + 1` to
`fig4Masses j`. -/
noncomputable def fig4MassZ (i : ℤ) : ℝ :=
  fig4Masses ⟨((i - 1) % 5).natAbs, by
    have := Int.emod_nonneg (i - 1) (by decide : (5 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (i - 1) (by decide : (0 : ℤ) < 5); omega⟩

lemma fig4MassZ_def (i : ℤ) : fig4MassZ i =
    fig4Masses ⟨((i - 1) % 5).natAbs, by
      have := Int.emod_nonneg (i - 1) (by decide : (5 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (i - 1) (by decide : (0 : ℤ) < 5); omega⟩ := by rfl

/-- Constant eigenfrequency sequence $\omega_0(i) = \sqrt{2}$ on $\mathbb{Z}$ for the homogeneous
five-pendulum benchmark. -/
noncomputable def fig4Omega0Z : ℤ → ℝ := fun _ ↦ Real.sqrt fig4Omega0Sq
lemma fig4Omega0Z_def : fig4Omega0Z = fun _ ↦ Real.sqrt fig4Omega0Sq := by rfl

private lemma fig4MassZ_periodic : Function.Periodic fig4MassZ ((5 : ℕ) : ℤ) := fun i ↦ by
  simp only [fig4MassZ_def]; congr 2
  rw [show i + ((5 : ℕ) : ℤ) - 1 = (i - 1) + 5 by ring, Int.add_emod_right]

private lemma fig4MassZ_unitCell (j : Fin 5) : fig4MassZ ((j : ℕ) + 1) = fig4Masses j := by
  simp only [fig4MassZ_def, add_sub_cancel_right]; congr 1; ext
  have hj : ((j : ℕ) : ℤ) % 5 = (j : ℕ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg j) (Nat.cast_lt.mpr j.isLt)
  simp only [hj, Int.natAbs_natCast]

/-- **Periodic lattice stop bands for the homogeneous five-pendulum benchmark**: for every
$\omega \in (0, \sqrt{2}) \cup (\sqrt{7}, \infty)$, the $5$-periodic coupled-pendulum lattice on
$\mathbb{Z}$ with literal $m_5 = 0$ admits zero Floquet–Bloch modes at real quasimomenta and every
bounded real or complex solution vanishes identically. -/
theorem fig4_periodic_stop_bands {ω : ℝ}
    (hω : ω ∈ Set.Ioo 0 (Real.sqrt 2) ∪ Set.Ioi (Real.sqrt 7)) :
    (¬∃ k : ℝ, ∃ u : ℤ → ℂ, IsPendulumBlochMode fig4MassZ fig4Omega0Z fig4Kappa ω 5 k u) ∧
      (∀ u : ℤ → ℝ, IsPendulumSolution fig4MassZ fig4Omega0Z fig4Kappa ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) ∧
      (∀ u : ℤ → ℂ, IsComplexPendulumSolution fig4MassZ fig4Omega0Z fig4Kappa ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) := by
  let F : ℤ → ℝ → ℝ := fun i ν ↦ -((ν ^ 2 - fig4Omega0Z i ^ 2) * fig4MassZ i / fig4Kappa)
  have hF_per : Function.Periodic (fun i ↦ F i ω) ((5 : ℕ) : ℤ) := fun i ↦ by
    dsimp only [F]; simp only [fig4Omega0Z_def]; rw [fig4MassZ_periodic i]
  have hprod_eq : unitCellForwardProd (fun _ ↦ -2) F ω 5 =
      Matrix.symplecticTransferProd
        (fun j ↦ pendulumParam (fig4Masses j) fig4Omega0Sq fig4Kappa ω) := by
    rw [unitCellForwardProd_def]; congr 1; funext j
    have hsq : fig4Omega0Z ((j : ℕ) + 1) ^ 2 = fig4Omega0Sq := by
      rw [fig4Omega0Z_def]; exact Real.sq_sqrt fig4Omega0Sq_pos.le
    dsimp only [F]; rw [pendulum_siteParam_eq, fig4MassZ_unitCell j, hsq]
  have htr : 2 < |(unitCellForwardProd (fun _ ↦ -2) F ω 5).trace| := by
    rw [hprod_eq]
    rcases hω with hlo | hhi
    · exact (fig4_combined_abs_trace_gt_two_low hlo).2
    · exact (fig4_combined_abs_trace_gt_two_high hhi).2
  refine ⟨?_, fun u hu hbdd i ↦
      eq_zero_of_isModulatedDiffSolution_of_bdd_of_stop_band (fun _ ↦ rfl) hF_per htr
        ((isPendulumSolution_iff_modulated _ _ fig4Kappa_pos.ne' ω u).mp hu) hbdd i,
    fun u hu hbdd i ↦
      eq_zero_of_isComplexModulatedDiffSolution_of_bdd_of_stop_band (fun _ ↦ rfl) hF_per htr
        ((isComplexPendulumSolution_iff_modulated _ _ fig4Kappa_pos.ne' ω u).mp hu) hbdd i⟩
  rintro ⟨k, u, hu⟩
  exact (not_exists_isModulatedBlochMode_iff_gt_two (by decide) (fun _ ↦ rfl) hF_per).mpr htr
    ⟨k, u, (isPendulumBlochMode_iff_modulated _ _ fig4Kappa_pos.ne' ω 5 k u).mp hu⟩

/-- Positive-mass repair tuple $(3/5, 2/5, 4/5, 7/10, m_5)$ replacing $m_5 = 0$ by any positive
fifth mass $m_5 > 0$. -/
noncomputable def fig4PosMasses (m₅ : ℝ) : Fin 5 → ℝ := ![3 / 5, 2 / 5, 4 / 5, 7 / 10, m₅]
lemma fig4PosMasses_def (m₅ : ℝ) : fig4PosMasses m₅ = ![3 / 5, 2 / 5, 4 / 5, 7 / 10, m₅] := by rfl
@[simp, grind =] lemma fig4PosMasses_zero (m₅ : ℝ) : fig4PosMasses m₅ 0 = 3 / 5 := by rfl
@[simp, grind =] lemma fig4PosMasses_one (m₅ : ℝ) : fig4PosMasses m₅ 1 = 2 / 5 := by rfl
@[simp, grind =] lemma fig4PosMasses_two (m₅ : ℝ) : fig4PosMasses m₅ 2 = 4 / 5 := by rfl
@[simp, grind =] lemma fig4PosMasses_three (m₅ : ℝ) : fig4PosMasses m₅ 3 = 7 / 10 := by rfl
@[simp, grind =] lemma fig4PosMasses_four (m₅ : ℝ) : fig4PosMasses m₅ 4 = m₅ := by rfl

/-- Strict positivity of `fig4PosMasses m₅` for every $m_5 > 0$. -/
theorem fig4PosMasses_pos {m₅ : ℝ} (hm₅ : 0 < m₅) : ∀ i : Fin 5, 0 < fig4PosMasses m₅ i := by
  intro i; fin_cases i <;> simp [hm₅]

/-- **Repaired low-frequency hierarchical band gap $(0, \sqrt{2})$ for any positive fifth mass
$m_5 > 0$**. -/
theorem fig4Pos_low_isHierarchicalBandGap {m₅ : ℝ} (hm₅ : 0 < m₅) :
    IsHierarchicalBandGap
      (fun i ω ↦ pendulumParam (fig4PosMasses m₅ i) fig4Omega0Sq fig4Kappa ω)
      0 (Real.sqrt 2) := by
  have hsq : Real.sqrt 2 ^ 2 = fig4Omega0Sq := by
    rw [Real.sq_sqrt (by norm_num), fig4Omega0Sq_def]
  rw [← hsq]
  exact pendulum_homogeneous_low_isHierarchicalBandGap (by decide) (fig4PosMasses_pos hm₅)
    fig4Kappa_pos (Real.sqrt_pos.mpr (by norm_num))

/-- **Repaired high-frequency hierarchical band gap
$(\sqrt{\max(7, 4\kappa / m_5 + 2)}, \infty)$ for any positive fifth mass $m_5 > 0$**. -/
theorem fig4Pos_high_isHierarchicalBandGapOn {m₅ : ℝ} (hm₅ : 0 < m₅) :
    IsHierarchicalBandGapOn
      (fun i ω ↦ pendulumParam (fig4PosMasses m₅ i) fig4Omega0Sq fig4Kappa ω)
      (Set.Ioi (Real.sqrt (max 7 (4 * fig4Kappa / m₅ + 2)))) := by
  have hthr : massSpringThreshold (by decide) (fig4PosMasses m₅) fig4Kappa =
      max 5 (4 * fig4Kappa / m₅) := by
    apply le_antisymm
    · rw [massSpringThreshold_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      (fin_cases i <;> simp [fig4Kappa_def]) <;> norm_num
    · refine max_le ?_ ?_
      · have h1 := massSpring_div_le_threshold (by decide) (fig4PosMasses m₅) fig4Kappa 1
        have h1_val : 4 * fig4Kappa / fig4PosMasses m₅ 1 = 5 := by
          rw [fig4Kappa_def, fig4PosMasses_one]; norm_num
        linarith
      · have h4 := massSpring_div_le_threshold (by decide) (fig4PosMasses m₅) fig4Kappa 4
        rwa [fig4PosMasses_four] at h4
  have hmax : massSpringThreshold (by decide) (fig4PosMasses m₅) fig4Kappa + Real.sqrt 2 ^ 2 =
      max 7 (4 * fig4Kappa / m₅ + 2) := by
    rw [hthr, Real.sq_sqrt (by norm_num)]
    rcases le_total 5 (4 * fig4Kappa / m₅) with hle | hle
    · rw [max_eq_right hle, max_eq_right (by linarith)]
    · rw [max_eq_left hle, max_eq_left (by linarith)]; norm_num
  have hsq : Real.sqrt 2 ^ 2 = fig4Omega0Sq := by
    rw [Real.sq_sqrt (by norm_num), fig4Omega0Sq_def]
  rw [← hmax]
  simpa only [hsq] using
    pendulum_homogeneous_high_isHierarchicalBandGapOn (by decide) (fig4PosMasses_pos hm₅)
      fig4Kappa_pos (Real.sqrt 2)

/-! ### 3. Modulated Pendulums and Thresholds $\Omega_1, \Omega_2, \Omega_3, \Omega_4$
(Section 4.2.2) -/

/-- First modulated-pendulum squared-frequency threshold
$\Omega_1 = \min_{i \in \mathrm{Fin}\,n} \omega_i^2$. -/
noncomputable def pendulumOmega1 {n : ℕ} (hn : 0 < n) (ω_sq : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) ω_sq
lemma pendulumOmega1_def {n : ℕ} (hn : 0 < n) (ω_sq : Fin n → ℝ) :
    pendulumOmega1 hn ω_sq =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) ω_sq := by rfl

/-- Second modulated-pendulum squared-frequency threshold
$\Omega_2 = \min_{i \in \mathrm{Fin}\,n} (4\kappa / m_i + \omega_i^2)$ as written in the source
display. -/
noncomputable def pendulumOmega2 {n : ℕ} (hn : 0 < n) (m ω_sq : Fin n → ℝ) (κ : ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    (fun i ↦ 4 * κ / m i + ω_sq i)
lemma pendulumOmega2_def {n : ℕ} (hn : 0 < n) (m ω_sq : Fin n → ℝ) (κ : ℝ) :
    pendulumOmega2 hn m ω_sq κ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ 4 * κ / m i + ω_sq i) := by rfl

/-- Third modulated-pendulum squared-frequency threshold
$\Omega_3 = \max_{i \in \mathrm{Fin}\,n} \omega_i^2$. -/
noncomputable def pendulumOmega3 {n : ℕ} (hn : 0 < n) (ω_sq : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) ω_sq
lemma pendulumOmega3_def {n : ℕ} (hn : 0 < n) (ω_sq : Fin n → ℝ) :
    pendulumOmega3 hn ω_sq =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) ω_sq := by rfl

/-- Fourth modulated-pendulum squared-frequency threshold
$\Omega_4 = \max_{i \in \mathrm{Fin}\,n} (4\kappa / m_i + \omega_i^2)$. -/
noncomputable def pendulumOmega4 {n : ℕ} (hn : 0 < n) (m ω_sq : Fin n → ℝ) (κ : ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    (fun i ↦ 4 * κ / m i + ω_sq i)
lemma pendulumOmega4_def {n : ℕ} (hn : 0 < n) (m ω_sq : Fin n → ℝ) (κ : ℝ) :
    pendulumOmega4 hn m ω_sq κ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ 4 * κ / m i + ω_sq i) := by rfl

/-- `pendulumOmega1 hn ω_sq` bounds every site squared eigenfrequency $\omega_i^2$ from below. -/
theorem pendulumOmega1_le {n : ℕ} (hn : 0 < n) (ω_sq : Fin n → ℝ) (i : Fin n) :
    pendulumOmega1 hn ω_sq ≤ ω_sq i :=
  Finset.inf'_le ω_sq (Finset.mem_univ i)

/-- Every site upper pass-band edge $4\kappa / m_i + \omega_i^2$ is bounded above by
`pendulumOmega4 hn m ω_sq κ`. -/
theorem pendulum_le_omega4 {n : ℕ} (hn : 0 < n) (m ω_sq : Fin n → ℝ) (κ : ℝ) (i : Fin n) :
    4 * κ / m i + ω_sq i ≤ pendulumOmega4 hn m ω_sq κ :=
  Finset.le_sup' (fun j ↦ 4 * κ / m j + ω_sq j) (Finset.mem_univ i)

/-- **Unconditional low-frequency hierarchical band gap for modulated pendulums**: when $0 < n$,
$0 < m_i$, $0 < \omega_i^2$ for all $i$, and $0 < \kappa$, the interval $(0, \sqrt{\Omega_1})$ is a
hierarchical band gap. -/
theorem pendulum_modulated_low_isHierarchicalBandGap {n : ℕ} (hn : 0 < n)
    {m ω_sq : Fin n → ℝ} {κ : ℝ} (hm : ∀ i, 0 < m i) (hω_sq : ∀ i, 0 < ω_sq i)
    (hκ : 0 < κ) :
    IsHierarchicalBandGap (fun i ω ↦ pendulumParam (m i) (ω_sq i) κ ω)
      0 (Real.sqrt (pendulumOmega1 hn ω_sq)) := by
  have hΩ1_pos : 0 < pendulumOmega1 hn ω_sq := by
    rw [pendulumOmega1_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hω_sq i
  refine isHierarchicalBandGap_of_forall_abs_gt_two hn (Real.sqrt_pos.mpr hΩ1_pos)
    fun ω hω i ↦ ?_
  have hsq : ω ^ 2 < ω_sq i :=
    (pendulum_sq_lt_of_lt_sqrt hω.1.le hω.2).trans_le (pendulumOmega1_le hn ω_sq i)
  exact (pendulum_abs_param_gt_two_iff (hm i) hκ (ω_sq i) ω).mpr (Or.inl hsq)

/-- **Unconditional high-frequency hierarchical band gap for modulated pendulums**: when $0 < n$,
$0 < m_i$, $0 \le \omega_i^2$ for all $i$, and $0 < \kappa$, the open ray
$(\sqrt{\Omega_4}, \infty)$ is a hierarchical band gap. -/
theorem pendulum_modulated_high_isHierarchicalBandGapOn {n : ℕ} (hn : 0 < n)
    {m ω_sq : Fin n → ℝ} {κ : ℝ} (hm : ∀ i, 0 < m i) (hω_sq : ∀ i, 0 ≤ ω_sq i)
    (hκ : 0 < κ) :
    IsHierarchicalBandGapOn (fun i ω ↦ pendulumParam (m i) (ω_sq i) κ ω)
      (Set.Ioi (Real.sqrt (pendulumOmega4 hn m ω_sq κ))) := by
  refine isHierarchicalBandGapOn_of_forall_abs_gt_two hn isOpen_Ioi Set.nonempty_Ioi
    fun ω hω i ↦ ?_
  have h0_pos : 0 < 4 * κ / m ⟨0, hn⟩ + ω_sq ⟨0, hn⟩ :=
    add_pos_of_pos_of_nonneg (div_pos (by positivity) (hm ⟨0, hn⟩)) (hω_sq ⟨0, hn⟩)
  have hΩ4_nn : 0 ≤ pendulumOmega4 hn m ω_sq κ :=
    (h0_pos.trans_le (pendulum_le_omega4 hn m ω_sq κ ⟨0, hn⟩)).le
  have hsq : pendulumOmega4 hn m ω_sq κ < ω ^ 2 := pendulum_sq_gt_of_gt_sqrt hΩ4_nn hω
  exact (pendulum_abs_param_gt_two_iff (hm i) hκ (ω_sq i) ω).mpr
    (Or.inr ((pendulum_le_omega4 hn m ω_sq κ i).trans_lt hsq))

/-! #### Five-Pendulum Benchmark and Counterexample to $\Omega_2 < \omega^2 < \Omega_3$
(Section 4.2.2, Figure 5) -/

/-- Gravitational acceleration $g = 10$ for the modulated five-pendulum benchmark. -/
def fig5Gravity : ℝ := 10
lemma fig5Gravity_def : fig5Gravity = 10 := by rfl

/-- Strict positivity of `fig5Gravity`. -/
theorem fig5Gravity_pos : 0 < fig5Gravity := by
  rw [fig5Gravity_def]; norm_num

/-- Alternating pendulum length tuple $(5, 20, 5, 20, 5)$ for the modulated five-pendulum
benchmark. -/
def fig5Lengths : Fin 5 → ℝ := ![5, 20, 5, 20, 5]
lemma fig5Lengths_def : fig5Lengths = ![5, 20, 5, 20, 5] := by rfl
@[simp, grind =] lemma fig5Lengths_zero : fig5Lengths 0 = 5 := by rfl
@[simp, grind =] lemma fig5Lengths_one : fig5Lengths 1 = 20 := by rfl
@[simp, grind =] lemma fig5Lengths_two : fig5Lengths 2 = 5 := by rfl
@[simp, grind =] lemma fig5Lengths_three : fig5Lengths 3 = 20 := by rfl
@[simp, grind =] lemma fig5Lengths_four : fig5Lengths 4 = 5 := by rfl

/-- All five pendulum lengths in `fig5Lengths` are strictly positive. -/
theorem fig5Lengths_pos : ∀ i : Fin 5, 0 < fig5Lengths i := by
  intro i; fin_cases i <;> simp

/-- Squared pendulum eigenfrequencies $\omega_i^2 = g / l_i$ for the modulated five-pendulum
benchmark. -/
noncomputable def fig5OmegaSq : Fin 5 → ℝ :=
  fun i ↦ fig5Gravity / fig5Lengths i
lemma fig5OmegaSq_def : fig5OmegaSq = fun i ↦ fig5Gravity / fig5Lengths i := by rfl
lemma fig5OmegaSq_apply (i : Fin 5) : fig5OmegaSq i = fig5Gravity / fig5Lengths i := by rfl
@[simp, grind =] lemma fig5OmegaSq_zero : fig5OmegaSq 0 = 2 := by
  rw [fig5OmegaSq_apply, fig5Gravity_def, fig5Lengths_zero]; norm_num
@[simp, grind =] lemma fig5OmegaSq_one : fig5OmegaSq 1 = 1 / 2 := by
  rw [fig5OmegaSq_apply, fig5Gravity_def, fig5Lengths_one]; norm_num
@[simp, grind =] lemma fig5OmegaSq_two : fig5OmegaSq 2 = 2 := by
  rw [fig5OmegaSq_apply, fig5Gravity_def, fig5Lengths_two]; norm_num
@[simp, grind =] lemma fig5OmegaSq_three : fig5OmegaSq 3 = 1 / 2 := by
  rw [fig5OmegaSq_apply, fig5Gravity_def, fig5Lengths_three]; norm_num
@[simp, grind =] lemma fig5OmegaSq_four : fig5OmegaSq 4 = 2 := by
  rw [fig5OmegaSq_apply, fig5Gravity_def, fig5Lengths_four]; norm_num

/-- Explicit tuple evaluation `fig5OmegaSq = ![2, 1 / 2, 2, 1 / 2, 2]`. -/
theorem fig5OmegaSq_eq : fig5OmegaSq = ![2, 1 / 2, 2, 1 / 2, 2] := by
  ext i; fin_cases i <;> simp

/-- All five squared eigenfrequencies in `fig5OmegaSq` are strictly positive. -/
theorem fig5OmegaSq_pos : ∀ i : Fin 5, 0 < fig5OmegaSq i := by
  intro i; fin_cases i <;> simp

/-- Spring stiffness $\kappa = 1 / 2$ for the modulated five-pendulum benchmark. -/
noncomputable def fig5Kappa : ℝ := 1 / 2
lemma fig5Kappa_def : fig5Kappa = 1 / 2 := by rfl

/-- Strict positivity of `fig5Kappa`. -/
theorem fig5Kappa_pos : 0 < fig5Kappa := by
  rw [fig5Kappa_def]; norm_num

/-- Unit-cell mass tuple $(6/5, 2, 1, 11/5, 6/5)$ for the modulated five-pendulum benchmark. -/
noncomputable def fig5Masses : Fin 5 → ℝ := ![6 / 5, 2, 1, 11 / 5, 6 / 5]
lemma fig5Masses_def : fig5Masses = ![6 / 5, 2, 1, 11 / 5, 6 / 5] := by rfl
@[simp, grind =] lemma fig5Masses_zero : fig5Masses 0 = 6 / 5 := by rfl
@[simp, grind =] lemma fig5Masses_one : fig5Masses 1 = 2 := by rfl
@[simp, grind =] lemma fig5Masses_two : fig5Masses 2 = 1 := by rfl
@[simp, grind =] lemma fig5Masses_three : fig5Masses 3 = 11 / 5 := by rfl
@[simp, grind =] lemma fig5Masses_four : fig5Masses 4 = 6 / 5 := by rfl

/-- All five masses in `fig5Masses` are strictly positive. -/
theorem fig5Masses_pos : ∀ i : Fin 5, 0 < fig5Masses i := by
  intro i; fin_cases i <;> simp

/-- Exact value $\Omega_1 = 1 / 2$ on the modulated five-pendulum benchmark. -/
theorem fig5_pendulumOmega1_eq :
    pendulumOmega1 (by decide) fig5OmegaSq = 1 / 2 := by
  apply le_antisymm
  · calc pendulumOmega1 (by decide) fig5OmegaSq ≤ fig5OmegaSq 1 :=
          pendulumOmega1_le (by decide) fig5OmegaSq 1
      _ = 1 / 2 := fig5OmegaSq_one
  · rw [pendulumOmega1_def]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fig5OmegaSq_zero,
      fig5OmegaSq_one, fig5OmegaSq_two, fig5OmegaSq_three, fig5OmegaSq_four] <;> norm_num

/-- Exact value $\Omega_2 = 31 / 22$ on the modulated five-pendulum benchmark (attained at index
`3 : Fin 5`, corresponding to the fourth site $m_4 = 11/5$, $\omega_4^2 = 1/2$). -/
theorem fig5_pendulumOmega2_eq :
    pendulumOmega2 (by decide) fig5Masses fig5OmegaSq fig5Kappa = 31 / 22 := by
  apply le_antisymm
  · rw [pendulumOmega2_def]
    calc Finset.univ.inf' _ (fun i ↦ 4 * fig5Kappa / fig5Masses i + fig5OmegaSq i)
        ≤ 4 * fig5Kappa / fig5Masses 3 + fig5OmegaSq 3 :=
          Finset.inf'_le (fun i ↦ 4 * fig5Kappa / fig5Masses i + fig5OmegaSq i) (Finset.mem_univ 3)
      _ = 31 / 22 := by rw [fig5Kappa_def, fig5Masses_three, fig5OmegaSq_three]; norm_num
  · rw [pendulumOmega2_def]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fig5Masses_zero,
      fig5Masses_one, fig5Masses_two, fig5Masses_three, fig5Masses_four, fig5OmegaSq_zero,
      fig5OmegaSq_one, fig5OmegaSq_two, fig5OmegaSq_three, fig5OmegaSq_four, fig5Kappa_def] <;>
      norm_num

/-- Exact value $\Omega_3 = 2$ on the modulated five-pendulum benchmark. -/
theorem fig5_pendulumOmega3_eq :
    pendulumOmega3 (by decide) fig5OmegaSq = 2 := by
  apply le_antisymm
  · rw [pendulumOmega3_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fig5OmegaSq_zero,
      fig5OmegaSq_one, fig5OmegaSq_two, fig5OmegaSq_three, fig5OmegaSq_four] <;> norm_num
  · rw [pendulumOmega3_def]
    calc (2 : ℝ) = fig5OmegaSq 0 := fig5OmegaSq_zero.symm
      _ ≤ Finset.univ.sup' _ fig5OmegaSq := Finset.le_sup' fig5OmegaSq (Finset.mem_univ 0)

/-- Exact value $\Omega_4 = 4$ on the modulated five-pendulum benchmark (attained at index
`2 : Fin 5`, corresponding to the third site $m_3 = 1$, $\omega_3^2 = 2$). -/
theorem fig5_pendulumOmega4_eq :
    pendulumOmega4 (by decide) fig5Masses fig5OmegaSq fig5Kappa = 4 := by
  apply le_antisymm
  · rw [pendulumOmega4_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fig5Masses_zero,
      fig5Masses_one, fig5Masses_two, fig5Masses_three, fig5Masses_four, fig5OmegaSq_zero,
      fig5OmegaSq_one, fig5OmegaSq_two, fig5OmegaSq_three, fig5OmegaSq_four, fig5Kappa_def] <;>
      norm_num
  · calc (4 : ℝ) = 4 * fig5Kappa / fig5Masses 2 + fig5OmegaSq 2 := by
          rw [fig5Kappa_def, fig5Masses_two, fig5OmegaSq_two]; norm_num
      _ ≤ pendulumOmega4 (by decide) fig5Masses fig5OmegaSq fig5Kappa :=
          pendulum_le_omega4 (by decide) fig5Masses fig5OmegaSq fig5Kappa 2

/-- **Counterexample to the intermediate formula $\Omega_2 < \omega^2 < \Omega_3$ on the
five-pendulum benchmark**: all physical positivity hypotheses hold, and $\omega = 6 / 5$ satisfies
$\Omega_2 = 31 / 22 < \omega^2 = 36 / 25 < 2 = \Omega_3$ (so
$\omega \in (\sqrt{31/22}, \sqrt{2})$), yet the second site (`1 : Fin 5`, $m_2 = 2$,
$\omega_2^2 = 1/2$) lies in its pass band with $|\mathrm{tr}\,S_2(6/5)| = 44 / 25 \le 2$, refuting
`IsHierarchicalBandGap` on $(\sqrt{\Omega_2}, \sqrt{\Omega_3})$. -/
theorem fig5_mid_omega_mem_Omegai_interval_not_bandGap :
    0 < fig5Kappa ∧
      (∀ i : Fin 5, 0 < fig5Masses i) ∧
      (∀ i : Fin 5, 0 < fig5Lengths i) ∧
      pendulumOmega2 (by decide) fig5Masses fig5OmegaSq fig5Kappa < (6 / 5 : ℝ) ^ 2 ∧
      (6 / 5 : ℝ) ^ 2 < pendulumOmega3 (by decide) fig5OmegaSq ∧
      (6 / 5 : ℝ) ∈ Set.Ioo (Real.sqrt (31 / 22)) (Real.sqrt 2) ∧
      |pendulumTrace (fig5Masses 1) (fig5OmegaSq 1) fig5Kappa (6 / 5)| = 44 / 25 ∧
      |pendulumTrace (fig5Masses 1) (fig5OmegaSq 1) fig5Kappa (6 / 5)| ≤ 2 ∧
      ¬IsHierarchicalBandGap
        (fun i ω ↦ pendulumParam (fig5Masses i) (fig5OmegaSq i) fig5Kappa ω)
        (Real.sqrt (pendulumOmega2 (by decide) fig5Masses fig5OmegaSq fig5Kappa))
        (Real.sqrt (pendulumOmega3 (by decide) fig5OmegaSq)) := by
  have hmem : (6 / 5 : ℝ) ∈ Set.Ioo (Real.sqrt (31 / 22)) (Real.sqrt 2) := by
    refine ⟨(Real.sqrt_lt' (by norm_num)).mpr (by norm_num),
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)⟩
  have htr : |pendulumTrace (fig5Masses 1) (fig5OmegaSq 1) fig5Kappa (6 / 5)| = 44 / 25 := by
    rw [pendulumTrace_apply, fig5Masses_one, fig5OmegaSq_one, fig5Kappa_def]; norm_num
  refine ⟨fig5Kappa_pos, fig5Masses_pos, fig5Lengths_pos, ?_, ?_, hmem, htr, ?_, ?_⟩
  · rw [fig5_pendulumOmega2_eq]; norm_num
  · rw [fig5_pendulumOmega3_eq]; norm_num
  · rw [htr]; norm_num
  · rw [fig5_pendulumOmega2_eq, fig5_pendulumOmega3_eq, isHierarchicalBandGap_iff_abs_gt_two]
    rintro ⟨-, hω⟩
    have h1 : 2 < |pendulumParam (fig5Masses 1) (fig5OmegaSq 1) fig5Kappa (6 / 5)| :=
      (hω (6 / 5) hmem).1 1
    rw [pendulumParam_eq_neg_pendulumTrace, abs_neg, htr] at h1
    linarith

/-! #### Sharp Repaired Mid-Frequency Hierarchical Band-Gap Theorem -/

/-- Sharp lower squared-frequency threshold
$\Omega_{2,\mathrm{sharp}} = \max_{i \in I_{\mathrm{low}}} (4\kappa / m_i + \omega_i^2)$ across the
low-eigenfrequency site subpopulation $I_{\mathrm{low}}$. -/
noncomputable def pendulumBipartitionOmega2 {n : ℕ} {I_low : Finset (Fin n)}
    (h_low : I_low.Nonempty) (m ω_sq : Fin n → ℝ) (κ : ℝ) : ℝ :=
  I_low.sup' h_low (fun i ↦ 4 * κ / m i + ω_sq i)
lemma pendulumBipartitionOmega2_def {n : ℕ} {I_low : Finset (Fin n)}
    (h_low : I_low.Nonempty) (m ω_sq : Fin n → ℝ) (κ : ℝ) :
  pendulumBipartitionOmega2 h_low m ω_sq κ =
      I_low.sup' h_low (fun i ↦ 4 * κ / m i + ω_sq i) := by rfl

/-- Sharp upper squared-frequency threshold
$\Omega_{3,\mathrm{sharp}} = \min_{i \in I_{\mathrm{high}}} \omega_i^2$ across the
high-eigenfrequency site subpopulation $I_{\mathrm{high}}$. -/
noncomputable def pendulumBipartitionOmega3 {n : ℕ} {I_high : Finset (Fin n)}
    (h_high : I_high.Nonempty) (ω_sq : Fin n → ℝ) : ℝ :=
  I_high.inf' h_high ω_sq
lemma pendulumBipartitionOmega3_def {n : ℕ} {I_high : Finset (Fin n)}
    (h_high : I_high.Nonempty) (ω_sq : Fin n → ℝ) :
    pendulumBipartitionOmega3 h_high ω_sq = I_high.inf' h_high ω_sq := by rfl

/-- **Sharp mid-frequency hierarchical band gap for bipartitioned coupled pendulums**: given a
nonempty unit cell ($0 < n$) with $0 < \kappa$, $0 < m_i$, and $0 \le \omega_i^2$ covered by two
nonempty site subsets $I_{\mathrm{low}}, I_{\mathrm{high}} \subseteq \mathrm{Fin}\,n$, whenever
$\Omega_{2,\mathrm{sharp}} = \max_{i \in I_{\mathrm{low}}} (4\kappa / m_i + \omega_i^2) <
\min_{i \in I_{\mathrm{high}}} \omega_i^2 = \Omega_{3,\mathrm{sharp}}$, the open interval
$(\sqrt{\Omega_{2,\mathrm{sharp}}}, \sqrt{\Omega_{3,\mathrm{sharp}}})$ is a hierarchical band
gap. -/
theorem pendulum_bipartition_mid_isHierarchicalBandGap {n : ℕ} (hn : 0 < n)
    {m ω_sq : Fin n → ℝ} {κ : ℝ} (hm : ∀ i, 0 < m i) (hω_sq : ∀ i, 0 ≤ ω_sq i)
    (hκ : 0 < κ) {I_low I_high : Finset (Fin n)} (h_low : I_low.Nonempty)
    (h_high : I_high.Nonempty) (h_cover : ∀ i : Fin n, i ∈ I_low ∨ i ∈ I_high)
    (hgap : pendulumBipartitionOmega2 h_low m ω_sq κ <
      pendulumBipartitionOmega3 h_high ω_sq) :
    IsHierarchicalBandGap (fun i ω ↦ pendulumParam (m i) (ω_sq i) κ ω)
      (Real.sqrt (pendulumBipartitionOmega2 h_low m ω_sq κ))
      (Real.sqrt (pendulumBipartitionOmega3 h_high ω_sq)) := by
  obtain ⟨i₀, hi₀⟩ := id h_low
  have hΩ2_pos : 0 < pendulumBipartitionOmega2 h_low m ω_sq κ := by
    have hi₀_pos : 0 < 4 * κ / m i₀ + ω_sq i₀ :=
      add_pos_of_pos_of_nonneg (div_pos (by positivity) (hm i₀)) (hω_sq i₀)
    exact hi₀_pos.trans_le (Finset.le_sup' (fun j ↦ 4 * κ / m j + ω_sq j) hi₀)
  have hsqrt_lt : Real.sqrt (pendulumBipartitionOmega2 h_low m ω_sq κ) <
      Real.sqrt (pendulumBipartitionOmega3 h_high ω_sq) :=
    Real.sqrt_lt_sqrt hΩ2_pos.le hgap
  refine isHierarchicalBandGap_of_forall_abs_gt_two hn hsqrt_lt fun ω hω i ↦ ?_
  have hω_nn : 0 ≤ ω := (Real.sqrt_nonneg _).trans hω.1.le
  have hsq_gt : pendulumBipartitionOmega2 h_low m ω_sq κ < ω ^ 2 :=
    pendulum_sq_gt_of_gt_sqrt hΩ2_pos.le hω.1
  have hsq_lt : ω ^ 2 < pendulumBipartitionOmega3 h_high ω_sq :=
    pendulum_sq_lt_of_lt_sqrt hω_nn hω.2
  rw [pendulum_abs_param_gt_two_iff (hm i) hκ]
  rcases h_cover i with hlo | hhi
  · right; exact (Finset.le_sup' (fun j ↦ 4 * κ / m j + ω_sq j) hlo).trans_lt hsq_gt
  · left; exact hsq_lt.trans_le (Finset.inf'_le ω_sq hhi)

/-- Low-eigenfrequency site subset $\{1, 3\} \subseteq \mathrm{Fin}\,5$ ($1$-indexed $\{2, 4\}$,
with $l_i = 20$ and $\omega_i^2 = 1/2$) for the five-pendulum benchmark. -/
def fig5LowSites : Finset (Fin 5) := {1, 3}
lemma fig5LowSites_def : fig5LowSites = {1, 3} := by rfl

/-- High-eigenfrequency site subset $\{0, 2, 4\} \subseteq \mathrm{Fin}\,5$ ($1$-indexed
$\{1, 3, 5\}$, with $l_i = 5$ and $\omega_i^2 = 2$) for the five-pendulum benchmark. -/
def fig5HighSites : Finset (Fin 5) := {0, 2, 4}
lemma fig5HighSites_def : fig5HighSites = {0, 2, 4} := by rfl

/-- Exact sharp lower mid-frequency threshold $\Omega_{2,\mathrm{sharp}} = 3 / 2$ on the
five-pendulum benchmark. -/
theorem fig5_bipartitionOmega2_eq :
    pendulumBipartitionOmega2 (I_low := fig5LowSites) (by decide)
      fig5Masses fig5OmegaSq fig5Kappa = 3 / 2 := by
  apply le_antisymm
  · rw [pendulumBipartitionOmega2_def]
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [fig5LowSites_def] at hi
    fin_cases hi <;> simp only [fig5Masses_one, fig5Masses_three, fig5OmegaSq_one,
      fig5OmegaSq_three, fig5Kappa_def] <;> norm_num
  · rw [pendulumBipartitionOmega2_def]
    have hmem : (1 : Fin 5) ∈ fig5LowSites := by decide
    calc (3 / 2 : ℝ) = 4 * fig5Kappa / fig5Masses 1 + fig5OmegaSq 1 := by
          rw [fig5Kappa_def, fig5Masses_one, fig5OmegaSq_one]; norm_num
      _ ≤ fig5LowSites.sup' _ (fun i ↦ 4 * fig5Kappa / fig5Masses i + fig5OmegaSq i) :=
          Finset.le_sup' (fun i ↦ 4 * fig5Kappa / fig5Masses i + fig5OmegaSq i) hmem

/-- Exact sharp upper mid-frequency threshold $\Omega_{3,\mathrm{sharp}} = 2$ on the five-pendulum
benchmark. -/
theorem fig5_bipartitionOmega3_eq :
    pendulumBipartitionOmega3 (I_high := fig5HighSites) (by decide) fig5OmegaSq = 2 := by
  apply le_antisymm
  · rw [pendulumBipartitionOmega3_def]
    have hmem : (0 : Fin 5) ∈ fig5HighSites := by decide
    calc fig5HighSites.inf' _ fig5OmegaSq ≤ fig5OmegaSq 0 := Finset.inf'_le fig5OmegaSq hmem
      _ = 2 := fig5OmegaSq_zero
  · rw [pendulumBipartitionOmega3_def]
    refine Finset.le_inf' _ _ fun i hi ↦ ?_
    rw [fig5HighSites_def] at hi
    fin_cases hi <;> simp only [fig5OmegaSq_zero, fig5OmegaSq_two, fig5OmegaSq_four, le_refl]

/-- **Low-frequency hierarchical band gap $(0, \sqrt{1/2})$ for the five-pendulum benchmark**. -/
theorem fig5_low_isHierarchicalBandGap :
    IsHierarchicalBandGap
      (fun i ω ↦ pendulumParam (fig5Masses i) (fig5OmegaSq i) fig5Kappa ω)
      0 (Real.sqrt (1 / 2)) := by
  rw [← fig5_pendulumOmega1_eq]
  exact pendulum_modulated_low_isHierarchicalBandGap (by decide) fig5Masses_pos fig5OmegaSq_pos
    fig5Kappa_pos

/-- **Repaired mid-frequency hierarchical band gap $(\sqrt{3/2}, \sqrt{2})$ for the five-pendulum
benchmark** ($3/2 < \omega^2 < 2$). -/
theorem fig5_repaired_mid_isHierarchicalBandGap :
    IsHierarchicalBandGap
      (fun i ω ↦ pendulumParam (fig5Masses i) (fig5OmegaSq i) fig5Kappa ω)
      (Real.sqrt (3 / 2)) (Real.sqrt 2) := by
  have hcover : ∀ i : Fin 5, i ∈ fig5LowSites ∨ i ∈ fig5HighSites := by decide
  have hgap :
      pendulumBipartitionOmega2 (I_low := fig5LowSites) (by decide)
        fig5Masses fig5OmegaSq fig5Kappa <
      pendulumBipartitionOmega3 (I_high := fig5HighSites) (by decide) fig5OmegaSq := by
    rw [fig5_bipartitionOmega2_eq, fig5_bipartitionOmega3_eq]; norm_num
  have hmid := pendulum_bipartition_mid_isHierarchicalBandGap (by decide) fig5Masses_pos
    (fun i ↦ (fig5OmegaSq_pos i).le) fig5Kappa_pos (by decide) (by decide) hcover hgap
  rwa [fig5_bipartitionOmega2_eq, fig5_bipartitionOmega3_eq] at hmid

/-- **High-frequency hierarchical band gap $(2, \infty)$ for the five-pendulum benchmark**
($4 = \Omega_4 < \omega^2$). -/
theorem fig5_high_isHierarchicalBandGapOn :
    IsHierarchicalBandGapOn
      (fun i ω ↦ pendulumParam (fig5Masses i) (fig5OmegaSq i) fig5Kappa ω)
      (Set.Ioi 2) := by
  have hsqrt : Real.sqrt (pendulumOmega4 (by decide) fig5Masses fig5OmegaSq fig5Kappa) = 2 := by
    rw [fig5_pendulumOmega4_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← hsqrt]
  exact pendulum_modulated_high_isHierarchicalBandGapOn (by decide) fig5Masses_pos
    (fun i ↦ (fig5OmegaSq_pos i).le) fig5Kappa_pos

end Papers.arxiv_2401_06689
