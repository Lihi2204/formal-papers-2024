module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Dunckley and Bryn Davies,
"Hierarchical band gaps in complex periodic systems", arXiv:2401.06689 (v1),
https://arxiv.org/abs/2401.06689. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06689.MainResults

/-!
# Locally Resonant Phononic Crystals and Effective-Mass Band Gaps

This module formalizes Section 4.3 (`\subsection{Resonant phononic crystals}`) of Lucas Dunckley and
Bryn Davies, *Hierarchical band gaps in complex periodic systems*, `arXiv:2401.06689v1`
(`hierarchical_ljd.tex`, lines 448–491, equations
`\label{eq:resonant}` and (4.11), and Figure 8 `\label{fig:phononic_3}`):

1. **Frequency-dependent effective mass and locally resonant difference equation
(`\label{eq:resonant}`, equation (4.11), lines 472–480)**:
- the singular effective mass $M_i^{\mathrm{eff}}(\omega) = M + \frac{m \omega_i^2}{\omega_i^2 -
  \omega^2}$ (`resonantEffMass`), real and complex solutions of the locally resonant difference
  equation $(2 \kappa - M_i^{\mathrm{eff}}(\omega) \omega^2) u_i = \kappa u_{i-1} + \kappa u_{i+1}$
  (`IsResonantPhononicSolution`, `IsComplexResonantPhononicSolution`), Floquet–Bloch modes
  (`IsResonantPhononicBlochMode`), and the on-site transfer parameter $t_i(\omega) =
  M_i^{\mathrm{eff}}(\omega) \omega^2 / \kappa - 2$ (`resonantParam`);
- equivalence away from resonance poles ($\omega^2 \ne \omega_i^2$) with the pole-free coupled
  host-resonator balance (`isResonantPhononicSolution_iff_cleared`) and, for $\kappa \ne 0$, with
  the canonical modulated difference equation of Section 2 with $V \equiv -2$ and
  $F(i, \omega) = -M_i^{\mathrm{eff}}(\omega) \omega^2 / \kappa$
  (`isResonantPhononicSolution_iff_modulated`, `isComplexResonantPhononicSolution_iff_modulated`),
  first-order state-vector propagation (`isResonantPhononicSolution_iff_stateVec`,
  `isComplexResonantPhononicSolution_iff_stateVec`), Floquet–Bloch mode equivalence
  (`isResonantPhononicBlochMode_iff_modulated`), and cleared-denominator membership in $\mathcal{T}$
  (`resonant_symplecticTransferSL_mem_transferSubset_iff`).
2. **Exact single-resonator pass-band and stop-band structure**:
- characteristic quadratic discriminant $\Delta = ((M + m)\omega_{\mathrm{res}}^2 + 4\kappa)^2 - 16
  M \kappa \omega_{\mathrm{res}}^2$ (`resonantDiscriminant`), its positive sum-of-squares
  decomposition (`resonantDiscriminant_eq_sq_add`, `resonantDiscriminant_pos`), and exact
  squared-frequency band edges $r_- < \omega_{\mathrm{res}}^2 < r_0 < r_+$ (`resonantLowerEdgeSq`,
  `resonantZeroMassSq`, `resonantUpperEdgeSq`, `resonant_edges_strict_order`);
- complete single-site pass/stop classification for $0 < M$, $0 < m$, $0 < \kappa$, $0 <
  \omega_{\mathrm{res}}$: low-frequency acoustic pass band $\omega^2 \le r_-$
  (`resonant_abs_param_le_two_of_le_lowerEdge`), intermediate local-resonance stop band $r_- <
  \omega^2 < r_0$ away from $\omega^2 = \omega_{\mathrm{res}}^2$
  (`resonant_abs_param_gt_two_of_mem_mid`), upper optical pass band $r_0 \le \omega^2 \le r_+$
  (`resonant_abs_param_le_two_of_mem_upper_pass`), high-frequency stop band $r_+ < \omega^2$
  (`resonant_abs_param_gt_two_of_upperEdge_lt`), and sharp equivalences
  (`resonant_abs_param_le_two_iff`, `resonant_abs_param_gt_two_iff`,
  `resonant_mem_transferSubset_iff`).
3. **Multi-resonator hierarchical band gaps and Figure 8 benchmark (lines 482–489)**:
- universal low-frequency pass band near $\omega = 0$ and absence of any hierarchical band gap of
  the form $(0, b)$ (`phononic_low_freq_all_pass_band`, `phononic_not_isHierarchicalBandGap_zero`),
  resonance-free intermediate hierarchical band gaps (`phononic_mid_isHierarchicalBandGap`),
  pole-free high-frequency hierarchical band gaps on $(\sqrt{\max_i r_{+,i}}, \infty)$
  (`phononic_high_isHierarchicalBandGapOn`), and periodic lattice stop-band consequences excluding
  Floquet–Bloch modes and nonzero bounded solutions on $\mathbb{Z}$ (`phononicPeriodicExt`,
  `periodic_ne_resonance_sq_of_unitCell`, `phononic_stop_band_of_isHierarchicalBandGapOn`,
  `phononic_mid_periodic_stop_band`, `phononic_high_periodic_stop_band`);
- concrete verification of the five-resonator system of Figure 8 (`fig8M`, `fig8m`, `fig8Kappa`,
  `fig8OmegaRes` with $\omega_1^2 = 6$, $\omega_2^2 = 4$, $\omega_3^2 = 8$, $\omega_4^2 = 6$,
  $\omega_5^2 = 10$, $m = 1/2$, $M = 2$, $\kappa = 1$) with exact band-gap thresholds
  $\Omega_1 = (29 - \sqrt{521})/4 = \max_i r_{-,i}$ (`fig8Omega1`,
  `fig8Omega1_eq_sup_lowerEdgeSq`), $\Omega_2 = 5 = \min_i r_{0,i}$ (`fig8Omega2`,
  `fig8Omega2_eq_inf_zeroMassSq`), and $\Omega_3 = (29 + \sqrt{521})/4 = \max_i r_{+,i}$
  (`fig8Omega3`, `fig8Omega3_eq_sup_upperEdgeSq`), establishing sharp resonance-free intermediate
  hierarchical band gaps on $(\sqrt{\Omega_1}, 2)$ and $(2, \sqrt{\Omega_2})$, the sharp
  high-frequency hierarchical band gap on $(\sqrt{\Omega_3}, \infty)$, and periodic stop-band
  exclusion on $\mathbb{Z}$ (`fig8_mid_lower_isHierarchicalBandGap`,
  `fig8_mid_upper_isHierarchicalBandGap`, `fig8_high_isHierarchicalBandGapOn`,
  `fig8_periodic_stop_bands`).

## Main declarations

- `Papers.«arxiv-2401.06689».resonantEffMass`,
  `Papers.«arxiv-2401.06689».IsResonantPhononicSolution`,
  `Papers.«arxiv-2401.06689».IsComplexResonantPhononicSolution`,
  `Papers.«arxiv-2401.06689».IsResonantPhononicBlochMode`,
  `Papers.«arxiv-2401.06689».resonantParam`,
  `Papers.«arxiv-2401.06689».isResonantPhononicSolution_iff_cleared`,
  `Papers.«arxiv-2401.06689».isResonantPhononicSolution_iff_modulated`,
  `Papers.«arxiv-2401.06689».isResonantPhononicSolution_iff_stateVec`,
  `Papers.«arxiv-2401.06689».resonant_symplecticTransferSL_mem_transferSubset_iff`: effective mass,
  locally resonant phononic difference equation, and pole-guarded reductions to Section 2 modulated
  transfer systems.
- `Papers.«arxiv-2401.06689».resonantDiscriminant`,
  `Papers.«arxiv-2401.06689».resonantDiscriminant_pos`,
  `Papers.«arxiv-2401.06689».resonantLowerEdgeSq`, `Papers.«arxiv-2401.06689».resonantZeroMassSq`,
  `Papers.«arxiv-2401.06689».resonantUpperEdgeSq`,
  `Papers.«arxiv-2401.06689».resonant_edges_strict_order`,
  `Papers.«arxiv-2401.06689».resonantLowerEdgeSq_lt_bare_cutoff`: discriminant and strict four-point
  ordering of squared-frequency band edges.
- `Papers.«arxiv-2401.06689».resonant_abs_param_le_two_of_le_lowerEdge`,
  `Papers.«arxiv-2401.06689».resonant_abs_param_gt_two_of_mem_mid`,
  `Papers.«arxiv-2401.06689».resonant_abs_param_le_two_of_mem_upper_pass`,
  `Papers.«arxiv-2401.06689».resonant_abs_param_gt_two_of_upperEdge_lt`,
  `Papers.«arxiv-2401.06689».resonant_abs_param_le_two_iff`,
  `Papers.«arxiv-2401.06689».resonant_abs_param_gt_two_iff`,
  `Papers.«arxiv-2401.06689».resonant_mem_transferSubset_iff`: complete single-resonator pass-band
  and stop-band classification.
- `Papers.«arxiv-2401.06689».phononicPeriodicExt`,
  `Papers.«arxiv-2401.06689».periodic_ne_resonance_sq_of_unitCell`,
  `Papers.«arxiv-2401.06689».phononic_stop_band_of_isHierarchicalBandGapOn`,
  `Papers.«arxiv-2401.06689».phononic_low_freq_all_pass_band`,
  `Papers.«arxiv-2401.06689».phononic_not_isHierarchicalBandGap_zero`,
  `Papers.«arxiv-2401.06689».phononic_mid_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».phononic_mid_periodic_stop_band`,
  `Papers.«arxiv-2401.06689».phononic_high_isHierarchicalBandGapOn`,
  `Papers.«arxiv-2401.06689».phononic_high_periodic_stop_band`: multi-resonator pass/stop theorems
  and periodic lattice stop-band exclusion.
- `Papers.«arxiv-2401.06689».fig8M`, `Papers.«arxiv-2401.06689».fig8m`,
  `Papers.«arxiv-2401.06689».fig8Kappa`, `Papers.«arxiv-2401.06689».fig8OmegaRes`,
  `Papers.«arxiv-2401.06689».fig8Omega1`, `Papers.«arxiv-2401.06689».fig8Omega2`,
  `Papers.«arxiv-2401.06689».fig8Omega3`,
  `Papers.«arxiv-2401.06689».fig8Omega1_eq_sup_lowerEdgeSq`,
  `Papers.«arxiv-2401.06689».fig8Omega2_eq_inf_zeroMassSq`,
  `Papers.«arxiv-2401.06689».fig8Omega3_eq_sup_upperEdgeSq`,
  `Papers.«arxiv-2401.06689».fig8_omega_bounds`,
  `Papers.«arxiv-2401.06689».fig8_low_freq_all_pass_band`,
  `Papers.«arxiv-2401.06689».fig8_mid_lower_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».fig8_mid_upper_isHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».fig8_high_isHierarchicalBandGapOn`,
  `Papers.«arxiv-2401.06689».fig8_periodic_stop_bands`: Figure 8 five-resonator benchmark and exact
  band-gap thresholds.

## Source correspondence

- Section 4.3, equation `\label{eq:resonant}` and equation (4.11) (lines 472–480):
  `resonantEffMass`, `IsResonantPhononicSolution`, `IsComplexResonantPhononicSolution`,
  `IsResonantPhononicBlochMode`, `resonantParam`, `isResonantPhononicSolution_iff_cleared`,
  `isResonantPhononicSolution_iff_modulated`, `isComplexResonantPhononicSolution_iff_modulated`,
  `isResonantPhononicSolution_iff_stateVec`, `isComplexResonantPhononicSolution_iff_stateVec`,
  `isResonantPhononicBlochMode_iff_modulated`,
  `resonant_symplecticTransferSL_mem_transferSubset_iff`.
- Section 4.3, single-resonator and complex-cell spectral band structure (lines 482–489):
  `resonantDiscriminant`, `resonantDiscriminant_pos`, `resonantLowerEdgeSq`, `resonantZeroMassSq`,
  `resonantUpperEdgeSq`, `resonant_edges_strict_order`, `resonant_abs_param_le_two_of_le_lowerEdge`,
  `resonant_abs_param_gt_two_of_mem_mid`, `resonant_abs_param_le_two_of_mem_upper_pass`,
  `resonant_abs_param_gt_two_of_upperEdge_lt`, `resonant_abs_param_le_two_iff`,
  `resonant_abs_param_gt_two_iff`, `resonant_mem_transferSubset_iff`,
  `phononic_low_freq_all_pass_band`, `phononic_not_isHierarchicalBandGap_zero`,
  `phononic_mid_isHierarchicalBandGap`, `phononic_high_isHierarchicalBandGapOn`.
- Section 4.3, Figure 8 (`\label{fig:phononic_3}`, lines 482–489): `fig8M`, `fig8m`, `fig8Kappa`,
  `fig8OmegaRes`, `fig8Omega1`, `fig8Omega2`, `fig8Omega3`, `fig8Omega1_eq_sup_lowerEdgeSq`,
  `fig8Omega2_eq_inf_zeroMassSq`, `fig8Omega3_eq_sup_upperEdgeSq`, `fig8_omega_bounds`,
  `fig8_low_freq_all_pass_band`, `fig8_mid_lower_isHierarchicalBandGap`,
  `fig8_mid_upper_isHierarchicalBandGap`, `fig8_high_isHierarchicalBandGapOn`,
  `fig8_periodic_stop_bands`.
-/

public section

namespace Papers.arxiv_2401_06689

/-! ### 1. Frequency-Dependent Effective Mass and Locally Resonant Difference Equation -/

/-- Frequency-dependent effective mass
$M^{\mathrm{eff}}(\omega) = M + m \omega_{\mathrm{res}}^2 / (\omega_{\mathrm{res}}^2 - \omega^2)$
of a locally resonant acoustic element with host mass $M$, resonator mass $m$, resonant frequency
$\omega_{\mathrm{res}}$, and wave frequency $\omega$. -/
noncomputable def resonantEffMass (M m ω_res ω : ℝ) : ℝ :=
  M + m * ω_res ^ 2 / (ω_res ^ 2 - ω ^ 2)
lemma resonantEffMass_def (M m ω_res ω : ℝ) :
    resonantEffMass M m ω_res ω = M + m * ω_res ^ 2 / (ω_res ^ 2 - ω ^ 2) := by rfl
@[simp, grind =] lemma resonantEffMass_apply (M m ω_res ω : ℝ) :
    resonantEffMass M m ω_res ω = M + m * ω_res ^ 2 / (ω_res ^ 2 - ω ^ 2) := by rfl

/-- At zero wave frequency ($\omega = 0$), a nonzero resonant frequency
$\omega_{\mathrm{res}} \ne 0$ yields static effective mass $M^{\mathrm{eff}}(0) = M + m$. -/
theorem resonantEffMass_zero {M m ω_res : ℝ} (hω : ω_res ≠ 0) :
    resonantEffMass M m ω_res 0 = M + m := by
  have hsq : ω_res ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rw [resonantEffMass_def]
  field_simp
  ring

/-- The effective mass $M^{\mathrm{eff}}(\omega)$ is an even function of $\omega$. -/
theorem resonantEffMass_neg (M m ω_res ω : ℝ) :
    resonantEffMass M m ω_res (-ω) = resonantEffMass M m ω_res ω := by
  simp only [resonantEffMass_apply, even_two.neg_pow]

/-- Away from the resonance pole ($\omega^2 \ne \omega_{\mathrm{res}}^2$), the effective mass
combines over a single denominator as
$\frac{(M + m)\omega_{\mathrm{res}}^2 - M \omega^2}{\omega_{\mathrm{res}}^2 - \omega^2}$. -/
theorem resonantEffMass_eq_div {M m ω_res ω : ℝ} (hres : ω ^ 2 ≠ ω_res ^ 2) :
    resonantEffMass M m ω_res ω =
      ((M + m) * ω_res ^ 2 - M * ω ^ 2) / (ω_res ^ 2 - ω ^ 2) := by
  have hsub : ω_res ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hres.symm
  rw [resonantEffMass_def]
  field_simp
  ring

/-- A real displacement sequence $u \colon \mathbb{Z} \to \mathbb{R}$ solves the locally resonant
phononic difference equation with host mass $M$, resonator mass $m$, spring stiffness $\kappa$,
resonant frequencies $\omega_{\mathrm{res}} \colon \mathbb{Z} \to \mathbb{R}$, and wave frequency
$\omega \in \mathbb{R}$ if
$(2 \kappa - M_i^{\mathrm{eff}}(\omega) \omega^2) u_i = \kappa u_{i-1} + \kappa u_{i+1}$ for all
$i \in \mathbb{Z}$. -/
def IsResonantPhononicSolution (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ) (u : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, (2 * κ - resonantEffMass M m (ω_res i) ω * ω ^ 2) * u i =
    κ * u (i - 1) + κ * u (i + 1)
lemma isResonantPhononicSolution_def (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ) (u : ℤ → ℝ) :
    IsResonantPhononicSolution M m κ ω_res ω u =
      ∀ i : ℤ, (2 * κ - resonantEffMass M m (ω_res i) ω * ω ^ 2) * u i =
        κ * u (i - 1) + κ * u (i + 1) := by rfl
@[simp, grind =] lemma isResonantPhononicSolution_iff (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ)
    (u : ℤ → ℝ) :
    IsResonantPhononicSolution M m κ ω_res ω u ↔
      ∀ i : ℤ, (2 * κ - resonantEffMass M m (ω_res i) ω * ω ^ 2) * u i =
        κ * u (i - 1) + κ * u (i + 1) := by rfl

/-- A complex displacement sequence $u \colon \mathbb{Z} \to \mathbb{C}$ solves the locally resonant
phononic difference equation with real parameters $M, m, \kappa$, resonant frequencies
$\omega_{\mathrm{res}} \colon \mathbb{Z} \to \mathbb{R}$, and wave frequency $\omega \in \mathbb{R}$
if $(2 \kappa - M_i^{\mathrm{eff}}(\omega) \omega^2) u_i = \kappa u_{i-1} + \kappa u_{i+1}$ for all
$i \in \mathbb{Z}$. -/
def IsComplexResonantPhononicSolution (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ i : ℤ, ((2 * κ - resonantEffMass M m (ω_res i) ω * ω ^ 2 : ℝ) : ℂ) * u i =
    (κ : ℂ) * u (i - 1) + (κ : ℂ) * u (i + 1)
lemma isComplexResonantPhononicSolution_def (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ) (u : ℤ → ℂ) :
    IsComplexResonantPhononicSolution M m κ ω_res ω u =
      ∀ i : ℤ, ((2 * κ - resonantEffMass M m (ω_res i) ω * ω ^ 2 : ℝ) : ℂ) * u i =
        (κ : ℂ) * u (i - 1) + (κ : ℂ) * u (i + 1) := by rfl
@[simp, grind =] lemma isComplexResonantPhononicSolution_iff (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ)
    (u : ℤ → ℂ) :
    IsComplexResonantPhononicSolution M m κ ω_res ω u ↔
      ∀ i : ℤ, ((2 * κ - resonantEffMass M m (ω_res i) ω * ω ^ 2 : ℝ) : ℂ) * u i =
        (κ : ℂ) * u (i - 1) + (κ : ℂ) * u (i + 1) := by rfl

/-- Every real solution of `IsResonantPhononicSolution` lifts via $\mathbb{R} \hookrightarrow
\mathbb{C}$ to a complex solution of `IsComplexResonantPhononicSolution`. -/
theorem IsResonantPhononicSolution.toComplex {M m κ : ℝ} {ω_res : ℤ → ℝ} {ω : ℝ} {u : ℤ → ℝ}
    (hu : IsResonantPhononicSolution M m κ ω_res ω u) :
    IsComplexResonantPhononicSolution M m κ ω_res ω (fun i ↦ (u i : ℂ)) := by
  rw [isComplexResonantPhononicSolution_iff]
  intro i
  exact_mod_cast hu i

/-- Real part of any complex solution of `IsComplexResonantPhononicSolution`. -/
theorem IsComplexResonantPhononicSolution.re {M m κ : ℝ} {ω_res : ℤ → ℝ} {ω : ℝ} {u : ℤ → ℂ}
    (hu : IsComplexResonantPhononicSolution M m κ ω_res ω u) :
    IsResonantPhononicSolution M m κ ω_res ω (fun i ↦ (u i).re) := by
  rw [isResonantPhononicSolution_iff]
  intro i
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using congrArg Complex.re (hu i)

/-- Imaginary part of any complex solution of `IsComplexResonantPhononicSolution`. -/
theorem IsComplexResonantPhononicSolution.im {M m κ : ℝ} {ω_res : ℤ → ℝ} {ω : ℝ} {u : ℤ → ℂ}
    (hu : IsComplexResonantPhononicSolution M m κ ω_res ω u) :
    IsResonantPhononicSolution M m κ ω_res ω (fun i ↦ (u i).im) := by
  rw [isResonantPhononicSolution_iff]
  intro i
  simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] using congrArg Complex.im (hu i)

/-- On-site symplectic transfer parameter
$t(\omega) = \frac{M^{\mathrm{eff}}(\omega) \omega^2}{\kappa} - 2$ of a locally resonant phononic
unit cell with host mass $M$, resonator mass $m$, spring stiffness $\kappa$, resonant frequency
$\omega_{\mathrm{res}}$, and wave frequency $\omega$. -/
noncomputable def resonantParam (M m κ ω_res ω : ℝ) : ℝ :=
  resonantEffMass M m ω_res ω * ω ^ 2 / κ - 2
lemma resonantParam_def (M m κ ω_res ω : ℝ) :
    resonantParam M m κ ω_res ω = resonantEffMass M m ω_res ω * ω ^ 2 / κ - 2 := by rfl
@[simp, grind =] lemma resonantParam_apply (M m κ ω_res ω : ℝ) :
    resonantParam M m κ ω_res ω = resonantEffMass M m ω_res ω * ω ^ 2 / κ - 2 := by rfl

/-- The locally resonant transfer parameter `resonantParam` is an even function of $\omega$. -/
theorem resonantParam_neg (M m κ ω_res ω : ℝ) :
    resonantParam M m κ ω_res (-ω) = resonantParam M m κ ω_res ω := by
  rw [resonantParam_def, resonantParam_def, resonantEffMass_neg, even_two.neg_pow]

private lemma resonant_siteParam_eq (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ) (i : ℤ) :
    siteParam (fun _ ↦ -2)
      (fun j ω' ↦ -(resonantEffMass M m (ω_res j) ω' * ω' ^ 2 / κ)) ω i =
      resonantParam M m κ (ω_res i) ω := by
  rw [siteParam_apply, resonantParam_def]
  ring

/-- Away from the local resonance poles ($\omega^2 \ne \omega_i^2$ for all $i \in \mathbb{Z}$),
`IsResonantPhononicSolution` is equivalent to the pole-free polynomial host-resonator balance
$((\omega_i^2 - \omega^2)(2\kappa - M\omega^2) - m \omega_i^2 \omega^2) u_i =
(\omega_i^2 - \omega^2)(\kappa u_{i-1} + \kappa u_{i+1})$. -/
theorem isResonantPhononicSolution_iff_cleared {M m κ : ℝ} {ω_res : ℤ → ℝ} {ω : ℝ}
    (hres : ∀ i : ℤ, ω ^ 2 ≠ (ω_res i) ^ 2) (u : ℤ → ℝ) :
    IsResonantPhononicSolution M m κ ω_res ω u ↔
      ∀ i : ℤ,
        (((ω_res i) ^ 2 - ω ^ 2) * (2 * κ - M * ω ^ 2) - m * (ω_res i) ^ 2 * ω ^ 2) * u i =
          ((ω_res i) ^ 2 - ω ^ 2) * (κ * u (i - 1) + κ * u (i + 1)) := by
  rw [isResonantPhononicSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hsub : (ω_res i) ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr (hres i).symm
  have hcoeff :
      ((ω_res i) ^ 2 - ω ^ 2) * (2 * κ - resonantEffMass M m (ω_res i) ω * ω ^ 2) =
        ((ω_res i) ^ 2 - ω ^ 2) * (2 * κ - M * ω ^ 2) - m * (ω_res i) ^ 2 * ω ^ 2 := by
    rw [resonantEffMass_eq_div (hres i)]
    field_simp
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linear_combination -hcoeff * u i + ((ω_res i) ^ 2 - ω ^ 2) * h
  · apply mul_left_cancel₀ hsub
    linear_combination hcoeff * u i + h

/-- Away from the local resonance poles ($\omega^2 \ne \omega_i^2$ for all $i \in \mathbb{Z}$) and
for nonzero spring stiffness $\kappa \ne 0$, the locally resonant phononic difference equation is
equivalent to the canonical modulated difference equation `IsModulatedDiffSolution` with
$V \equiv -2$ and $F(i, \omega) = -M_i^{\mathrm{eff}}(\omega) \omega^2 / \kappa$. -/
theorem isResonantPhononicSolution_iff_modulated {M m κ : ℝ} (hκ : κ ≠ 0) {ω_res : ℤ → ℝ}
    {ω : ℝ} (hres : ∀ i : ℤ, ω ^ 2 ≠ (ω_res i) ^ 2) (u : ℤ → ℝ) :
    IsResonantPhononicSolution M m κ ω_res ω u ↔
      IsModulatedDiffSolution (fun _ ↦ -2)
        (fun i ω ↦ -(resonantEffMass M m (ω_res i) ω * ω ^ 2 / κ)) ω u := by
  rw [isResonantPhononicSolution_iff_cleared hres, isModulatedDiffSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hsub : (ω_res i) ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr (hres i).symm
  have hmod :
      κ * ((ω_res i) ^ 2 - ω ^ 2) *
        ((u (i + 1) + u (i - 1) + (-2) * u i) -
          -(resonantEffMass M m (ω_res i) ω * ω ^ 2 / κ) * u i) =
        ((ω_res i) ^ 2 - ω ^ 2) * (κ * u (i - 1) + κ * u (i + 1)) -
          (((ω_res i) ^ 2 - ω ^ 2) * (2 * κ - M * ω ^ 2) - m * (ω_res i) ^ 2 * ω ^ 2) * u i := by
    rw [resonantEffMass_eq_div (hres i)]
    field_simp
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← sub_eq_zero]
    apply mul_left_cancel₀ (mul_ne_zero hκ hsub)
    rw [mul_zero]
    linear_combination hmod - h
  · have h0 : u (i + 1) + u (i - 1) + (-2) * u i -
        -(resonantEffMass M m (ω_res i) ω * ω ^ 2 / κ) * u i = 0 :=
      sub_eq_zero.mpr h
    linear_combination hmod - κ * ((ω_res i) ^ 2 - ω ^ 2) * h0

/-- Complex counterpart of `isResonantPhononicSolution_iff_modulated` away from local resonance
poles ($\omega^2 \ne \omega_i^2$ for all $i \in \mathbb{Z}$) and for $\kappa \ne 0$. -/
theorem isComplexResonantPhononicSolution_iff_modulated {M m κ : ℝ} (hκ : κ ≠ 0) {ω_res : ℤ → ℝ}
    {ω : ℝ} (hres : ∀ i : ℤ, ω ^ 2 ≠ (ω_res i) ^ 2) (u : ℤ → ℂ) :
    IsComplexResonantPhononicSolution M m κ ω_res ω u ↔
      IsComplexModulatedDiffSolution (fun _ ↦ -2)
        (fun i ω ↦ -(resonantEffMass M m (ω_res i) ω * ω ^ 2 / κ)) ω u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have hre := ((isResonantPhononicSolution_iff_modulated hκ hres _).mp hu.re)
    have him := ((isResonantPhononicSolution_iff_modulated hκ hres _).mp hu.im)
    rw [isModulatedDiffSolution_iff] at hre him
    rw [isComplexModulatedDiffSolution_iff]
    intro i
    refine Complex.ext ?_ ?_
    · simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, neg_zero, zero_mul, sub_zero]
        using hre i
    · simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, neg_zero, zero_mul, add_zero]
        using him i
  · have hre := ((isResonantPhononicSolution_iff_modulated hκ hres _).mpr hu.re)
    have him := ((isResonantPhononicSolution_iff_modulated hκ hres _).mpr hu.im)
    rw [isResonantPhononicSolution_iff] at hre him
    rw [isComplexResonantPhononicSolution_iff]
    intro i
    refine Complex.ext ?_ ?_
    · simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] using hre i
    · simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] using him i

/-- First-order symplectic transfer-matrix recurrence for real solutions of the locally resonant
phononic difference equation away from resonance poles ($\omega^2 \ne \omega_i^2$) and for
$\kappa \ne 0$:
$\mathbf{u}_{i+1} = -T(\mathrm{resonantParam}(M, m, \kappa, \omega_i, \omega)) \mathbf{u}_i$. -/
theorem isResonantPhononicSolution_iff_stateVec {M m κ : ℝ} (hκ : κ ≠ 0) {ω_res : ℤ → ℝ}
    {ω : ℝ} (hres : ∀ i : ℤ, ω ^ 2 ≠ (ω_res i) ^ 2) (u : ℤ → ℝ) :
    IsResonantPhononicSolution M m κ ω_res ω u ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (-Matrix.symplecticTransfer (resonantParam M m κ (ω_res i) ω)).mulVec
            (JacobiOperator.unitStateVec u i) := by
  rw [isResonantPhononicSolution_iff_modulated hκ hres, isModulatedDiffSolution_iff_stateVec]
  simp only [resonant_siteParam_eq]

/-- First-order symplectic transfer-matrix recurrence for complex solutions of the locally resonant
phononic difference equation away from resonance poles ($\omega^2 \ne \omega_i^2$) and for
$\kappa \ne 0$. -/
theorem isComplexResonantPhononicSolution_iff_stateVec {M m κ : ℝ} (hκ : κ ≠ 0) {ω_res : ℤ → ℝ}
    {ω : ℝ} (hres : ∀ i : ℤ, ω ^ 2 ≠ (ω_res i) ^ 2) (u : ℤ → ℂ) :
    IsComplexResonantPhononicSolution M m κ ω_res ω u ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (-Matrix.symplecticTransfer (resonantParam M m κ (ω_res i) ω : ℂ)).mulVec
            (JacobiOperator.unitStateVec u i) := by
  rw [isComplexResonantPhononicSolution_iff_modulated hκ hres,
    isComplexModulatedDiffSolution_iff_stateVec]
  simp only [resonant_siteParam_eq]

/-- A complex displacement sequence $u \colon \mathbb{Z} \to \mathbb{C}$ is a *Floquet–Bloch mode*
of the locally resonant phononic crystal at wave frequency $\omega$, period $n$, and quasimomentum
$k \in \mathbb{R}$ if $u$ is a nonzero complex solution satisfying
$u(i + n) = e^{\mathrm{i} n k} u(i)$ for all $i \in \mathbb{Z}$. -/
def IsResonantPhononicBlochMode (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ) (n : ℕ) (k : ℝ)
    (u : ℤ → ℂ) : Prop :=
  IsComplexResonantPhononicSolution M m κ ω_res ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
    ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i

lemma isResonantPhononicBlochMode_def (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ) (n : ℕ) (k : ℝ)
    (u : ℤ → ℂ) :
    IsResonantPhononicBlochMode M m κ ω_res ω n k u =
      (IsComplexResonantPhononicSolution M m κ ω_res ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
        ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i) := by
  rfl

@[simp, grind =] lemma isResonantPhononicBlochMode_iff (M m κ : ℝ) (ω_res : ℤ → ℝ) (ω : ℝ) (n : ℕ)
    (k : ℝ) (u : ℤ → ℂ) :
    IsResonantPhononicBlochMode M m κ ω_res ω n k u ↔
      IsComplexResonantPhononicSolution M m κ ω_res ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
        ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i := by
  rfl

/-- Equivalence between `IsResonantPhononicBlochMode` and `IsModulatedBlochMode` away from local
resonance poles ($\omega^2 \ne \omega_i^2$) and for $\kappa \ne 0$. -/
theorem isResonantPhononicBlochMode_iff_modulated {M m κ : ℝ} (hκ : κ ≠ 0) {ω_res : ℤ → ℝ}
    {ω : ℝ} (hres : ∀ i : ℤ, ω ^ 2 ≠ (ω_res i) ^ 2) (n : ℕ) (k : ℝ) (u : ℤ → ℂ) :
    IsResonantPhononicBlochMode M m κ ω_res ω n k u ↔
      IsModulatedBlochMode (fun _ ↦ -2)
        (fun i ω ↦ -(resonantEffMass M m (ω_res i) ω * ω ^ 2 / κ)) ω n k u := by
  rw [isResonantPhononicBlochMode_iff, isModulatedBlochMode_iff,
    isComplexResonantPhononicSolution_iff_modulated hκ hres]

/-- Away from the resonance pole ($\omega^2 \ne \omega_{\mathrm{res}}^2$) and for $\kappa \ne 0$,
the single-site transfer matrix $T(\mathrm{resonantParam}(M, m, \kappa, \omega_{\mathrm{res}},
\omega))$ belongs to the hyperbolic transfer subset $\mathcal{T}$ if and only if
$2 |\kappa (\omega_{\mathrm{res}}^2 - \omega^2)| <
|((M + m)\omega_{\mathrm{res}}^2 - M \omega^2)\omega^2 -
2 \kappa (\omega_{\mathrm{res}}^2 - \omega^2)|$. -/
theorem resonant_symplecticTransferSL_mem_transferSubset_iff {M m κ ω_res ω : ℝ} (hκ : κ ≠ 0)
    (hres : ω ^ 2 ≠ ω_res ^ 2) :
    Matrix.symplecticTransferSL (resonantParam M m κ ω_res ω) ∈ transferSubset ↔
      2 * |κ * (ω_res ^ 2 - ω ^ 2)| <
        |((M + m) * ω_res ^ 2 - M * ω ^ 2) * ω ^ 2 - 2 * κ * (ω_res ^ 2 - ω ^ 2)| := by
  have hsub : ω_res ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hres.symm
  have hden : κ * (ω_res ^ 2 - ω ^ 2) ≠ 0 := mul_ne_zero hκ hsub
  have hfrac :
      resonantParam M m κ ω_res ω =
        (((M + m) * ω_res ^ 2 - M * ω ^ 2) * ω ^ 2 - 2 * κ * (ω_res ^ 2 - ω ^ 2)) /
          (κ * (ω_res ^ 2 - ω ^ 2)) := by
    rw [resonantParam_def, resonantEffMass_eq_div hres]
    field_simp
  rw [symplecticTransferSL_mem_transferSubset_iff, hfrac, abs_div,
    lt_div_iff₀ (abs_pos.mpr hden)]

/-! ### 2. Exact Single-Resonator Pass-Band and Stop-Band Structure -/

/-- Characteristic quadratic discriminant
$\Delta = ((M + m) \omega_{\mathrm{res}}^2 + 4 \kappa)^2 - 16 M \kappa \omega_{\mathrm{res}}^2$
of the band-edge equation $M x^2 - ((M + m)\omega_{\mathrm{res}}^2 + 4\kappa) x +
4 \kappa \omega_{\mathrm{res}}^2 = 0$ in $x = \omega^2$. -/
def resonantDiscriminant (M m κ ω_res : ℝ) : ℝ :=
  ((M + m) * ω_res ^ 2 + 4 * κ) ^ 2 - 16 * M * κ * ω_res ^ 2
lemma resonantDiscriminant_def (M m κ ω_res : ℝ) :
    resonantDiscriminant M m κ ω_res =
      ((M + m) * ω_res ^ 2 + 4 * κ) ^ 2 - 16 * M * κ * ω_res ^ 2 := by rfl
@[simp, grind =] lemma resonantDiscriminant_apply (M m κ ω_res : ℝ) :
    resonantDiscriminant M m κ ω_res =
      ((M + m) * ω_res ^ 2 + 4 * κ) ^ 2 - 16 * M * κ * ω_res ^ 2 := by rfl

/-- Sum-of-squares decomposition of `resonantDiscriminant`:
$\Delta = ((M + m)\omega_{\mathrm{res}}^2 - 4\kappa)^2 + 16 m \kappa \omega_{\mathrm{res}}^2$. -/
theorem resonantDiscriminant_eq_sq_add (M m κ ω_res : ℝ) :
    resonantDiscriminant M m κ ω_res =
      ((M + m) * ω_res ^ 2 - 4 * κ) ^ 2 + 16 * m * κ * ω_res ^ 2 := by
  rw [resonantDiscriminant_def]
  ring

/-- Strict positivity of `resonantDiscriminant` whenever $0 < m$, $0 < \kappa$, and
$0 < \omega_{\mathrm{res}}$. -/
theorem resonantDiscriminant_pos (M : ℝ) {m κ ω_res : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hω : 0 < ω_res) :
    0 < resonantDiscriminant M m κ ω_res := by
  rw [resonantDiscriminant_eq_sq_add]
  positivity

/-- Lower squared-frequency band edge
$r_- = \frac{((M + m)\omega_{\mathrm{res}}^2 + 4\kappa) - \sqrt{\Delta}}{2 M}$, marking the top of
the low-frequency acoustic pass band ($t(\omega) = 2$). -/
noncomputable def resonantLowerEdgeSq (M m κ ω_res : ℝ) : ℝ :=
  (((M + m) * ω_res ^ 2 + 4 * κ) - Real.sqrt (resonantDiscriminant M m κ ω_res)) / (2 * M)
lemma resonantLowerEdgeSq_def (M m κ ω_res : ℝ) :
    resonantLowerEdgeSq M m κ ω_res =
      (((M + m) * ω_res ^ 2 + 4 * κ) - Real.sqrt (resonantDiscriminant M m κ ω_res)) / (2 * M) := by
  rfl
@[simp, grind =] lemma resonantLowerEdgeSq_apply (M m κ ω_res : ℝ) :
    resonantLowerEdgeSq M m κ ω_res =
      (((M + m) * ω_res ^ 2 + 4 * κ) - Real.sqrt (resonantDiscriminant M m κ ω_res)) / (2 * M) := by
  rfl

/-- Zero-effective-mass squared frequency $r_0 = \frac{M + m}{M} \omega_{\mathrm{res}}^2$, marking
the bottom of the upper optical pass band ($M^{\mathrm{eff}}(\omega) = 0$, $t(\omega) = -2$). -/
noncomputable def resonantZeroMassSq (M m ω_res : ℝ) : ℝ :=
  (M + m) / M * ω_res ^ 2
lemma resonantZeroMassSq_def (M m ω_res : ℝ) :
    resonantZeroMassSq M m ω_res = (M + m) / M * ω_res ^ 2 := by rfl
@[simp, grind =] lemma resonantZeroMassSq_apply (M m ω_res : ℝ) :
    resonantZeroMassSq M m ω_res = (M + m) / M * ω_res ^ 2 := by rfl

/-- Upper squared-frequency band edge
$r_+ = \frac{((M + m)\omega_{\mathrm{res}}^2 + 4\kappa) + \sqrt{\Delta}}{2 M}$, marking the top of
the upper optical pass band and the onset of the high-frequency stop band ($t(\omega) = 2$). -/
noncomputable def resonantUpperEdgeSq (M m κ ω_res : ℝ) : ℝ :=
  (((M + m) * ω_res ^ 2 + 4 * κ) + Real.sqrt (resonantDiscriminant M m κ ω_res)) / (2 * M)
lemma resonantUpperEdgeSq_def (M m κ ω_res : ℝ) :
    resonantUpperEdgeSq M m κ ω_res =
      (((M + m) * ω_res ^ 2 + 4 * κ) + Real.sqrt (resonantDiscriminant M m κ ω_res)) / (2 * M) := by
  rfl
@[simp, grind =] lemma resonantUpperEdgeSq_apply (M m κ ω_res : ℝ) :
    resonantUpperEdgeSq M m κ ω_res =
      (((M + m) * ω_res ^ 2 + 4 * κ) + Real.sqrt (resonantDiscriminant M m κ ω_res)) / (2 * M) := by
  rfl

/-- Away from the resonance pole ($\omega^2 \ne \omega_{\mathrm{res}}^2$) and for $M \ne 0$, the
effective mass vanishes if and only if $\omega^2 = \mathrm{resonantZeroMassSq}(M, m,
\omega_{\mathrm{res}})$. -/
theorem resonantEffMass_eq_zero_iff {M m ω_res ω : ℝ} (hM : M ≠ 0) (hres : ω ^ 2 ≠ ω_res ^ 2) :
    resonantEffMass M m ω_res ω = 0 ↔ ω ^ 2 = resonantZeroMassSq M m ω_res := by
  have hsub : ω_res ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hres.symm
  rw [resonantEffMass_eq_div hres, div_eq_zero_iff, resonantZeroMassSq_def]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · have hnum : (M + m) * ω_res ^ 2 - M * ω ^ 2 = 0 := h.resolve_right hsub
    field_simp
    linear_combination -hnum
  · rw [h]
    field_simp
    ring

private lemma resonant_quad_factor {M m κ ω_res : ℝ} (hM : 0 < M) (hm : 0 < m) (hκ : 0 < κ)
    (hω : 0 < ω_res) (x : ℝ) :
    M * (x - resonantLowerEdgeSq M m κ ω_res) * (x - resonantUpperEdgeSq M m κ ω_res) =
      M * x ^ 2 - ((M + m) * ω_res ^ 2 + 4 * κ) * x + 4 * κ * ω_res ^ 2 := by
  have hΔ : 0 ≤ resonantDiscriminant M m κ ω_res := (resonantDiscriminant_pos M hm hκ hω).le
  have hsq : Real.sqrt (resonantDiscriminant M m κ ω_res) ^ 2 =
      ((M + m) * ω_res ^ 2 + 4 * κ) ^ 2 - 16 * M * κ * ω_res ^ 2 := by
    rw [Real.sq_sqrt hΔ, resonantDiscriminant_def]
  have hMne : M ≠ 0 := hM.ne'
  rw [resonantLowerEdgeSq_def, resonantUpperEdgeSq_def]
  field_simp
  linear_combination -hsq

private lemma resonantLowerEdgeSq_lt_upperEdgeSq {M m κ ω_res : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) :
    resonantLowerEdgeSq M m κ ω_res < resonantUpperEdgeSq M m κ ω_res := by
  have hs : 0 < Real.sqrt (resonantDiscriminant M m κ ω_res) :=
    Real.sqrt_pos.mpr (resonantDiscriminant_pos M hm hκ hω)
  rw [resonantLowerEdgeSq_def, resonantUpperEdgeSq_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private lemma resonant_mem_open_roots_of_quad_neg {M m κ ω_res x : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res)
    (hneg : M * x ^ 2 - ((M + m) * ω_res ^ 2 + 4 * κ) * x + 4 * κ * ω_res ^ 2 < 0) :
    resonantLowerEdgeSq M m κ ω_res < x ∧ x < resonantUpperEdgeSq M m κ ω_res := by
  rw [← resonant_quad_factor hM hm hκ hω x, mul_assoc] at hneg
  have hprod :
      (x - resonantLowerEdgeSq M m κ ω_res) * (x - resonantUpperEdgeSq M m κ ω_res) < 0 :=
    neg_of_mul_neg_right hneg hM.le
  have hlt := resonantLowerEdgeSq_lt_upperEdgeSq hM hm hκ hω
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Strict four-point ordering of squared-frequency band edges**: for $0 < M$, $0 < m$,
$0 < \kappa$, and $0 < \omega_{\mathrm{res}}$,
$$0 < r_- < \omega_{\mathrm{res}}^2 < r_0 < r_+.$$ -/
theorem resonant_edges_strict_order {M m κ ω_res : ℝ} (hM : 0 < M) (hm : 0 < m) (hκ : 0 < κ)
    (hω : 0 < ω_res) :
    0 < resonantLowerEdgeSq M m κ ω_res ∧
      resonantLowerEdgeSq M m κ ω_res < ω_res ^ 2 ∧
      ω_res ^ 2 < resonantZeroMassSq M m ω_res ∧
      resonantZeroMassSq M m ω_res < resonantUpperEdgeSq M m κ ω_res := by
  have ha : 0 < ω_res ^ 2 := sq_pos_of_pos hω
  have hPa : M * (ω_res ^ 2) ^ 2 - ((M + m) * ω_res ^ 2 + 4 * κ) * ω_res ^ 2 +
      4 * κ * ω_res ^ 2 < 0 := by
    have hid : M * (ω_res ^ 2) ^ 2 - ((M + m) * ω_res ^ 2 + 4 * κ) * ω_res ^ 2 +
        4 * κ * ω_res ^ 2 = -(m * (ω_res ^ 2) ^ 2) := by ring
    rw [hid]
    linarith [mul_pos hm (sq_pos_of_pos ha)]
  obtain ⟨hr_lt_a, -⟩ := resonant_mem_open_roots_of_quad_neg hM hm hκ hω hPa
  have ha_lt_r0 : ω_res ^ 2 < resonantZeroMassSq M m ω_res := by
    rw [resonantZeroMassSq_def]
    have h1 : 1 < (M + m) / M := (lt_div_iff₀ hM).mpr (by linarith)
    nlinarith
  have hPr0 : M * (resonantZeroMassSq M m ω_res) ^ 2 -
      ((M + m) * ω_res ^ 2 + 4 * κ) * resonantZeroMassSq M m ω_res + 4 * κ * ω_res ^ 2 < 0 := by
    have hMne : M ≠ 0 := hM.ne'
    have hid : M * (resonantZeroMassSq M m ω_res) ^ 2 -
        ((M + m) * ω_res ^ 2 + 4 * κ) * resonantZeroMassSq M m ω_res + 4 * κ * ω_res ^ 2 =
        -(4 * κ * m * ω_res ^ 2 / M) := by
      rw [resonantZeroMassSq_def]
      field_simp
      ring
    rw [hid]
    linarith [div_pos (by positivity : 0 < 4 * κ * m * ω_res ^ 2) hM]
  obtain ⟨-, hr0_lt_rp⟩ := resonant_mem_open_roots_of_quad_neg hM hm hκ hω hPr0
  have hP0 := resonant_quad_factor hM hm hκ hω 0
  have hr_pos : 0 < resonantLowerEdgeSq M m κ ω_res := by
    have hrp_pos : 0 < resonantUpperEdgeSq M m κ ω_res := by linarith
    have hMp : 0 < M * resonantUpperEdgeSq M m κ ω_res := mul_pos hM hrp_pos
    have hprod : 0 < (M * resonantUpperEdgeSq M m κ ω_res) * resonantLowerEdgeSq M m κ ω_res := by
      have h0 : (M * resonantUpperEdgeSq M m κ ω_res) * resonantLowerEdgeSq M m κ ω_res =
          4 * κ * ω_res ^ 2 := by linear_combination hP0
      rw [h0]
      positivity
    exact pos_of_mul_pos_right hprod hMp.le
  exact ⟨hr_pos, hr_lt_a, ha_lt_r0, hr0_lt_rp⟩

/-- Subwavelength acoustic cutoff depression: for $0 < M$, $0 < m$, $0 < \kappa$, and
$0 < \omega_{\mathrm{res}}$, the lower band edge $r_-$ lies strictly below the bare host-lattice
cutoff $4 \kappa / M$ (while $r_+$ lies strictly above $4 \kappa / M$). -/
theorem resonantLowerEdgeSq_lt_bare_cutoff {M m κ ω_res : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) :
    resonantLowerEdgeSq M m κ ω_res < 4 * κ / M ∧
      4 * κ / M < resonantUpperEdgeSq M m κ ω_res := by
  refine resonant_mem_open_roots_of_quad_neg hM hm hκ hω ?_
  have hMne : M ≠ 0 := hM.ne'
  have hid : M * (4 * κ / M) ^ 2 - ((M + m) * ω_res ^ 2 + 4 * κ) * (4 * κ / M) +
      4 * κ * ω_res ^ 2 = -(4 * κ * m * ω_res ^ 2 / M) := by
    field_simp
    ring
  rw [hid]
  linarith [div_pos (by positivity : 0 < 4 * κ * m * ω_res ^ 2) hM]

private lemma resonantParam_add_two_mul {M : ℝ} (m : ℝ) {κ ω_res ω : ℝ} (hM : M ≠ 0) (hκ : κ ≠ 0)
    (hres : ω ^ 2 ≠ ω_res ^ 2) :
    (resonantParam M m κ ω_res ω + 2) * (κ * (ω ^ 2 - ω_res ^ 2)) =
      M * ω ^ 2 * (ω ^ 2 - resonantZeroMassSq M m ω_res) := by
  have hsub : ω_res ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hres.symm
  rw [resonantParam_def, resonantEffMass_def, resonantZeroMassSq_def]
  field_simp
  ring

private lemma resonantParam_sub_two_mul {M m κ ω_res ω : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) (hres : ω ^ 2 ≠ ω_res ^ 2) :
    (resonantParam M m κ ω_res ω - 2) * (κ * (ω ^ 2 - ω_res ^ 2)) =
      M * (ω ^ 2 - resonantLowerEdgeSq M m κ ω_res) *
        (ω ^ 2 - resonantUpperEdgeSq M m κ ω_res) := by
  have hsub : ω_res ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hres.symm
  have hκne : κ ≠ 0 := hκ.ne'
  rw [resonant_quad_factor hM hm hκ hω (ω ^ 2), resonantParam_def, resonantEffMass_def]
  field_simp
  ring

/-- **Low-frequency acoustic pass band**: for $0 < M$, $0 < m$, $0 < \kappa$, and
$0 < \omega_{\mathrm{res}}$, every frequency satisfying $\omega^2 \le r_-$ avoids the resonance pole
($\omega^2 \ne \omega_{\mathrm{res}}^2$) and lies in the single-site pass band
$|\mathrm{resonantParam}(M, m, \kappa, \omega_{\mathrm{res}}, \omega)| \le 2$. -/
theorem resonant_abs_param_le_two_of_le_lowerEdge {M m κ ω_res ω : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) (hle : ω ^ 2 ≤ resonantLowerEdgeSq M m κ ω_res) :
    ω ^ 2 ≠ ω_res ^ 2 ∧ |resonantParam M m κ ω_res ω| ≤ 2 := by
  obtain ⟨-, hr_lt_a, ha_lt_r0, hr0_lt_rp⟩ := resonant_edges_strict_order hM hm hκ hω
  have hres : ω ^ 2 ≠ ω_res ^ 2 := by linarith
  refine ⟨hres, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hadd := resonantParam_add_two_mul m hM.ne' hκ.ne' hres
    have hden : κ * (ω ^ 2 - ω_res ^ 2) < 0 := mul_neg_of_pos_of_neg hκ (by linarith)
    have hnum : M * ω ^ 2 * (ω ^ 2 - resonantZeroMassSq M m ω_res) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith
  · have hsub := resonantParam_sub_two_mul hM hm hκ hω hres
    have hden : κ * (ω ^ 2 - ω_res ^ 2) < 0 := mul_neg_of_pos_of_neg hκ (by linarith)
    have hf1 : M * (ω ^ 2 - resonantLowerEdgeSq M m κ ω_res) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hM.le (by linarith)
    have hnum : M * (ω ^ 2 - resonantLowerEdgeSq M m κ ω_res) *
        (ω ^ 2 - resonantUpperEdgeSq M m κ ω_res) ≥ 0 :=
      mul_nonneg_of_nonpos_of_nonpos hf1 (by linarith)
    nlinarith

/-- **Intermediate local-resonance stop band**: for $0 < M$, $0 < m$, $0 < \kappa$, and
$0 < \omega_{\mathrm{res}}$, every frequency satisfying $r_- < \omega^2 < r_0$ and
$\omega^2 \ne \omega_{\mathrm{res}}^2$ lies in the single-site stop band
$2 < |\mathrm{resonantParam}(M, m, \kappa, \omega_{\mathrm{res}}, \omega)|$. -/
theorem resonant_abs_param_gt_two_of_mem_mid {M m κ ω_res ω : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) (hlow : resonantLowerEdgeSq M m κ ω_res < ω ^ 2)
    (hhigh : ω ^ 2 < resonantZeroMassSq M m ω_res) (hres : ω ^ 2 ≠ ω_res ^ 2) :
    2 < |resonantParam M m κ ω_res ω| := by
  obtain ⟨-, -, ha_lt_r0, hr0_lt_rp⟩ := resonant_edges_strict_order hM hm hκ hω
  rcases lt_or_gt_of_ne hres with hlt | hgt
  · have hsub := resonantParam_sub_two_mul hM hm hκ hω hres
    have hden : κ * (ω ^ 2 - ω_res ^ 2) < 0 := mul_neg_of_pos_of_neg hκ (by linarith)
    have hf1 : 0 < M * (ω ^ 2 - resonantLowerEdgeSq M m κ ω_res) :=
      mul_pos hM (by linarith)
    have hnum : M * (ω ^ 2 - resonantLowerEdgeSq M m κ ω_res) *
        (ω ^ 2 - resonantUpperEdgeSq M m κ ω_res) < 0 :=
      mul_neg_of_pos_of_neg hf1 (by linarith)
    exact lt_abs.mpr (Or.inl (by nlinarith))
  · have hadd := resonantParam_add_two_mul m hM.ne' hκ.ne' hres
    have hden : 0 < κ * (ω ^ 2 - ω_res ^ 2) := mul_pos hκ (by linarith)
    have hω_sq_pos : 0 < ω ^ 2 := lt_trans (sq_pos_of_pos hω) hgt
    have hnum : M * ω ^ 2 * (ω ^ 2 - resonantZeroMassSq M m ω_res) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hM hω_sq_pos) (by linarith)
    exact lt_abs.mpr (Or.inr (by nlinarith))

/-- **Upper optical pass band**: for $0 < M$, $0 < m$, $0 < \kappa$, and
$0 < \omega_{\mathrm{res}}$, every frequency satisfying $r_0 \le \omega^2 \le r_+$ avoids the
resonance pole ($\omega^2 \ne \omega_{\mathrm{res}}^2$) and lies in the single-site pass band
$|\mathrm{resonantParam}(M, m, \kappa, \omega_{\mathrm{res}}, \omega)| \le 2$. -/
theorem resonant_abs_param_le_two_of_mem_upper_pass {M m κ ω_res ω : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) (hlow : resonantZeroMassSq M m ω_res ≤ ω ^ 2)
    (hhigh : ω ^ 2 ≤ resonantUpperEdgeSq M m κ ω_res) :
    ω ^ 2 ≠ ω_res ^ 2 ∧ |resonantParam M m κ ω_res ω| ≤ 2 := by
  obtain ⟨-, hr_lt_a, ha_lt_r0, -⟩ := resonant_edges_strict_order hM hm hκ hω
  have hres : ω ^ 2 ≠ ω_res ^ 2 := by linarith
  refine ⟨hres, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hadd := resonantParam_add_two_mul m hM.ne' hκ.ne' hres
    have hden : 0 < κ * (ω ^ 2 - ω_res ^ 2) := mul_pos hκ (by linarith)
    have hnum : 0 ≤ M * ω ^ 2 * (ω ^ 2 - resonantZeroMassSq M m ω_res) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  · have hsub := resonantParam_sub_two_mul hM hm hκ hω hres
    have hden : 0 < κ * (ω ^ 2 - ω_res ^ 2) := mul_pos hκ (by linarith)
    have hf1 : 0 < M * (ω ^ 2 - resonantLowerEdgeSq M m κ ω_res) :=
      mul_pos hM (by linarith)
    have hnum : M * (ω ^ 2 - resonantLowerEdgeSq M m κ ω_res) *
        (ω ^ 2 - resonantUpperEdgeSq M m κ ω_res) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hf1.le (by linarith)
    nlinarith

/-- **High-frequency stop band**: for $0 < M$, $0 < m$, $0 < \kappa$, and
$0 < \omega_{\mathrm{res}}$, every frequency satisfying $r_+ < \omega^2$ avoids the resonance pole
($\omega^2 \ne \omega_{\mathrm{res}}^2$) and lies in the single-site stop band
$2 < |\mathrm{resonantParam}(M, m, \kappa, \omega_{\mathrm{res}}, \omega)|$. -/
theorem resonant_abs_param_gt_two_of_upperEdge_lt {M m κ ω_res ω : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) (hlt : resonantUpperEdgeSq M m κ ω_res < ω ^ 2) :
    ω ^ 2 ≠ ω_res ^ 2 ∧ 2 < |resonantParam M m κ ω_res ω| := by
  obtain ⟨-, hr_lt_a, ha_lt_r0, hr0_lt_rp⟩ := resonant_edges_strict_order hM hm hκ hω
  have hres : ω ^ 2 ≠ ω_res ^ 2 := by linarith
  have hsub := resonantParam_sub_two_mul hM hm hκ hω hres
  have hden : 0 < κ * (ω ^ 2 - ω_res ^ 2) := mul_pos hκ (by linarith)
  have hnum : 0 < M * (ω ^ 2 - resonantLowerEdgeSq M m κ ω_res) *
      (ω ^ 2 - resonantUpperEdgeSq M m κ ω_res) :=
    mul_pos (mul_pos hM (by linarith)) (by linarith)
  exact ⟨hres, lt_abs.mpr (Or.inl (by nlinarith))⟩

/-- Complete pass-band characterization away from resonance ($\omega^2 \ne \omega_{\mathrm{res}}^2$)
for $0 < M$, $0 < m$, $0 < \kappa$, and $0 < \omega_{\mathrm{res}}$:
$|\mathrm{resonantParam}| \le 2$ holds if and only if $\omega^2 \le r_-$ or
$r_0 \le \omega^2 \le r_+$. -/
theorem resonant_abs_param_le_two_iff {M m κ ω_res ω : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) (hres : ω ^ 2 ≠ ω_res ^ 2) :
    |resonantParam M m κ ω_res ω| ≤ 2 ↔
      ω ^ 2 ≤ resonantLowerEdgeSq M m κ ω_res ∨
        (resonantZeroMassSq M m ω_res ≤ ω ^ 2 ∧ ω ^ 2 ≤ resonantUpperEdgeSq M m κ ω_res) := by
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · rcases le_or_gt (ω ^ 2) (resonantLowerEdgeSq M m κ ω_res) with h1 | h1
    · exact Or.inl h1
    · rcases lt_or_ge (ω ^ 2) (resonantZeroMassSq M m ω_res) with h2 | h2
      · linarith [resonant_abs_param_gt_two_of_mem_mid hM hm hκ hω h1 h2 hres]
      · rcases le_or_gt (ω ^ 2) (resonantUpperEdgeSq M m κ ω_res) with h3 | h3
        · exact Or.inr ⟨h2, h3⟩
        · linarith [(resonant_abs_param_gt_two_of_upperEdge_lt hM hm hκ hω h3).2]
  · rcases h with h1 | ⟨h2, h3⟩
    · exact (resonant_abs_param_le_two_of_le_lowerEdge hM hm hκ hω h1).2
    · exact (resonant_abs_param_le_two_of_mem_upper_pass hM hm hκ hω h2 h3).2

/-- Complete stop-band characterization away from resonance ($\omega^2 \ne \omega_{\mathrm{res}}^2$)
for $0 < M$, $0 < m$, $0 < \kappa$, and $0 < \omega_{\mathrm{res}}$:
$2 < |\mathrm{resonantParam}|$ holds if and only if $r_- < \omega^2 < r_0$ or $r_+ < \omega^2$. -/
theorem resonant_abs_param_gt_two_iff {M m κ ω_res ω : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) (hres : ω ^ 2 ≠ ω_res ^ 2) :
    2 < |resonantParam M m κ ω_res ω| ↔
      (resonantLowerEdgeSq M m κ ω_res < ω ^ 2 ∧ ω ^ 2 < resonantZeroMassSq M m ω_res) ∨
        resonantUpperEdgeSq M m κ ω_res < ω ^ 2 := by
  rw [← not_le, resonant_abs_param_le_two_iff hM hm hκ hω hres]
  obtain ⟨-, hr_lt_a, ha_lt_r0, hr0_lt_rp⟩ := resonant_edges_strict_order hM hm hκ hω
  constructor
  · intro hnot
    push Not at hnot
    rcases lt_or_ge (ω ^ 2) (resonantZeroMassSq M m ω_res) with hlt | hge
    · exact Or.inl ⟨hnot.1, hlt⟩
    · exact Or.inr (hnot.2 hge)
  · rintro (⟨h1, h2⟩ | h3)
    · rintro (hle | ⟨hge, -⟩) <;> linarith
    · rintro (hle | ⟨-, hle⟩) <;> linarith

/-- Single-site $\mathcal{T}$-membership characterization in terms of squared-frequency band edges
for $0 < M$, $0 < m$, $0 < \kappa$, $0 < \omega_{\mathrm{res}}$, and
$\omega^2 \ne \omega_{\mathrm{res}}^2$. -/
theorem resonant_mem_transferSubset_iff {M m κ ω_res ω : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) (hω : 0 < ω_res) (hres : ω ^ 2 ≠ ω_res ^ 2) :
    Matrix.symplecticTransferSL (resonantParam M m κ ω_res ω) ∈ transferSubset ↔
      (resonantLowerEdgeSq M m κ ω_res < ω ^ 2 ∧ ω ^ 2 < resonantZeroMassSq M m ω_res) ∨
        resonantUpperEdgeSq M m κ ω_res < ω ^ 2 := by
  rw [symplecticTransferSL_mem_transferSubset_iff, resonant_abs_param_gt_two_iff hM hm hκ hω hres]

/-! ### 3. Multi-Resonator Hierarchical Band Gaps and Periodic Lattice Stop Bands -/

/-- Canonical $n$-periodic extension ($0 < n$) of a unit-cell resonant-frequency tuple
$\omega_{\mathrm{res}} \colon \mathrm{Fin}\,n \to \mathbb{R}$ to $\mathbb{Z} \to \mathbb{R}$,
mapping each fundamental-cell index $(j : \mathbb{N}) + 1$ ($j \in \mathrm{Fin}\,n$) to
$\omega_{\mathrm{res}}(j)$. -/
def phononicPeriodicExt {n : ℕ} (hn : 0 < n) (ω_res : Fin n → ℝ) (i : ℤ) : ℝ :=
  ω_res ⟨((i - 1) % (n : ℤ)).natAbs, by
    have := Int.emod_nonneg (i - 1) (by omega : (n : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (i - 1) (by omega : 0 < (n : ℤ)); omega⟩

lemma phononicPeriodicExt_def {n : ℕ} (hn : 0 < n) (ω_res : Fin n → ℝ) (i : ℤ) :
    phononicPeriodicExt hn ω_res i =
      ω_res ⟨((i - 1) % (n : ℤ)).natAbs, by
        have := Int.emod_nonneg (i - 1) (by omega : (n : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos (i - 1) (by omega : 0 < (n : ℤ)); omega⟩ := by
  rfl

/-- `phononicPeriodicExt` is $n$-periodic on $\mathbb{Z}$. -/
theorem phononicPeriodicExt_periodic {n : ℕ} (hn : 0 < n) (ω_res : Fin n → ℝ) :
    Function.Periodic (phononicPeriodicExt hn ω_res) (n : ℤ) := by
  intro i
  simp only [phononicPeriodicExt_def]
  congr 2
  rw [show i + (n : ℤ) - 1 = (i - 1) + (n : ℤ) by ring, Int.add_emod_right]

/-- On the fundamental unit cell $\{1, \dots, n\}$, `phononicPeriodicExt` recovers
$\omega_{\mathrm{res}}$. -/
@[simp, grind =] theorem phononicPeriodicExt_unitCell {n : ℕ} (hn : 0 < n) (ω_res : Fin n → ℝ)
    (j : Fin n) :
    phononicPeriodicExt hn ω_res ((j : ℕ) + 1) = ω_res j := by
  simp only [phononicPeriodicExt_def, add_sub_cancel_right]
  congr 1
  ext
  have hj : ((j : ℕ) : ℤ) % (n : ℤ) = (j : ℕ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg j) (Nat.cast_lt.mpr j.isLt)
  simp only [hj, Int.natAbs_natCast]

/-- Every lattice value of `phononicPeriodicExt` belongs to the range of $\omega_{\mathrm{res}}$. -/
theorem phononicPeriodicExt_mem_range {n : ℕ} (hn : 0 < n) (ω_res : Fin n → ℝ) (i : ℤ) :
    ∃ j : Fin n, phononicPeriodicExt hn ω_res i = ω_res j :=
  ⟨_, rfl⟩

/-- If an $n$-periodic resonant-frequency profile $\omega_{\mathrm{res}} \colon \mathbb{Z} \to
\mathbb{R}$ ($0 < n$) avoids resonance on the fundamental unit cell $\{1, \dots, n\}$, then it
avoids resonance at every lattice site $i \in \mathbb{Z}$. -/
theorem periodic_ne_resonance_sq_of_unitCell {n : ℕ} (hn : 0 < n) {ω_res : ℤ → ℝ}
    (hper : Function.Periodic ω_res (n : ℤ)) {ω : ℝ}
    (hcell : ∀ j : Fin n, ω ^ 2 ≠ (ω_res ((j : ℕ) + 1)) ^ 2) (i : ℤ) :
    ω ^ 2 ≠ (ω_res i) ^ 2 := by
  have hnonneg : 0 ≤ (i - 1) % (n : ℤ) := Int.emod_nonneg (i - 1) (by omega)
  have hlt : (i - 1) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos (i - 1) (by omega)
  let j : Fin n := ⟨((i - 1) % (n : ℤ)).natAbs, by omega⟩
  have hj : ((j : ℕ) : ℤ) = (i - 1) % (n : ℤ) := Int.ofNat_natAbs_of_nonneg hnonneg
  have hdiv := Int.emod_add_mul_ediv (i - 1) (n : ℤ)
  have hshift := hper.int_mul ((i - 1) / (n : ℤ)) (((j : ℕ) : ℤ) + 1)
  rw [Int.cast_id] at hshift
  have hi : ω_res i = ω_res (((j : ℕ) : ℤ) + 1) := by
    rw [← hshift]
    congr 1
    linear_combination -hdiv - hj
  rw [hi]
  exact hcell j

/-- **Periodic lattice stop-band exclusion from a hierarchical band gap**: for an $n$-periodic
resonant-frequency profile $\omega_{\mathrm{res}} \colon \mathbb{Z} \to \mathbb{R}$ ($0 < n$,
$\kappa \ne 0$), if $I \subseteq \mathbb{R}$ is a hierarchical band gap of the unit-cell transfer
parameters $j \mapsto \mathrm{resonantParam}(M, m, \kappa, \omega_{\mathrm{res}}(j + 1), \cdot)$,
then at every $\omega \in I$ avoiding all local resonance poles ($\omega^2 \ne
\omega_{\mathrm{res}}(i)^2$ for all $i \in \mathbb{Z}$):
1. no Floquet–Bloch mode exists at any real quasimomentum $k \in \mathbb{R}$;
2. every bounded real solution on $\mathbb{Z}$ vanishes identically;
3. every bounded complex solution on $\mathbb{Z}$ vanishes identically. -/
theorem phononic_stop_band_of_isHierarchicalBandGapOn {M m κ : ℝ} (hκ : κ ≠ 0) {n : ℕ}
    (hn : 0 < n) {ω_res : ℤ → ℝ} (hper : Function.Periodic ω_res (n : ℤ)) {I : Set ℝ}
    (hI : IsHierarchicalBandGapOn
      (fun j : Fin n ↦ fun ω ↦ resonantParam M m κ (ω_res ((j : ℕ) + 1)) ω) I)
    {ω : ℝ} (hω : ω ∈ I) (hres : ∀ i : ℤ, ω ^ 2 ≠ (ω_res i) ^ 2) :
    (∀ k : ℝ, ¬∃ u : ℤ → ℂ, IsResonantPhononicBlochMode M m κ ω_res ω n k u) ∧
      (∀ u : ℤ → ℝ, IsResonantPhononicSolution M m κ ω_res ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) ∧
      (∀ u : ℤ → ℂ, IsComplexResonantPhononicSolution M m κ ω_res ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) := by
  let V : ℤ → ℝ := fun _ ↦ -2
  let F : ℤ → ℝ → ℝ := fun i ω' ↦ -(resonantEffMass M m (ω_res i) ω' * ω' ^ 2 / κ)
  have hV : Function.Periodic V (n : ℤ) := fun _ ↦ rfl
  have hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ) := fun i ↦ by simp only [F, hper i]
  have hI' :
      IsHierarchicalBandGapOn (fun j : Fin n ↦ fun ω' ↦ siteParam V F ω' ((j : ℕ) + 1)) I := by
    simpa only [V, F, resonant_siteParam_eq] using hI
  refine ⟨fun k ⟨u, hu⟩ ↦ ?_, fun u hu hbdd i ↦ ?_, fun u hu hbdd i ↦ ?_⟩
  · exact hI'.not_exists_isModulatedBlochMode hn hω hV hF k
      ⟨u, (isResonantPhononicBlochMode_iff_modulated hκ hres n k u).mp hu⟩
  · exact hI'.eq_zero_of_isModulatedDiffSolution_of_bdd hω hV hF
      ((isResonantPhononicSolution_iff_modulated hκ hres u).mp hu) hbdd i
  · exact hI'.eq_zero_of_isComplexModulatedDiffSolution_of_bdd hω hV hF
      ((isComplexResonantPhononicSolution_iff_modulated hκ hres u).mp hu) hbdd i

/-- Strict positivity of the minimum lower pass-band edge across any nonempty collection of
resonators ($0 < n$, $0 < M$, $0 < m$, $0 < \kappa$, $\forall i,\, 0 < \omega_i$). -/
theorem phononic_low_freq_inf_pos {n : ℕ} (hn : 0 < n) {M m κ : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hκ : 0 < κ) {ω_res : Fin n → ℝ} (hω : ∀ i, 0 < ω_res i) :
    0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i ↦ resonantLowerEdgeSq M m κ (ω_res i)) := by
  rw [Finset.lt_inf'_iff]
  intro i _
  exact (resonant_edges_strict_order hM hm hκ (hω i)).1

/-- **Universal low-frequency pass band across all constituent cells**: for $0 < n$, $0 < M$,
$0 < m$, $0 < \kappa$, and $\forall i,\, 0 < \omega_i$, whenever
$\omega^2 \le \min_i r_-(M, m, \kappa, \omega_i)$, every constituent cell $i \in \mathrm{Fin}\,n$
avoids resonance and satisfies $|\mathrm{resonantParam}(M, m, \kappa, \omega_i, \omega)| \le 2$. -/
theorem phononic_low_freq_all_pass_band {n : ℕ} (hn : 0 < n) {M m κ : ℝ} (hM : 0 < M)
    (hm : 0 < m) (hκ : 0 < κ) {ω_res : Fin n → ℝ} (hω : ∀ i, 0 < ω_res i) {ω : ℝ}
    (hle : ω ^ 2 ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ resonantLowerEdgeSq M m κ (ω_res i)))
    (i : Fin n) :
    ω ^ 2 ≠ (ω_res i) ^ 2 ∧ |resonantParam M m κ (ω_res i) ω| ≤ 2 := by
  let h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hi : ω ^ 2 ≤ resonantLowerEdgeSq M m κ (ω_res i) :=
    hle.trans (Finset.inf'_le (fun j ↦ resonantLowerEdgeSq M m κ (ω_res j)) (Finset.mem_univ i))
  exact resonant_abs_param_le_two_of_le_lowerEdge hM hm hκ (hω i) hi

/-- **Absence of low-frequency hierarchical band gaps starting at $0$**: because every constituent
resonator has a low-frequency pass band $(0, \sqrt{r_{-,i}}]$, no interval $(0, b)$ is a
hierarchical band gap for $0 < n$, $0 < M$, $0 < m$, $0 < \kappa$, and
$\forall i,\, 0 < \omega_i$. -/
theorem phononic_not_isHierarchicalBandGap_zero {n : ℕ} (hn : 0 < n) {M m κ : ℝ} (hM : 0 < M)
    (hm : 0 < m) (hκ : 0 < κ) {ω_res : Fin n → ℝ} (hω : ∀ i, 0 < ω_res i) (b : ℝ) :
    ¬IsHierarchicalBandGap (fun i ω ↦ resonantParam M m κ (ω_res i) ω) 0 b := by
  rw [isHierarchicalBandGap_iff_abs_gt_two]
  rintro ⟨hb, hgap⟩
  let h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  let rMin : ℝ := Finset.univ.inf' h_ne (fun i ↦ resonantLowerEdgeSq M m κ (ω_res i))
  have hrMin : 0 < rMin := phononic_low_freq_inf_pos hn hM hm hκ hω
  let ω₀ : ℝ := min (b / 2) (Real.sqrt rMin)
  have hω₀_pos : 0 < ω₀ := lt_min (half_pos hb) (Real.sqrt_pos.mpr hrMin)
  have hω₀_lt : ω₀ < b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb)
  have hω₀_sq : ω₀ ^ 2 ≤ rMin := by
    have hle : ω₀ ≤ Real.sqrt rMin := min_le_right _ _
    calc ω₀ ^ 2 ≤ (Real.sqrt rMin) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hω₀_pos, abs_of_pos (Real.sqrt_pos.mpr hrMin)]; exact hle)
      _ = rMin := Real.sq_sqrt hrMin.le
  let i₀ : Fin n := ⟨0, hn⟩
  have hpass := (phononic_low_freq_all_pass_band hn hM hm hκ hω hω₀_sq i₀).2
  have hstop := (hgap ω₀ ⟨hω₀_pos, hω₀_lt⟩).1 i₀
  linarith

/-- **Intermediate local-resonance hierarchical band gap**: if $0 < n$, $0 < M$, $0 < m$,
$0 < \kappa$, $\forall i,\, 0 < \omega_i$, $0 \le a < b$,
$\max_i r_{-,i} \le a^2$, $b^2 \le \min_i r_{0,i}$, and $(a, b)$ contains no resonance pole
($\omega^2 \ne \omega_i^2$ on $(a, b)$), then $(a, b)$ is a hierarchical band gap. -/
theorem phononic_mid_isHierarchicalBandGap {n : ℕ} (hn : 0 < n) {M m κ : ℝ} (hM : 0 < M)
    (hm : 0 < m) (hκ : 0 < κ) {ω_res : Fin n → ℝ} (hω : ∀ i, 0 < ω_res i) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hlow : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i ↦ resonantLowerEdgeSq M m κ (ω_res i)) ≤ a ^ 2)
    (hhigh : b ^ 2 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i ↦ resonantZeroMassSq M m (ω_res i)))
    (hres : ∀ i : Fin n, ∀ ω ∈ Set.Ioo a b, ω ^ 2 ≠ (ω_res i) ^ 2) :
    IsHierarchicalBandGap (fun i ω ↦ resonantParam M m κ (ω_res i) ω) a b := by
  let h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  refine isHierarchicalBandGap_of_forall_abs_gt_two hn hab fun ω hmem i ↦ ?_
  rcases hmem with ⟨haω, hωb⟩
  have ha_sq : a ^ 2 < ω ^ 2 := by nlinarith
  have hb_sq : ω ^ 2 < b ^ 2 := by nlinarith
  have hi_low : resonantLowerEdgeSq M m κ (ω_res i) < ω ^ 2 :=
    lt_of_le_of_lt
      ((Finset.le_sup' (fun j ↦ resonantLowerEdgeSq M m κ (ω_res j)) (Finset.mem_univ i)).trans
        hlow)
      ha_sq
  have hi_high : ω ^ 2 < resonantZeroMassSq M m (ω_res i) :=
    lt_of_lt_of_le hb_sq
      (hhigh.trans
        (Finset.inf'_le (fun j ↦ resonantZeroMassSq M m (ω_res j)) (Finset.mem_univ i)))
  exact resonant_abs_param_gt_two_of_mem_mid hM hm hκ (hω i) hi_low hi_high (hres i ω ⟨haω, hωb⟩)

/-- **Periodic lattice stop-band exclusion in an intermediate hierarchical band gap**: for any
$n$-periodic resonant-frequency lattice $\omega_{\mathrm{res}}^{\mathbb{Z}} \colon \mathbb{Z} \to
\mathbb{R}$ extending the unit-cell tuple $\omega_{\mathrm{res}} \colon \mathrm{Fin}\,n \to
\mathbb{R}$ on $\{1, \dots, n\}$, every frequency $\omega \in (a, b)$ satisfying the hypotheses of
`phononic_mid_isHierarchicalBandGap` admits no Floquet–Bloch modes and no nonzero bounded real or
complex solutions on $\mathbb{Z}$. -/
theorem phononic_mid_periodic_stop_band {n : ℕ} (hn : 0 < n) {M m κ : ℝ} (hM : 0 < M)
    (hm : 0 < m) (hκ : 0 < κ) {ω_res : Fin n → ℝ} (hω : ∀ i, 0 < ω_res i)
    {ω_res_Z : ℤ → ℝ} (hper : Function.Periodic ω_res_Z (n : ℤ))
    (hcell : ∀ j : Fin n, ω_res_Z ((j : ℕ) + 1) = ω_res j)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hlow : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i ↦ resonantLowerEdgeSq M m κ (ω_res i)) ≤ a ^ 2)
    (hhigh : b ^ 2 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i ↦ resonantZeroMassSq M m (ω_res i)))
    (hres : ∀ i : Fin n, ∀ ω ∈ Set.Ioo a b, ω ^ 2 ≠ (ω_res i) ^ 2)
    {ω : ℝ} (hmem : ω ∈ Set.Ioo a b) :
    (∀ k : ℝ, ¬∃ u : ℤ → ℂ, IsResonantPhononicBlochMode M m κ ω_res_Z ω n k u) ∧
      (∀ u : ℤ → ℝ, IsResonantPhononicSolution M m κ ω_res_Z ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) ∧
      (∀ u : ℤ → ℂ, IsComplexResonantPhononicSolution M m κ ω_res_Z ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) := by
  have hgap := IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo.mp
    (phononic_mid_isHierarchicalBandGap hn hM hm hκ hω ha hab hlow hhigh hres)
  have hgapZ : IsHierarchicalBandGapOn
      (fun j : Fin n ↦ fun ω' ↦ resonantParam M m κ (ω_res_Z ((j : ℕ) + 1)) ω')
      (Set.Ioo a b) := by
    simpa only [hcell] using hgap
  have hresZ : ∀ i : ℤ, ω ^ 2 ≠ (ω_res_Z i) ^ 2 :=
    periodic_ne_resonance_sq_of_unitCell hn hper fun j ↦ by rw [hcell j]; exact hres j ω hmem
  exact phononic_stop_band_of_isHierarchicalBandGapOn hκ.ne' hn hper hgapZ hmem hresZ

/-- **High-frequency hierarchical band gap**: for $0 < n$, $0 < M$, $0 < m$, $0 < \kappa$, and
$\forall i,\, 0 < \omega_i$, the open ray $(\sqrt{\max_i r_{+,i}}, \infty)$ is completely free of
resonance poles and forms a hierarchical band gap for the multi-resonator system. -/
theorem phononic_high_isHierarchicalBandGapOn {n : ℕ} (hn : 0 < n) {M m κ : ℝ} (hM : 0 < M)
    (hm : 0 < m) (hκ : 0 < κ) {ω_res : Fin n → ℝ} (hω : ∀ i, 0 < ω_res i) :
    IsHierarchicalBandGapOn (fun i ω ↦ resonantParam M m κ (ω_res i) ω)
      (Set.Ioi (Real.sqrt
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
          (fun i ↦ resonantUpperEdgeSq M m κ (ω_res i))))) := by
  let h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  let R : ℝ := Finset.univ.sup' h_ne (fun i ↦ resonantUpperEdgeSq M m κ (ω_res i))
  let i₀ : Fin n := ⟨0, hn⟩
  have hR_pos : 0 < R := by
    obtain ⟨h1, h2, h3, h4⟩ := resonant_edges_strict_order hM hm hκ (hω i₀)
    have hi₀ : resonantUpperEdgeSq M m κ (ω_res i₀) ≤ R :=
      Finset.le_sup' (fun j ↦ resonantUpperEdgeSq M m κ (ω_res j)) (Finset.mem_univ i₀)
    linarith
  refine isHierarchicalBandGapOn_of_forall_abs_gt_two hn isOpen_Ioi Set.nonempty_Ioi
    fun ω hmem i ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hlt_ω : Real.sqrt R < ω := hmem
  have hR_lt_sq : R < ω ^ 2 := by
    calc R = (Real.sqrt R) ^ 2 := (Real.sq_sqrt hR_pos.le).symm
      _ < ω ^ 2 := by nlinarith
  have hi_lt : resonantUpperEdgeSq M m κ (ω_res i) < ω ^ 2 :=
    lt_of_le_of_lt
      (Finset.le_sup' (fun j ↦ resonantUpperEdgeSq M m κ (ω_res j)) (Finset.mem_univ i))
      hR_lt_sq
  exact (resonant_abs_param_gt_two_of_upperEdge_lt hM hm hκ (hω i) hi_lt).2

/-- Every frequency in the high-frequency hierarchical band gap $(\sqrt{\max_i r_{+,i}}, \infty)$
lies strictly above every constituent resonance pole ($\omega^2 \ne \omega_i^2$). -/
theorem phononic_high_ne_resonance_sq {n : ℕ} (hn : 0 < n) {M m κ : ℝ} (hM : 0 < M)
    (hm : 0 < m) (hκ : 0 < κ) {ω_res : Fin n → ℝ} (hω : ∀ i, 0 < ω_res i) {ω : ℝ}
    (hmem : ω ∈ Set.Ioi (Real.sqrt
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ resonantUpperEdgeSq M m κ (ω_res i)))))
    (i : Fin n) :
    ω ^ 2 ≠ (ω_res i) ^ 2 := by
  let h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  let R : ℝ := Finset.univ.sup' h_ne (fun j ↦ resonantUpperEdgeSq M m κ (ω_res j))
  obtain ⟨h1, h2, h3, h4⟩ := resonant_edges_strict_order hM hm hκ (hω i)
  have hiR : resonantUpperEdgeSq M m κ (ω_res i) ≤ R :=
    Finset.le_sup' (fun j ↦ resonantUpperEdgeSq M m κ (ω_res j)) (Finset.mem_univ i)
  have hR_pos : 0 < R := by linarith
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hlt_ω : Real.sqrt R < ω := hmem
  have hR_lt_sq : R < ω ^ 2 := by
    calc R = (Real.sqrt R) ^ 2 := (Real.sq_sqrt hR_pos.le).symm
      _ < ω ^ 2 := by nlinarith
  exact (resonant_abs_param_gt_two_of_upperEdge_lt hM hm hκ (hω i) (lt_of_le_of_lt hiR hR_lt_sq)).1

/-- **Periodic lattice stop-band exclusion in the high-frequency hierarchical band gap**: for any
$n$-periodic resonant-frequency lattice $\omega_{\mathrm{res}}^{\mathbb{Z}}$ extending
$\omega_{\mathrm{res}}$ on $\{1, \dots, n\}$, every frequency
$\omega > \sqrt{\max_i r_{+,i}}$ admits no Floquet–Bloch modes and no nonzero bounded real or
complex solutions on $\mathbb{Z}$. -/
theorem phononic_high_periodic_stop_band {n : ℕ} (hn : 0 < n) {M m κ : ℝ} (hM : 0 < M)
    (hm : 0 < m) (hκ : 0 < κ) {ω_res : Fin n → ℝ} (hω : ∀ i, 0 < ω_res i)
    {ω_res_Z : ℤ → ℝ} (hper : Function.Periodic ω_res_Z (n : ℤ))
    (hcell : ∀ j : Fin n, ω_res_Z ((j : ℕ) + 1) = ω_res j) {ω : ℝ}
    (hmem : ω ∈ Set.Ioi (Real.sqrt
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ resonantUpperEdgeSq M m κ (ω_res i))))) :
    (∀ k : ℝ, ¬∃ u : ℤ → ℂ, IsResonantPhononicBlochMode M m κ ω_res_Z ω n k u) ∧
      (∀ u : ℤ → ℝ, IsResonantPhononicSolution M m κ ω_res_Z ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) ∧
      (∀ u : ℤ → ℂ, IsComplexResonantPhononicSolution M m κ ω_res_Z ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) := by
  have hgapZ : IsHierarchicalBandGapOn
      (fun j : Fin n ↦ fun ω' ↦ resonantParam M m κ (ω_res_Z ((j : ℕ) + 1)) ω')
      (Set.Ioi (Real.sqrt
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
          (fun i ↦ resonantUpperEdgeSq M m κ (ω_res i))))) := by
    simpa only [hcell] using phononic_high_isHierarchicalBandGapOn hn hM hm hκ hω
  have hresZ : ∀ i : ℤ, ω ^ 2 ≠ (ω_res_Z i) ^ 2 :=
    periodic_ne_resonance_sq_of_unitCell hn hper fun j ↦ by
      rw [hcell j]
      exact phononic_high_ne_resonance_sq hn hM hm hκ hω hmem j
  exact phononic_stop_band_of_isHierarchicalBandGapOn hκ.ne' hn hper hgapZ hmem hresZ

/-! ### 4. Figure 8 Five-Resonator Benchmark -/

/-- Host mass $M = 2$ of the five-resonator locally resonant phononic crystal benchmark. -/
def fig8M : ℝ := 2
lemma fig8M_def : fig8M = 2 := by rfl

/-- Local resonator mass $m = 1 / 2$ ($0.5$) of the five-resonator locally resonant phononic
crystal benchmark. -/
noncomputable def fig8m : ℝ := 1 / 2
lemma fig8m_def : fig8m = 1 / 2 := by rfl

/-- Spring stiffness $\kappa = 1$ of the five-resonator locally resonant phononic crystal
benchmark. -/
def fig8Kappa : ℝ := 1
lemma fig8Kappa_def : fig8Kappa = 1 := by rfl

/-- Unit-cell resonant frequencies $\omega_1 = \sqrt{6}$, $\omega_2 = 2$, $\omega_3 = \sqrt{8}$,
$\omega_4 = \sqrt{6}$, $\omega_5 = \sqrt{10}$ ($\omega_i^2 \in \{6, 4, 8, 6, 10\}$) of the
five-resonator locally resonant phononic crystal benchmark. -/
noncomputable def fig8OmegaRes : Fin 5 → ℝ :=
  ![Real.sqrt 6, 2, Real.sqrt 8, Real.sqrt 6, Real.sqrt 10]
lemma fig8OmegaRes_def :
    fig8OmegaRes = ![Real.sqrt 6, 2, Real.sqrt 8, Real.sqrt 6, Real.sqrt 10] := by rfl
@[simp, grind =] lemma fig8OmegaRes_zero : fig8OmegaRes 0 = Real.sqrt 6 := by rfl
@[simp, grind =] lemma fig8OmegaRes_one : fig8OmegaRes 1 = 2 := by rfl
@[simp, grind =] lemma fig8OmegaRes_two : fig8OmegaRes 2 = Real.sqrt 8 := by rfl
@[simp, grind =] lemma fig8OmegaRes_three : fig8OmegaRes 3 = Real.sqrt 6 := by rfl
@[simp, grind =] lemma fig8OmegaRes_four : fig8OmegaRes 4 = Real.sqrt 10 := by rfl

/-- Exact squared resonant frequencies $\omega_1^2 = 6$, $\omega_2^2 = 4$, $\omega_3^2 = 8$,
$\omega_4^2 = 6$, $\omega_5^2 = 10$ of the five-resonator locally resonant phononic crystal
benchmark. -/
theorem fig8OmegaRes_sq :
    (fig8OmegaRes 0) ^ 2 = 6 ∧ (fig8OmegaRes 1) ^ 2 = 4 ∧ (fig8OmegaRes 2) ^ 2 = 8 ∧
      (fig8OmegaRes 3) ^ 2 = 6 ∧ (fig8OmegaRes 4) ^ 2 = 10 := by
  simp only [fig8OmegaRes_zero, fig8OmegaRes_one, fig8OmegaRes_two, fig8OmegaRes_three,
    fig8OmegaRes_four]
  refine ⟨Real.sq_sqrt (by norm_num), by norm_num, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩

private lemma fig8OmegaRes_sq_bounds (i : Fin 5) :
    4 ≤ (fig8OmegaRes i) ^ 2 ∧ (fig8OmegaRes i) ^ 2 ≤ 10 ∧
      ((fig8OmegaRes i) ^ 2 = 4 ∨ 6 ≤ (fig8OmegaRes i) ^ 2) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := fig8OmegaRes_sq
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4] <;>
    norm_num

/-- Strict positivity of all physical parameters $M$, $m$, $\kappa$, and $\omega_i$ of the
five-resonator locally resonant phononic crystal benchmark. -/
theorem fig8_params_pos :
    0 < fig8M ∧ 0 < fig8m ∧ 0 < fig8Kappa ∧ ∀ i : Fin 5, 0 < fig8OmegaRes i := by
  rw [fig8M_def, fig8m_def, fig8Kappa_def]
  refine ⟨by norm_num, by norm_num, by norm_num, fun i ↦ ?_⟩
  fin_cases i <;> dsimp only
  · exact fig8OmegaRes_zero ▸ Real.sqrt_pos.mpr (by norm_num)
  · exact fig8OmegaRes_one ▸ by norm_num
  · exact fig8OmegaRes_two ▸ Real.sqrt_pos.mpr (by norm_num)
  · exact fig8OmegaRes_three ▸ Real.sqrt_pos.mpr (by norm_num)
  · exact fig8OmegaRes_four ▸ Real.sqrt_pos.mpr (by norm_num)

/-- Exact lower intermediate band-gap squared-frequency threshold
$\Omega_1 = \frac{29 - \sqrt{521}}{4}$ of the five-resonator locally resonant phononic crystal
benchmark. -/
noncomputable def fig8Omega1 : ℝ := (29 - Real.sqrt 521) / 4
lemma fig8Omega1_def : fig8Omega1 = (29 - Real.sqrt 521) / 4 := by rfl

/-- Exact upper intermediate band-gap squared-frequency threshold $\Omega_2 = 5$ of the
five-resonator locally resonant phononic crystal benchmark. -/
def fig8Omega2 : ℝ := 5
lemma fig8Omega2_def : fig8Omega2 = 5 := by rfl

/-- Exact high-frequency band-gap squared-frequency threshold
$\Omega_3 = \frac{29 + \sqrt{521}}{4}$ of the five-resonator locally resonant phononic crystal
benchmark. -/
noncomputable def fig8Omega3 : ℝ := (29 + Real.sqrt 521) / 4
lemma fig8Omega3_def : fig8Omega3 = (29 + Real.sqrt 521) / 4 := by rfl

private lemma fig8_sqrt_521_bounds : (113 : ℝ) / 5 < Real.sqrt 521 ∧ Real.sqrt 521 < 23 := by
  refine ⟨?_, ?_⟩
  · calc (113 : ℝ) / 5 = Real.sqrt (((113 : ℝ) / 5) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 521 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc Real.sqrt 521 < Real.sqrt (23 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 23 := Real.sqrt_sq (by norm_num)

/-- Sharp numerical enclosures for the squared-frequency band-gap thresholds $\Omega_1, \Omega_2,
\Omega_3$ of the five-resonator locally resonant phononic crystal benchmark:
$1 < \Omega_1 < 2$, $4 < \Omega_2$, and $12 < \Omega_3 < 13$. -/
theorem fig8_omega_bounds :
    1 < fig8Omega1 ∧ fig8Omega1 < 2 ∧ 4 < fig8Omega2 ∧ 12 < fig8Omega3 ∧ fig8Omega3 < 13 := by
  obtain ⟨hlo, hhi⟩ := fig8_sqrt_521_bounds
  rw [fig8Omega1_def, fig8Omega2_def, fig8Omega3_def]
  exact ⟨by linarith, by linarith, by norm_num, by linarith, by linarith⟩

private lemma fig8_edges_at_four :
    resonantLowerEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes 4) = fig8Omega1 ∧
      resonantUpperEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes 4) = fig8Omega3 := by
  have h4 : (fig8OmegaRes 4) ^ 2 = 10 := fig8OmegaRes_sq.2.2.2.2
  rw [resonantLowerEdgeSq_def, resonantUpperEdgeSq_def, resonantDiscriminant_def, h4,
    fig8M_def, fig8m_def, fig8Kappa_def, fig8Omega1_def, fig8Omega3_def]
  norm_num

/-- Every constituent cell of the five-resonator locally resonant phononic crystal benchmark has
lower band edge strictly below $2$ ($r_{-,i} < 4 \kappa / M = 2$). -/
theorem fig8_lowerEdgeSq_lt_two (i : Fin 5) :
    resonantLowerEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i) < 2 := by
  obtain ⟨hM, hm, hκ, hω⟩ := fig8_params_pos
  calc resonantLowerEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i)
      < 4 * fig8Kappa / fig8M := (resonantLowerEdgeSq_lt_bare_cutoff hM hm hκ (hω i)).1
    _ = 2 := by rw [fig8M_def, fig8Kappa_def]; norm_num

/-- Every constituent cell of the five-resonator locally resonant phononic crystal benchmark has
zero-effective-mass squared frequency at least $5$ ($r_{0,i} = \frac{5}{4} \omega_i^2 \ge 5$,
attained at $\omega_2^2 = 4$). -/
theorem fig8_five_le_zeroMassSq (i : Fin 5) :
    5 ≤ resonantZeroMassSq fig8M fig8m (fig8OmegaRes i) := by
  obtain ⟨ha_ge, -, -⟩ := fig8OmegaRes_sq_bounds i
  rw [resonantZeroMassSq_def, fig8M_def, fig8m_def]
  linarith

/-- Exact equality $\Omega_1 = \max_{i \in \mathrm{Fin}\,5} r_{-,i}$, attained at the fifth
resonator ($\omega_5^2 = 10$), for the five-resonator locally resonant phononic crystal
benchmark. -/
theorem fig8Omega1_eq_sup_lowerEdgeSq :
    fig8Omega1 = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ resonantLowerEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i)) := by
  obtain ⟨hM, hm, hκ, hω⟩ := fig8_params_pos
  have hlt85 : fig8Omega1 < 8 / 5 := by
    obtain ⟨hlo, -⟩ := fig8_sqrt_521_bounds
    rw [fig8Omega1_def]
    linarith
  have hP4 := resonant_quad_factor hM hm hκ (hω 4) fig8Omega1
  rw [fig8_edges_at_four.1, sub_self, mul_zero, zero_mul, fig8OmegaRes_sq.2.2.2.2] at hP4
  refine le_antisymm ?_ ?_
  · rw [← fig8_edges_at_four.1]
    exact Finset.le_sup' (fun i ↦ resonantLowerEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i))
      (Finset.mem_univ 4)
  · rw [Finset.sup'_le_iff]
    intro i _
    obtain ⟨ha_ge, ha_le, -⟩ := fig8OmegaRes_sq_bounds i
    obtain ⟨-, -, ha_lt_r0, hr0_lt_rp⟩ := resonant_edges_strict_order hM hm hκ (hω i)
    have hPi := resonant_quad_factor hM hm hκ (hω i) fig8Omega1
    rw [fig8M_def, fig8m_def] at ha_lt_r0
    rw [fig8M_def, fig8m_def, fig8Kappa_def] at hP4 hPi hr0_lt_rp ⊢
    nlinarith

/-- Exact equality $\Omega_2 = \min_{i \in \mathrm{Fin}\,5} r_{0,i}$, attained at the second
resonator ($\omega_2^2 = 4$), for the five-resonator locally resonant phononic crystal
benchmark. -/
theorem fig8Omega2_eq_inf_zeroMassSq :
    fig8Omega2 = Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ resonantZeroMassSq fig8M fig8m (fig8OmegaRes i)) := by
  refine le_antisymm ?_ ?_
  · rw [fig8Omega2_def, Finset.le_inf'_iff]
    intro i _
    exact fig8_five_le_zeroMassSq i
  · calc Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ resonantZeroMassSq fig8M fig8m (fig8OmegaRes i))
        ≤ resonantZeroMassSq fig8M fig8m (fig8OmegaRes 1) :=
          Finset.inf'_le (fun i ↦ resonantZeroMassSq fig8M fig8m (fig8OmegaRes i))
            (Finset.mem_univ 1)
      _ = fig8Omega2 := by
          rw [resonantZeroMassSq_def, fig8OmegaRes_one, fig8M_def, fig8m_def, fig8Omega2_def]
          norm_num

/-- Exact equality $\Omega_3 = \max_{i \in \mathrm{Fin}\,5} r_{+,i}$, attained at the fifth
resonator ($\omega_5^2 = 10$), for the five-resonator locally resonant phononic crystal
benchmark. -/
theorem fig8Omega3_eq_sup_upperEdgeSq :
    fig8Omega3 = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ resonantUpperEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i)) := by
  obtain ⟨hM, hm, hκ, hω⟩ := fig8_params_pos
  have hgt12 : 12 < fig8Omega3 := fig8_omega_bounds.2.2.2.1
  have hP4 := resonant_quad_factor hM hm hκ (hω 4) fig8Omega3
  rw [fig8_edges_at_four.2, sub_self, mul_zero, fig8OmegaRes_sq.2.2.2.2] at hP4
  refine le_antisymm ?_ ?_
  · rw [← fig8_edges_at_four.2]
    exact Finset.le_sup' (fun i ↦ resonantUpperEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i))
      (Finset.mem_univ 4)
  · rw [Finset.sup'_le_iff]
    intro i _
    obtain ⟨-, ha_le, -⟩ := fig8OmegaRes_sq_bounds i
    have hr_lt := fig8_lowerEdgeSq_lt_two i
    have hPi := resonant_quad_factor hM hm hκ (hω i) fig8Omega3
    rw [fig8M_def, fig8m_def, fig8Kappa_def] at hP4 hPi hr_lt ⊢
    nlinarith

/-- Every constituent cell of the five-resonator locally resonant phononic crystal benchmark has
upper band edge strictly below $13$ ($\max_i r_{+,i} = \Omega_3 < 13$). -/
theorem fig8_upperEdgeSq_lt_thirteen (i : Fin 5) :
    resonantUpperEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i) < 13 := by
  calc resonantUpperEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i)
      ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ resonantUpperEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes j)) :=
        Finset.le_sup' (fun j ↦ resonantUpperEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes j))
          (Finset.mem_univ i)
    _ = fig8Omega3 := fig8Omega3_eq_sup_upperEdgeSq.symm
    _ < 13 := fig8_omega_bounds.2.2.2.2

/-- For the five-resonator locally resonant phononic crystal benchmark, every constituent cell
satisfies $1 < r_{-,i}$, so all five cells lie in their low-frequency pass bands for
$\omega^2 \le 1$, and no interval $(0, b)$ is a hierarchical band gap. -/
theorem fig8_low_freq_all_pass_band :
    (∀ i : Fin 5, 1 < resonantLowerEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i)) ∧
      (∀ ω : ℝ, ω ^ 2 ≤ 1 → ∀ i : Fin 5,
        ω ^ 2 ≠ (fig8OmegaRes i) ^ 2 ∧
          |resonantParam fig8M fig8m fig8Kappa (fig8OmegaRes i) ω| ≤ 2) ∧
      (∀ b : ℝ,
        ¬IsHierarchicalBandGap
          (fun i ω ↦ resonantParam fig8M fig8m fig8Kappa (fig8OmegaRes i) ω) 0 b) := by
  obtain ⟨hM, hm, hκ, hω⟩ := fig8_params_pos
  have h1_lt : ∀ i : Fin 5, 1 < resonantLowerEdgeSq fig8M fig8m fig8Kappa (fig8OmegaRes i) := by
    intro i
    obtain ⟨ha_ge, -, -⟩ := fig8OmegaRes_sq_bounds i
    obtain ⟨-, -, ha_lt_r0, hr0_lt_rp⟩ := resonant_edges_strict_order hM hm hκ (hω i)
    have hP1 := resonant_quad_factor hM hm hκ (hω i) 1
    rw [fig8M_def, fig8m_def] at ha_lt_r0
    rw [fig8M_def, fig8m_def, fig8Kappa_def] at hr0_lt_rp hP1 ⊢
    nlinarith
  refine ⟨h1_lt, fun ω hω_le i ↦ ?_,
    phononic_not_isHierarchicalBandGap_zero (by decide) hM hm hκ hω⟩
  exact resonant_abs_param_le_two_of_le_lowerEdge hM hm hκ (hω i) (hω_le.trans (h1_lt i).le)

/-- **Sharp lower resonance-free intermediate hierarchical band gap**: on $(\sqrt{\Omega_1}, 2)$
(corresponding to $\Omega_1 < \omega^2 < 4$), every constituent cell of the five-resonator locally
resonant phononic crystal benchmark avoids resonance and $(\sqrt{\Omega_1}, 2)$ is a hierarchical
band gap. -/
theorem fig8_mid_lower_isHierarchicalBandGap :
    (∀ i : Fin 5, ∀ ω ∈ Set.Ioo (Real.sqrt fig8Omega1) 2, ω ^ 2 ≠ (fig8OmegaRes i) ^ 2) ∧
      IsHierarchicalBandGap
        (fun i ω ↦ resonantParam fig8M fig8m fig8Kappa (fig8OmegaRes i) ω)
        (Real.sqrt fig8Omega1) 2 := by
  obtain ⟨hM, hm, hκ, hω⟩ := fig8_params_pos
  obtain ⟨h1_lt, h_lt2, -, -, -⟩ := fig8_omega_bounds
  have hab : Real.sqrt fig8Omega1 < 2 := by
    calc Real.sqrt fig8Omega1 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hres :
      ∀ i : Fin 5, ∀ ω ∈ Set.Ioo (Real.sqrt fig8Omega1) 2, ω ^ 2 ≠ (fig8OmegaRes i) ^ 2 := by
    intro i ω ⟨h1, h2⟩
    have hsqrt_pos : 0 < Real.sqrt fig8Omega1 := Real.sqrt_pos.mpr (by linarith)
    have hsq_lt : ω ^ 2 < 4 := by nlinarith
    have ha_ge : 4 ≤ (fig8OmegaRes i) ^ 2 := (fig8OmegaRes_sq_bounds i).1
    linarith
  refine ⟨hres, phononic_mid_isHierarchicalBandGap (by decide) hM hm hκ hω
    (Real.sqrt_nonneg fig8Omega1) hab ?_ ?_ hres⟩
  · rw [Real.sq_sqrt (by linarith), ← fig8Omega1_eq_sup_lowerEdgeSq]
  · rw [← fig8Omega2_eq_inf_zeroMassSq, fig8Omega2_def]
    norm_num

/-- **Sharp upper resonance-free intermediate hierarchical band gap**: on $(2, \sqrt{\Omega_2})$
(corresponding to $4 < \omega^2 < \Omega_2 = 5$), every constituent cell of the five-resonator
locally resonant phononic crystal benchmark avoids resonance and $(2, \sqrt{\Omega_2})$ is a
hierarchical band gap. -/
theorem fig8_mid_upper_isHierarchicalBandGap :
    (∀ i : Fin 5, ∀ ω ∈ Set.Ioo 2 (Real.sqrt fig8Omega2), ω ^ 2 ≠ (fig8OmegaRes i) ^ 2) ∧
      IsHierarchicalBandGap
        (fun i ω ↦ resonantParam fig8M fig8m fig8Kappa (fig8OmegaRes i) ω)
        2 (Real.sqrt fig8Omega2) := by
  obtain ⟨hM, hm, hκ, hω⟩ := fig8_params_pos
  have hab : (2 : ℝ) < Real.sqrt fig8Omega2 := by
    rw [fig8Omega2_def]
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hres :
      ∀ i : Fin 5, ∀ ω ∈ Set.Ioo 2 (Real.sqrt fig8Omega2), ω ^ 2 ≠ (fig8OmegaRes i) ^ 2 := by
    intro i ω ⟨h1, h2⟩
    have hsq_gt : 4 < ω ^ 2 := by nlinarith
    have hsq_lt : ω ^ 2 < 5 := by
      rw [fig8Omega2_def] at h2
      calc ω ^ 2 < (Real.sqrt 5) ^ 2 := by nlinarith
        _ = 5 := Real.sq_sqrt (by norm_num)
    rcases (fig8OmegaRes_sq_bounds i).2.2 with heq4 | hge6 <;> linarith
  refine ⟨hres, phononic_mid_isHierarchicalBandGap (by decide) hM hm hκ hω (by norm_num) hab
    ?_ ?_ hres⟩
  · rw [← fig8Omega1_eq_sup_lowerEdgeSq]
    linarith [fig8_omega_bounds.2.1]
  · rw [Real.sq_sqrt (by rw [fig8Omega2_def]; norm_num), ← fig8Omega2_eq_inf_zeroMassSq]

/-- **Sharp high-frequency hierarchical band gap**: on $(\sqrt{\Omega_3}, \infty)$ (corresponding
to $\Omega_3 < \omega^2$), every constituent cell of the five-resonator locally resonant phononic
crystal benchmark avoids resonance and $(\sqrt{\Omega_3}, \infty)$ is a hierarchical band gap. -/
theorem fig8_high_isHierarchicalBandGapOn :
    (∀ i : Fin 5, ∀ ω ∈ Set.Ioi (Real.sqrt fig8Omega3), ω ^ 2 ≠ (fig8OmegaRes i) ^ 2) ∧
      IsHierarchicalBandGapOn
        (fun i ω ↦ resonantParam fig8M fig8m fig8Kappa (fig8OmegaRes i) ω)
        (Set.Ioi (Real.sqrt fig8Omega3)) := by
  obtain ⟨hM, hm, hκ, hω⟩ := fig8_params_pos
  refine ⟨fun i ω hmem ↦ ?_, ?_⟩
  · rw [fig8Omega3_eq_sup_upperEdgeSq] at hmem
    exact phononic_high_ne_resonance_sq (by decide) hM hm hκ hω hmem i
  · rw [fig8Omega3_eq_sup_upperEdgeSq]
    exact phononic_high_isHierarchicalBandGapOn (by decide) hM hm hκ hω

/-- **Periodic lattice stop-band exclusion for the five-resonator locally resonant phononic crystal
benchmark**: for the $5$-periodic lattice `phononicPeriodicExt (Nat.zero_lt_succ 4) fig8OmegaRes`,
every frequency
$\omega \in (\sqrt{\Omega_1}, 2) \cup (2, \sqrt{\Omega_2}) \cup (\sqrt{\Omega_3}, \infty)$ admits
no Floquet–Bloch modes at any real quasimomentum $k \in \mathbb{R}$ and every bounded real or
complex solution on $\mathbb{Z}$ vanishes identically. -/
theorem fig8_periodic_stop_bands {ω : ℝ}
    (hω : ω ∈ Set.Ioo (Real.sqrt fig8Omega1) 2 ∪ Set.Ioo 2 (Real.sqrt fig8Omega2) ∪
      Set.Ioi (Real.sqrt fig8Omega3)) :
    (∀ k : ℝ,
      ¬∃ u : ℤ → ℂ,
        IsResonantPhononicBlochMode fig8M fig8m fig8Kappa
          (phononicPeriodicExt (Nat.zero_lt_succ 4) fig8OmegaRes) ω 5 k u) ∧
      (∀ u : ℤ → ℝ,
        IsResonantPhononicSolution fig8M fig8m fig8Kappa
          (phononicPeriodicExt (Nat.zero_lt_succ 4) fig8OmegaRes) ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) ∧
      (∀ u : ℤ → ℂ,
        IsComplexResonantPhononicSolution fig8M fig8m fig8Kappa
          (phononicPeriodicExt (Nat.zero_lt_succ 4) fig8OmegaRes) ω u →
        Bornology.IsBounded (Set.range u) → ∀ i : ℤ, u i = 0) := by
  have hκ : fig8Kappa ≠ 0 := by rw [fig8Kappa_def]; norm_num
  have hper := phononicPeriodicExt_periodic (Nat.zero_lt_succ 4) fig8OmegaRes
  obtain ⟨I, hI, hmem, hcell_res⟩ : ∃ I : Set ℝ,
      IsHierarchicalBandGapOn
        (fun j ω' ↦ resonantParam fig8M fig8m fig8Kappa (fig8OmegaRes j) ω') I ∧ ω ∈ I ∧
        (∀ j : Fin 5, ω ^ 2 ≠ (fig8OmegaRes j) ^ 2) := by
    rcases hω with (hmid1 | hmid2) | hhigh
    · exact ⟨_, IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo.mp
        fig8_mid_lower_isHierarchicalBandGap.2, hmid1,
        fun j ↦ fig8_mid_lower_isHierarchicalBandGap.1 j ω hmid1⟩
    · exact ⟨_, IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo.mp
        fig8_mid_upper_isHierarchicalBandGap.2, hmid2,
        fun j ↦ fig8_mid_upper_isHierarchicalBandGap.1 j ω hmid2⟩
    · exact ⟨_, fig8_high_isHierarchicalBandGapOn.2, hhigh,
        fun j ↦ fig8_high_isHierarchicalBandGapOn.1 j ω hhigh⟩
  have hIZ : IsHierarchicalBandGapOn
      (fun j : Fin 5 ↦ fun ω' ↦
        resonantParam fig8M fig8m fig8Kappa
          (phononicPeriodicExt (Nat.zero_lt_succ 4) fig8OmegaRes ((j : ℕ) + 1)) ω') I := by
    simpa only [phononicPeriodicExt_unitCell] using hI
  have hresZ : ∀ i : ℤ, ω ^ 2 ≠ (phononicPeriodicExt (Nat.zero_lt_succ 4) fig8OmegaRes i) ^ 2 := by
    intro i
    obtain ⟨j, hj⟩ := phononicPeriodicExt_mem_range (Nat.zero_lt_succ 4) fig8OmegaRes i
    rw [hj]
    exact hcell_res j
  exact phononic_stop_band_of_isHierarchicalBandGapOn hκ (Nat.zero_lt_succ 4) hper hIZ hmem hresZ

end Papers.arxiv_2401_06689
