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
# Mechanical Examples I: Coupled Masses and Springs

This module formalizes Section 4.1 (`\label{sec:massspring}`, lines 307–353) of Lucas Dunckley and
Bryn Davies, *Hierarchical band gaps in complex periodic systems*, `arXiv:2401.06689v1`
(`hierarchical_ljd.tex`):

- real and complex time-harmonic difference equations
  $u_{i+1} + u_{i-1} - 2 u_i = -(\omega^2 m_i / \kappa) u_i$ (`IsMassSpringSolution`,
  `IsComplexMassSpringSolution`, `\label{eq:springs_1}`), single-site transfer parameter
  $t_i(\omega) = \omega^2 m_i / \kappa - 2$ (`massSpringParam`), equivalence with the canonical
  modulated difference equation for $\kappa \ne 0$ (`isMassSpringSolution_iff_modulated`,
  `isComplexMassSpringSolution_iff_modulated`) and with the first-order transfer-matrix recurrence
  (`isMassSpringSolution_iff_stateVec`, `isComplexMassSpringSolution_iff_stateVec`,
  `\label{eq:springs_2}`);
- single-site stop-band characterization $T(t_i(\omega)) \in \mathcal{T} \iff 4\kappa / m_i <
  \omega^2$ (`massSpring_abs_param_gt_two_iff`, `massSpring_mem_transferSubset_iff`);
- high-frequency threshold $\max_i (4\kappa / m_i) = 4\kappa / \min_i m_i$ (`massSpringThreshold`,
  `massSpringThreshold_eq_div_inf`, `massSpring_exists_argmin_threshold`), the high-frequency
  hierarchical band gap on $(\sqrt{\max_i (4\kappa / m_i)}, \infty)$
  (`massSpring_isHierarchicalBandGapOn_Ioi`), periodic stop-band exclusion of Bloch modes and
  nonzero bounded solutions on $\mathbb{Z}$ (`massSpring_not_exists_blochMode_of_gt_threshold`,
  `massSpring_eq_zero_of_bdd_of_gt_threshold`, `massSpring_eq_zero_complex_of_bdd_of_gt_threshold`),
  and arrangement/repetition invariance (`massSpring_isHierarchicalBandGapOn_reindex`);
- the five-mass benchmark of Figure 2 (`\label{fig:masses_2}`, lines 339–348: `fig2Masses`,
  `fig2Kappa`, `fig2_argmin_eq_three`, `fig2_threshold_eq_six`, `fig2_isHierarchicalBandGapOn`).

## Main declarations

- `Papers.«arxiv-2401.06689».IsMassSpringSolution`,
  `Papers.«arxiv-2401.06689».IsComplexMassSpringSolution`,
  `Papers.«arxiv-2401.06689».massSpringParam`,
  `Papers.«arxiv-2401.06689».isMassSpringSolution_iff_modulated`,
  `Papers.«arxiv-2401.06689».isComplexMassSpringSolution_iff_modulated`,
  `Papers.«arxiv-2401.06689».isMassSpringSolution_iff_stateVec`,
  `Papers.«arxiv-2401.06689».isComplexMassSpringSolution_iff_stateVec`,
  `Papers.«arxiv-2401.06689».massSpring_abs_param_gt_two_iff`,
  `Papers.«arxiv-2401.06689».massSpring_mem_transferSubset_iff`: mass-spring difference equation,
  transfer-matrix system, and single-site band-gap criterion.
- `Papers.«arxiv-2401.06689».massSpringThreshold`,
  `Papers.«arxiv-2401.06689».massSpringThreshold_eq_div_inf`,
  `Papers.«arxiv-2401.06689».massSpring_exists_argmin_threshold`,
  `Papers.«arxiv-2401.06689».massSpring_isHierarchicalBandGapOn_Ioi`,
  `Papers.«arxiv-2401.06689».IsMassSpringBlochMode`,
  `Papers.«arxiv-2401.06689».massSpring_not_exists_blochMode_of_gt_threshold`,
  `Papers.«arxiv-2401.06689».massSpring_eq_zero_of_bdd_of_gt_threshold`,
  `Papers.«arxiv-2401.06689».massSpring_eq_zero_complex_of_bdd_of_gt_threshold`,
  `Papers.«arxiv-2401.06689».massSpring_isHierarchicalBandGapOn_reindex`,
  `Papers.«arxiv-2401.06689».fig2Masses`, `Papers.«arxiv-2401.06689».fig2Kappa`,
  `Papers.«arxiv-2401.06689».fig2_argmin_eq_three`,
  `Papers.«arxiv-2401.06689».fig2_threshold_eq_six`,
  `Papers.«arxiv-2401.06689».fig2_isHierarchicalBandGapOn`: high-frequency mass-spring hierarchical
  band gap, stop-band vanishing, arrangement invariance, and Figure 2 benchmark.

## Source correspondence

- Section 4 (`\label{sec:examples}`), Section 4.1 (`\label{sec:massspring}`), equations
  `\label{eq:springs_1}`, `\label{eq:springs_2}`, (4.3), and Figure 2 (`\label{fig:masses_2}`,
  lines 307–353): `IsMassSpringSolution` through `fig2_isHierarchicalBandGapOn`.
-/

public section

namespace Papers.arxiv_2401_06689

/-! ### 1. Coupled Masses and Springs (Section 4.1) -/

/-- A real displacement sequence $u \colon \mathbb{Z} \to \mathbb{R}$ solves the time-harmonic
mass-spring difference equation with site masses $m \colon \mathbb{Z} \to \mathbb{R}$, spring
stiffness $\kappa \in \mathbb{R}$, and angular frequency $\omega \in \mathbb{R}$ if
$u(i + 1) + u(i - 1) - 2 u(i) = -(\omega^2 m(i) / \kappa) u(i)$ for all $i \in \mathbb{Z}$. -/
def IsMassSpringSolution (m : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, u (i + 1) + u (i - 1) - 2 * u i = -(ω ^ 2 * m i / κ) * u i
lemma isMassSpringSolution_def (m : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℝ) :
    IsMassSpringSolution m κ ω u =
      ∀ i : ℤ, u (i + 1) + u (i - 1) - 2 * u i = -(ω ^ 2 * m i / κ) * u i := by rfl
@[simp, grind =] lemma isMassSpringSolution_iff (m : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℝ) :
    IsMassSpringSolution m κ ω u ↔
      ∀ i : ℤ, u (i + 1) + u (i - 1) - 2 * u i = -(ω ^ 2 * m i / κ) * u i := by rfl

/-- A complex displacement sequence $u \colon \mathbb{Z} \to \mathbb{C}$ solves the time-harmonic
mass-spring difference equation with site masses $m \colon \mathbb{Z} \to \mathbb{R}$, spring
stiffness $\kappa \in \mathbb{R}$, and frequency $\omega \in \mathbb{R}$ if
$u(i + 1) + u(i - 1) - 2 u(i) = -(\omega^2 m(i) / \kappa) u(i)$ for all $i \in \mathbb{Z}$. -/
def IsComplexMassSpringSolution (m : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ i : ℤ, u (i + 1) + u (i - 1) - 2 * u i = -((ω ^ 2 * m i / κ : ℝ) : ℂ) * u i
lemma isComplexMassSpringSolution_def (m : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℂ) :
    IsComplexMassSpringSolution m κ ω u =
      ∀ i : ℤ, u (i + 1) + u (i - 1) - 2 * u i = -((ω ^ 2 * m i / κ : ℝ) : ℂ) * u i := by rfl
@[simp, grind =] lemma isComplexMassSpringSolution_iff (m : ℤ → ℝ) (κ ω : ℝ) (u : ℤ → ℂ) :
    IsComplexMassSpringSolution m κ ω u ↔
      ∀ i : ℤ, u (i + 1) + u (i - 1) - 2 * u i = -((ω ^ 2 * m i / κ : ℝ) : ℂ) * u i := by rfl

/-- Single-site symplectic transfer parameter $t_i(\omega) = \omega^2 m_i / \kappa - 2$ for a mass
$m_i$ coupled by springs of stiffness $\kappa$ at frequency $\omega$. -/
noncomputable def massSpringParam (m_i κ ω : ℝ) : ℝ :=
  ω ^ 2 * m_i / κ - 2
lemma massSpringParam_def (m_i κ ω : ℝ) :
    massSpringParam m_i κ ω = ω ^ 2 * m_i / κ - 2 := by rfl
@[simp, grind =] lemma massSpringParam_apply (m_i κ ω : ℝ) :
    massSpringParam m_i κ ω = ω ^ 2 * m_i / κ - 2 := by rfl

/-- Equivalence between `IsMassSpringSolution m κ ω u` and the canonical modulated difference
equation `IsModulatedDiffSolution (fun _ ↦ -2) (fun i ω ↦ -(ω ^ 2 * m i / κ)) ω u` for nonzero
spring stiffness $\kappa \ne 0$. -/
theorem isMassSpringSolution_iff_modulated (m : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (u : ℤ → ℝ) :
    IsMassSpringSolution m κ ω u ↔
      IsModulatedDiffSolution (fun _ ↦ -2) (fun i ω ↦ -(ω ^ 2 * m i / κ)) ω u := by
  simp only [isMassSpringSolution_iff, isModulatedDiffSolution_iff]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> apply mul_left_cancel₀ hκ <;>
    (have hmul := congrArg (κ * ·) h; field_simp [hκ] at hmul ⊢; linear_combination hmul)

/-- Equivalence between `IsComplexMassSpringSolution m κ ω u` and
`IsComplexModulatedDiffSolution (fun _ ↦ -2) (fun i ω ↦ -(ω ^ 2 * m i / κ)) ω u` for nonzero
spring stiffness $\kappa \ne 0$. -/
theorem isComplexMassSpringSolution_iff_modulated (m : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (u : ℤ → ℂ) :
    IsComplexMassSpringSolution m κ ω u ↔
      IsComplexModulatedDiffSolution (fun _ ↦ -2) (fun i ω ↦ -(ω ^ 2 * m i / κ)) ω u := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  simp only [isComplexMassSpringSolution_iff, isComplexModulatedDiffSolution_iff]
  refine forall_congr' fun i ↦ ?_
  push_cast
  constructor <;> intro h <;> apply mul_left_cancel₀ hκC <;>
    (have hmul := congrArg ((κ : ℂ) * ·) h; field_simp [hκC] at hmul ⊢; linear_combination hmul)

/-- Every real mass-spring solution lifts via $\mathbb{R} \hookrightarrow \mathbb{C}$ to a complex
mass-spring solution. -/
theorem IsMassSpringSolution.toComplex {m : ℤ → ℝ} {κ ω : ℝ} {u : ℤ → ℝ}
    (hu : IsMassSpringSolution m κ ω u) :
    IsComplexMassSpringSolution m κ ω (fun i ↦ (u i : ℂ)) := by
  rw [isComplexMassSpringSolution_iff]; intro i; exact_mod_cast hu i

/-- Real part of any complex solution of the mass-spring difference equation. -/
theorem IsComplexMassSpringSolution.re {m : ℤ → ℝ} {κ ω : ℝ} {u : ℤ → ℂ}
    (hu : IsComplexMassSpringSolution m κ ω u) :
    IsMassSpringSolution m κ ω (fun i ↦ (u i).re) := by
  rw [isMassSpringSolution_iff]; intro i
  have h := congrArg Complex.re (hu i)
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at h
  linarith

/-- Imaginary part of any complex solution of the mass-spring difference equation. -/
theorem IsComplexMassSpringSolution.im {m : ℤ → ℝ} {κ ω : ℝ} {u : ℤ → ℂ}
    (hu : IsComplexMassSpringSolution m κ ω u) :
    IsMassSpringSolution m κ ω (fun i ↦ (u i).im) := by
  rw [isMassSpringSolution_iff]; intro i
  have h := congrArg Complex.im (hu i)
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at h
  linarith

/-- Site transfer parameter of the modulated formulation of a mass-spring chain equals
`massSpringParam (m i) κ ω`. -/
theorem massSpring_siteParam_eq (m : ℤ → ℝ) (κ ω : ℝ) (i : ℤ) :
    siteParam (fun _ ↦ -2) (fun i ω ↦ -(ω ^ 2 * m i / κ)) ω i = massSpringParam (m i) κ ω := by
  simp only [siteParam_apply, massSpringParam_apply]; ring

/-- First-order transfer-matrix reformulation for real mass-spring solutions ($\kappa \ne 0$):
`IsMassSpringSolution m κ ω u` holds if and only if
$(u(i), u(i + 1))^\top = -T(\omega^2 m(i) / \kappa - 2) (u(i - 1), u(i))^\top$ for all
$i \in \mathbb{Z}$. -/
theorem isMassSpringSolution_iff_stateVec (m : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (u : ℤ → ℝ) :
    IsMassSpringSolution m κ ω u ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (-Matrix.symplecticTransfer (massSpringParam (m i) κ ω)).mulVec
            (JacobiOperator.unitStateVec u i) := by
  rw [isMassSpringSolution_iff_modulated m hκ ω u, isModulatedDiffSolution_iff_stateVec]
  simp only [massSpring_siteParam_eq]

/-- First-order transfer-matrix reformulation for complex mass-spring solutions ($\kappa \ne 0$). -/
theorem isComplexMassSpringSolution_iff_stateVec (m : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ)
    (u : ℤ → ℂ) :
    IsComplexMassSpringSolution m κ ω u ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec u (i + 1) =
          (-Matrix.symplecticTransfer (massSpringParam (m i) κ ω : ℂ)).mulVec
            (JacobiOperator.unitStateVec u i) := by
  rw [isComplexMassSpringSolution_iff_modulated m hκ ω u,
    isComplexModulatedDiffSolution_iff_stateVec]
  simp only [massSpring_siteParam_eq]

/-- Single-site scalar band-gap criterion for a positive mass $m_i > 0$ and positive stiffness
$\kappa > 0$: $2 < |\omega^2 m_i / \kappa - 2|$ holds if and only if $4\kappa / m_i < \omega^2$. -/
theorem massSpring_abs_param_gt_two_iff {m_i κ : ℝ} (hm : 0 < m_i) (hκ : 0 < κ) (ω : ℝ) :
    2 < |massSpringParam m_i κ ω| ↔ 4 * κ / m_i < ω ^ 2 := by
  rw [massSpringParam_apply, lt_abs]
  have hnonneg : 0 ≤ ω ^ 2 * m_i / κ := div_nonneg (mul_nonneg (sq_nonneg ω) hm.le) hκ.le
  constructor
  · rintro (hhi | hlo)
    · have h4 : 4 < ω ^ 2 * m_i / κ := by linarith
      rw [lt_div_iff₀ hκ] at h4
      rwa [div_lt_iff₀ hm]
    · linarith
  · intro hω
    left
    rw [div_lt_iff₀ hm] at hω
    have h4 : 4 < ω ^ 2 * m_i / κ := (lt_div_iff₀ hκ).mpr hω
    linarith

/-- Single-site $\mathcal{T}$-membership criterion for a mass-spring chain ($m_i > 0$,
$\kappa > 0$): $T(\omega^2 m_i / \kappa - 2) \in \mathcal{T}$ if and only if
$4\kappa / m_i < \omega^2$. -/
theorem massSpring_mem_transferSubset_iff {m_i κ : ℝ} (hm : 0 < m_i) (hκ : 0 < κ) (ω : ℝ) :
    Matrix.symplecticTransferSL (massSpringParam m_i κ ω) ∈ transferSubset ↔
      4 * κ / m_i < ω ^ 2 := by
  rw [symplecticTransferSL_mem_transferSubset_iff, massSpring_abs_param_gt_two_iff hm hκ]

/-- High-frequency squared-frequency threshold $\max_{i \in \mathrm{Fin}\,n} (4\kappa / m_i)$ for a
nonempty unit cell ($0 < n$) of masses $m \colon \mathrm{Fin}\,n \to \mathbb{R}$ and spring
stiffness $\kappa \in \mathbb{R}$. -/
noncomputable def massSpringThreshold {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (κ : ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    (fun i ↦ 4 * κ / m i)
lemma massSpringThreshold_def {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (κ : ℝ) :
    massSpringThreshold hn m κ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ 4 * κ / m i) := by rfl

/-- Every site cutoff $4\kappa / m_i$ is bounded above by `massSpringThreshold hn m κ`. -/
theorem massSpring_div_le_threshold {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (κ : ℝ) (i : Fin n) :
    4 * κ / m i ≤ massSpringThreshold hn m κ :=
  Finset.le_sup' (fun j ↦ 4 * κ / m j) (Finset.mem_univ i)

/-- Strict upper bounds on `massSpringThreshold hn m κ` hold if and only if they hold at every
site. -/
theorem massSpringThreshold_lt_iff {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (κ c : ℝ) :
    massSpringThreshold hn m κ < c ↔ ∀ i : Fin n, 4 * κ / m i < c := by
  rw [massSpringThreshold_def, Finset.sup'_lt_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Positivity of `massSpringThreshold hn m κ` when $0 < \kappa$ and $0 < m_i$ for all $i$. -/
theorem massSpringThreshold_pos {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} {κ : ℝ}
    (hm : ∀ i, 0 < m i) (hκ : 0 < κ) :
    0 < massSpringThreshold hn m κ :=
  (div_pos (by positivity) (hm ⟨0, hn⟩)).trans_le (massSpring_div_le_threshold hn m κ ⟨0, hn⟩)

/-- For $0 < \kappa$ and strictly positive masses $m_i > 0$, the high-frequency threshold
$\max_i (4\kappa / m_i)$ equals $4\kappa / \min_i m_i$. -/
theorem massSpringThreshold_eq_div_inf {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} {κ : ℝ}
    (hm : ∀ i, 0 < m i) (hκ : 0 < κ) :
    massSpringThreshold hn m κ =
      4 * κ / Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) m := by
  let h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' h_ne m
  have hmin_pos : 0 < Finset.univ.inf' h_ne m := hi₀ ▸ hm i₀
  apply le_antisymm
  · rw [massSpringThreshold_def]
    refine Finset.sup'_le h_ne _ fun i _ ↦ ?_
    exact div_le_div_of_nonneg_left (by positivity) hmin_pos (Finset.inf'_le m (Finset.mem_univ i))
  · rw [hi₀]
    exact massSpring_div_le_threshold hn m κ i₀

/-- Existence of a lightest-mass site $N \in \mathrm{Fin}\,n$ attaining both $\min_i m_i$ and the
high-frequency threshold $4\kappa / m_N$. -/
theorem massSpring_exists_argmin_threshold {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} {κ : ℝ}
    (hm : ∀ i, 0 < m i) (hκ : 0 < κ) :
    ∃ N : Fin n, (∀ i : Fin n, m N ≤ m i) ∧ massSpringThreshold hn m κ = 4 * κ / m N := by
  let h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  obtain ⟨N, -, hN⟩ := Finset.exists_mem_eq_inf' h_ne m
  refine ⟨N, fun i ↦ hN ▸ Finset.inf'_le m (Finset.mem_univ i), ?_⟩
  rw [massSpringThreshold_eq_div_inf hn hm hκ, hN]

private lemma massSpring_sq_gt_of_gt_sqrt {a ω : ℝ} (ha : 0 ≤ a) (hω : Real.sqrt a < ω) :
    a < ω ^ 2 := by
  have hsqrt_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsq : (Real.sqrt a) ^ 2 < ω ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hsqrt_nn, abs_of_pos (hsqrt_nn.trans_lt hω)]; exact hω)
  rwa [Real.sq_sqrt ha] at hsq

/-- **High-frequency hierarchical band gap for coupled masses and springs**: when $0 < n$,
$0 < \kappa$, and $0 < m_i$ for all $i \in \mathrm{Fin}\,n$, the open ray
$(\sqrt{\max_i (4\kappa / m_i)}, \infty)$ is a hierarchical band gap for the unit-cell transfer
parameters $\omega \mapsto \omega^2 m_i / \kappa - 2$. -/
theorem massSpring_isHierarchicalBandGapOn_Ioi {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} {κ : ℝ}
    (hm : ∀ i, 0 < m i) (hκ : 0 < κ) :
    IsHierarchicalBandGapOn (fun i ω ↦ massSpringParam (m i) κ ω)
      (Set.Ioi (Real.sqrt (massSpringThreshold hn m κ))) := by
  refine isHierarchicalBandGapOn_of_forall_abs_gt_two hn isOpen_Ioi Set.nonempty_Ioi
    fun ω hω i ↦ ?_
  have hsq : massSpringThreshold hn m κ < ω ^ 2 :=
    massSpring_sq_gt_of_gt_sqrt (massSpringThreshold_pos hn hm hκ).le hω
  exact (massSpring_abs_param_gt_two_iff (hm i) hκ ω).mpr
    ((massSpring_div_le_threshold hn m κ i).trans_lt hsq)

/-- A sequence $u \colon \mathbb{Z} \to \mathbb{C}$ is a *Floquet–Bloch mode* of an $n$-periodic
mass-spring chain at frequency $\omega$ and quasimomentum $k \in \mathbb{R}$ if $u$ is a nonzero
complex mass-spring solution satisfying $u(i + n) = e^{\mathrm{i} n k} u(i)$ for all
$i \in \mathbb{Z}$. -/
def IsMassSpringBlochMode (M : ℤ → ℝ) (κ ω : ℝ) (n : ℕ) (k : ℝ) (u : ℤ → ℂ) : Prop :=
  IsComplexMassSpringSolution M κ ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
    ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i
lemma isMassSpringBlochMode_def (M : ℤ → ℝ) (κ ω : ℝ) (n : ℕ) (k : ℝ) (u : ℤ → ℂ) :
    IsMassSpringBlochMode M κ ω n k u =
      (IsComplexMassSpringSolution M κ ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
        ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i) := by rfl
@[simp, grind =] lemma isMassSpringBlochMode_iff (M : ℤ → ℝ) (κ ω : ℝ) (n : ℕ) (k : ℝ)
    (u : ℤ → ℂ) :
    IsMassSpringBlochMode M κ ω n k u ↔
      IsComplexMassSpringSolution M κ ω u ∧ (∃ i : ℤ, u i ≠ 0) ∧
        ∀ i : ℤ, u (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * u i := by rfl

/-- Equivalence between `IsMassSpringBlochMode` and `IsModulatedBlochMode` ($\kappa \ne 0$). -/
theorem isMassSpringBlochMode_iff_modulated (M : ℤ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (ω : ℝ) (n : ℕ)
    (k : ℝ) (u : ℤ → ℂ) :
    IsMassSpringBlochMode M κ ω n k u ↔
      IsModulatedBlochMode (fun _ ↦ -2) (fun i ω ↦ -(ω ^ 2 * M i / κ)) ω n k u := by
  rw [isMassSpringBlochMode_iff, isModulatedBlochMode_iff,
    isComplexMassSpringSolution_iff_modulated M hκ ω u]

private lemma massSpring_periodic_bandGapOn {n : ℕ} (hn : 0 < n) {M : ℤ → ℝ} {m : Fin n → ℝ}
    {κ : ℝ} (hcell : ∀ i : Fin n, M ((i : ℕ) + 1) = m i) (hm : ∀ i, 0 < m i) (hκ : 0 < κ) :
    IsHierarchicalBandGapOn
      (fun j : Fin n ↦ fun ω ↦
        siteParam (fun _ ↦ -2) (fun i ω ↦ -(ω ^ 2 * M i / κ)) ω ((j : ℕ) + 1))
      (Set.Ioi (Real.sqrt (massSpringThreshold hn m κ))) := by
  have hsite :
      (fun j : Fin n ↦ fun ω ↦
        siteParam (fun _ ↦ -2) (fun i ω ↦ -(ω ^ 2 * M i / κ)) ω ((j : ℕ) + 1)) =
        fun j ω ↦ massSpringParam (m j) κ ω := by
    ext j ω; rw [massSpring_siteParam_eq, hcell j]
  rw [hsite]
  exact massSpring_isHierarchicalBandGapOn_Ioi hn hm hκ

private lemma massSpring_periodic_mod {n : ℕ} {M : ℤ → ℝ} (hM : Function.Periodic M (n : ℤ))
    (κ ω : ℝ) :
    Function.Periodic (fun i ↦ -(ω ^ 2 * M i / κ)) (n : ℤ) := fun i ↦ by
  dsimp only; rw [hM i]

/-- **High-frequency Bloch stop-band exclusion for periodic mass-spring chains**: for any
$n$-periodic mass sequence $M \colon \mathbb{Z} \to \mathbb{R}$ ($0 < n$) with unit-cell masses
$M(i + 1) = m_i > 0$ and stiffness $\kappa > 0$, no Floquet–Bloch mode exists at any real
quasimomentum $k \in \mathbb{R}$ whenever $\omega > \sqrt{\max_i (4\kappa / m_i)}$. -/
theorem massSpring_not_exists_blochMode_of_gt_threshold {n : ℕ} (hn : 0 < n) {M : ℤ → ℝ}
    {m : Fin n → ℝ} {κ ω : ℝ} (hM : Function.Periodic M (n : ℤ))
    (hcell : ∀ i : Fin n, M ((i : ℕ) + 1) = m i) (hm : ∀ i, 0 < m i) (hκ : 0 < κ)
    (hω : Real.sqrt (massSpringThreshold hn m κ) < ω) :
    ¬∃ k : ℝ, ∃ u : ℤ → ℂ, IsMassSpringBlochMode M κ ω n k u := by
  rintro ⟨k, u, hu⟩
  exact (massSpring_periodic_bandGapOn hn hcell hm hκ).not_exists_isModulatedBlochMode hn hω
    (fun _ ↦ rfl) (massSpring_periodic_mod hM κ ω) k
    ⟨u, (isMassSpringBlochMode_iff_modulated M hκ.ne' ω n k u).mp hu⟩

/-- **High-frequency vanishing of bounded real solutions for periodic mass-spring chains**: for any
$n$-periodic mass sequence $M \colon \mathbb{Z} \to \mathbb{R}$ ($0 < n$) with unit-cell masses
$M(i + 1) = m_i > 0$ and $\kappa > 0$, at every frequency $\omega > \sqrt{\max_i (4\kappa / m_i)}$
every bounded real solution $u \colon \mathbb{Z} \to \mathbb{R}$ vanishes identically. -/
theorem massSpring_eq_zero_of_bdd_of_gt_threshold {n : ℕ} (hn : 0 < n) {M : ℤ → ℝ}
    {m : Fin n → ℝ} {κ ω : ℝ} (hM : Function.Periodic M (n : ℤ))
    (hcell : ∀ i : Fin n, M ((i : ℕ) + 1) = m i) (hm : ∀ i, 0 < m i) (hκ : 0 < κ)
    (hω : Real.sqrt (massSpringThreshold hn m κ) < ω) {u : ℤ → ℝ}
    (hu : IsMassSpringSolution M κ ω u) (hbdd : Bornology.IsBounded (Set.range u)) (i : ℤ) :
    u i = 0 :=
  (massSpring_periodic_bandGapOn hn hcell hm hκ).eq_zero_of_isModulatedDiffSolution_of_bdd hω
    (fun _ ↦ rfl) (massSpring_periodic_mod hM κ ω)
    ((isMassSpringSolution_iff_modulated M hκ.ne' ω u).mp hu) hbdd i

/-- **High-frequency vanishing of bounded complex solutions for periodic mass-spring chains**: for
any $n$-periodic mass sequence $M \colon \mathbb{Z} \to \mathbb{R}$ ($0 < n$) with unit-cell masses
$M(i + 1) = m_i > 0$ and $\kappa > 0$, at every frequency $\omega > \sqrt{\max_i (4\kappa / m_i)}$
every bounded complex solution $u \colon \mathbb{Z} \to \mathbb{C}$ vanishes identically. -/
theorem massSpring_eq_zero_complex_of_bdd_of_gt_threshold {n : ℕ} (hn : 0 < n) {M : ℤ → ℝ}
    {m : Fin n → ℝ} {κ ω : ℝ} (hM : Function.Periodic M (n : ℤ))
    (hcell : ∀ i : Fin n, M ((i : ℕ) + 1) = m i) (hm : ∀ i, 0 < m i) (hκ : 0 < κ)
    (hω : Real.sqrt (massSpringThreshold hn m κ) < ω) {u : ℤ → ℂ}
    (hu : IsComplexMassSpringSolution M κ ω u) (hbdd : Bornology.IsBounded (Set.range u))
    (i : ℤ) :
    u i = 0 :=
  (massSpring_periodic_bandGapOn hn hcell hm hκ).eq_zero_of_isComplexModulatedDiffSolution_of_bdd hω
    (fun _ ↦ rfl) (massSpring_periodic_mod hM κ ω)
    ((isComplexMassSpringSolution_iff_modulated M hκ.ne' ω u).mp hu) hbdd i

/-- **Arrangement and repetition invariance for mass-spring chains**: any nonempty unit-cell
rearrangement or repetition $\sigma \colon \mathrm{Fin}\,L \to \mathrm{Fin}\,n$ ($0 < L$, $0 < n$)
of positive masses $m_i > 0$ with stiffness $\kappa > 0$ inherits the high-frequency hierarchical
band gap $(\sqrt{\max_i (4\kappa / m_i)}, \infty)$. -/
theorem massSpring_isHierarchicalBandGapOn_reindex {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (σ : Fin L → Fin n) {m : Fin n → ℝ} {κ : ℝ} (hm : ∀ i, 0 < m i) (hκ : 0 < κ) :
    IsHierarchicalBandGapOn (fun j ω ↦ massSpringParam (m (σ j)) κ ω)
      (Set.Ioi (Real.sqrt (massSpringThreshold hn m κ))) :=
  (massSpring_isHierarchicalBandGapOn_Ioi hn hm hκ).reindex hL σ

/-! #### Five-Mass Benchmark (Section 4.1, Figure 2) -/

/-- Five-element unit-cell mass tuple $(3/5, 1, 4/5, 1/2, 1)$ for the benchmark mass-spring
chain. -/
noncomputable def fig2Masses : Fin 5 → ℝ :=
  ![3 / 5, 1, 4 / 5, 1 / 2, 1]
lemma fig2Masses_def : fig2Masses = ![3 / 5, 1, 4 / 5, 1 / 2, 1] := by rfl
@[simp, grind =] lemma fig2Masses_zero : fig2Masses 0 = 3 / 5 := by rfl
@[simp, grind =] lemma fig2Masses_one : fig2Masses 1 = 1 := by rfl
@[simp, grind =] lemma fig2Masses_two : fig2Masses 2 = 4 / 5 := by rfl
@[simp, grind =] lemma fig2Masses_three : fig2Masses 3 = 1 / 2 := by rfl
@[simp, grind =] lemma fig2Masses_four : fig2Masses 4 = 1 := by rfl

/-- All five masses in `fig2Masses` are strictly positive. -/
theorem fig2Masses_pos : ∀ i : Fin 5, 0 < fig2Masses i := by
  intro i; fin_cases i <;> simp

/-- Spring stiffness $\kappa = 3 / 4$ for the five-mass benchmark chain. -/
noncomputable def fig2Kappa : ℝ :=
  3 / 4
lemma fig2Kappa_def : fig2Kappa = 3 / 4 := by rfl

/-- Strict positivity of `fig2Kappa`. -/
theorem fig2Kappa_pos : 0 < fig2Kappa := by
  rw [fig2Kappa_def]; norm_num

/-- Index `3 : Fin 5` (fourth site in $1$-indexed notation, $m_4 = 1/2$) minimizes `fig2Masses` and
attains $4 \kappa / m_4 = 6$. -/
theorem fig2_argmin_eq_three :
    (∀ i : Fin 5, fig2Masses 3 ≤ fig2Masses i) ∧ 4 * fig2Kappa / fig2Masses 3 = 6 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fig2Masses_zero,
      fig2Masses_one, fig2Masses_two, fig2Masses_three, fig2Masses_four] <;> norm_num
  · rw [fig2Kappa_def, fig2Masses_three]; norm_num

/-- The high-frequency squared-frequency threshold of the five-mass benchmark equals $6$. -/
theorem fig2_threshold_eq_six :
    massSpringThreshold (by decide) fig2Masses fig2Kappa = 6 := by
  apply le_antisymm
  · rw [massSpringThreshold_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fig2Masses_zero,
      fig2Masses_one, fig2Masses_two, fig2Masses_three, fig2Masses_four, fig2Kappa_def] <;> norm_num
  · calc (6 : ℝ) = 4 * fig2Kappa / fig2Masses 3 := fig2_argmin_eq_three.2.symm
      _ ≤ massSpringThreshold (by decide) fig2Masses fig2Kappa :=
        massSpring_div_le_threshold (by decide) fig2Masses fig2Kappa 3

/-- The five-mass benchmark chain exhibits a hierarchical band gap on $(\sqrt{6}, \infty)$. -/
theorem fig2_isHierarchicalBandGapOn :
    IsHierarchicalBandGapOn (fun i ω ↦ massSpringParam (fig2Masses i) fig2Kappa ω)
      (Set.Ioi (Real.sqrt 6)) := by
  rw [← fig2_threshold_eq_six]
  exact massSpring_isHierarchicalBandGapOn_Ioi (by decide) fig2Masses_pos fig2Kappa_pos

end Papers.arxiv_2401_06689
