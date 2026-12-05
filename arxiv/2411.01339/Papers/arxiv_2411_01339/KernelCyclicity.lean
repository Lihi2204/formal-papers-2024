module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Viet Hai, Waleed Noor, Osmar Reis
   Severiano, "Cyclicity of composition operators on the Paley-Wiener spaces", arXiv:2411.01339,
   https://arxiv.org/abs/2411.01339v1, DOI: https://doi.org/10.5802/crmath.765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CarlemanCompleteness
public import PaperLib.Analysis.Fourier.PaleyWienerZeros
public import PaperLib.Dynamics.LinearDynamics.Cyclicity
public import Papers.arxiv_2411_01339.AdjointFormula

/-!
# Cyclicity of Reproducing Kernels for Translation Composition Operators

This module formalizes the cyclicity dichotomy for the Paley–Wiener reproducing kernels
$(k_w)_{w \in \mathbb{C}}$ in $B^2_\sigma$ (`MeasureTheory.PaleyWienerSpace σ`, $\sigma > 0$) under
the translation composition operator $C_\phi$ with symbol $\phi(z) = z + b$ ($b \in \mathbb{C}$),
proved under standard Lean axioms.

## Main declarations

- Fourier multiplier and reproducing-kernel spectral bridge at $a = 1$:
  `fourierCompOp_one_eq_expMulCLM`, `fourierCompOpAdjoint_one_eq_expMulCLM`,
  `paleyWienerFourier_reproducingKernel_eq_smul_expIccLp`,
  `isCyclicVector_compOp_one_iff_expMulCLM`,
  `isCyclicVector_compOp_one_reproducingKernel_iff_expMulCLM`,
  `isCyclicVector_expMulCLM_expIccLp_iff_dense_span`, and
  `isCyclicVector_compOp_one_reproducingKernel_iff_dense_span`.
- Positive kernel-cyclicity regimes:
  `isCyclicVector_compOp_one_reproducingKernel_of_im_ne_zero` ($b \in \mathbb{C} \setminus
  \mathbb{R}$, via the Paley–Wiener Blaschke zero condition),
  `isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_lt` ($b \in \mathbb{R}$,
  $0 < |b| < \pi / \sigma$, via Carleman's exponential completeness theorem), combined forms
  `thm_cyclic_vector_part1` and `thm_cyclic_vector_part1'`, and operator cyclicity corollary
  `isCyclic_compOp_one_of_im_ne_zero_or_norm_lt`.
- Critical Nyquist non-cyclicity of reproducing kernels for real shifts ($b \in \mathbb{R}$,
  $|b| = \pi / \sigma$):
  `not_isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_eq`,
  `thm_cyclic_vector_part2_repaired`, and `thm_cyclic_vector_part2_repaired'`.
- Concrete counterexample and regime witnesses on $B^2_\pi$:
  `isCyclicVector_compOp_one_I_reproducingKernel_pi`,
  `errata_thm_cyclic_vector_part2_counterexample`, and
  `reproducingKernel_pi_cyclicity_dichotomy_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.01339v1`), Section 3:
- Theorem 3.4 (`\label{cyclic vector}`, `main.tex:525–540`):
  - Non-real shift $b \in \mathbb{C} \setminus \mathbb{R}$ (`main.tex:531–535`):
    `isCyclicVector_compOp_one_reproducingKernel_of_im_ne_zero`.
  - Spectral reduction to completeness of $(e^{i b n t})_{n \ge 0}$ in $L^2[-\sigma, \sigma]$
    (`main.tex:535–537`): `paleyWienerFourier_reproducingKernel_eq_smul_expIccLp`,
    `isCyclicVector_compOp_one_reproducingKernel_iff_expMulCLM`,
    `isCyclicVector_expMulCLM_expIccLp_iff_dense_span`,
    `isCyclicVector_compOp_one_reproducingKernel_iff_dense_span`.
  - Real sub-Nyquist shift $0 < |b| < \pi / \sigma$ (`main.tex:537–539`):
    `isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_lt`,
    `thm_cyclic_vector_part1`, `thm_cyclic_vector_part1'`.
  - Real critical Nyquist shift $|b| = \pi / \sigma$ (`main.tex:528, 539–540`):
    `not_isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_eq`,
    `thm_cyclic_vector_part2_repaired`, `thm_cyclic_vector_part2_repaired'`.

## Formalization Notes

In `arXiv:2411.01339v1`, Theorem 3.4(2) (`main.tex:528`) writes "never cyclic for $C_\phi$ when
$|b| = \pi / \sigma$" without repeating the case hypothesis $b \in \mathbb{R}$ introduced in the
proof (`main.tex:535`: "So now let $b \in \mathbb{R}$"). For non-real shifts with
$|b| = \pi / \sigma$ (for instance $\sigma = \pi$ and $b = i$, where $|b| = 1 = \pi / \pi$),
Theorem 3.4(1) applies and every reproducing kernel $k_w$ is a cyclic vector for $C_\phi$; this is
certified by `errata_thm_cyclic_vector_part2_counterexample` (see `README.md#formalization-notes`,
Item 1).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01339

open ContinuousLinearMap Filter MeasureTheory Metric Real Set
open scoped ContinuousLinearMap ENNReal InnerProductSpace Topology

/-! ### 1. Fourier Multiplier and Reproducing-Kernel Bridge at `a = 1` -/

/-- At dilation $a = 1$, the Fourier-side weighted composition operator $\widehat{C}_{z+b}$ on
$L^2[-\sigma, \sigma]$ is identical to the exponential multiplication operator
`MeasureTheory.Lp.expMulCLM σ b`. -/
@[simp, grind =]
theorem fourierCompOp_one_eq_expMulCLM {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ) :
    fourierCompOp hσ one_ne_zero (by norm_num) b = MeasureTheory.Lp.expMulCLM σ b := by
  ext1 F
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_fourierCompOp_one hσ b F, MeasureTheory.Lp.coeFn_expMulCLM σ b F]
    with t h1 h2
  rw [h1, h2]

/-- At dilation $a = 1$, the explicit Fourier-side adjoint operator $\widehat{C}_{z+b}^*$ on
$L^2[-\sigma, \sigma]$ equals `MeasureTheory.Lp.expMulCLM σ (-star b)`. -/
@[simp, grind =]
theorem fourierCompOpAdjoint_one_eq_expMulCLM {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ) :
    fourierCompOpAdjoint hσ one_ne_zero (by norm_num) b =
      MeasureTheory.Lp.expMulCLM σ (-star b) := by
  rw [← adjoint_fourierCompOp hσ one_ne_zero (by norm_num) b, fourierCompOp_one_eq_expMulCLM,
    MeasureTheory.Lp.adjoint_expMulCLM]

/-- Unitary Fourier transform of the Paley–Wiener reproducing kernel $k_w \in B^2_\sigma$:
$\mathfrak{F}(k_w) = (2\pi)^{-1/2} E_{-\overline{w}}$ in $L^2[-\sigma, \sigma]$. -/
@[simp, grind =]
theorem paleyWienerFourier_reproducingKernel_eq_smul_expIccLp {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ) :
    PaleyWienerSpace.paleyWienerFourier hσ (PaleyWienerSpace.reproducingKernel hσ w) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ • MeasureTheory.Lp.expIccLp σ (-star w) := by
  apply Lp.ext_iff.mpr
  filter_upwards [PaleyWienerSpace.coeFn_paleyWienerFourier_reproducingKernel hσ w,
    Lp.coeFn_smul (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹)
      (MeasureTheory.Lp.expIccLp σ (-star w)),
    MeasureTheory.Lp.coeFn_expIccLp σ (-star w)] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  congr 2
  ring

private lemma isCyclicVector_smul_right_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {c : ℂ} (hc : c ≠ 0) (x : X) :
    Dynamics.IsCyclicVector T (c • x) ↔ Dynamics.IsCyclicVector T x := by
  have hspan : Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) (c • x)) =
      Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) x) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨n, rfl⟩
      dsimp only
      rw [(T ^ n).map_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨n, rfl⟩)
    · rintro _ ⟨n, rfl⟩
      dsimp only
      have heq : (T ^ n) x = c⁻¹ • (T ^ n) (c • x) := by
        rw [(T ^ n).map_smul, inv_smul_smul₀ hc]
      rw [heq]
      exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨n, rfl⟩)
  rw [Dynamics.isCyclicVector_iff, Dynamics.isCyclicVector_iff, hspan]

private lemma dense_image_continuousLinearEquiv_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ X] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (s : Set X) :
    Dense (e '' s) ↔ Dense s := by
  constructor
  · intro hd
    have hd' := e.symm.surjective.denseRange.dense_image e.symm.continuous hd
    rwa [← Set.image_comp, show (⇑e.symm ∘ ⇑e) = id by ext x; simp, Set.image_id] at hd'
  · exact e.surjective.denseRange.dense_image e.continuous

/-- Unitary Fourier intertwining reduces cyclicity of $f \in B^2_\sigma$ for $C_{z+b}$ to cyclicity
of $\mathfrak{F} f \in L^2[-\sigma, \sigma]$ for the multiplication operator
`MeasureTheory.Lp.expMulCLM σ b`. -/
theorem isCyclicVector_compOp_one_iff_expMulCLM {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ)
    (f : PaleyWienerSpace σ) :
    Dynamics.IsCyclicVector (compOp hσ one_ne_zero (by norm_num) b) f ↔
      Dynamics.IsCyclicVector (MeasureTheory.Lp.expMulCLM σ b)
        (PaleyWienerSpace.paleyWienerFourier hσ f) := by
  refine Dynamics.isCyclicVector_map_linearIsometryEquiv_iff
    (e := PaleyWienerSpace.paleyWienerFourier hσ) (fun g ↦ ?_)
  rw [paleyWienerFourier_compOp_apply, fourierCompOp_one_eq_expMulCLM]

/-- Since $\mathfrak{F}(k_w) = (2\pi)^{-1/2} E_{-\overline{w}}$ with $(2\pi)^{-1/2} \ne 0$, the
reproducing kernel $k_w \in B^2_\sigma$ is cyclic for $C_{z+b}$ if and only if the exponential
$E_{-\overline{w}} \in L^2[-\sigma, \sigma]$ is cyclic for `MeasureTheory.Lp.expMulCLM σ b`. -/
theorem isCyclicVector_compOp_one_reproducingKernel_iff_expMulCLM {σ : ℝ} (hσ : 0 ≤ σ)
    (b w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ one_ne_zero (by norm_num) b)
        (PaleyWienerSpace.reproducingKernel hσ w) ↔
      Dynamics.IsCyclicVector (MeasureTheory.Lp.expMulCLM σ b)
        (MeasureTheory.Lp.expIccLp σ (-star w)) := by
  have hc : (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [isCyclicVector_compOp_one_iff_expMulCLM,
    paleyWienerFourier_reproducingKernel_eq_smul_expIccLp, isCyclicVector_smul_right_iff hc]

/-- Because multiplication by $e^{i c t}$ (`MeasureTheory.Lp.expMulCLE σ c`) is a continuous linear
automorphism of $L^2[-\sigma, \sigma]$ mapping $E_{n b}$ to $E_{n b + c} = M_{e^{i b t}}^n E_c$,
cyclicity of $E_c$ for $M_{e^{i b t}}$ is equivalent to completeness of
$(E_{n b})_{n \in \mathbb{N}}$ in $L^2[-\sigma, \sigma]$, independent of the frequency shift
$c \in \mathbb{C}$. -/
theorem isCyclicVector_expMulCLM_expIccLp_iff_dense_span (σ : ℝ) (b c : ℂ) :
    Dynamics.IsCyclicVector (MeasureTheory.Lp.expMulCLM σ b) (MeasureTheory.Lp.expIccLp σ c) ↔
      Dense (Submodule.span ℂ
        (Set.range fun n : ℕ ↦ MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b)) :
        Set (Lp ℂ 2 (volume.restrict (Icc (-σ) σ)))) := by
  rw [Dynamics.isCyclicVector_iff]
  let e := MeasureTheory.Lp.expMulCLE σ c
  have himg : (Submodule.span ℂ
      (Set.range fun n : ℕ ↦
        ((MeasureTheory.Lp.expMulCLM σ b) ^ n) (MeasureTheory.Lp.expIccLp σ c)) :
      Set (Lp ℂ 2 (volume.restrict (Icc (-σ) σ)))) =
      e '' (Submodule.span ℂ
        (Set.range fun n : ℕ ↦ MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b)) :
        Set (Lp ℂ 2 (volume.restrict (Icc (-σ) σ)))) := by
    have hmap : Submodule.span ℂ
        (Set.range fun n : ℕ ↦
          ((MeasureTheory.Lp.expMulCLM σ b) ^ n) (MeasureTheory.Lp.expIccLp σ c)) =
        (Submodule.span ℂ
          (Set.range fun n : ℕ ↦ MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b))).map
          e.toLinearEquiv.toLinearMap := by
      rw [LinearMap.map_span]
      congr 1
      ext F
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun n ↦ ?_
      have hpow : ((MeasureTheory.Lp.expMulCLM σ b) ^ n) (MeasureTheory.Lp.expIccLp σ c) =
          e (MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b)) := by
        dsimp only [e]
        rw [MeasureTheory.Lp.expMulCLM_pow, MeasureTheory.Lp.expMulCLM_expIccLp,
          MeasureTheory.Lp.coe_expMulCLE, MeasureTheory.Lp.expMulCLM_expIccLp, add_comm]
      rw [hpow]
      rfl
    rw [hmap, Submodule.map_coe]
    rfl
  rw [himg, dense_image_continuousLinearEquiv_iff]

/-- Spectral completeness characterization of reproducing-kernel cyclicity: for $0 \le \sigma$ and
$b, w \in \mathbb{C}$, the reproducing kernel $k_w \in B^2_\sigma$ is cyclic for $C_{z+b}$ if and
only if the unilateral exponential family $(E_{n b})_{n \in \mathbb{N}}$ has dense span in
$L^2[-\sigma, \sigma]$ (in particular, independent of $w \in \mathbb{C}$). -/
theorem isCyclicVector_compOp_one_reproducingKernel_iff_dense_span {σ : ℝ} (hσ : 0 ≤ σ)
    (b w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ one_ne_zero (by norm_num) b)
        (PaleyWienerSpace.reproducingKernel hσ w) ↔
      Dense (Submodule.span ℂ
        (Set.range fun n : ℕ ↦ MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b)) :
        Set (Lp ℂ 2 (volume.restrict (Icc (-σ) σ)))) := by
  rw [isCyclicVector_compOp_one_reproducingKernel_iff_expMulCLM,
    isCyclicVector_expMulCLM_expIccLp_iff_dense_span]

/-! ### 2. Cyclicity Dichotomy for Reproducing Kernels -/

/-- For $\sigma > 0$ and $b \in \mathbb{C} \setminus \mathbb{R}$ ($\mathrm{Im}(b) \ne 0$), every
reproducing kernel $k_w \in B^2_\sigma$ ($w \in \mathbb{C}$) is a cyclic vector for $C_{z+b}$,
because any function orthogonal to $(C_{z+b}^n k_w)_{n \ge 0} = (k_{w - n\overline{b}})_{n \ge 0}$
vanishes along the non-real ray $w_n = w - n\overline{b}$, violating the Paley–Wiener Blaschke zero
condition. -/
theorem isCyclicVector_compOp_one_reproducingKernel_of_im_ne_zero {σ : ℝ} (hσ : 0 < σ)
    {b : ℂ} (hb : b.im ≠ 0) (w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
      (PaleyWienerSpace.reproducingKernel hσ.le w) := by
  rw [Dynamics.isCyclicVector_iff_forall_inner_left_eq_zero]
  intro f hf
  have hc_im : (-star b).im ≠ 0 := by simpa using hb
  refine PaleyWienerSpace.eq_zero_of_zeros_arithProg_im_ne_zero hσ.le (w₀ := w) hc_im fun n ↦ ?_
  have horth := hf n
  rw [compOp_pow_reproducingKernel_one, PaleyWienerSpace.inner_reproducingKernel_right,
    star_eq_zero] at horth
  simpa [sub_eq_add_neg, mul_neg] using horth

/-- For $\sigma > 0$ and $b \in \mathbb{R}$ ($\mathrm{Im}(b) = 0$) with $0 < |b| < \pi / \sigma$,
every reproducing kernel $k_w \in B^2_\sigma$ ($w \in \mathbb{C}$) is a cyclic vector for
$C_{z+b}$, proved via Carleman's exponential completeness theorem in $L^2[-\sigma, \sigma]$. -/
theorem isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_lt {σ : ℝ}
    (hσ : 0 < σ) {b : ℂ} (hb_im : b.im = 0) (hb0 : 0 < ‖b‖) (hb_lt : ‖b‖ < Real.pi / σ)
    (w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
      (PaleyWienerSpace.reproducingKernel hσ.le w) := by
  rw [isCyclicVector_compOp_one_reproducingKernel_iff_dense_span]
  let r : ℝ := b.re
  have hr : b = (r : ℂ) := by apply Complex.ext <;> simp [r, hb_im]
  rw [hr] at hb0 hb_lt ⊢
  rw [Complex.norm_real, Real.norm_eq_abs] at hb0 hb_lt
  have hr0 : r ≠ 0 := abs_pos.mp hb0
  refine (MeasureTheory.Lp.dense_span_expIccLp_nat_mul hσ hr0 hb_lt).mono (Submodule.span_mono ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨n, congrArg (MeasureTheory.Lp.expIccLp σ) (by push_cast; rfl)⟩

/-- For $\sigma > 0$ and $\phi(z) = z + b$, if either $\mathrm{Im}(b) \ne 0$ or
$\mathrm{Im}(b) = 0$ with $0 < \|b\| < \pi / \sigma$, then every reproducing kernel
$k_w \in B^2_\sigma$ ($w \in \mathbb{C}$) is a cyclic vector for $C_\phi$. -/
theorem thm_cyclic_vector_part1 {σ : ℝ} (hσ : 0 < σ) {b : ℂ}
    (hb : b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ < Real.pi / σ)) (w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
      (PaleyWienerSpace.reproducingKernel hσ.le w) := by
  rcases hb with hne | ⟨him, hb0, hblt⟩
  · exact isCyclicVector_compOp_one_reproducingKernel_of_im_ne_zero hσ hne w
  · exact isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_lt hσ him hb0 hblt w

/-- Set-membership formulation of positive reproducing-kernel cyclicity: if either
$b \in \mathbb{C} \setminus \mathbb{R}$ or $b = r \in \mathbb{R}$ with $0 < |r| < \pi / \sigma$,
then every reproducing kernel $k_w \in B^2_\sigma$ ($w \in \mathbb{C}$) is cyclic for $C_{z+b}$. -/
theorem thm_cyclic_vector_part1' {σ : ℝ} (hσ : 0 < σ) {b : ℂ}
    (hb : b ∉ Set.range Complex.ofReal ∨
      ∃ r : ℝ, b = r ∧ 0 < |r| ∧ |r| < Real.pi / σ) (w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
      (PaleyWienerSpace.reproducingKernel hσ.le w) := by
  refine thm_cyclic_vector_part1 hσ ?_ w
  rcases hb with hnot | ⟨r, rfl, hr0, hrlt⟩
  · refine Or.inl fun him ↦ hnot ⟨b.re, ?_⟩
    apply Complex.ext <;> simp [him]
  · refine Or.inr ⟨Complex.ofReal_im r, ?_, ?_⟩
    · simpa [Complex.norm_real] using hr0
    · simpa [Complex.norm_real] using hrlt

/-- Operator-cyclicity consequence (evaluating at $w = 0$): $C_{z+b}$ is cyclic on $B^2_\sigma$
whenever $\mathrm{Im}(b) \ne 0$ or $\mathrm{Im}(b) = 0$ with $0 < \|b\| < \pi / \sigma$. -/
theorem isCyclic_compOp_one_of_im_ne_zero_or_norm_lt {σ : ℝ} (hσ : 0 < σ) {b : ℂ}
    (hb : b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ < Real.pi / σ)) :
    Dynamics.IsCyclic (compOp hσ.le one_ne_zero (by norm_num) b) :=
  ⟨PaleyWienerSpace.reproducingKernel hσ.le 0, thm_cyclic_vector_part1 hσ hb 0⟩

/-- For $\sigma > 0$ and $b \in \mathbb{R}$ ($\mathrm{Im}(b) = 0$) at the critical Nyquist spacing
$\|b\| = \pi / \sigma$, no reproducing kernel $k_w \in B^2_\sigma$ ($w \in \mathbb{C}$) is a cyclic
vector for $C_{z+b}$, because the bilateral system $(E_{n b})_{n \in \mathbb{Z}}$ is an orthogonal
basis of $L^2[-\sigma, \sigma]$, leaving the nonzero negative mode $E_{-b}$ orthogonal to
$(E_{n b})_{n \in \mathbb{N}}$. -/
theorem not_isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_eq {σ : ℝ}
    (hσ : 0 < σ) {b : ℂ} (hb_im : b.im = 0) (hb_eq : ‖b‖ = Real.pi / σ) (w : ℂ) :
    ¬ Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
      (PaleyWienerSpace.reproducingKernel hσ.le w) := by
  rw [isCyclicVector_compOp_one_reproducingKernel_iff_dense_span]
  intro hd
  let r : ℝ := b.re
  have hb_re : (r : ℂ) = b := by apply Complex.ext <;> simp [r, hb_im]
  have hr_abs : |r| = Real.pi / σ := by
    rw [← hb_eq, ← hb_re, Complex.norm_real, Real.norm_eq_abs]
  let v : Lp ℂ 2 (volume.restrict (Icc (-σ) σ)) := MeasureTheory.Lp.expIccLp σ (-b)
  have hsc : (((Real.sqrt (2 * σ) : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have horth_gen : ∀ n : ℕ, ⟪v, MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b)⟫_ℂ = 0 := by
    intro n
    have horth_basis := MeasureTheory.Lp.orthonormal_nyquistHilbertBasis hσ
    rcases eq_or_eq_neg_of_abs_eq hr_abs with hr | hr
    · have h01 := orthonormal_iff_ite.mp horth_basis (-1) (n : ℤ)
      have hne : (-1 : ℤ) ≠ (n : ℤ) := by omega
      simp only [hne, ↓reduceIte, inner_smul_left, inner_smul_right, map_inv₀,
        Complex.conj_ofReal] at h01
      have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left hsc)).resolve_left hsc
      have hv_eq : v = MeasureTheory.Lp.expIccLp σ ((((-1 : ℤ) : ℝ) * (Real.pi / σ) : ℝ) : ℂ) := by
        dsimp only [v]; rw [← hb_re, hr]; congr 1; push_cast; ring
      have hn_eq : MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b) =
          MeasureTheory.Lp.expIccLp σ ((((n : ℤ) : ℝ) * (Real.pi / σ) : ℝ) : ℂ) := by
        rw [← hb_re, hr]; congr 1; push_cast; rfl
      rwa [hv_eq, hn_eq]
    · have h01 := orthonormal_iff_ite.mp horth_basis 1 (-(n : ℤ))
      have hne : (1 : ℤ) ≠ -(n : ℤ) := by omega
      simp only [hne, ↓reduceIte, inner_smul_left, inner_smul_right, map_inv₀,
        Complex.conj_ofReal] at h01
      have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left hsc)).resolve_left hsc
      have hv_eq : v = MeasureTheory.Lp.expIccLp σ ((((1 : ℤ) : ℝ) * (Real.pi / σ) : ℝ) : ℂ) := by
        dsimp only [v]; rw [← hb_re, hr]; congr 1; push_cast; ring
      have hn_eq : MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b) =
          MeasureTheory.Lp.expIccLp σ ((((-(n : ℤ) : ℤ) : ℝ) * (Real.pi / σ) : ℝ) : ℂ) := by
        rw [← hb_re, hr]; congr 1; push_cast; ring
      rwa [hv_eq, hn_eq]
  have hsub : (Submodule.span ℂ
      (Set.range fun n : ℕ ↦ MeasureTheory.Lp.expIccLp σ ((n : ℂ) * b)) :
      Set (Lp ℂ 2 (volume.restrict (Icc (-σ) σ)))) ⊆ {F | ⟪v, F⟫_ℂ = 0} := fun F hF ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by
        change ⟪v, x + y⟫_ℂ = 0
        change ⟪v, x⟫_ℂ = 0 at hx
        change ⟪v, y⟫_ℂ = 0 at hy
        rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by
        change ⟪v, c • x⟫_ℂ = 0
        change ⟪v, x⟫_ℂ = 0 at hx
        rw [inner_smul_right, hx, mul_zero]) hF
    rintro _ ⟨n, rfl⟩
    exact horth_gen n
  have hclosed : IsClosed {F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ)) | ⟪v, F⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hself : ⟪v, v⟫_ℂ = 0 := closure_minimal hsub hclosed (hd v)
  exact MeasureTheory.Lp.expIccLp_ne_zero hσ (-b) (inner_self_eq_zero.mp hself)

/-- Non-cyclicity of every reproducing kernel $k_w \in B^2_\sigma$ ($\sigma > 0$) for $C_{z+b}$ at
the critical Nyquist spacing $\|b\| = \pi / \sigma$ under the real-translation hypothesis
$\mathrm{Im}(b) = 0$. -/
theorem thm_cyclic_vector_part2_repaired {σ : ℝ} (hσ : 0 < σ) {b : ℂ} (hb_im : b.im = 0)
    (hb_eq : ‖b‖ = Real.pi / σ) (w : ℂ) :
    ¬ Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
      (PaleyWienerSpace.reproducingKernel hσ.le w) :=
  not_isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_eq hσ hb_im hb_eq w

/-- Real-parameter formulation of critical-Nyquist kernel non-cyclicity: if $b = r \in \mathbb{R}$
with $|r| = \pi / \sigma$ ($\sigma > 0$), then no reproducing kernel $k_w \in B^2_\sigma$ is cyclic
for $C_{z+b}$. -/
theorem thm_cyclic_vector_part2_repaired' {σ : ℝ} (hσ : 0 < σ) {b : ℂ}
    (hb : ∃ r : ℝ, b = r ∧ |r| = Real.pi / σ) (w : ℂ) :
    ¬ Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
      (PaleyWienerSpace.reproducingKernel hσ.le w) := by
  rcases hb with ⟨r, rfl, hr⟩
  exact not_isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_eq hσ
    (Complex.ofReal_im r) (by simpa [Complex.norm_real] using hr) w

/-! ### 3. Counterexample and Concrete Regime Witnesses on `PaleyWienerSpace π` -/

/-- At $\sigma = \pi$ and $b = i$, every reproducing kernel $k_w \in B^2_\pi$ ($w \in \mathbb{C}$)
is cyclic for $C_{z+i}$, even though $\|i\| = 1 = \pi / \pi$. -/
theorem isCyclicVector_compOp_one_I_reproducingKernel_pi (w : ℂ) :
    Dynamics.IsCyclicVector (compOp Real.pi_pos.le one_ne_zero (by norm_num) Complex.I)
      (PaleyWienerSpace.reproducingKernel Real.pi_pos.le w) :=
  isCyclicVector_compOp_one_reproducingKernel_of_im_ne_zero Real.pi_pos
    (by simp : Complex.I.im ≠ 0) w

/-- On the canonical Paley–Wiener space $B^2_\pi$ ($\sigma = \pi > 0$) with non-real translation
$b = i \in \mathbb{C}$, the critical modulus identity $\|b\| = 1 = \pi / \sigma$ holds, yet every
reproducing kernel $k_w$ (and in particular $k_0$) is a cyclic vector for $C_{z+i}$, demonstrating
that $\mathrm{Im}(b) = 0$ ($b \in \mathbb{R}$) is indispensable for critical-modulus
non-cyclicity. -/
theorem errata_thm_cyclic_vector_part2_counterexample :
    0 < Real.pi ∧ ‖(Complex.I : ℂ)‖ = Real.pi / Real.pi ∧
      (∀ w : ℂ, Dynamics.IsCyclicVector
        (compOp Real.pi_pos.le one_ne_zero (by norm_num) Complex.I)
        (PaleyWienerSpace.reproducingKernel Real.pi_pos.le w)) ∧
      Dynamics.IsCyclicVector
        (compOp Real.pi_pos.le one_ne_zero (by norm_num) Complex.I)
        (PaleyWienerSpace.reproducingKernel Real.pi_pos.le 0) :=
  ⟨Real.pi_pos, by rw [Complex.norm_I, div_self Real.pi_ne_zero],
    isCyclicVector_compOp_one_I_reproducingKernel_pi,
    isCyclicVector_compOp_one_I_reproducingKernel_pi 0⟩

/-- Concrete regime-separation witness on $B^2_\pi$ ($\sigma = \pi$, critical threshold
$\pi / \sigma = 1$): $k_0$ is cyclic for $C_{z+i}$ (non-real shift of critical modulus $1$) and for
$C_{z + 1/2}$ (real sub-Nyquist shift $|1/2| < 1$), whereas $k_0$ is not cyclic for $C_{z+1}$ (real
critical-Nyquist shift $|1| = 1$). -/
theorem reproducingKernel_pi_cyclicity_dichotomy_witness :
    Dynamics.IsCyclicVector
        (compOp Real.pi_pos.le one_ne_zero (by norm_num) Complex.I)
        (PaleyWienerSpace.reproducingKernel Real.pi_pos.le 0) ∧
      Dynamics.IsCyclicVector
        (compOp Real.pi_pos.le one_ne_zero (by norm_num) (1 / 2 : ℂ))
        (PaleyWienerSpace.reproducingKernel Real.pi_pos.le 0) ∧
      ¬ Dynamics.IsCyclicVector
        (compOp Real.pi_pos.le one_ne_zero (by norm_num) (1 : ℂ))
        (PaleyWienerSpace.reproducingKernel Real.pi_pos.le 0) := by
  refine ⟨isCyclicVector_compOp_one_I_reproducingKernel_pi 0, ?_, ?_⟩
  · refine isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_lt Real.pi_pos
      (by simp) (by norm_num) ?_ 0
    rw [div_self Real.pi_ne_zero]
    norm_num
  · refine not_isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_eq Real.pi_pos
      (by simp) ?_ 0
    rw [norm_one, div_self Real.pi_ne_zero]

end Papers.arxiv_2411_01339
