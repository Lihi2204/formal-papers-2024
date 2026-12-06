module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Definitions and Core Operators for Scattering Convolution Networks

Foundational definitions, canonical function-space carriers, matrix-dilation operators,
convolution and modulus operators on $L^2(\mathbb{R}^d)$, scattering propagators, semi-discrete
Parseval filter banks, energy remainders, Fourier-weighted Sobolev spaces, cone-annulus
frequency-localization predicates, dominated weights, and wavelet filter banks for
`arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.Eucl`, `Papers.arxiv_2406_05121.L2Signal`,
  `Papers.arxiv_2406_05121.FilterFun`: Euclidean domain $\mathbb{R}^d$, Hilbert signal space
  $L^2(\mathbb{R}^d; \mathbb{C})$, and filter carrier $L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$.
* `Papers.arxiv_2406_05121.sphericalShell`, `Papers.arxiv_2406_05121.IsOrderSeq`,
  `Papers.arxiv_2406_05121.IsPosAntitoneNullSeq`: closed spherical shells
  $\mathcal{S}_{r, R}(x)$, asymptotic domination $W_N \in \mathcal{O}(E_N)$, and positive
  nonincreasing null-sequences.
* `Papers.arxiv_2406_05121.glEquiv`, `Papers.arxiv_2406_05121.dilateFilter1`,
  `Papers.arxiv_2406_05121.dilateL2`, `Papers.arxiv_2406_05121.involutionFilter`: invertible
  matrix action, $L^1$-normalized matrix dilation $D_A^1$, unitary $L^2$-normalized matrix
  dilation $D_A^2$, and involution $f^*(x) = \overline{f(-x)}$.
* `Papers.arxiv_2406_05121.convL2`, `Papers.arxiv_2406_05121.modulusL2`,
  `Papers.arxiv_2406_05121.stepPropagator`, `Papers.arxiv_2406_05121.pathPropagator`,
  `Papers.arxiv_2406_05121.windowedPathPropagator`: $L^2 \times L^1$ convolution $f * \psi$,
  pointwise modulus $|f|$, single-step propagator $U[\psi]$, path propagator $U[p]$, and
  windowed propagator $S[p; \chi]$.
* `Papers.arxiv_2406_05121.pathSet`, `Papers.arxiv_2406_05121.allPaths`,
  `Papers.arxiv_2406_05121.energyRemainder`,
  `Papers.arxiv_2406_05121.IsSemiDiscreteParsevalFrame`,
  `Papers.arxiv_2406_05121.IsScatteringFilterBank`: scattering path sets $\Phi^N$ and
  $\mathcal{P}_\Psi$, energy remainder $W_N[\Phi](f)$, semi-discrete Parseval frames, and
  scattering filter banks $\mathfrak{F} = \{\chi\} \cup \Psi$.
* `Papers.arxiv_2406_05121.fourierWeightedL2`, `Papers.arxiv_2406_05121.sobolevH`,
  `Papers.arxiv_2406_05121.logSobolevH`, `Papers.arxiv_2406_05121.freqRadius`,
  `Papers.arxiv_2406_05121.decompSpace`: Fourier-weighted spaces $\mathcal{F}L_\omega^2$,
  fractional Sobolev spaces $H^s$, logarithmic Sobolev spaces $H^s_{\log}$, frequency radius
  $d_\psi$, and generalized Sobolev decomposition spaces $\mathcal{D}_\omega(\Psi; L^2)$.
* `Papers.arxiv_2406_05121.canonicalAxis`, `Papers.arxiv_2406_05121.orthantCone`,
  `Papers.arxiv_2406_05121.rotatedOrthantCone`, `Papers.arxiv_2406_05121.decayFactor`,
  `Papers.arxiv_2406_05121.IsConeAnnulusLocalized`,
  `Papers.arxiv_2406_05121.IsWeaklyDomWeight`,
  `Papers.arxiv_2406_05121.IsStronglyDomWeight`: cone-annulus localization and dominated
  weights.
* `Papers.arxiv_2406_05121.HasUniformFreqConcentration`,
  `Papers.arxiv_2406_05121.ufcBound`, `Papers.arxiv_2406_05121.IsWaveletAdmissible`,
  `Papers.arxiv_2406_05121.waveletIndexSet`, `Papers.arxiv_2406_05121.waveletFilter`,
  `Papers.arxiv_2406_05121.waveletLowPass`, `Papers.arxiv_2406_05121.waveletSet`,
  `Papers.arxiv_2406_05121.IsWaveletGenerated`: uniform frequency concentration and
  directional wavelet filter banks.

## Source correspondence

* Section 1.4 (`ACHA_FuGe25.tex`, lines 212–293)
* Section 1.5 (`ACHA_FuGe25.tex`, lines 295–360, 408–414)
* Section 2 (`ACHA_FuGe25.tex`, lines 825, 998, 1008)
* Section 3 (`ACHA_FuGe25.tex`, lines 1092–1104, 1157, 1326–1332, 1345–1352)
* Section 4 (`ACHA_FuGe25.tex`, lines 1547–1550, 1610–1641, 1708–1710)

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Matrix.Norms.L2Operator
  Convolution

/-! ### Fundamental Function-Space Carriers and Geometry -/

/-- Euclidean space $\mathbb{R}^d$ modeled canonically as `EuclideanSpace ℝ (Fin d)`. -/
abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The Hilbert space $L^2(\mathbb{R}^d; \mathbb{C})$ of complex-valued square-integrable signals
on $\mathbb{R}^d$ with respect to Lebesgue measure. -/
abbrev L2Signal (d : ℕ) : Type := Lp ℂ 2 (volume : Measure (Eucl d))

/-- The space $L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ of integrable, square-integrable filters
on $\mathbb{R}^d$, modeled as the canonical subtype of `L2Signal d` whose underlying equivalence
class is integrable. -/
abbrev FilterFun (d : ℕ) : Type := {ψ : L2Signal d // Integrable (⇑ψ) volume}

/-- Scattering path of filters in $L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, ordered from the
first-layer filter applied to the input signal to the deepest-layer filter. -/
abbrev ScatPath (d : ℕ) : Type := List (FilterFun d)

/-- The closed spherical shell $\mathcal{S}_{r, R}(x) = \overline{B_R(x)} \setminus B_r(x)$ in
$\mathbb{R}^d$ with center $x$, inner radius $r$, and outer radius $R$. -/
def sphericalShell {d : ℕ} (x : Eucl d) (r R : ℝ) : Set (Eucl d) :=
  Metric.closedBall x R \ Metric.ball x r

theorem sphericalShell_def {d : ℕ} (x : Eucl d) (r R : ℝ) :
    sphericalShell x r R = Metric.closedBall x R \ Metric.ball x r := by
  rfl

@[simp, grind =]
theorem mem_sphericalShell_iff {d : ℕ} {x ξ : Eucl d} {r R : ℝ} :
    ξ ∈ sphericalShell x r R ↔ r ≤ dist ξ x ∧ dist ξ x ≤ R := by
  simp [sphericalShell, Metric.mem_closedBall, Metric.mem_ball, and_comm]

/-- Membership in the origin-centered spherical shell $\mathcal{S}_{r, R}(0)$. -/
theorem mem_sphericalShell_zero_iff {d : ℕ} {ξ : Eucl d} {r R : ℝ} :
    ξ ∈ sphericalShell (0 : Eucl d) r R ↔ r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R := by
  simp [mem_sphericalShell_iff]

/-- Asymptotic domination $W_N \in \mathcal{O}(E_N)$ for positive-integer-indexed real sequences:
there exist $C > 0$ and $N_0 \ge 1$ such that $W_N \le C \cdot E_N$ for all $N \ge N_0$. -/
def IsOrderSeq (W E : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀, W N ≤ C * E N

theorem isOrderSeq_def (W E : ℕ → ℝ) :
    IsOrderSeq W E ↔ ∃ C > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀, W N ≤ C * E N := by
  rfl

@[simp]
theorem isOrderSeq_iff {W E : ℕ → ℝ} :
    IsOrderSeq W E ↔ ∃ C > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀, W N ≤ C * E N := by
  rfl

/-- Positive nonincreasing null-sequence predicate $E = (E_N)_{N \ge 1}$ with $E_N > 0$ for all
$N \ge 1$, $E$ antitone on $[1, \infty)$, and $\lim_{N \to \infty} E_N = 0$. -/
def IsPosAntitoneNullSeq (E : ℕ → ℝ) : Prop :=
  (∀ N ≥ 1, 0 < E N) ∧ AntitoneOn E (Ici 1) ∧ Tendsto E atTop (𝓝 0)

theorem isPosAntitoneNullSeq_def (E : ℕ → ℝ) :
    IsPosAntitoneNullSeq E ↔
      (∀ N ≥ 1, 0 < E N) ∧ AntitoneOn E (Ici 1) ∧ Tendsto E atTop (𝓝 0) := by
  rfl

@[simp]
theorem isPosAntitoneNullSeq_iff {E : ℕ → ℝ} :
    IsPosAntitoneNullSeq E ↔
      (∀ N ≥ 1, 0 < E N) ∧ AntitoneOn E (Ici 1) ∧ Tendsto E atTop (𝓝 0) := by
  rfl

/-! ### Invertible Matrix Action, Dilations $D_A^1$, $D_A^2$, and Involution $f^*$ -/

/-- The continuous linear equivalence $\mathbb{R}^d \simeq_L \mathbb{R}^d$ induced by an
invertible real $d \times d$ matrix $A \in \mathrm{GL}_d(\mathbb{R})$. -/
def glEquiv {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) : Eucl d ≃L[ℝ] Eucl d :=
  (A : Matrix (Fin d) (Fin d) ℝ).toEuclideanCLE A.det_ne_zero

theorem glEquiv_def {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (x : Eucl d) :
    glEquiv A x = (A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x := by
  exact Matrix.toEuclideanCLE_apply (A : Matrix (Fin d) (Fin d) ℝ) A.det_ne_zero x

@[simp, grind =]
theorem glEquiv_apply {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (x : Eucl d) :
    glEquiv A x = (A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x := by
  exact Matrix.toEuclideanCLE_apply (A : Matrix (Fin d) (Fin d) ℝ) A.det_ne_zero x

@[simp]
theorem glEquiv_symm {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (glEquiv A).symm = glEquiv A⁻¹ := by
  have hsymm : ∀ B : Matrix.GeneralLinearGroup (Fin d) ℝ,
      glEquiv B = Matrix.GeneralLinearGroup.ofEuclideanCLE.symm B :=
    fun B ↦ (Matrix.GeneralLinearGroup.ofEuclideanCLE_symm_apply B).symm
  rw [hsymm A, hsymm A⁻¹, map_inv]
  rfl

@[simp]
theorem det_glEquiv {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    LinearMap.det (glEquiv A : Eucl d →ₗ[ℝ] Eucl d) = (A : Matrix (Fin d) (Fin d) ℝ).det :=
  Matrix.det_toEuclideanCLE (A : Matrix (Fin d) (Fin d) ℝ) A.det_ne_zero

private lemma map_glEquiv_volume {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Measure.map (glEquiv A) (volume : Measure (Eucl d)) =
      ENNReal.ofReal |((A : Matrix (Fin d) (Fin d) ℝ).det)⁻¹| • volume := by
  have hdet : LinearMap.det (glEquiv A : Eucl d →ₗ[ℝ] Eucl d) ≠ 0 := by
    rw [det_glEquiv]
    exact Matrix.GeneralLinearGroup.det_ne_zero A
  simpa [det_glEquiv] using Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet

private def precompL2 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    L2Signal d ≃L[ℂ] L2Signal d :=
  Lp.compEquivOfMapLeSmul ℂ (glEquiv A).continuous.measurable ENNReal.ofReal_ne_top
    (map_glEquiv_volume A).le (glEquiv A⁻¹).continuous.measurable ENNReal.ofReal_ne_top
    (map_glEquiv_volume A⁻¹).le
    (fun x ↦ by simpa [glEquiv_symm] using (glEquiv A).left_inv x)
    (fun x ↦ by simpa [glEquiv_symm] using (glEquiv A).right_inv x)

private lemma coeFn_precompL2 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (f : L2Signal d) :
    (precompL2 A f : Eucl d → ℂ) =ᵐ[volume] fun x ↦ f (glEquiv A x) := by
  rw [precompL2, Lp.compEquivOfMapLeSmul_apply]
  exact Lp.coeFn_compOfMapLeSmul _ _ _ f

/-- Unitary $L^2$-normalized matrix dilation $(D_A^2 f)(x) = |\det A|^{1/2} f(A x)$ on
$L^2(\mathbb{R}^d; \mathbb{C})$ for $A \in \mathrm{GL}_d(\mathbb{R})$. -/
def dilateL2 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    L2Signal d ≃ₗᵢ[ℂ] L2Signal d :=
  let c : ℝ := |(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2)
  have hdet_pos : 0 < |(A : Matrix (Fin d) (Fin d) ℝ).det| :=
    abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero A)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hdet_pos _
  { (precompL2 A).toLinearEquiv.trans
      (LinearEquiv.smulOfNeZero ℂ _ (c : ℂ) (Complex.ofReal_ne_zero.mpr hc_pos.ne')) with
    norm_map' f := by
      have hae := coeFn_precompL2 A f
      have hnorm : ‖precompL2 A f‖ =
          (|((A : Matrix (Fin d) (Fin d) ℝ).det)⁻¹| ^ ((1 : ℝ) / 2)) * ‖f‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae,
          show (fun x ↦ f (glEquiv A x)) = (⇑f) ∘ ⇑(glEquiv A) from rfl,
          Measure.eLpNorm_comp_continuousLinearEquiv volume (⇑f) (glEquiv A) 2,
          det_glEquiv, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal (abs_nonneg _)]
        congr 2
        norm_num
      simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.smulOfNeZero_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        hnorm, ← mul_assoc]
      have hmul : c * |((A : Matrix (Fin d) (Fin d) ℝ).det)⁻¹| ^ ((1 : ℝ) / 2) = 1 := by
        rw [abs_inv, Real.inv_rpow hdet_pos.le, mul_inv_cancel₀ hc_pos.ne']
      rw [hmul, one_mul] }

theorem coeFn_dilateL2 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    (dilateL2 A f : Eucl d → ℂ) =ᵐ[volume]
      fun x ↦ ((|(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        f ((A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x) := by
  have hae := coeFn_precompL2 A f
  have hsmul := Lp.coeFn_smul
    ((|(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) (precompL2 A f)
  filter_upwards [hsmul, hae] with x hx1 hx2
  change (((|(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • precompL2 A f :
    L2Signal d) x = _
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, glEquiv_apply]

/-- $L^1$-normalized matrix dilation $(D_A^1 f)(x) = |\det A| f(A x)$ on $L^2(\mathbb{R}^d)$ for
$A \in \mathrm{GL}_d(\mathbb{R})$. -/
def dilateSignal1 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    L2Signal d :=
  ((|(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • dilateL2 A f

theorem dilateSignal1_def {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    dilateSignal1 A f =
      ((|(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • dilateL2 A f := by
  rfl

theorem coeFn_dilateSignal1 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    (dilateSignal1 A f : Eucl d → ℂ) =ᵐ[volume]
      fun x ↦ ((|(A : Matrix (Fin d) (Fin d) ℝ).det| : ℝ) : ℂ) *
        f ((A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x) := by
  have hdet_pos : 0 < |(A : Matrix (Fin d) (Fin d) ℝ).det| :=
    abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero A)
  have hsq : |(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) *
      |(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) =
      |(A : Matrix (Fin d) (Fin d) ℝ).det| := by
    rw [← Real.rpow_add hdet_pos]
    norm_num
  filter_upwards [Lp.coeFn_smul
    ((|(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) (dilateL2 A f),
    coeFn_dilateL2 A f] with x hx1 hx2
  rw [dilateSignal1, hx1, Pi.smul_apply, hx2, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hsq]

private lemma integrable_dilateSignal1 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (ψ : FilterFun d) : Integrable (⇑(dilateSignal1 A ψ.1)) volume := by
  have hcomp :
      Integrable (fun x ↦ ψ.1 ((A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x)) volume := by
    have hcomp' : Integrable (⇑ψ.1 ∘ glEquiv A) volume := by
      rw [← memLp_one_iff_integrable, memLp_iff,
        Measure.eLpNorm_comp_continuousLinearEquiv volume (⇑ψ.1) (glEquiv A) 1]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        (memLp_one_iff_integrable.mpr ψ.2).eLpNorm_lt_top
    simpa only [Function.comp_def, glEquiv_apply] using hcomp'
  exact (hcomp.const_mul ((|(A : Matrix (Fin d) (Fin d) ℝ).det| : ℝ) : ℂ)).congr
    (coeFn_dilateSignal1 A ψ.1).symm

/-- $L^1$-normalized matrix dilation $(D_A^1 \psi)(x) = |\det A| \psi(A x)$ on the filter space
$L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
def dilateFilter1 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (ψ : FilterFun d) :
    FilterFun d :=
  ⟨dilateSignal1 A ψ.1, integrable_dilateSignal1 A ψ⟩

theorem dilateFilter1_def {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (ψ : FilterFun d) :
    (dilateFilter1 A ψ).1 = dilateSignal1 A ψ.1 := by
  rfl

@[simp]
theorem val_dilateFilter1 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (ψ : FilterFun d) :
    (dilateFilter1 A ψ).1 = dilateSignal1 A ψ.1 := by
  rfl

private lemma memLp_involution_aux {d : ℕ} (ψ : FilterFun d) :
    MemLp (fun x : Eucl d ↦ starRingEnd ℂ (ψ.1 (-x))) 2 volume := by
  have hneg : MemLp (fun x : Eucl d ↦ ψ.1 (-x)) 2 volume :=
    (Lp.memLp ψ.1).comp_measurePreserving (Measure.measurePreserving_neg volume)
  exact hneg.of_le (Complex.continuous_conj.comp_aestronglyMeasurable
    hneg.aestronglyMeasurable) (Eventually.of_forall fun _ ↦ by simp)

private lemma integrable_involution_aux {d : ℕ} (ψ : FilterFun d) :
    Integrable (fun x : Eucl d ↦ starRingEnd ℂ (ψ.1 (-x))) volume := by
  have hneg : Integrable (fun x : Eucl d ↦ ψ.1 (-x)) volume :=
    memLp_one_iff_integrable.mp <|
      (memLp_one_iff_integrable.mpr ψ.2).comp_measurePreserving
        (Measure.measurePreserving_neg volume)
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hneg

/-- Involution $\psi^*(x) = \overline{\psi(-x)}$ on filters in
$L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
def involutionFilter {d : ℕ} (ψ : FilterFun d) : FilterFun d :=
  ⟨(memLp_involution_aux ψ).toLp (fun x : Eucl d ↦ starRingEnd ℂ (ψ.1 (-x))),
    (integrable_involution_aux ψ).congr (memLp_involution_aux ψ).coeFn_toLp.symm⟩

theorem coeFn_involutionFilter {d : ℕ} (ψ : FilterFun d) :
    (involutionFilter ψ : FilterFun d).1 =ᵐ[volume]
      fun x : Eucl d ↦ starRingEnd ℂ (ψ.1 (-x)) :=
  (memLp_involution_aux ψ).coeFn_toLp

/-! ### Convolution $f * \psi$, Modulus $|f|$, and Scattering Propagators -/

private lemma memLp_conv_filter {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) :
    MemLp ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) 2 volume := by
  have hsymm : ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) =
      ((⇑ψ.1) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑f)) :=
    convolution_symm (ContinuousLinearMap.mul ℂ ℂ)
      (ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a)
  rw [hsymm, memLp_iff]
  calc eLpNorm ((⇑ψ.1) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑f)) 2 volume
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (⇑ψ.1) 1 volume * eLpNorm (⇑f) 2 volume :=
        eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ) ψ.2.aestronglyMeasurable
          (Lp.aestronglyMeasurable f) (by norm_num)
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.mpr ψ.2).eLpNorm_lt_top)
        (Lp.memLp f).eLpNorm_lt_top

/-- Spatial convolution $f * \psi \in L^2(\mathbb{R}^d)$ for a signal $f \in L^2(\mathbb{R}^d)$
and a filter $\psi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, well-defined via Young's
convolution inequality. -/
def convL2 {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) : L2Signal d :=
  (memLp_conv_filter f ψ).toLp ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1))

theorem coeFn_convL2 {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) :
    (convL2 f ψ : Eucl d → ℂ) =ᵐ[volume]
      ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) :=
  (memLp_conv_filter f ψ).coeFn_toLp

private lemma memLp_modulus_aux {d : ℕ} (f : L2Signal d) :
    MemLp (fun x : Eucl d ↦ ((‖f x‖ : ℝ) : ℂ)) 2 volume :=
  (Lp.memLp f).of_le
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp f).norm.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp)

/-- Pointwise modulus operator $M(f) = |f| \in L^2(\mathbb{R}^d; \mathbb{C})$ sending a
complex-valued signal $f$ to the nonnegative real-valued signal $x \mapsto \|f(x)\|$. -/
def modulusL2 {d : ℕ} (f : L2Signal d) : L2Signal d :=
  (memLp_modulus_aux f).toLp (fun x : Eucl d ↦ ((‖f x‖ : ℝ) : ℂ))

theorem coeFn_modulusL2 {d : ℕ} (f : L2Signal d) :
    (modulusL2 f : Eucl d → ℂ) =ᵐ[volume] fun x : Eucl d ↦ ((‖f x‖ : ℝ) : ℂ) :=
  (memLp_modulus_aux f).coeFn_toLp

/-- Single-step scattering propagator $U[\psi]f = |f * \psi|$ on $L^2(\mathbb{R}^d)$. -/
def stepPropagator {d : ℕ} (ψ : FilterFun d) (f : L2Signal d) : L2Signal d :=
  modulusL2 (convL2 f ψ)

theorem stepPropagator_def {d : ℕ} (ψ : FilterFun d) (f : L2Signal d) :
    stepPropagator ψ f = modulusL2 (convL2 f ψ) := by
  rfl

@[simp, grind =]
theorem stepPropagator_apply {d : ℕ} (ψ : FilterFun d) (f : L2Signal d) :
    stepPropagator ψ f = modulusL2 (convL2 f ψ) := by
  rfl

/-- Scattering propagator $U[p]f = U[\psi_N] \cdots U[\psi_1]f$ along a finite filter path
$p = [\psi_1, \dots, \psi_N]$, with $U[[]] = \mathrm{id}_{L^2(\mathbb{R}^d)}$. -/
def pathPropagator {d : ℕ} (p : ScatPath d) (f : L2Signal d) : L2Signal d :=
  p.foldl (fun g ψ ↦ stepPropagator ψ g) f

theorem pathPropagator_def {d : ℕ} (p : ScatPath d) (f : L2Signal d) :
    pathPropagator p f = p.foldl (fun g ψ ↦ stepPropagator ψ g) f := by
  rfl

@[simp, grind =]
theorem pathPropagator_nil {d : ℕ} (f : L2Signal d) :
    pathPropagator ([] : ScatPath d) f = f := by
  rfl

@[simp, grind =]
theorem pathPropagator_cons {d : ℕ} (ψ : FilterFun d) (p : ScatPath d) (f : L2Signal d) :
    pathPropagator (ψ :: p) f = pathPropagator p (stepPropagator ψ f) := by
  rfl

/-- Action of the path propagator on a singleton path $[\psi]$. -/
theorem pathPropagator_singleton {d : ℕ} (ψ : FilterFun d) (f : L2Signal d) :
    pathPropagator [ψ] f = stepPropagator ψ f := by
  rfl

theorem pathPropagator_append {d : ℕ} (p q : ScatPath d) (f : L2Signal d) :
    pathPropagator (p ++ q) f = pathPropagator q (pathPropagator p f) := by
  simp [pathPropagator, List.foldl_append]

/-- Windowed scattering propagator $S[p; \chi]f = (U[p]f) * \chi$ along a path $p$ with
output-generating window $\chi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
def windowedPathPropagator {d : ℕ} (p : ScatPath d) (χ : FilterFun d) (f : L2Signal d) :
    L2Signal d :=
  convL2 (pathPropagator p f) χ

theorem windowedPathPropagator_def {d : ℕ} (p : ScatPath d) (χ : FilterFun d) (f : L2Signal d) :
    windowedPathPropagator p χ f = convL2 (pathPropagator p f) χ := by
  rfl

@[simp, grind =]
theorem windowedPathPropagator_nil {d : ℕ} (χ : FilterFun d) (f : L2Signal d) :
    windowedPathPropagator ([] : ScatPath d) χ f = convL2 f χ := by
  rfl

/-! ### Path Sets, Parseval Filter Banks, $\ell^2$-Operators, and Energy Remainder -/

/-- The set $\Phi^N$ of scattering paths of length $N$ with filters drawn from $\Phi$. -/
def pathSet {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ) : Set (ScatPath d) :=
  {p : ScatPath d | p.length = N ∧ ∀ ψ ∈ p, ψ ∈ Φ}

theorem pathSet_def {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ) :
    pathSet Φ N = {p : ScatPath d | p.length = N ∧ ∀ ψ ∈ p, ψ ∈ Φ} := by
  rfl

@[simp, grind =]
theorem mem_pathSet_iff {d : ℕ} {Φ : Set (FilterFun d)} {N : ℕ} {p : ScatPath d} :
    p ∈ pathSet Φ N ↔ p.length = N ∧ ∀ ψ ∈ p, ψ ∈ Φ := by
  rfl

@[simp]
theorem pathSet_zero {d : ℕ} (Φ : Set (FilterFun d)) :
    pathSet Φ 0 = {([] : ScatPath d)} := by
  ext p
  cases p <;> simp [pathSet]

/-- The set $\mathcal{P}_\Psi = \bigcup_{N=0}^\infty \Psi^N$ of all finite-length scattering
paths with filters in $\Psi$. -/
def allPaths {d : ℕ} (Ψ : Set (FilterFun d)) : Set (ScatPath d) :=
  {p : ScatPath d | ∀ ψ ∈ p, ψ ∈ Ψ}

theorem allPaths_def {d : ℕ} (Ψ : Set (FilterFun d)) :
    allPaths Ψ = {p : ScatPath d | ∀ ψ ∈ p, ψ ∈ Ψ} := by
  rfl

@[simp, grind =]
theorem mem_allPaths_iff {d : ℕ} {Ψ : Set (FilterFun d)} {p : ScatPath d} :
    p ∈ allPaths Ψ ↔ ∀ ψ ∈ p, ψ ∈ Ψ := by
  rfl

/-- Energy remainder $W_N[\Phi](f) = \sum_{p \in \Phi^N} \|U[p]f\|_2^2$ at network depth $N$ for
a filter collection $\Phi$. -/
def energyRemainder {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ) (f : L2Signal d) : ℝ :=
  ∑' p : pathSet Φ N, ‖pathPropagator p.1 f‖ ^ 2

theorem energyRemainder_def {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ) (f : L2Signal d) :
    energyRemainder Φ N f = ∑' p : pathSet Φ N, ‖pathPropagator p.1 f‖ ^ 2 := by
  rfl

@[simp]
theorem energyRemainder_zero {d : ℕ} (Φ : Set (FilterFun d)) (f : L2Signal d) :
    energyRemainder Φ 0 f = ‖f‖ ^ 2 := by
  rw [energyRemainder]
  have hsub : Subsingleton (pathSet Φ 0) := by
    refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ Subtype.ext ?_⟩
    rw [pathSet_zero, mem_singleton_iff] at hp hq
    exact hp.trans hq.symm
  rw [tsum_eq_single ⟨[], by simp⟩ (fun x hx ↦ False.elim (hx (hsub.elim x _)))]
  simp

/-- Semi-discrete Parseval frame predicate for a countable filter collection
$\Phi \subseteq L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$: for every $f \in L^2(\mathbb{R}^d)$,
$\sum_{\psi \in \Phi} \|f * \psi\|_2^2 = \|f\|_2^2$ with unconditional convergence. -/
def IsSemiDiscreteParsevalFrame {d : ℕ} (Φ : Set (FilterFun d)) : Prop :=
  Φ.Countable ∧ ∀ f : L2Signal d, HasSum (fun ψ : Φ ↦ ‖convL2 f ψ.1‖ ^ 2) (‖f‖ ^ 2)

theorem isSemiDiscreteParsevalFrame_def {d : ℕ} (Φ : Set (FilterFun d)) :
    IsSemiDiscreteParsevalFrame Φ ↔
      Φ.Countable ∧ ∀ f : L2Signal d, HasSum (fun ψ : Φ ↦ ‖convL2 f ψ.1‖ ^ 2) (‖f‖ ^ 2) := by
  rfl

@[simp]
theorem isSemiDiscreteParsevalFrame_iff {d : ℕ} {Φ : Set (FilterFun d)} :
    IsSemiDiscreteParsevalFrame Φ ↔
      Φ.Countable ∧ ∀ f : L2Signal d, HasSum (fun ψ : Φ ↦ ‖convL2 f ψ.1‖ ^ 2) (‖f‖ ^ 2) := by
  rfl

/-- Standing scattering filter-bank class for $\mathfrak{F} = \{\chi\} \cup \Psi$: $\Psi$ is a
countable collection of filters disjoint from the output-generating window $\chi$, and
$\|f * \chi\|_2^2 + \sum_{\psi \in \Psi} \|f * \psi\|_2^2 = \|f\|_2^2$ holds for all
$f \in L^2(\mathbb{R}^d)$. -/
class IsScatteringFilterBank {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d)) : Prop where
  /-- The high-pass filter set $\Psi$ is countable. -/
  countable_filters : Ψ.Countable
  /-- The window filter $\chi$ is distinct from the high-pass filters in $\Psi$. -/
  window_not_mem : χ ∉ Ψ
  /-- Semi-discrete Parseval frame identity
  $\|f * \chi\|_2^2 + \sum_{\psi \in \Psi} \|f * \psi\|_2^2 = \|f\|_2^2$. -/
  hasSum_filter_norm_sq :
    ∀ f : L2Signal d, HasSum (fun ψ : Ψ ↦ ‖convL2 f ψ.1‖ ^ 2) (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2)

/-- Restricted path-set propagator $U[P] : L^2(\mathbb{R}^d) \to \ell^2(P; L^2(\mathbb{R}^d))$
bundled on any path set $P$ for which $(U[p]f)_{p \in P}$ is square-summable. -/
def pathSetPropagator {d : ℕ} (P : Set (ScatPath d)) (f : L2Signal d)
    (hf : Memℓp (fun p : P ↦ pathPropagator p.1 f) 2) :
    lp (fun _ : P ↦ L2Signal d) 2 :=
  ⟨fun p : P ↦ pathPropagator p.1 f, hf⟩

@[simp]
theorem pathSetPropagator_apply {d : ℕ} (P : Set (ScatPath d)) (f : L2Signal d)
    (hf : Memℓp (fun p : P ↦ pathPropagator p.1 f) 2) (p : P) :
    (pathSetPropagator P f hf : ∀ _ : P, L2Signal d) p = pathPropagator p.1 f := by
  rfl

/-- Restricted windowed path-set propagator
$S[P; \chi] : L^2(\mathbb{R}^d) \to \ell^2(P; L^2(\mathbb{R}^d))$ bundled on any path set $P$
for which $(S[p; \chi]f)_{p \in P}$ is square-summable. -/
def windowedPathSetPropagator {d : ℕ} (P : Set (ScatPath d)) (χ : FilterFun d) (f : L2Signal d)
    (hf : Memℓp (fun p : P ↦ windowedPathPropagator p.1 χ f) 2) :
    lp (fun _ : P ↦ L2Signal d) 2 :=
  ⟨fun p : P ↦ windowedPathPropagator p.1 χ f, hf⟩

@[simp]
theorem windowedPathSetPropagator_apply {d : ℕ} (P : Set (ScatPath d)) (χ : FilterFun d)
    (f : L2Signal d) (hf : Memℓp (fun p : P ↦ windowedPathPropagator p.1 χ f) 2) (p : P) :
    (windowedPathSetPropagator P χ f hf : ∀ _ : P, L2Signal d) p =
      windowedPathPropagator p.1 χ f := by
  rfl

/-- Asymptotic dilation energy floor
$\delta = \inf_{\|f\|_2 = 1} \inf_{k \ge 1} \limsup_{m \to \infty} W_k[\Psi](D_{A_m}^2 f)$. -/
def asympDilationFloor {d : ℕ} (Ψ : Set (FilterFun d))
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ) : ℝ :=
  sInf {x : ℝ | ∃ f : L2Signal d, ‖f‖ = 1 ∧ ∃ k : ℕ, 1 ≤ k ∧
    x = limsup (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) f)) atTop}

theorem asympDilationFloor_def {d : ℕ} (Ψ : Set (FilterFun d))
    (A : ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ) :
    asympDilationFloor Ψ A =
      sInf {x : ℝ | ∃ f : L2Signal d, ‖f‖ = 1 ∧ ∃ k : ℕ, 1 ≤ k ∧
        x = limsup (fun m : ℕ ↦ energyRemainder Ψ k (dilateL2 (A m) f)) atTop} := by
  rfl

/-- The set $Y_E = \{f \in L^2(\mathbb{R}^d) \mid W_N[\Psi](f) \in \mathcal{O}(E_N)\}$ of input
signals whose scattering energy remainder obeys the decay rate $E$. -/
def decayRateSet {d : ℕ} (Ψ : Set (FilterFun d)) (E : ℕ → ℝ) : Set (L2Signal d) :=
  {f : L2Signal d | IsOrderSeq (fun N ↦ energyRemainder Ψ N f) E}

theorem decayRateSet_def {d : ℕ} (Ψ : Set (FilterFun d)) (E : ℕ → ℝ) :
    decayRateSet Ψ E = {f : L2Signal d | IsOrderSeq (fun N ↦ energyRemainder Ψ N f) E} := by
  rfl

@[simp, grind =]
theorem mem_decayRateSet_iff {d : ℕ} {Ψ : Set (FilterFun d)} {E : ℕ → ℝ} {f : L2Signal d} :
    f ∈ decayRateSet Ψ E ↔ IsOrderSeq (fun N ↦ energyRemainder Ψ N f) E := by
  rfl

/-! ### Weighted Fourier Spaces, Sobolev Spaces, and Decomposition Spaces -/

/-- Fourier-weighted $L^2$ space
$\mathcal{F}L_\omega^2(\mathbb{R}^d) = \{f \in L^2(\mathbb{R}^d) \mid
\omega(\|\cdot\|_2) \widehat{f} \in L^2(\mathbb{R}^d)\}$. -/
def fourierWeightedL2 (d : ℕ) (ω : ℝ → ℝ) : Set (L2Signal d) :=
  {f : L2Signal d |
    MemLp (fun ξ : Eucl d ↦ ((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ) 2 volume}

theorem fourierWeightedL2_def (d : ℕ) (ω : ℝ → ℝ) :
    fourierWeightedL2 d ω =
      {f : L2Signal d |
        MemLp (fun ξ : Eucl d ↦ ((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ) 2 volume} := by
  rfl

@[simp, grind =]
theorem mem_fourierWeightedL2_iff {d : ℕ} {ω : ℝ → ℝ} {f : L2Signal d} :
    f ∈ fourierWeightedL2 d ω ↔
      MemLp (fun ξ : Eucl d ↦ ((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ) 2 volume := by
  rfl

/-- Squared norm $\int_{\mathbb{R}^d} \omega(\|\xi\|_2)^2 |\widehat{f}(\xi)|^2\,\mathrm{d}\xi$ on
$\mathcal{F}L_\omega^2(\mathbb{R}^d)$. -/
def fourierWeightedNormSq {d : ℕ} (ω : ℝ → ℝ) (f : L2Signal d) : ℝ :=
  ∫ ξ : Eucl d, ω ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2

theorem fourierWeightedNormSq_def {d : ℕ} (ω : ℝ → ℝ) (f : L2Signal d) :
    fourierWeightedNormSq ω f = ∫ ξ : Eucl d, ω ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 := by
  rfl

/-- Fractional Sobolev radial weight $\omega_s(t) = (1 + t^2)^{s / 2}$. -/
def sobolevWeight (s : ℝ) (t : ℝ) : ℝ :=
  (1 + t ^ 2) ^ (s / 2)

theorem sobolevWeight_def (s t : ℝ) : sobolevWeight s t = (1 + t ^ 2) ^ (s / 2) := by
  rfl

@[simp, grind =]
theorem sobolevWeight_apply (s t : ℝ) : sobolevWeight s t = (1 + t ^ 2) ^ (s / 2) := by
  rfl

/-- Fractional Sobolev space $H^s(\mathbb{R}^d) = \mathcal{F}L_{\omega_s}^2(\mathbb{R}^d)$. -/
def sobolevH (d : ℕ) (s : ℝ) : Set (L2Signal d) :=
  fourierWeightedL2 d (sobolevWeight s)

theorem sobolevH_def (d : ℕ) (s : ℝ) : sobolevH d s = fourierWeightedL2 d (sobolevWeight s) := by
  rfl

/-- Squared fractional Sobolev norm
$\|f\|_{H^s(\mathbb{R}^d)}^2 = \int_{\mathbb{R}^d} (1 + \|\xi\|_2^2)^s |\widehat{f}(\xi)|^2
\,\mathrm{d}\xi$. -/
def sobolevNormSq {d : ℕ} (s : ℝ) (f : L2Signal d) : ℝ :=
  fourierWeightedNormSq (sobolevWeight s) f

theorem sobolevNormSq_def {d : ℕ} (s : ℝ) (f : L2Signal d) :
    sobolevNormSq s f = fourierWeightedNormSq (sobolevWeight s) f := by
  rfl

/-- Logarithmic Sobolev radial weight $\omega_{s, \log}(t) = (\ln(e + t))^s$. -/
def logSobolevWeight (s : ℝ) (t : ℝ) : ℝ :=
  (Real.log (Real.exp 1 + t)) ^ s

theorem logSobolevWeight_def (s t : ℝ) :
    logSobolevWeight s t = (Real.log (Real.exp 1 + t)) ^ s := by
  rfl

@[simp, grind =]
theorem logSobolevWeight_apply (s t : ℝ) :
    logSobolevWeight s t = (Real.log (Real.exp 1 + t)) ^ s := by
  rfl

/-- Logarithmic Sobolev space
$H^s_{\log}(\mathbb{R}^d) = \mathcal{F}L_{\omega_{s, \log}}^2(\mathbb{R}^d)$. -/
def logSobolevH (d : ℕ) (s : ℝ) : Set (L2Signal d) :=
  fourierWeightedL2 d (logSobolevWeight s)

theorem logSobolevH_def (d : ℕ) (s : ℝ) :
    logSobolevH d s = fourierWeightedL2 d (logSobolevWeight s) := by
  rfl

/-- Squared logarithmic Sobolev norm
$\|f\|_{H^s_{\log}(\mathbb{R}^d)}^2 = \int_{\mathbb{R}^d} \ln^{2s}(e + \|\xi\|_2)
|\widehat{f}(\xi)|^2\,\mathrm{d}\xi$. -/
def logSobolevNormSq {d : ℕ} (s : ℝ) (f : L2Signal d) : ℝ :=
  fourierWeightedNormSq (logSobolevWeight s) f

theorem logSobolevNormSq_def {d : ℕ} (s : ℝ) (f : L2Signal d) :
    logSobolevNormSq s f = fourierWeightedNormSq (logSobolevWeight s) f := by
  rfl

/-- Chebyshev circumradius
$d_\psi = \inf_{\xi' \in \mathbb{R}^d} \sup_{\xi \in \mathrm{supp}(\widehat{\psi})}
\|\xi - \xi'\|_2$ of the frequency support of a filter $\psi$ (automatically equal to $0$ when
$\mathrm{supp}(\widehat{\psi}) = \emptyset$). -/
def freqRadius {d : ℕ} (ψ : FilterFun d) : ℝ :=
  sInf ((fun ξ' : Eucl d ↦ sSup ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' tsupport (𝓕 (⇑ψ.1)))) '' univ)

theorem freqRadius_def {d : ℕ} (ψ : FilterFun d) :
    freqRadius ψ =
      sInf ((fun ξ' : Eucl d ↦
        sSup ((fun ξ : Eucl d ↦ ‖ξ - ξ'‖) '' tsupport (𝓕 (⇑ψ.1)))) '' univ) := by
  rfl

/-- Generalized Sobolev decomposition space
$\mathcal{D}_\omega(\Psi; L^2(\mathbb{R}^d)) = \{f \in L^2(\mathbb{R}^d) \mid
\sum_{\psi \in \Psi} \omega(d_\psi)^2 \|f * \psi\|_2^2 < \infty\}$. -/
def decompSpace {d : ℕ} (Ψ : Set (FilterFun d)) (ω : ℝ → ℝ) : Set (L2Signal d) :=
  {f : L2Signal d | Summable (fun ψ : Ψ ↦ ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2)}

theorem decompSpace_def {d : ℕ} (Ψ : Set (FilterFun d)) (ω : ℝ → ℝ) :
    decompSpace Ψ ω =
      {f : L2Signal d | Summable (fun ψ : Ψ ↦ ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2)} := by
  rfl

@[simp, grind =]
theorem mem_decompSpace_iff {d : ℕ} {Ψ : Set (FilterFun d)} {ω : ℝ → ℝ} {f : L2Signal d} :
    f ∈ decompSpace Ψ ω ↔
      Summable (fun ψ : Ψ ↦ ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) := by
  rfl

/-! ### Cone-Annulus Analyticity Localization and Dominated Weights -/

/-- Canonical unit diagonal vector $\nu^* \in \mathbb{S}^{d-1}$ with entries
$\nu^*_k = 1 / \sqrt{d}$. -/
def canonicalAxis (d : ℕ) : Eucl d :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (Real.sqrt d)⁻¹)

theorem canonicalAxis_def (d : ℕ) :
    canonicalAxis d = WithLp.toLp 2 (fun _ : Fin d ↦ (Real.sqrt d)⁻¹) := by
  rfl

@[simp]
theorem canonicalAxis_apply (d : ℕ) (k : Fin d) :
    canonicalAxis d k = (Real.sqrt d)⁻¹ := by
  rfl

/-- Closed cone $C^\rho = \{x \in \mathbb{R}_{\ge 0}^d \mid \langle x, \nu^* \rangle \ge
(1 - \rho) \|x\|_2\}$ in the first canonical orthant with angular parameter $\rho$. -/
def orthantCone (d : ℕ) (ρ : ℝ) : Set (Eucl d) :=
  {x : Eucl d | (∀ k : Fin d, 0 ≤ x k) ∧ (1 - ρ) * ‖x‖ ≤ ⟪x, canonicalAxis d⟫_ℝ}

theorem orthantCone_def (d : ℕ) (ρ : ℝ) :
    orthantCone d ρ =
      {x : Eucl d | (∀ k : Fin d, 0 ≤ x k) ∧ (1 - ρ) * ‖x‖ ≤ ⟪x, canonicalAxis d⟫_ℝ} := by
  rfl

@[simp, grind =]
theorem mem_orthantCone_iff {d : ℕ} {ρ : ℝ} {x : Eucl d} :
    x ∈ orthantCone d ρ ↔ (∀ k : Fin d, 0 ≤ x k) ∧ (1 - ρ) * ‖x‖ ≤ ⟪x, canonicalAxis d⟫_ℝ := by
  rfl

/-- Rotated orthant cone $C_A^\rho = \{A x \mid x \in C^\rho\}$ for $A \in O_d(\mathbb{R})$. -/
def rotatedOrthantCone {d : ℕ} (A : Matrix.orthogonalGroup (Fin d) ℝ) (ρ : ℝ) : Set (Eucl d) :=
  (A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin '' orthantCone d ρ

theorem rotatedOrthantCone_def {d : ℕ} (A : Matrix.orthogonalGroup (Fin d) ℝ) (ρ : ℝ) :
    rotatedOrthantCone A ρ = (A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin '' orthantCone d ρ := by
  rfl

/-- Exponential frequency-contraction factor
$\alpha(\gamma, \rho) = \sqrt{1 - \frac{4\gamma}{(1 + \gamma)^2} (1 - \rho)^2}$. -/
def decayFactor (γ ρ : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * γ / (1 + γ) ^ 2 * (1 - ρ) ^ 2)

theorem decayFactor_def (γ ρ : ℝ) :
    decayFactor γ ρ = Real.sqrt (1 - 4 * γ / (1 + γ) ^ 2 * (1 - ρ) ^ 2) := by
  rfl

/-- High-pass scale-interference and directional analyticity condition on a filter bank $\Psi$:
$\kappa \ge 2$, $\rho \in [0, 1)$, $(r_j)_{j \ge 1}$ is a positive strictly increasing scale
sequence with $\gamma = \inf_{j \ge 1} (r_j / r_{j + \kappa}) > 0$, and $\Psi$ admits a
partition $\Psi = \bigsqcup_{j \ge 1} \Psi_j$ such that every $\psi \in \Psi_j$ has frequency
support contained in $H_{A_\psi}^\rho \cap \mathcal{S}_{r_j, r_{j + \kappa}}$ for some
$A_\psi \in O_d(\mathbb{R})$. -/
def IsConeAnnulusLocalized {d : ℕ} (Ψ : Set (FilterFun d)) (κ : ℕ) (r : ℕ → ℝ) (γ ρ : ℝ) : Prop :=
  2 ≤ κ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
  (∀ j ≥ 1, 0 < r j) ∧ StrictMonoOn r (Ici 1) ∧
  γ = sInf ((fun j : ℕ ↦ r j / r (j + κ)) '' Ici 1) ∧ 0 < γ ∧
  ∃ Ψpart : ℕ → Set (FilterFun d),
    (∀ i ≥ 1, ∀ j ≥ 1, i ≠ j → Disjoint (Ψpart i) (Ψpart j)) ∧
    Ψ = (⋃ j ∈ Ici 1, Ψpart j) ∧
    ∀ j ≥ 1, ∀ ψ ∈ Ψpart j, ∃ A : Matrix.orthogonalGroup (Fin d) ℝ,
      tsupport (𝓕 (⇑ψ.1)) ⊆ rotatedOrthantCone A ρ ∩ sphericalShell 0 (r j) (r (j + κ))

theorem isConeAnnulusLocalized_def {d : ℕ} (Ψ : Set (FilterFun d)) (κ : ℕ) (r : ℕ → ℝ)
    (γ ρ : ℝ) :
    IsConeAnnulusLocalized Ψ κ r γ ρ ↔
      2 ≤ κ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ j ≥ 1, 0 < r j) ∧ StrictMonoOn r (Ici 1) ∧
      γ = sInf ((fun j : ℕ ↦ r j / r (j + κ)) '' Ici 1) ∧ 0 < γ ∧
      ∃ Ψpart : ℕ → Set (FilterFun d),
        (∀ i ≥ 1, ∀ j ≥ 1, i ≠ j → Disjoint (Ψpart i) (Ψpart j)) ∧
        Ψ = (⋃ j ∈ Ici 1, Ψpart j) ∧
        ∀ j ≥ 1, ∀ ψ ∈ Ψpart j, ∃ A : Matrix.orthogonalGroup (Fin d) ℝ,
          tsupport (𝓕 (⇑ψ.1)) ⊆ rotatedOrthantCone A ρ ∩ sphericalShell 0 (r j) (r (j + κ)) := by
  rfl

/-- Auxiliary ratio $h_{k, \omega}(t) = t^k \cdot \omega(t)^{-2}$ associated with a radial
weight $\omega : (0, \infty) \to (0, \infty)$. -/
def weightAux (k : ℝ) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ k * (ω t) ^ (-2 : ℤ)

theorem weightAux_def (k : ℝ) (ω : ℝ → ℝ) (t : ℝ) :
    weightAux k ω t = t ^ k * (ω t) ^ (-2 : ℤ) := by
  rfl

@[simp, grind =]
theorem weightAux_apply (k : ℝ) (ω : ℝ → ℝ) (t : ℝ) :
    weightAux k ω t = t ^ k * (ω t) ^ (-2 : ℤ) := by
  rfl

/-- Weakly $t^k$-dominated weight predicate on $(0, \infty)$: $k > 0$, $\omega > 0$ and
nondecreasing on $(0, \infty)$, and there exists $T > 0$ such that $h_{k, \omega}$ is bounded
above on $(0, T)$, nondecreasing on $[T, \infty)$, and diverges to $+\infty$ as $t \to \infty$. -/
def IsWeaklyDomWeight (k : ℝ) (ω : ℝ → ℝ) : Prop :=
  0 < k ∧ (∀ t > 0, 0 < ω t) ∧ MonotoneOn ω (Ioi 0) ∧
  ∃ T > 0, BddAbove (weightAux k ω '' Ioo 0 T) ∧
    MonotoneOn (weightAux k ω) (Ici T) ∧
    Tendsto (weightAux k ω) atTop atTop

theorem isWeaklyDomWeight_def (k : ℝ) (ω : ℝ → ℝ) :
    IsWeaklyDomWeight k ω ↔
      0 < k ∧ (∀ t > 0, 0 < ω t) ∧ MonotoneOn ω (Ioi 0) ∧
      ∃ T > 0, BddAbove (weightAux k ω '' Ioo 0 T) ∧
        MonotoneOn (weightAux k ω) (Ici T) ∧
        Tendsto (weightAux k ω) atTop atTop := by
  rfl

/-- Strongly $t^k$-dominated weight predicate on $(0, \infty)$: $\omega$ is weakly
$t^k$-dominated and $h_{k, \omega}$ is nondecreasing on the entire interval $(0, \infty)$. -/
def IsStronglyDomWeight (k : ℝ) (ω : ℝ → ℝ) : Prop :=
  IsWeaklyDomWeight k ω ∧ MonotoneOn (weightAux k ω) (Ioi 0)

theorem isStronglyDomWeight_def (k : ℝ) (ω : ℝ → ℝ) :
    IsStronglyDomWeight k ω ↔ IsWeaklyDomWeight k ω ∧ MonotoneOn (weightAux k ω) (Ioi 0) := by
  rfl

@[simp]
theorem isStronglyDomWeight_iff {k : ℝ} {ω : ℝ → ℝ} :
    IsStronglyDomWeight k ω ↔ IsWeaklyDomWeight k ω ∧ MonotoneOn (weightAux k ω) (Ioi 0) := by
  rfl

/-! ### Uniform Frequency Concentration (UFC) and Wavelet Filter Banks -/

/-- Uniform frequency concentration (UFC) predicate: $\Psi$ satisfies cone-annulus localization
and $\{d_\psi \mid \psi \in \Psi\}$ is bounded above. -/
def HasUniformFreqConcentration {d : ℕ} (Ψ : Set (FilterFun d)) (κ : ℕ) (r : ℕ → ℝ)
    (γ ρ : ℝ) : Prop :=
  IsConeAnnulusLocalized Ψ κ r γ ρ ∧ BddAbove (freqRadius '' Ψ)

theorem hasUniformFreqConcentration_def {d : ℕ} (Ψ : Set (FilterFun d)) (κ : ℕ) (r : ℕ → ℝ)
    (γ ρ : ℝ) :
    HasUniformFreqConcentration Ψ κ r γ ρ ↔
      IsConeAnnulusLocalized Ψ κ r γ ρ ∧ BddAbove (freqRadius '' Ψ) := by
  rfl

/-- Uniform frequency radius supremum $D_\Psi = \sup_{\psi \in \Psi} d_\psi$. -/
def ufcBound {d : ℕ} (Ψ : Set (FilterFun d)) : ℝ :=
  sSup (freqRadius '' Ψ)

theorem ufcBound_def {d : ℕ} (Ψ : Set (FilterFun d)) :
    ufcBound Ψ = sSup (freqRadius '' Ψ) := by
  rfl

/-- Orthogonal reflection $-I_d \in O_d(\mathbb{R})$. -/
def negOrthogonal (d : ℕ) : Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨-(1 : Matrix (Fin d) (Fin d) ℝ), by simp [Matrix.mem_orthogonalGroup_iff]⟩

@[simp]
theorem coe_negOrthogonal (d : ℕ) :
    (negOrthogonal d : Matrix (Fin d) (Fin d) ℝ) = -1 := by
  rfl

/-- Scalar-times-orthogonal invertible matrix $s \cdot M \in \mathrm{GL}_d(\mathbb{R})$ for
$s \ne 0$ and $M \in O_d(\mathbb{R})$. -/
def scaleOrthogonalGL {d : ℕ} (s : ℝ) (hs : s ≠ 0) (M : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix.GeneralLinearGroup (Fin d) ℝ :=
  ⟨s • (M : Matrix (Fin d) (Fin d) ℝ),
    s⁻¹ • ((M⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ),
    by
      have hM : (M : Matrix (Fin d) (Fin d) ℝ) *
          ((M⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
        simp
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul, hM],
    by
      have hM : ((M⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
          (M : Matrix (Fin d) (Fin d) ℝ) = 1 := by
        simp
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, hM]⟩

@[simp]
theorem coe_scaleOrthogonalGL {d : ℕ} (s : ℝ) (hs : s ≠ 0)
    (M : Matrix.orthogonalGroup (Fin d) ℝ) :
    (scaleOrthogonalGL s hs M : Matrix (Fin d) (Fin d) ℝ) =
      s • (M : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- Transpose automorphism $L \mapsto L^T$ on $\mathrm{GL}_d(\mathbb{R})$. -/
def transposeGL {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Matrix.GeneralLinearGroup (Fin d) ℝ :=
  ⟨(L : Matrix (Fin d) (Fin d) ℝ)ᵀ, ((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ)ᵀ,
    by simp [← Matrix.transpose_mul],
    by simp [← Matrix.transpose_mul]⟩

@[simp]
theorem coe_transposeGL {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (transposeGL L : Matrix (Fin d) (Fin d) ℝ) = (L : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  rfl

/-- Admissibility of a wavelet/scaling-function pair $(\psi, \phi) \in
(L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d))^2$ for $(a, G)$-wavelet scattering: $a > 1$,
$G < O_d(\mathbb{R})$ is a finite subgroup containing $-I_d$, and for almost every
$\xi \in \mathbb{R}^d$,
$|\widehat{\phi}(\xi)|^2 + \sum_{j=1}^\infty \sum_{M \in G}
|\widehat{\psi}(a^{-j} M^{-1} \xi)|^2 = 1$. -/
def IsWaveletAdmissible {d : ℕ} (a : ℝ) (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (ψ φ : FilterFun d) : Prop :=
  1 < a ∧ (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)).Finite ∧ negOrthogonal d ∈ G ∧
  ∀ᵐ ξ : Eucl d ∂volume,
    HasSum (fun j : ℕ ↦ ∑' M : G,
      ‖𝓕 (⇑ψ.1) ((a ^ (-(j + 1 : ℤ))) •
        (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2)
      (1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2)

theorem isWaveletAdmissible_def {d : ℕ} (a : ℝ) (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (ψ φ : FilterFun d) :
    IsWaveletAdmissible a G ψ φ ↔
      1 < a ∧ (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)).Finite ∧ negOrthogonal d ∈ G ∧
      ∀ᵐ ξ : Eucl d ∂volume,
        HasSum (fun j : ℕ ↦ ∑' M : G,
          ‖𝓕 (⇑ψ.1) ((a ^ (-(j + 1 : ℤ))) •
            (((M.1⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) :
              Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ))‖ ^ 2)
          (1 - ‖𝓕 (⇑φ.1) ξ‖ ^ 2) := by
  rfl

/-- Wavelet dilation-rotation index set
$\Lambda(a, G, J) = \{a^j M \mid j \in \mathbb{Z}_{> -J},\, M \in G\} \subseteq
\mathrm{GL}_d(\mathbb{R})$ for $a > 1$. -/
def waveletIndexSet {d : ℕ} (a : ℝ) (ha : 1 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ) :
    Set (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
  {L | ∃ j : ℤ, -J < j ∧ ∃ M : Matrix.orthogonalGroup (Fin d) ℝ, M ∈ G ∧
    L = scaleOrthogonalGL (a ^ j) (zpow_ne_zero j (by linarith)) M}

theorem waveletIndexSet_def {d : ℕ} (a : ℝ) (ha : 1 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ) :
    waveletIndexSet a ha G J =
      {L | ∃ j : ℤ, -J < j ∧ ∃ M : Matrix.orthogonalGroup (Fin d) ℝ, M ∈ G ∧
        L = scaleOrthogonalGL (a ^ j) (zpow_ne_zero j (by linarith)) M} := by
  rfl

/-- Wavelet filter $\psi_L = D_{L^T}^1 \psi$ indexed by $L \in \mathrm{GL}_d(\mathbb{R})$. -/
def waveletFilter {d : ℕ} (ψ : FilterFun d) (L : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    FilterFun d :=
  dilateFilter1 (transposeGL L) ψ

theorem waveletFilter_def {d : ℕ} (ψ : FilterFun d)
    (L : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    waveletFilter ψ L = dilateFilter1 (transposeGL L) ψ := by
  rfl

/-- Low-pass scaling filter $\phi_J = D_{a^{-J} I_d}^1 \phi$ at coarse scale $J \in \mathbb{Z}$. -/
def waveletLowPass {d : ℕ} (a : ℝ) (ha : 1 < a) (J : ℤ) (φ : FilterFun d) : FilterFun d :=
  dilateFilter1 (scaleOrthogonalGL (a ^ (-J)) (zpow_ne_zero (-J) (by linarith)) 1) φ

theorem waveletLowPass_def {d : ℕ} (a : ℝ) (ha : 1 < a) (J : ℤ) (φ : FilterFun d) :
    waveletLowPass a ha J φ =
      dilateFilter1 (scaleOrthogonalGL (a ^ (-J)) (zpow_ne_zero (-J) (by linarith)) 1) φ := by
  rfl

/-- Wavelet high-pass filter set
$\mathrm{Wav}(\psi, a, G, J) = \{\psi_L \mid L \in \Lambda(a, G, J)\}$. -/
def waveletSet {d : ℕ} (ψ : FilterFun d) (a : ℝ) (ha : 1 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ) : Set (FilterFun d) :=
  waveletFilter ψ '' waveletIndexSet a ha G J

theorem waveletSet_def {d : ℕ} (ψ : FilterFun d) (a : ℝ) (ha : 1 < a)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ) :
    waveletSet ψ a ha G J = waveletFilter ψ '' waveletIndexSet a ha G J := by
  rfl

/-- Wavelet-generated filter-bank predicate: there exist $a > 1$, a finite subgroup
$G < O_d(\mathbb{R})$ with $-I_d \in G$, $J \in \mathbb{Z}$, and an $(a, G)$-admissible pair
$(\psi, \phi)$ such that $\Psi = \mathrm{Wav}(\psi, a, G, J)$. -/
def IsWaveletGenerated {d : ℕ} (Ψ : Set (FilterFun d)) : Prop :=
  ∃ (a : ℝ) (ha : 1 < a) (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ)
    (ψ φ : FilterFun d),
    IsWaveletAdmissible a G ψ φ ∧ Ψ = waveletSet ψ a ha G J

theorem isWaveletGenerated_def {d : ℕ} (Ψ : Set (FilterFun d)) :
    IsWaveletGenerated Ψ ↔
      ∃ (a : ℝ) (ha : 1 < a) (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (J : ℤ)
        (ψ φ : FilterFun d),
        IsWaveletAdmissible a G ψ φ ∧ Ψ = waveletSet ψ a ha G J := by
  rfl

/-- Finite mixed $(\ell^1, L^2(\mathbb{R}^d))$ scattering norm predicate
$\sum_{N=0}^\infty \sqrt{W_N[\Psi](f)} < \infty$. -/
def HasFiniteMixedScatteringNorm {d : ℕ} (Ψ : Set (FilterFun d)) (f : L2Signal d) : Prop :=
  Summable (fun N : ℕ ↦ Real.sqrt (energyRemainder Ψ N f))

theorem hasFiniteMixedScatteringNorm_def {d : ℕ} (Ψ : Set (FilterFun d)) (f : L2Signal d) :
    HasFiniteMixedScatteringNorm Ψ f ↔
      Summable (fun N : ℕ ↦ Real.sqrt (energyRemainder Ψ N f)) := by
  rfl

end Papers.arxiv_2406_05121
