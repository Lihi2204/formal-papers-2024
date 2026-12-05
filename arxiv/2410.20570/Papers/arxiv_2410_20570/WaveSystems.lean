module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v1), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Papers.arxiv_2410_20570.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Plane-Wave Amplitude Systems, Spectral Dichotomy, and Non-Normality

Section 5 of Benzi, La Pegna, and Mariano (`arXiv:2410.20570v1`, `MB_DLP_PMM.tex` lines 465–714):
plane-wave reduction of the Navier–phason PDEs, projector algebra of `dirProj`, the
$6 \times 6$ systems of Sections 5.1–5.2 with Weyl bounds, Errata Note 3 (`MB_DLP_PMM.tex` line
592), and
repaired stability, and the $9 \times 9$ systems of Sections 5.3–5.4
with unconditional non-normality under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_20570

open InnerProductSpace Laplacian Matrix MeasureTheory NormedSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Plane-Wave Ansatz and Spatial Differential Operators -/

/-- Real plane-wave field. -/
def planeWaveField (uAmp : Vec3C) (k : ℝ) (n x₀ x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ((uAmp i) * Complex.exp (Complex.I * ((k * ⟪n, x - x₀⟫_ℝ : ℝ) : ℂ))).re
theorem planeWaveField_def (uAmp : Vec3C) (k : ℝ) (n x₀ x : Vec3) :
    planeWaveField uAmp k n x₀ x = WithLp.toLp 2 fun i ↦
      ((uAmp i) * Complex.exp (Complex.I * ((k * ⟪n, x - x₀⟫_ℝ : ℝ) : ℂ))).re := by rfl
@[simp] theorem planeWaveField_apply (uAmp : Vec3C) (k : ℝ) (n x₀ x : Vec3) (i : Fin 3) :
    planeWaveField uAmp k n x₀ x i =
      ((uAmp i) * Complex.exp (Complex.I * ((k * ⟪n, x - x₀⟫_ℝ : ℝ) : ℂ))).re := by rfl
private lemma hasFDerivAt_planeWaveField (uAmp : Vec3C) (k : ℝ) (n x₀ x : Vec3) :
    HasFDerivAt (planeWaveField uAmp k n x₀)
      ((innerSL ℝ n).smulRight (planeWaveField ((Complex.I * (k : ℂ)) • uAmp) k n x₀ x)) x := by
  have hcs (w : Vec3C) (y : Vec3) : planeWaveField w k n x₀ y =
      Real.cos (k * ⟪n, y - x₀⟫_ℝ) • (WithLp.toLp 2 fun i ↦ (w i).re) -
        Real.sin (k * ⟪n, y - x₀⟫_ℝ) • (WithLp.toLp 2 fun i ↦ (w i).im) := by
    ext i; rw [planeWaveField_apply, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  let θ : Vec3 → ℝ := fun y ↦ k * ⟪n, y - x₀⟫_ℝ
  have hθ : HasFDerivAt θ (k • innerSL ℝ n) x := by
    simpa [θ] using
      ((innerSL ℝ n).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_mul k
  let uRe : Vec3 := WithLp.toLp 2 fun i ↦ (uAmp i).re
  let uIm : Vec3 := WithLp.toLp 2 fun i ↦ (uAmp i).im
  have hdiff := (((Real.hasDerivAt_cos (θ x)).comp_hasFDerivAt x hθ).smul_const uRe).sub
    (((Real.hasDerivAt_sin (θ x)).comp_hasFDerivAt x hθ).smul_const uIm)
  rw [show ((fun y ↦ (Real.cos ∘ θ) y • uRe) - fun y ↦ (Real.sin ∘ θ) y • uIm) =
    planeWaveField uAmp k n x₀ from funext fun y ↦ (hcs uAmp y).symm] at hdiff
  refine hdiff.congr_fderiv (by
    ext v i; rw [sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, hcs]
    simp only [smul_apply, innerSL_apply_apply, θ, uRe, uIm, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring)
private lemma planeWaveField_add (u₁ u₂ : Vec3C) (k : ℝ) (n x₀ x : Vec3) :
    planeWaveField (u₁ + u₂) k n x₀ x =
      planeWaveField u₁ k n x₀ x + planeWaveField u₂ k n x₀ x := by ext i; simp [add_mul]
private lemma planeWaveField_real_smul (c : ℝ) (uAmp : Vec3C) (k : ℝ) (n x₀ x : Vec3) :
    planeWaveField ((c : ℂ) • uAmp) k n x₀ x = c • planeWaveField uAmp k n x₀ x := by
  ext i; simp [mul_assoc]
private lemma sum_sq_of_norm_eq_one {n : Vec3} (hn : ‖n‖ = 1) : ∑ k : Fin 3, n k * n k = 1 := by
  have hnsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnsq; simpa [Real.norm_eq_abs, sq_abs, sq] using hnsq
private lemma toComplex_real_smul {m n : Type*} (r : ℝ) (A : Matrix m n ℝ) :
    (r • A).toComplex = (r : ℂ) • A.toComplex := Matrix.toComplex_smul_real (𝕜 := ℝ) r A
private lemma toComplex_affine_dirProj (a b : ℝ) (n : Vec3) :
    (a • (1 : Mat3) + b • dirProj n).toComplex =
      (a : ℂ) • (1 : Mat3C) + (b : ℂ) • (dirProj n).toComplex := by
  rw [Matrix.toComplex_add, toComplex_real_smul, toComplex_real_smul, Matrix.toComplex_one]
private lemma I_mul_ofReal_sq (k : ℝ) :
    (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ)) = -(k ^ 2 : ℂ) := by
  rw [show (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ)) = Complex.I ^ 2 * (k : ℂ) ^ 2 by ring,
    Complex.I_sq]; ring

/-- Spatial Laplacian of `planeWaveField` along a unit propagation direction `‖n‖ = 1`. -/
theorem laplacian_planeWaveField (uAmp : Vec3C) (k : ℝ) {n : Vec3} (hn : ‖n‖ = 1) (x₀ x : Vec3) :
    Δ (planeWaveField uAmp k n x₀) x = planeWaveField ((-(k ^ 2) : ℂ) • uAmp) k n x₀ x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hfd : fderiv ℝ (planeWaveField uAmp k n x₀) = fun y ↦ (innerSL ℝ n).smulRight
      (planeWaveField ((Complex.I * (k : ℂ)) • uAmp) k n x₀ y) := by
    ext y v i; exact congrArg (fun L ↦ L v i) (hasFDerivAt_planeWaveField uAmp k n x₀ y).fderiv
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (planeWaveField uAmp k n x₀)) x := by
    rw [hfd]; exact ((ContinuousLinearMap.smulRightL ℝ Vec3 Vec3 (innerSL ℝ n)).hasFDerivAt.comp x
      (hasFDerivAt_planeWaveField ((Complex.I * (k : ℂ)) • uAmp) k n x₀ x)).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
  have hterm : ∀ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (planeWaveField uAmp k n x₀) y (b j)) x
      (b j) = (n j * n j) • planeWaveField ((-(k ^ 2) : ℂ) • uAmp) k n x₀ x := fun j ↦ by
    rw [show (fun y ↦ fderiv ℝ (planeWaveField uAmp k n x₀) y (b j)) =
      n j • planeWaveField ((Complex.I * (k : ℂ)) • uAmp) k n x₀ by
        ext y i; rw [hfd, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right],
      ((hasFDerivAt_planeWaveField ((Complex.I * (k : ℂ)) • uAmp) k n x₀ x).const_smul
        (n j)).fderiv]
    simp [b, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, I_mul_ofReal_sq]
  simp_rw [hterm, ← Finset.sum_smul, sum_sq_of_norm_eq_one hn, one_smul]

/-- Spatial gradient-of-divergence $\nabla(\mathrm{div}\,\cdot)$ of `planeWaveField`. -/
theorem gradDivVec3_planeWaveField (uAmp : Vec3C) (k : ℝ) (n x₀ x : Vec3) :
    gradDivVec3 (planeWaveField uAmp k n x₀) x = planeWaveField
      ((-(k ^ 2) : ℂ) • WithLp.toLp 2 ((dirProj n).toComplex *ᵥ uAmp.ofLp)) k n x₀ x := by
  have hdiv : MeasureTheory.fderivDivergence (planeWaveField uAmp k n x₀) =
      ⇑(innerSL ℝ n) ∘ planeWaveField ((Complex.I * (k : ℂ)) • uAmp) k n x₀ := by
    ext y; rw [MeasureTheory.fderivDivergence_apply, Function.comp_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hproj := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (planeWaveField uAmp k n x₀ y) j).comp y
      (hasFDerivAt_planeWaveField uAmp k n x₀ y)
    change (fderiv ℝ ((fun f : Vec3 ↦ f.ofLp j) ∘ planeWaveField uAmp k n x₀) y)
      (EuclideanSpace.single j 1) = _; rw [hproj.fderiv]
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.smul_apply, smul_eq_mul]; ring
  ext i; rw [gradDivVec3_apply, hdiv, ((innerSL ℝ n).hasFDerivAt.comp x
    (hasFDerivAt_planeWaveField ((Complex.I * (k : ℂ)) • uAmp) k n x₀ x)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    real_inner_smul_right, smul_smul, I_mul_ofReal_sq]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, planeWaveField_apply, PiLp.smul_apply, mulVec,
    Matrix.toComplex_apply, dirProj_apply, RCLike.re_to_real, RCLike.im_to_real,
    Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -(k ^ 2 : ℂ) * (((n i * n j : ℝ) : ℂ) * uAmp j) =
    ((n i * n j : ℝ) : ℂ) * (-(k ^ 2 : ℂ) * uAmp j) by push_cast; ring,
    mul_assoc (((n i * n j : ℝ) : ℂ)), Complex.re_ofReal_mul]; ring

/-- Spatial Fourier injectivity for `planeWaveField` at `k ≠ 0` and `‖n‖ = 1`. -/
theorem planeWaveField_eq_zero_iff (w : Vec3C) {k : ℝ} (hk : k ≠ 0) {n : Vec3} (hn : ‖n‖ = 1)
    (x₀ : Vec3) : (∀ x : Vec3, planeWaveField w k n x₀ x = 0) ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun hw x ↦ by ext i; simp [hw]⟩
  ext i
  have h0 : (w i).re = 0 := by
    simpa [planeWaveField_apply] using congrArg (fun v : Vec3 ↦ v i) (h x₀)
  have h1 := congrArg (fun v : Vec3 ↦ v i) (h (x₀ + (Real.pi / (2 * k)) • n))
  rw [planeWaveField_apply, show k * ⟪n, x₀ + (Real.pi / (2 * k)) • n - x₀⟫_ℝ = Real.pi / 2 by
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
        mul_one]; field_simp [hk],
    mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
  simp only [PiLp.zero_apply, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, neg_eq_zero] at h1
  exact Complex.ext h0 h1
private lemma planeWaveField_eq_iff (w₁ w₂ : Vec3C) {k : ℝ} (hk : k ≠ 0) {n : Vec3} (hn : ‖n‖ = 1)
    (x₀ : Vec3) :
    (∀ x : Vec3, planeWaveField w₁ k n x₀ x = planeWaveField w₂ k n x₀ x) ↔ w₁ = w₂ := by
  have hsub (x : Vec3) : planeWaveField (w₁ - w₂) k n x₀ x =
      planeWaveField w₁ k n x₀ x - planeWaveField w₂ k n x₀ x := by ext i; simp [sub_mul]
  rw [← sub_eq_zero, ← planeWaveField_eq_zero_iff (w₁ - w₂) hk hn x₀]; simp_rw [hsub, sub_eq_zero]
private def planeWaveCLM (k : ℝ) (n x₀ x : Vec3) : Vec3C →L[ℝ] Vec3 where
  toFun u := planeWaveField u k n x₀ x; map_add' u₁ u₂ := planeWaveField_add u₁ u₂ k n x₀ x
  map_smul' c u := by simpa [Complex.real_smul] using planeWaveField_real_smul c u k n x₀ x
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    Complex.continuous_re.comp ((PiLp.continuous_apply 2 _ i).mul continuous_const)
private lemma deriv_planeWaveField {f : ℝ → Vec3C} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (k : ℝ) (n x₀ x : Vec3) :
    deriv (fun s ↦ planeWaveField (f s) k n x₀ x) t = planeWaveField (deriv f t) k n x₀ x :=
  ((planeWaveCLM k n x₀ x).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
private lemma planeWave_op_comb (a b k : ℝ) {n : Vec3} (hn : ‖n‖ = 1) (u₀ : Vec3C) (x₀ x : Vec3) :
    a • Δ (planeWaveField u₀ k n x₀) x + b • gradDivVec3 (planeWaveField u₀ k n x₀) x =
      planeWaveField (WithLp.toLp 2 ((-(k ^ 2 : ℂ)) •
        (((a : ℂ) • (1 : Mat3C) + (b : ℂ) • (dirProj n).toComplex) *ᵥ u₀.ofLp))) k n x₀ x := by
  rw [laplacian_planeWaveField u₀ k hn, gradDivVec3_planeWaveField, ← planeWaveField_real_smul,
    ← planeWaveField_real_smul, ← planeWaveField_add]
  congr 1; ext i; simp [add_mulVec, smul_mulVec]; ring
private lemma planeWave_four_op (a₁ b₁ a₂ b₂ k : ℝ) {n : Vec3} (hn : ‖n‖ = 1)
    (u₀ ν₀ : Vec3C) (x₀ x : Vec3) :
    a₁ • Δ (planeWaveField u₀ k n x₀) x + b₁ • gradDivVec3 (planeWaveField u₀ k n x₀) x +
        a₂ • Δ (planeWaveField ν₀ k n x₀) x + b₂ • gradDivVec3 (planeWaveField ν₀ k n x₀) x =
      planeWaveField (WithLp.toLp 2 ((-(k ^ 2 : ℂ)) •
        ((((a₁ : ℂ) • (1 : Mat3C) + (b₁ : ℂ) • (dirProj n).toComplex) *ᵥ u₀.ofLp) +
          (((a₂ : ℂ) • (1 : Mat3C) + (b₂ : ℂ) • (dirProj n).toComplex) *ᵥ ν₀.ofLp))))
        k n x₀ x := by
  rw [add_assoc (_ + _), planeWave_op_comb _ _ k hn, planeWave_op_comb _ _ k hn,
    ← planeWaveField_add]; congr 1; ext i; simp; ring

/-- Plane-wave momentum balance PDE equivalence. -/
theorem planeWave_momentum_iff (lam mu chi alpha rho k : ℝ) {n : Vec3} (hn : ‖n‖ = 1)
    (hrho : 0 < rho) (hk : k ≠ 0) (x₀ : Vec3) {uAmp νAmp : ℝ → Vec3C} {t : ℝ}
    (hu₁ : Differentiable ℝ uAmp) (hu₂ : DifferentiableAt ℝ (deriv uAmp) t) :
    (∀ x : Vec3, rho • deriv (deriv (fun s ↦ planeWaveField (uAmp s) k n x₀ x)) t =
      momentumRHS mu (lam + mu) chi alpha
        (planeWaveField (uAmp t) k n x₀) (planeWaveField (νAmp t) k n x₀) x) ↔
      (deriv (deriv uAmp) t).ofLp = (waveK1 lam mu rho k n).toComplex *ᵥ (uAmp t).ofLp +
        ((1 / rho : ℝ) : ℂ) • ((waveK2 chi alpha k n).toComplex *ᵥ (νAmp t).ofLp) := by
  have hd2 (x : Vec3) : deriv (deriv (fun s ↦ planeWaveField (uAmp s) k n x₀ x)) t =
      planeWaveField (deriv (deriv uAmp) t) k n x₀ x := by
    rw [show deriv (fun s ↦ planeWaveField (uAmp s) k n x₀ x) =
      fun s ↦ planeWaveField (deriv uAmp s) k n x₀ x from
        funext fun s ↦ deriv_planeWaveField (hu₁ s) k n x₀ x, deriv_planeWaveField hu₂ k n x₀ x]
  simp_rw [hd2, ← planeWaveField_real_smul, momentumRHS_def,
    planeWave_four_op mu (lam + mu) chi alpha k hn, planeWaveField_eq_iff _ _ hk hn x₀]
  have hrhoC : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrho.ne'
  rw [PiLp.ext_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [waveK1_def, waveK2_def, toComplex_real_smul, toComplex_real_smul,
    toComplex_affine_dirProj, toComplex_affine_dirProj]
  simp only [PiLp.smul_apply, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one]
  exact ⟨fun h ↦ by
      rw [← mul_div_cancel_left₀ ((deriv (deriv uAmp) t).ofLp i) hrhoC, h]
      field_simp [hrhoC]; ring,
    fun h ↦ by rw [h]; field_simp [hrhoC]; ring⟩

/-- Plane-wave microstructural diffusion PDE equivalence. -/
theorem planeWave_diffusion_iff (chi alpha zeta gamma k0 ς k : ℝ) {n : Vec3} (hn : ‖n‖ = 1)
    (hk : k ≠ 0) (x₀ : Vec3) {uAmp νAmp : ℝ → Vec3C} {t : ℝ} (hν : DifferentiableAt ℝ νAmp t) :
    (∀ x : Vec3, selfActionLinear k0 ς (planeWaveField (νAmp t) k n x₀ x)
        (deriv (fun s ↦ planeWaveField (νAmp s) k n x₀ x) t) = diffusionRHS chi alpha zeta gamma
        (planeWaveField (uAmp t) k n x₀) (planeWaveField (νAmp t) k n x₀) x) ↔
      (ς : ℂ) • (deriv νAmp t).ofLp + (k0 : ℂ) • (νAmp t).ofLp =
        (waveK2 chi alpha k n).toComplex *ᵥ (uAmp t).ofLp - ((k ^ 2 : ℝ) : ℂ) •
          (((zeta : ℂ) • (1 : Mat3C) + (gamma : ℂ) • (dirProj n).toComplex) *ᵥ (νAmp t).ofLp) := by
  have hlhs (x : Vec3) : selfActionLinear k0 ς (planeWaveField (νAmp t) k n x₀ x)
      (deriv (fun s ↦ planeWaveField (νAmp s) k n x₀ x) t) =
      planeWaveField ((k0 : ℂ) • νAmp t + (ς : ℂ) • deriv νAmp t) k n x₀ x := by
    rw [selfActionLinear_apply, deriv_planeWaveField hν k n x₀ x,
      ← planeWaveField_real_smul, ← planeWaveField_real_smul, ← planeWaveField_add]
  simp_rw [hlhs, diffusionRHS_def, planeWave_four_op chi alpha zeta gamma k hn,
    planeWaveField_eq_iff _ _ hk hn x₀, PiLp.ext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_; rw [waveK2_def, toComplex_real_smul, toComplex_affine_dirProj]
  simp only [PiLp.add_apply, PiLp.smul_apply, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-! ### Orthogonal Projector Algebra of `dirProj` -/

/-- The rank-one tensor $\mathbf{n} \otimes \mathbf{n}$ is symmetric. -/
theorem isSymm_dirProj (n : Vec3) : (dirProj n).IsSymm := by ext i j; simp [mul_comm]
private lemma isSymm_smul_affine_dirProj (c a b : ℝ) (n : Vec3) :
    (c • (a • (1 : Mat3) + b • dirProj n)).IsSymm :=
  ((Matrix.isSymm_one.smul a).add ((isSymm_dirProj n).smul b)).smul c
private lemma dirProj_mulVec (n v : Vec3) : dirProj n *ᵥ v.ofLp = ⟪n, v⟫_ℝ • n.ofLp := by
  ext i; rw [mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dirProj_apply, star_trivial, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For a unit direction `‖n‖ = 1`, `dirProj n` is idempotent. -/
theorem dirProj_mul_self {n : Vec3} (hn : ‖n‖ = 1) : dirProj n * dirProj n = dirProj n := by
  ext i j; rw [Matrix.mul_apply]; simp only [dirProj_apply]
  rw [show (∑ k : Fin 3, n i * n k * (n k * n j)) = (n i * n j) * ∑ k : Fin 3, n k * n k by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_sq_of_norm_eq_one hn, mul_one]

/-- For a unit direction `‖n‖ = 1`, $\mathrm{tr}(\mathbf{n} \otimes \mathbf{n}) = 1$. -/
theorem trace_dirProj_of_norm_eq_one {n : Vec3} (hn : ‖n‖ = 1) : (dirProj n).trace = 1 := by
  rw [Matrix.trace]; simpa [dirProj_apply] using sum_sq_of_norm_eq_one hn

/-- Multiplication law for $a I + b (\mathbf{n} \otimes \mathbf{n})$ when `‖n‖ = 1`. -/
theorem affine_dirProj_mul {n : Vec3} (hn : ‖n‖ = 1) (a b c d : ℝ) :
    (a • (1 : Mat3) + b • dirProj n) * (c • (1 : Mat3) + d • dirProj n) =
      (a * c) • (1 : Mat3) + (a * d + b * c + b * d) • dirProj n := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    dirProj_mul_self hn]; ext i j; simp; ring
private lemma affine_dirProj_comm (n : Vec3) (a b c d : ℝ) :
    (a • (1 : Mat3) + b • dirProj n) * (c • (1 : Mat3) + d • dirProj n) =
      (c • (1 : Mat3) + d • dirProj n) * (a • (1 : Mat3) + b • dirProj n) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext i j; simp; ring
private lemma affine_dirProj_mul_inv {n : Vec3} (hn : ‖n‖ = 1) {a b : ℝ} (ha : a ≠ 0)
    (hab : a + b ≠ 0) : (a • (1 : Mat3) + b • dirProj n) *
      (a⁻¹ • (1 : Mat3) + ((a + b)⁻¹ - a⁻¹) • dirProj n) = 1 := by
  rw [affine_dirProj_mul hn, mul_inv_cancel₀ ha, one_smul,
    show a * ((a + b)⁻¹ - a⁻¹) + b * a⁻¹ + b * ((a + b)⁻¹ - a⁻¹) = 0 by
      field_simp [ha, hab]; ring, zero_smul, add_zero]

/-- Explicit inverse of $a I + b (\mathbf{n} \otimes \mathbf{n})$ for `‖n‖ = 1`, `a, a+b ≠ 0`. -/
theorem inv_affine_dirProj {n : Vec3} (hn : ‖n‖ = 1) {a b : ℝ} (ha : a ≠ 0) (hab : a + b ≠ 0) :
    (a • (1 : Mat3) + b • dirProj n)⁻¹ = a⁻¹ • (1 : Mat3) + ((a + b)⁻¹ - a⁻¹) • dirProj n :=
  Matrix.inv_eq_right_inv (affine_dirProj_mul_inv hn ha hab)

/-- Longitudinal eigenvalue `a + b` of $a I + b (\mathbf{n} \otimes \mathbf{n})$ along `n`. -/
theorem affine_dirProj_mulVec_self {n : Vec3} (hn : ‖n‖ = 1) (a b : ℝ) :
    (a • (1 : Mat3) + b • dirProj n) *ᵥ n.ofLp = (a + b) • n.ofLp := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dirProj_mulVec,
    real_inner_self_eq_norm_sq, hn, one_pow, one_smul, add_smul]

/-- Transverse eigenvalue `a` of $a I + b (\mathbf{n} \otimes \mathbf{n})$ when `⟪n, w⟫ = 0`. -/
theorem affine_dirProj_mulVec_of_inner_eq_zero (n : Vec3) {w : Vec3} (hw : ⟪n, w⟫_ℝ = 0)
    (a b : ℝ) : (a • (1 : Mat3) + b • dirProj n) *ᵥ w.ofLp = a • w.ofLp := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dirProj_mulVec, hw, zero_smul, smul_zero,
    add_zero]

/-- The transverse plane `(ℝ ∙ n)ᗮ` orthogonal to a unit vector `n : Vec3` has dimension `2`. -/
theorem finrank_orthogonal_span_unit {n : Vec3} (hn : ‖n‖ = 1) :
    Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by
  have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hn
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
  rw [finrank_span_singleton hn0, finrank_euclideanSpace, Fintype.card_fin] at hsum; omega
private lemma mem_spectrum_toComplex_of_mulVec_eq {M : Mat3} {r : ℝ} {v : Vec3}
    (hv : ‖v‖ = 1) (heig : M *ᵥ v.ofLp = r • v.ofLp) : (r : ℂ) ∈ spectrum ℂ M.toComplex := by
  let vC : Fin 3 → ℂ := fun i ↦ (v i : ℂ)
  have hvC0 : vC ≠ 0 := fun h0 ↦ by
    have : v = 0 := by ext i; exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
    simp [this] at hv
  have hker : ((r : ℂ) • (1 : Mat3C) - M.toComplex) *ᵥ vC = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]; ext i; have hi := congrFun heig i
    simp only [Matrix.toComplex_real, mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, vC, smul_eq_mul] at hi ⊢
    rw [show (r : ℂ) * (v.ofLp i : ℂ) - ∑ j : Fin 3, (M i j : ℂ) * (v.ofLp j : ℂ) =
      ((r * v.ofLp i - ∑ j : Fin 3, M i j * v.ofLp j : ℝ) : ℂ) by push_cast; rfl,
      hi, sub_self, Complex.ofReal_zero]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; rintro hu
  rcases isUnit_iff_exists_inv'.mp hu with ⟨B, hB⟩
  exact hvC0 (by rw [← one_mulVec vC, ← hB, ← mulVec_mulVec, hker, mulVec_zero])

/-- Exact complex spectrum of $a I + b (\mathbf{n} \otimes \mathbf{n})$ for `‖n‖ = 1`. -/
theorem spectrum_affine_dirProj_toComplex {n : Vec3} (hn : ‖n‖ = 1) (a b : ℝ) :
    spectrum ℂ (a • (1 : Mat3) + b • dirProj n).toComplex = {(a : ℂ), ((a + b : ℝ) : ℂ)} := by
  let P : Mat3C := (dirProj n).toComplex
  have hP2 : P * P = P := by dsimp [P]; rw [← Matrix.toComplex_mul, dirProj_mul_self hn]
  have hmulC (c₁ d₁ c₂ d₂ : ℂ) : (c₁ • (1 : Mat3C) + d₁ • P) * (c₂ • (1 : Mat3C) + d₂ • P) =
      (c₁ * c₂) • (1 : Mat3C) + (c₁ * d₂ + d₁ * c₂ + d₁ * d₂) • P := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP2]
    ext i j; simp; ring
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro hz; by_contra hne; push Not at hne; rcases hne with ⟨hza, hzab⟩
    have hd1 := sub_ne_zero.mpr hza; have hd2 := sub_ne_zero.mpr hzab
    let Q : Mat3C :=
      (z - (a : ℂ))⁻¹ • (1 : Mat3C) + ((z - ((a + b : ℝ) : ℂ))⁻¹ - (z - (a : ℂ))⁻¹) • P
    have hmul : (z • (1 : Mat3C) - (a • (1 : Mat3) + b • dirProj n).toComplex) * Q = 1 := by
      rw [show z • (1 : Mat3C) - (a • (1 : Mat3) + b • dirProj n).toComplex =
        (z - (a : ℂ)) • (1 : Mat3C) + (-(b : ℂ)) • P by
          rw [toComplex_affine_dirProj]; ext i j; simp [P]; ring,
        hmulC, mul_inv_cancel₀ hd1, one_smul,
        show (z - (a : ℂ)) * ((z - ((a + b : ℝ) : ℂ))⁻¹ - (z - (a : ℂ))⁻¹) +
          (-(b : ℂ)) * (z - (a : ℂ))⁻¹ +
          (-(b : ℂ)) * ((z - ((a + b : ℝ) : ℂ))⁻¹ - (z - (a : ℂ))⁻¹) = 0 by
            push_cast at hd2 ⊢; field_simp [hd1, hd2]; ring, zero_smul, add_zero]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz
    exact hz (isUnit_iff_exists_inv.mpr ⟨Q, hmul⟩)
  · rintro (rfl | rfl)
    · have hpos : 0 < Module.finrank ℝ (ℝ ∙ n)ᗮ := by rw [finrank_orthogonal_span_unit hn]; omega
      obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      have hw1 : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hv0 (Subtype.ext h))]
      have hwn : ⟪n, (‖v‖⁻¹ : ℝ) • v⟫_ℝ = 0 := by
        rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv,
          mul_zero]
      exact mem_spectrum_toComplex_of_mulVec_eq hw1
        (affine_dirProj_mulVec_of_inner_eq_zero n hwn a b)
    · exact mem_spectrum_toComplex_of_mulVec_eq hn (affine_dirProj_mulVec_self hn a b)
private lemma isHermitian_of_isSymm {K : Mat3} (hK : K.IsSymm) : K.IsHermitian := by
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma isSymm_of_isHermitian {K : Mat3} (hK : K.IsHermitian) : K.IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hK
private lemma mem_spectrum_toComplex_iff_exists_eigenvalue {K : Mat3} (hK : K.IsSymm) (μ : ℂ) :
    μ ∈ spectrum ℂ K.toComplex ↔
      ∃ i : Fin 3, μ = ((isHermitian_of_isSymm hK).eigenvalues i : ℂ) := by
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, (isHermitian_of_isSymm hK).charpoly_eq,
    map_prod]; simp [Polynomial.aeval_X, sub_eq_zero, Finset.prod_eq_zero_iff]

/-! ### Section 5.1: Wave Evolution in the Absence of Self-Action -/

private lemma eliminate_micro_amplitude {n : Vec3} (hn : ‖n‖ = 1) {a b : ℝ}
    (ha : a ≠ 0) (hab : a + b ≠ 0) (rho : ℝ) (K₁ K₂ Mu : Mat3) {u ν uDDot : Fin 3 → ℝ}
    (hmicro : (a • (1 : Mat3) + b • dirProj n) *ᵥ ν = -(Mu *ᵥ u))
    (hmacro : uDDot = K₁ *ᵥ u + (1 / rho) • (K₂ *ᵥ ν)) :
    uDDot = (K₁ - (1 / rho) •
      (K₂ * ((a⁻¹ • (1 : Mat3) + ((a + b)⁻¹ - a⁻¹) • dirProj n) * Mu))) *ᵥ u := by
  let Mν : Mat3 := a • (1 : Mat3) + b • dirProj n
  have hleft : Mν⁻¹ * Mν = 1 := by
    dsimp only [Mν]; rw [inv_affine_dirProj hn ha hab, affine_dirProj_comm]
    exact affine_dirProj_mul_inv hn ha hab
  have hν : ν = -((Mν⁻¹ * Mu) *ᵥ u) := by
    rw [← one_mulVec ν, ← hleft, ← mulVec_mulVec, hmicro, mulVec_neg, mulVec_mulVec]
  rw [hmacro, hν, mulVec_neg, smul_neg, ← sub_eq_add_neg, mulVec_mulVec, ← smul_mulVec,
    ← sub_mulVec]; dsimp only [Mν]; rw [inv_affine_dirProj hn ha hab]

/-- Section 5.1 elimination. -/
theorem noSelfAction_elimination (lam mu zeta gamma chi alpha rho k : ℝ) {n : Vec3}
    (hn : ‖n‖ = 1) (hrho : 0 < rho) (hzeta : zeta ≠ 0) (hzg : zeta + gamma ≠ 0)
    {u ν uDDot : Fin 3 → ℝ}
    (hmicro : (zeta • (1 : Mat3) + gamma • dirProj n) *ᵥ ν =
      -((chi • (1 : Mat3) + alpha • dirProj n) *ᵥ u))
    (hmacro : uDDot = waveK1 lam mu rho k n *ᵥ u + (1 / rho) • (waveK2 chi alpha k n *ᵥ ν)) :
    uDDot = stiffnessNoSelf lam mu zeta gamma chi alpha rho k n *ᵥ u := by
  rw [eliminate_micro_amplitude hn hzeta hzg rho _ _ _ hmicro hmacro]; congr 1
  rw [waveK1_def, waveK2_def, affine_dirProj_mul hn, stiffnessNoSelf_def, smul_mul_assoc,
    affine_dirProj_mul hn]; have hrho0 := hrho.ne'
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    dirProj_apply, smul_eq_mul]; field_simp [hrho0, hzeta, hzg]; ring

/-- First-order $6 \times 6$ state-space reduction. -/
theorem waveMatrix6_deriv_iff (K : Mat3) {u v : ℝ → (Fin 3 → ℝ)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ Sum.elim (u s) (v s)) t = waveMatrix6 K *ᵥ Sum.elim (u t) (v t) ↔
      deriv u t = v t ∧ deriv v t = K *ᵥ u t := by
  have hq : ∀ idx : Idx6, DifferentiableAt ℝ (fun s ↦ Sum.elim (u s) (v s) idx) t := by
    rintro (i | i); exacts [differentiableAt_pi.mp hu i, differentiableAt_pi.mp hv i]
  rw [show deriv (fun s ↦ Sum.elim (u s) (v s)) t = Sum.elim (deriv u t) (deriv v t) by
      ext (i | i) <;> [rw [deriv_pi hq, deriv_pi (differentiableAt_pi.mp hu)];
        rw [deriv_pi hq, deriv_pi (differentiableAt_pi.mp hv)]] <;> rfl,
    show waveMatrix6 K *ᵥ Sum.elim (u t) (v t) = Sum.elim (v t) (K *ᵥ u t) by
      rw [waveMatrix6_def, Matrix.fromBlocks_mulVec]; simp]
  exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Outer Gram identity $A A^\top = \mathrm{diag}(I, \mathbb{K} \mathbb{K}^\top)$ (line 532). -/
theorem waveMatrix6_mul_transpose (K : Mat3) :
    waveMatrix6 K * (waveMatrix6 K)ᵀ = Matrix.fromBlocks 1 0 0 (K * Kᵀ) := by
  rw [waveMatrix6_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp

/-- Inner Gram identity $A^\top A = \mathrm{diag}(\mathbb{K}^\top \mathbb{K}, I)$ (line 542). -/
theorem transpose_mul_waveMatrix6 (K : Mat3) :
    (waveMatrix6 K)ᵀ * waveMatrix6 K = Matrix.fromBlocks (Kᵀ * K) 0 0 1 := by
  rw [waveMatrix6_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp

/-- Square identity $A^2 = \mathrm{diag}(\mathbb{K}, \mathbb{K})$ (line 555). -/
theorem waveMatrix6_sq (K : Mat3) : waveMatrix6 K ^ 2 = Matrix.fromBlocks K 0 0 K := by
  rw [sq, waveMatrix6_def, Matrix.fromBlocks_multiply]; simp

/-- Exact normality characterization for `waveMatrix6 K`. -/
theorem isStarNormal_waveMatrix6_iff (K : Mat3) :
    IsStarNormal (waveMatrix6 K) ↔ Kᵀ * K = 1 ∧ K * Kᵀ = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨?_⟩⟩
  · have hc : (waveMatrix6 K)ᵀ * waveMatrix6 K = waveMatrix6 K * (waveMatrix6 K)ᵀ := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        h.star_comm_self.eq
    rw [transpose_mul_waveMatrix6, waveMatrix6_mul_transpose, Matrix.fromBlocks_inj] at hc
    exact ⟨hc.1, hc.2.2.2.symm⟩
  · rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul_waveMatrix6,
      waveMatrix6_mul_transpose, h1, h2]

/-- For symmetric $\mathbb{K}$, `waveMatrix6 K` is normal if and only if $\mathbb{K}^2 = I$. -/
theorem isStarNormal_waveMatrix6_iff_sq_eq_one {K : Mat3} (hK : K.IsSymm) :
    IsStarNormal (waveMatrix6 K) ↔ K ^ 2 = 1 := by
  rw [isStarNormal_waveMatrix6_iff, hK.eq, ← sq, and_self]

/-- Non-normality of `waveMatrix6 K` when symmetric $\mathbb{K}$ satisfies $K^2 \neq I$. -/
theorem not_isStarNormal_waveMatrix6 {K : Mat3} (hK : K.IsSymm) (hK2 : K ^ 2 ≠ 1) :
    ¬ IsStarNormal (waveMatrix6 K) := mt (isStarNormal_waveMatrix6_iff_sq_eq_one hK).mp hK2

/-- Exact square-root spectrum of `waveMatrix6 K` (line 560). -/
theorem spectrum_waveMatrix6_toComplex (K : Mat3) :
    spectrum ℂ (waveMatrix6 K).toComplex = {z : ℂ | z ^ 2 ∈ spectrum ℂ K.toComplex} := by
  ext z; simp only [Set.mem_ofPred_eq, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  refine not_iff_not.mpr ?_
  let L : Mat6C := Matrix.fromBlocks (z • (1 : Mat3C)) 1 (-1) 0
  let R : Mat6C := Matrix.fromBlocks 1 0 (z • (1 : Mat3C)) 1
  have hL : IsUnit L := isUnit_iff_exists_inv.mpr
    ⟨Matrix.fromBlocks 0 (-1) 1 (z • (1 : Mat3C)), by simp [L, Matrix.fromBlocks_multiply]⟩
  have hR : IsUnit R := isUnit_iff_exists_inv.mpr
    ⟨Matrix.fromBlocks 1 0 ((-z) • (1 : Mat3C)) 1, by simp [R, Matrix.fromBlocks_multiply]⟩
  have hprod : L * (z • (1 : Mat6C) - (waveMatrix6 K).toComplex) * R =
      Matrix.fromBlocks (z ^ 2 • (1 : Mat3C) - K.toComplex) 0 0 (1 : Mat3C) := by
    rw [show z • (1 : Mat6C) - (waveMatrix6 K).toComplex =
      Matrix.fromBlocks (z • (1 : Mat3C)) (-1) (-K.toComplex) (z • (1 : Mat3C)) by
        rw [waveMatrix6_def]; ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]]
    simp only [L, R, Matrix.fromBlocks_multiply, mul_zero, zero_mul, zero_add, one_mul, mul_one,
      mul_neg, mul_smul_comm, smul_smul]
    ext (i | i) (j | j) <;> simp [sub_eq_add_neg, add_comm, sq]
  rw [← hL.mul_left_iff (b := z • (1 : Mat6C) - (waveMatrix6 K).toComplex),
    ← hR.mul_right_iff (a := L * (z • (1 : Mat6C) - (waveMatrix6 K).toComplex)), hprod,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]
private lemma neg_posSemidef_of_eigenvalues_nonpos {K : Mat3} (hK : K.IsSymm)
    (hle : ∀ i : Fin 3, (isHermitian_of_isSymm hK).eigenvalues i ≤ 0) : (-K).PosSemidef := by
  have hKH := isHermitian_of_isSymm hK
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hKH.neg, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hmax : hKH.eigenvaluesInc ⟨Fintype.card (Fin 3) - 1, by simp⟩ ≤ 0 := by
      rw [hKH.eigenvaluesInc_def, ← hKH.eigenvalues_apply_equivOfCardEq]; exact hle _
    have hxK := le_trans ((Matrix.rayleighQuotient_le_iff hx0).mp
      (hKH.rayleighQuotient_le_eigenvaluesInc_last hx0))
      (mul_nonpos_of_nonpos_of_nonneg hmax (dotProduct_self_star_nonneg x))
    simpa [neg_mulVec, dotProduct_neg] using neg_nonneg.mpr hxK

/-- For symmetric $K$, every eigenvalue of `waveMatrix6 K` is real or purely imaginary. -/
theorem waveMatrix6_im_eq_zero_or_re_eq_zero {K : Mat3} (hK : K.IsSymm)
    {z : ℂ} (hz : z ∈ spectrum ℂ (waveMatrix6 K).toComplex) : z.im = 0 ∨ z.re = 0 := by
  rw [spectrum_waveMatrix6_toComplex] at hz
  obtain ⟨i, hi⟩ := (mem_spectrum_toComplex_iff_exists_eigenvalue hK (z ^ 2)).mp hz
  have him : (z ^ 2).im = 0 := by rw [hi, Complex.ofReal_im]
  rw [sq, Complex.mul_im] at him; exact (mul_eq_zero.mp (by linarith : z.re * z.im = 0)).symm
private lemma sqrt_mem_spectrum_waveMatrix6 {K : Mat3} (hK : K.IsSymm) (i : Fin 3)
    (hi : 0 ≤ (isHermitian_of_isSymm hK).eigenvalues i) :
    ((Real.sqrt ((isHermitian_of_isSymm hK).eigenvalues i) : ℂ) ∈
      spectrum ℂ (waveMatrix6 K).toComplex) ∧
      (-(Real.sqrt ((isHermitian_of_isSymm hK).eigenvalues i) : ℂ) ∈
        spectrum ℂ (waveMatrix6 K).toComplex) := by
  constructor <;> rw [spectrum_waveMatrix6_toComplex, Set.mem_ofPred_eq,
    mem_spectrum_toComplex_iff_exists_eigenvalue hK] <;>
    exact ⟨i, by simp [← Complex.ofReal_pow, Real.sq_sqrt hi]⟩
private lemma waveMatrix6_eig_sq_re {K : Mat3} (hK : K.IsSymm) {z : ℂ}
    (hz : z ∈ spectrum ℂ (waveMatrix6 K).toComplex) :
    ∃ i : Fin 3, z.re ^ 2 - z.im ^ 2 = (isHermitian_of_isSymm hK).eigenvalues i ∧
      (z.im = 0 ∨ z.re = 0) := by
  have hor := waveMatrix6_im_eq_zero_or_re_eq_zero hK hz
  rw [spectrum_waveMatrix6_toComplex] at hz
  obtain ⟨i, hi⟩ := (mem_spectrum_toComplex_iff_exists_eigenvalue hK (z ^ 2)).mp hz
  exact ⟨i, by simpa [sq, Complex.mul_re] using congrArg Complex.re hi, hor⟩

/-- Definiteness dichotomy, positive-definite branch (line 561). -/
theorem waveMatrix6_posDef_eigenvalues {K : Mat3} (hK : K.PosDef) :
    (∀ z ∈ spectrum ℂ (waveMatrix6 K).toComplex, z.im = 0 ∧ z.re ≠ 0) ∧
      (∃ z ∈ spectrum ℂ (waveMatrix6 K).toComplex, z.im = 0 ∧ 0 < z.re) ∧
      (∃ z ∈ spectrum ℂ (waveMatrix6 K).toComplex, z.im = 0 ∧ z.re < 0) := by
  have hKS := isSymm_of_isHermitian hK.1
  obtain ⟨hp1, hp2⟩ := sqrt_mem_spectrum_waveMatrix6 hKS 0 (hK.eigenvalues_pos 0).le
  have hr := Real.sqrt_pos.mpr (hK.eigenvalues_pos 0)
  refine ⟨fun z hz ↦ ?_, ⟨_, hp1, by simp, by simpa using hr⟩,
    ⟨_, hp2, by simp, by simpa using neg_lt_zero.mpr hr⟩⟩
  obtain ⟨i, hre, hor⟩ := waveMatrix6_eig_sq_re hKS hz
  have hpos := hK.eigenvalues_pos i
  exact hor.elim (fun h0 ↦ ⟨h0, fun hr0 ↦ by rw [hr0, h0] at hre; norm_num at hre; linarith⟩)
    (fun h0 ↦ absurd hre (by rw [h0]; nlinarith [sq_nonneg z.im]))

/-- Definiteness dichotomy, negative-definite branch (line 561). -/
theorem waveMatrix6_negDef_eigenvalues {K : Mat3} (hNK : (-K).PosDef) :
    (∀ z ∈ spectrum ℂ (waveMatrix6 K).toComplex, z.re = 0 ∧ z.im ≠ 0) ∧
      (waveMatrix6 K).spectralAbscissa = 0 := by
  have hKS : K.IsSymm := by
    rw [Matrix.IsSymm, ← neg_inj, ← Matrix.transpose_neg, (isSymm_of_isHermitian hNK.1).eq]
  have hKH := isHermitian_of_isSymm hKS
  have hpure (z : ℂ) (hz : z ∈ spectrum ℂ (waveMatrix6 K).toComplex) : z.re = 0 ∧ z.im ≠ 0 := by
    obtain ⟨i, hre, hor⟩ := waveMatrix6_eig_sq_re hKS hz
    have hv0 : (hKH.eigenvectorBasis i : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := hKH.eigenvectorBasis.orthonormal.1 i; simp [WithLp.ofLp_injective 2 h0] at h1
    have hp := hNK.dotProduct_mulVec_pos hv0; rw [neg_mulVec, dotProduct_neg, neg_pos] at hp
    have hneg : hKH.eigenvalues i < 0 := by simpa [hKH.eigenvalues_eq i] using hp
    exact hor.elim (fun h0 ↦ absurd hre (by rw [h0]; nlinarith [sq_nonneg z.re]))
      (fun h0 ↦ ⟨h0, fun hi0 ↦ by rw [h0, hi0] at hre; norm_num at hre; linarith⟩)
  refine ⟨hpure, le_antisymm
    ((Matrix.spectralAbscissa_le_iff_forall_re_le _ 0).mpr fun z hz ↦ (hpure z hz).1.le) ?_⟩
  obtain ⟨z, hz, hzeq⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa (waveMatrix6 K)
  rw [← hzeq, (hpure z hz).1]

/-- Definiteness dichotomy, indefinite branch (line 561). -/
theorem waveMatrix6_indefinite_eigenvalues {K : Mat3} (hK : K.IsSymm)
    (hpos : ∃ x : Fin 3 → ℝ, 0 < x ⬝ᵥ (K *ᵥ x)) (hneg : ∃ y : Fin 3 → ℝ, y ⬝ᵥ (K *ᵥ y) < 0) :
    (∃ z ∈ spectrum ℂ (waveMatrix6 K).toComplex, z.im = 0 ∧ 0 < z.re) ∧
      (∃ z ∈ spectrum ℂ (waveMatrix6 K).toComplex, z.im = 0 ∧ z.re < 0) ∧
      (∃ z ∈ spectrum ℂ (waveMatrix6 K).toComplex, z.re = 0 ∧ z.im ≠ 0) := by
  have hKH := isHermitian_of_isSymm hK
  have hex_pos : ∃ i : Fin 3, 0 < hKH.eigenvalues i := by
    by_contra hall; push Not at hall; obtain ⟨x, hx⟩ := hpos
    have hnx := (neg_posSemidef_of_eigenvalues_nonpos hK hall).dotProduct_mulVec_nonneg x
    rw [star_trivial, neg_mulVec, dotProduct_neg] at hnx; linarith
  have hex_neg : ∃ j : Fin 3, hKH.eigenvalues j < 0 := by
    by_contra hall; push Not at hall; obtain ⟨y, hy⟩ := hneg
    have hpy := (hKH.posSemidef_iff_eigenvalues_nonneg.mpr hall).dotProduct_mulVec_nonneg y
    rw [star_trivial] at hpy; linarith
  obtain ⟨i, hi⟩ := hex_pos; obtain ⟨j, hj⟩ := hex_neg
  obtain ⟨hp1, hp2⟩ := sqrt_mem_spectrum_waveMatrix6 hK i hi.le
  have hri := Real.sqrt_pos.mpr hi; have hrj := Real.sqrt_pos.mpr (neg_pos.mpr hj)
  refine ⟨⟨_, hp1, by simp, by simpa using hri⟩,
    ⟨_, hp2, by simp, by simpa using neg_lt_zero.mpr hri⟩,
    ⟨Complex.I * (Real.sqrt (-hKH.eigenvalues j) : ℂ), ?_, by simp, by simpa using hrj.ne'⟩⟩
  rw [spectrum_waveMatrix6_toComplex, Set.mem_ofPred_eq,
    mem_spectrum_toComplex_iff_exists_eigenvalue hK]
  exact ⟨j, by rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_pos.mpr hj).le,
    Complex.ofReal_neg]; ring⟩

/-- Weyl symmetric perturbation bound for the stiffness matrix $\mathbb{K}$ (lines 562–564). -/
theorem weyl_perturbation_stiffness {K E : Mat3} (hK : K.IsHermitian) (hE : E.IsHermitian)
    (hKE : (K + E).IsHermitian) (i : Fin (Fintype.card (Fin 3))) :
    |hKE.eigenvaluesInc i - hK.eigenvaluesInc i| ≤ ‖E‖ := by
  have hup := hK.eigenvaluesInc_add_le hE hKE i (j := 0) (by simpa using i.isLt)
  have hlo := hK.le_eigenvaluesInc_add hE hKE i ⟨0, by simp⟩ (Fin.zero_le i)
  simp only [Nat.add_zero, Nat.sub_zero] at hup hlo
  have h0_mat : (0 : Mat3).IsHermitian := isHermitian_zero
  have hE_abs (m : Fin (Fintype.card (Fin 3))) : |hE.eigenvaluesInc m| ≤ ‖E‖ := by
    have h0 := hE.abs_eigenvalues₀_sub_le_norm h0_mat m.rev
    rwa [sub_zero, ← hE.eigenvaluesInc_def, ← h0_mat.eigenvaluesInc_rev_eq_eigenvalues₀,
      IsHermitian.eigenvaluesInc_zero, sub_zero] at h0
  exact abs_sub_le_iff.mpr
    ⟨by linarith [(abs_le.mp (hE_abs ⟨Fintype.card (Fin 3) - 1, by simp⟩)).2],
      by linarith [(abs_le.mp (hE_abs ⟨0, by simp⟩)).1]⟩

/-! ### Section 5.2: Conservative Self-Action, Errata Note 3, and Repaired Stability -/

/-- Section 5.2 elimination. -/
theorem conservativeSelfAction_elimination (lam mu zeta gamma chi alpha k0 rho k : ℝ) {n : Vec3}
    (hn : ‖n‖ = 1) (hrho : 0 < rho) (hz1 : k0 + zeta * k ^ 2 ≠ 0)
    (hz2 : k0 + k ^ 2 * (zeta + gamma) ≠ 0) {u ν uDDot : Fin 3 → ℝ}
    (hmicro : ((k0 + zeta * k ^ 2) • (1 : Mat3) + (gamma * k ^ 2) • dirProj n) *ᵥ ν =
      -(k ^ 2 • ((chi • (1 : Mat3) + alpha • dirProj n) *ᵥ u)))
    (hmacro : uDDot = waveK1 lam mu rho k n *ᵥ u + (1 / rho) • (waveK2 chi alpha k n *ᵥ ν)) :
    uDDot = stiffnessConservative lam mu zeta gamma chi alpha k0 rho k n *ᵥ u := by
  have hz2e : (k0 + zeta * k ^ 2) + gamma * k ^ 2 = k0 + k ^ 2 * (zeta + gamma) := by ring
  have hmicro' : ((k0 + zeta * k ^ 2) • (1 : Mat3) + (gamma * k ^ 2) • dirProj n) *ᵥ ν =
      -((k ^ 2 • (chi • (1 : Mat3) + alpha • dirProj n)) *ᵥ u) := by rwa [smul_mulVec]
  rw [eliminate_micro_amplitude hn hz1 (hz2e.symm ▸ hz2) rho _ _ _ hmicro' hmacro]; congr 1
  rw [hz2e, waveK1_def, waveK2_def, stiffnessConservative_def, mul_smul_comm,
    affine_dirProj_mul hn, smul_mul_assoc, mul_smul_comm, affine_dirProj_mul hn]
  have hrho0 := hrho.ne'
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    dirProj_apply, smul_eq_mul]; field_simp [hrho0, hz1, hz2]; ring

/-- At $k_0 = 0$ and $k \neq 0$, `stiffnessConservative` reduces to `stiffnessNoSelf`. -/
theorem stiffnessConservative_zero_eq_noSelf (lam mu zeta gamma chi alpha rho : ℝ) {k : ℝ}
    (hk : k ≠ 0) (n : Vec3) :
    stiffnessConservative lam mu zeta gamma chi alpha 0 rho k n =
      stiffnessNoSelf lam mu zeta gamma chi alpha rho k n := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rw [stiffnessConservative_def, stiffnessNoSelf_def,
    show chi ^ 2 * k ^ 2 / (0 + zeta * k ^ 2) = chi ^ 2 / zeta by
      rw [zero_add, mul_div_mul_right _ _ hk2],
    show k ^ 2 * ((alpha + chi) ^ 2 / (0 + k ^ 2 * (zeta + gamma)) -
        chi ^ 2 / (0 + zeta * k ^ 2)) = (alpha + chi) ^ 2 / (zeta + gamma) - chi ^ 2 / zeta by
      rw [zero_add, zero_add, mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ hk2,
        ← mul_div_assoc, mul_comm (k ^ 2) (chi ^ 2), mul_div_mul_right _ _ hk2]]
  congr 2; ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Concrete conservative Al-Pd-Mn acoustic matrix in GPa-normalized units
($K = 10^{-9} K_{\mathrm{SI}}$), taking Section 7 GPa numerical moduli alongside $\rho = 5100$. -/
def alPdMnConservativeCounterexampleK : Mat3 :=
  stiffnessConservative 85 65 (44 / 1000) (198 / 10000) (1 / 10) 0 1 5100 1
    (EuclideanSpace.single 0 1)
theorem alPdMnConservativeCounterexampleK_def :
    alPdMnConservativeCounterexampleK =
      stiffnessConservative 85 65 (44 / 1000) (198 / 10000) (1 / 10) 0 1 5100 1
        (EuclideanSpace.single 0 1) := by rfl

/-- Errata Note 3 counterexample (`MB_DLP_PMM.tex` line 592) on the GPa-normalized Al-Pd-Mn
conservative stiffness matrix $K = 10^{-9} K_{\mathrm{SI}}$. -/
theorem conservative_negDef_stable_counterexample :
    let K := alPdMnConservativeCounterexampleK
    (-K).PosDef ∧ (∀ z ∈ spectrum ℂ (waveMatrix6 K).toComplex, z.re = 0) ∧
      (waveMatrix6 K).spectralAbscissa = 0 ∧
      (∃ (P : Mat6C) (d : Idx6 → ℂ),
        IsUnit P ∧ (waveMatrix6 K).toComplex = P * Matrix.diagonal d * P⁻¹) ∧
      ∃ C > 0, ∀ t : ℝ, ‖exp (t • waveMatrix6 K)‖ ≤ C := by
  dsimp only; let K := alPdMnConservativeCounterexampleK
  let a : ℝ := 1357 / 106488; let b : ℝ := 9255071 / 314672040
  have ha : 0 < a := by norm_num [a]
  have hab : 0 < a + b := by norm_num [a, b]
  let ω : Fin 3 → ℝ := fun j ↦ if j = 0 then Real.sqrt (a + b) else Real.sqrt a
  have hω (j : Fin 3) : 0 < ω j := by by_cases hj : j = 0 <;> simp [ω, hj, ha, hab]
  have hKd : K = Matrix.diagonal fun j ↦ -(ω j ^ 2) := by
    change alPdMnConservativeCounterexampleK = _
    rw [alPdMnConservativeCounterexampleK_def, stiffnessConservative_def]
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi0 : i = 0
      · simp [ω, hi0, Real.sq_sqrt hab.le, a, b]; norm_num
      · simp [ω, hi0, Real.sq_sqrt ha.le]; norm_num [a]
    · rw [Matrix.diagonal_apply_ne _ hij]; by_cases hi0 : i = 0
      · subst hi0; simp [hij, Ne.symm hij]
      · simp [hij, hi0]
  have hPD : (-K).PosDef := by
    have hnegK : -K = Matrix.diagonal fun j ↦ ω j ^ 2 := by
      rw [hKd, ← Matrix.diagonal_neg]; simp [neg_neg]
    rw [hnegK]; exact Matrix.PosDef.diagonal fun j ↦ sq_pos_of_pos (hω j)
  let Ω : Mat3C := Matrix.diagonal fun j ↦ (ω j : ℂ)
  let Ωinv : Mat3C := Matrix.diagonal fun j ↦ ((ω j : ℂ))⁻¹
  have hΩ_inv : Ω * Ωinv = 1 := by
    simp only [Ω, Ωinv, Matrix.diagonal_mul_diagonal]
    rw [show (fun j ↦ (ω j : ℂ) * ((ω j : ℂ))⁻¹) = fun _ ↦ 1 from funext fun j ↦
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hω j).ne'), Matrix.diagonal_one]
  let P : Mat6C := Matrix.fromBlocks 1 1 (Complex.I • Ω) ((-Complex.I) • Ω)
  let Q : Mat6C := ((1 / 2 : ℂ)) • Matrix.fromBlocks 1 ((-Complex.I) • Ωinv) 1 (Complex.I • Ωinv)
  have hPQ : P * Q = 1 := by
    simp only [P, Q, mul_smul_comm, Matrix.fromBlocks_multiply, one_mul, mul_one,
      smul_mul_assoc, hΩ_inv, smul_smul]; ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  have hQP : Q * P = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Idx6)).mp hPQ
  let d : Idx6 → ℂ := Sum.elim (fun j ↦ Complex.I * (ω j : ℂ)) (fun j ↦ -Complex.I * (ω j : ℂ))
  have hKc : K.toComplex = -(Ω * Ω) := by
    rw [hKd]; ext i j; by_cases hij : i = j <;> simp [Ω, hij, sq]
  have hdiag : (waveMatrix6 K).toComplex = P * Matrix.diagonal d * Q := by
    rw [show (waveMatrix6 K).toComplex = Matrix.fromBlocks 0 1 K.toComplex 0 by
        rw [waveMatrix6_def]; ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij],
      hKc, show Matrix.diagonal d = Matrix.fromBlocks (Complex.I • Ω) 0 0 ((-Complex.I) • Ω) by
        ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [d, Ω, hij], eq_comm]
    simp only [P, Q, mul_smul_comm, smul_mul_assoc, Matrix.fromBlocks_multiply,
      mul_zero, add_zero, zero_add, one_mul, mul_one, hΩ_inv, smul_smul]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, Matrix.neg_apply] <;> ring
  obtain ⟨hpure, habs⟩ := waveMatrix6_negDef_eigenvalues hPD
  refine ⟨hPD, fun z hz ↦ (hpure z hz).1, habs,
    ⟨P, d, isUnit_iff_exists_inv.mpr ⟨Q, hPQ⟩, Matrix.inv_eq_right_inv hPQ ▸ hdiag⟩,
    ⟨‖P‖ * ‖Q‖ + 1, by positivity, fun t ↦ ?_⟩⟩
  let uP : Mat6Cˣ := ⟨P, Q, hPQ, hQP⟩
  have hsmul : (t : ℂ) • (waveMatrix6 K).toComplex =
      (uP : Mat6C) * Matrix.diagonal (fun idx ↦ (t : ℂ) * d idx) * (↑uP⁻¹ : Mat6C) := by
    change _ = P * Matrix.diagonal (fun idx ↦ (t : ℂ) * d idx) * Q
    rw [hdiag, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
  have hd_norm : ‖exp fun idx : Idx6 ↦ (t : ℂ) * d idx‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun idx ↦ by
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]; rcases idx with j | j <;> simp [d]
  rw [← Matrix.l2_opNorm_toComplex, Matrix.toComplex_exp, toComplex_real_smul, hsmul,
    Matrix.exp_units_conj, Matrix.exp_diagonal]
  change ‖P * Matrix.diagonal (exp fun idx ↦ (t : ℂ) * d idx) * Q‖ ≤ _
  calc ‖P * Matrix.diagonal (exp fun idx ↦ (t : ℂ) * d idx) * Q‖
      ≤ ‖P‖ * ‖Matrix.diagonal (exp fun idx ↦ (t : ℂ) * d idx)‖ * ‖Q‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg Q))
    _ ≤ ‖P‖ * 1 * ‖Q‖ := by rw [Matrix.l2_opNorm_diagonal]; gcongr
    _ ≤ ‖P‖ * ‖Q‖ + 1 := by linarith

/-- Repaired Section 5.2 spectral instability criterion for symmetric $K \in M_3(\mathbb{R})$. -/
theorem waveMatrix6_spectrallyUnstable_iff {K : Mat3} (hK : K.IsSymm) :
    (0 < (waveMatrix6 K).spectralAbscissa ↔ ∃ μ ∈ spectrum ℂ K.toComplex, 0 < μ.re) ∧
      ((∃ μ ∈ spectrum ℂ K.toComplex, 0 < μ.re) ↔ ¬ (-K).PosSemidef) := by
  have hKH := isHermitian_of_isSymm hK
  refine ⟨⟨fun hpos ↦ ?_, fun ⟨μ, hμ, hμpos⟩ ↦ ?_⟩,
    ⟨fun ⟨μ, hμ, hμpos⟩ hpsd ↦ ?_, fun hnot ↦ ?_⟩⟩
  · obtain ⟨z, hz, hzeq⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa (waveMatrix6 K)
    have hzre : 0 < z.re := hzeq ▸ hpos
    have hzim := (waveMatrix6_im_eq_zero_or_re_eq_zero hK hz).resolve_right hzre.ne'
    rw [spectrum_waveMatrix6_toComplex] at hz
    refine ⟨z ^ 2, hz, ?_⟩; rw [sq, Complex.mul_re, hzim]; nlinarith
  · obtain ⟨i, rfl⟩ := (mem_spectrum_toComplex_iff_exists_eigenvalue hK μ).mp hμ
    simp only [Complex.ofReal_re] at hμpos
    obtain ⟨hz_mem, _⟩ := sqrt_mem_spectrum_waveMatrix6 hK i hμpos.le
    exact (by simpa using Real.sqrt_pos.mpr hμpos :
      0 < (Real.sqrt (hKH.eigenvalues i) : ℂ).re).trans_le (Matrix.re_le_spectralAbscissa hz_mem)
  · obtain ⟨i, rfl⟩ := (mem_spectrum_toComplex_iff_exists_eigenvalue hK μ).mp hμ
    simp only [Complex.ofReal_re] at hμpos
    have hv := hpsd.dotProduct_mulVec_nonneg (hKH.eigenvectorBasis i)
    rw [neg_mulVec, dotProduct_neg] at hv
    have heq := hKH.eigenvalues_eq i; simp only [RCLike.re_to_real] at heq; linarith
  · by_contra hall; push Not at hall; apply hnot
    refine neg_posSemidef_of_eigenvalues_nonpos hK fun i ↦ ?_
    simpa only [Complex.ofReal_re] using hall (hKH.eigenvalues i : ℂ)
      ((mem_spectrum_toComplex_iff_exists_eigenvalue hK _).mpr ⟨i, rfl⟩)

/-! ### Sections 5.3 and 5.4: Dissipative and Complete $9 \times 9$ Wave-Diffusion Systems -/

/-- At $k_0 = 0$, `waveK3Complete` reduces to `waveK3Dissipative`. -/
theorem waveK3Complete_zero (zeta gamma ς k : ℝ) (n : Vec3) :
    waveK3Complete zeta gamma 0 ς k n = waveK3Dissipative zeta gamma ς k n := by
  rw [waveK3Complete_def, waveK3Dissipative_def, zero_div, add_zero]

/-- At $k_0 = 0$, `waveMatrix9Complete` reduces to `waveMatrix9Dissipative`. -/
theorem waveMatrix9Complete_zero (lam mu zeta gamma chi alpha rho ς k : ℝ) (n : Vec3) :
    waveMatrix9Complete lam mu zeta gamma chi alpha 0 rho ς k n =
      waveMatrix9Dissipative lam mu zeta gamma chi alpha rho ς k n := by
  rw [waveMatrix9Complete_def, waveMatrix9Dissipative_def, waveK3Complete_zero]

/-- First-order $9 \times 9$ state-space reduction. -/
theorem quasicrystalBlockMatrix_deriv_iff (rho ς : ℝ) (K₁ K₂ K₃ : Mat3)
    {u v ν : ℝ → (Fin 3 → ℝ)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) (hν : DifferentiableAt ℝ ν t) :
    deriv (fun s ↦ Sum.elim (Sum.elim (u s) (v s)) (ν s)) t =
        quasicrystalBlockMatrix rho ς K₁ K₂ K₃ *ᵥ Sum.elim (Sum.elim (u t) (v t)) (ν t) ↔
      deriv u t = v t ∧ deriv v t = K₁ *ᵥ u t + (1 / rho) • (K₂ *ᵥ ν t) ∧
        deriv ν t = (1 / ς) • (K₂ *ᵥ u t) + K₃ *ᵥ ν t := by
  have hq : ∀ idx : Idx9,
      DifferentiableAt ℝ (fun s ↦ Sum.elim (Sum.elim (u s) (v s)) (ν s) idx) t := by
    rintro ((i | i) | i)
    exacts [differentiableAt_pi.mp hu i, differentiableAt_pi.mp hv i, differentiableAt_pi.mp hν i]
  rw [show deriv (fun s ↦ Sum.elim (Sum.elim (u s) (v s)) (ν s)) t =
      Sum.elim (Sum.elim (deriv u t) (deriv v t)) (deriv ν t) by
        ext ((i | i) | i) <;> [rw [deriv_pi hq, deriv_pi (differentiableAt_pi.mp hu)];
          rw [deriv_pi hq, deriv_pi (differentiableAt_pi.mp hv)];
          rw [deriv_pi hq, deriv_pi (differentiableAt_pi.mp hν)]] <;> rfl,
    show quasicrystalBlockMatrix rho ς K₁ K₂ K₃ *ᵥ Sum.elim (Sum.elim (u t) (v t)) (ν t) =
      Sum.elim (Sum.elim (v t) (K₁ *ᵥ u t + (1 / rho) • (K₂ *ᵥ ν t)))
        ((1 / ς) • (K₂ *ᵥ u t) + K₃ *ᵥ ν t) by
      rw [quasicrystalBlockMatrix_def, blockMatrix3x3_def, Matrix.fromBlocks_mulVec,
        Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec]
      ext ((i | i) | i) <;> simp [smul_mulVec]]
  exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl (Sum.inl i)),
      funext fun i ↦ congrFun h (Sum.inl (Sum.inr i)), funext fun i ↦ congrFun h (Sum.inr i)⟩,
    fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3]⟩

/-- Outer $3 \times 3$ block Gram identity $A A^\top$ (lines 654–663). -/
theorem quasicrystalBlockMatrix_mul_transpose (rho ς : ℝ) (K₁ K₂ K₃ : Mat3) :
    quasicrystalBlockMatrix rho ς K₁ K₂ K₃ * (quasicrystalBlockMatrix rho ς K₁ K₂ K₃)ᵀ =
      blockMatrix3x3 1 0 0 0 (K₁ * K₁ᵀ + (1 / rho ^ 2) • (K₂ * K₂ᵀ))
        ((1 / ς) • (K₁ * K₂ᵀ) + (1 / rho) • (K₂ * K₃ᵀ))
        0 ((1 / ς) • (K₂ * K₁ᵀ) + (1 / rho) • (K₃ * K₂ᵀ))
        ((1 / ς ^ 2) • (K₂ * K₂ᵀ) + K₃ * K₃ᵀ) := by
  rw [quasicrystalBlockMatrix_def, blockMatrix3x3_def, blockMatrix3x3_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_fromRows,
    Matrix.transpose_fromCols, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.transpose_smul, smul_smul, sq]

/-- Inner $3 \times 3$ block Gram identity $A^\top A$ (lines 667–676). -/
theorem transpose_mul_quasicrystalBlockMatrix (rho ς : ℝ) (K₁ K₂ K₃ : Mat3) :
    (quasicrystalBlockMatrix rho ς K₁ K₂ K₃)ᵀ * quasicrystalBlockMatrix rho ς K₁ K₂ K₃ =
      blockMatrix3x3 (K₁ᵀ * K₁ + (1 / ς ^ 2) • (K₂ᵀ * K₂)) 0
        ((1 / rho) • (K₁ᵀ * K₂) + (1 / ς) • (K₂ᵀ * K₃)) 0 1 0
        ((1 / rho) • (K₂ᵀ * K₁) + (1 / ς) • (K₃ᵀ * K₂)) 0
        ((1 / rho ^ 2) • (K₂ᵀ * K₂) + K₃ᵀ * K₃) := by
  rw [quasicrystalBlockMatrix_def, blockMatrix3x3_def, blockMatrix3x3_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_fromRows,
    Matrix.transpose_fromCols, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.transpose_smul, smul_smul, sq]

/-- Unconditional non-normality of `waveMatrix9Complete` when $(\chi, \alpha) \neq (0, 0)$. -/
theorem not_isStarNormal_waveMatrix9Complete
    {lam mu zeta gamma chi alpha k0 rho ς k : ℝ} {n : Vec3}
    (hrho : 0 < rho) (hς : 0 < ς) (hk : k ≠ 0) (hn : ‖n‖ = 1)
    (hmu : 0 < mu) (hlam : 0 < lam + 2 * mu) (hzeta : 0 < zeta) (hzg : 0 < zeta + gamma)
    (hk0 : 0 ≤ k0) (hca : (chi, alpha) ≠ (0, 0)) :
    ¬ IsStarNormal (waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n) := by
  intro hnorm; let K₁ := waveK1 lam mu rho k n; let K₂ := waveK2 chi alpha k n
  let K₃ := waveK3Complete zeta gamma k0 ς k n; have hcomm := hnorm.star_comm_self.eq
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    waveMatrix9Complete_def, transpose_mul_quasicrystalBlockMatrix,
    quasicrystalBlockMatrix_mul_transpose] at hcomm
  have hb23 : (1 / ς) • (K₁ * K₂ᵀ) + (1 / rho) • (K₂ * K₃ᵀ) = 0 := by
    ext i j; simpa [blockMatrix3x3_def] using
      congrArg (fun M : Mat9 ↦ M (Sum.inl (Sum.inr i)) (Sum.inr j)) hcomm.symm
  have hK2_symm : K₂ᵀ = K₂ := by
    dsimp [K₂]; rw [waveK2_def]; exact isSymm_smul_affine_dirProj _ _ _ n
  have hK3_symm : K₃ᵀ = K₃ := by
    dsimp [K₃]; rw [waveK3Complete_def]; exact isSymm_smul_affine_dirProj _ _ _ n
  have hK23_comm : K₂ * K₃ = K₃ * K₂ := by
    dsimp [K₂, K₃]; rw [waveK2_def, waveK3Complete_def, smul_mul_smul_comm, affine_dirProj_comm,
      ← smul_mul_smul_comm]
  rw [hK2_symm, hK3_symm, hK23_comm, ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul] at hb23
  let a₁₃ : ℝ := -((k ^ 2 * mu + k ^ 2 * zeta + k0) / (ς * rho))
  let b₁₃ : ℝ := -((k ^ 2 * (lam + mu) + k ^ 2 * gamma) / (ς * rho))
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have ha13_neg : a₁₃ < 0 := neg_lt_zero.mpr (by positivity)
  have hab13_neg : a₁₃ + b₁₃ < 0 := by
    rw [show a₁₃ + b₁₃ =
        -((k ^ 2 * (lam + 2 * mu) + k ^ 2 * (zeta + gamma) + k0) / (ς * rho)) by
      dsimp [a₁₃, b₁₃]; ring]; exact neg_lt_zero.mpr (by positivity)
  rw [show (1 / ς) • K₁ + (1 / rho) • K₃ = a₁₃ • (1 : Mat3) + b₁₃ • dirProj n by
    dsimp [K₁, K₃, a₁₃, b₁₃]; rw [waveK1_def, waveK3Complete_def]
    ext i j; simp; field_simp [hrho.ne', hς.ne', hk]; ring] at hb23
  have hinv : (a₁₃⁻¹ • (1 : Mat3) + ((a₁₃ + b₁₃)⁻¹ - a₁₃⁻¹) • dirProj n) *
      (a₁₃ • (1 : Mat3) + b₁₃ • dirProj n) = 1 := by
    rw [affine_dirProj_comm]; exact affine_dirProj_mul_inv hn ha13_neg.ne hab13_neg.ne
  have hK2_zero : K₂ = 0 := by rw [← one_mul K₂, ← hinv, mul_assoc, hb23, mul_zero]
  dsimp [K₂] at hK2_zero; rw [waveK2_def, smul_eq_zero] at hK2_zero
  have h0 := hK2_zero.resolve_left (neg_ne_zero.mpr hk2_pos.ne')
  have htr : chi * 3 + alpha = 0 := by
    simpa [trace_dirProj_of_norm_eq_one hn] using congrArg Matrix.trace h0
  have hn0 : n.ofLp ≠ 0 := fun h ↦ by simp [WithLp.ofLp_injective 2 h] at hn
  have hlg : chi + alpha = 0 := (smul_eq_zero.mp (by
    rw [← affine_dirProj_mulVec_self hn, h0, zero_mulVec])).resolve_right hn0
  exact hca (Prod.ext (by linarith) (by linarith))

/-- Non-normality of `waveMatrix9Dissipative` whenever $(\chi, \alpha) \neq (0, 0)$. -/
theorem not_isStarNormal_waveMatrix9Dissipative
    {lam mu zeta gamma chi alpha rho ς k : ℝ} {n : Vec3}
    (hrho : 0 < rho) (hς : 0 < ς) (hk : k ≠ 0) (hn : ‖n‖ = 1)
    (hmu : 0 < mu) (hlam : 0 < lam + 2 * mu) (hzeta : 0 < zeta) (hzg : 0 < zeta + gamma)
    (hca : (chi, alpha) ≠ (0, 0)) :
    ¬ IsStarNormal (waveMatrix9Dissipative lam mu zeta gamma chi alpha rho ς k n) := by
  rw [← waveMatrix9Complete_zero]
  exact not_isStarNormal_waveMatrix9Complete hrho hς hk hn hmu hlam hzeta hzg le_rfl hca

end Papers.arxiv_2410_20570
end
