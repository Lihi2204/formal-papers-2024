module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Liu, Fukai Chen, Junqing Chen,
   Lingyun Qiu, Zuoqiang Shi, "Neumann Series-based Neural Operator for Solving Inverse Medium
   Problem", arXiv:2409.09480 (v1), https://arxiv.org/abs/2409.09480v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Helmholtz Kernel, Multiplication Operators, and Conjugate-Adjoint Symmetry

Canonical `L²` and `L^∞` function spaces on two-dimensional scattering domains `Ω ⊆ ℝ²`, the
incident plane wave `u^i(x) = exp(i k x · d)`, the two-dimensional outgoing Helmholtz Green's
function `G(x, y) = -(i / 4) H_0^{(1)}(k |x - y|)`, pointwise scatterer multiplication operators
`M_q : L²(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`, complex-conjugate operators `A ↦ (g ↦ star (A (star g)))`, and
symmetric Hilbert–Schmidt integral operators `T_K` (specializing to the constant-coefficient
Helmholtz integral operator `\hat{S}`).

## Main declarations

* `Papers.arxiv_2409_09480.E2`, `H2`, `LInf`, `LInfReal`: canonical Euclidean domain and
  `L²` / `L^∞` spaces.
* `Papers.arxiv_2409_09480.incidentPlaneWave`: incident plane wave `exp(i k ⟪d, x⟫)`.
* `Papers.arxiv_2409_09480.helmholtzGreenKernel2D`, `helmholtzGreenKernel2D_symm`: 2D outgoing
  Helmholtz Green's function and its spatial symmetry `G(x, y) = G(y, x)`.
* `Papers.arxiv_2409_09480.mulOp`, `mulOpCLM`: bounded pointwise scatterer multiplication on
  `L²` and its linear dependence on `q ∈ L^∞`.
* `Papers.arxiv_2409_09480.conjOp`: complex-conjugate operator `g ↦ star (A (star g))`.
* `Papers.arxiv_2409_09480.symmKernelOp`, `adjoint_symmKernelOp`, `helmholtzBaseOp`,
  `adjoint_helmholtzBaseOp`: boundedness and conjugate-adjoint identity `T† = conjOp T` for
  symmetric `L²` integral kernels and the constant-coefficient Helmholtz operator `\hat{S}`.

## Source correspondence

* `main.tex` (`arXiv:2409.09480v1`):
  - Section 1: plane wave `u^i(x) = \exp(i k x \cdot d)`.
  - Section 2, eq. `\eqref{integration}`: Green's function `G(x, y) = -(i/4) H_0^{(1)}(k|x-y|)`
    and constant-coefficient integral operator `\hat{\mathcal{S}}(f)`.
  - Appendix A: conjugate-adjoint identity `\hat{\mathcal{S}}^* =
    \overline{\hat{\mathcal{S}}}` derived from `G(x, y) = G(y, x)` and Fubini's theorem.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ENNReal NNReal InnerProduct InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_09480

/-! ### 1. Canonical Domains, Function Spaces, Plane Waves, and 2D Helmholtz Kernel -/

/-- Two-dimensional ambient Euclidean space `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Complex Hilbert space `L²(μ; ℂ)` on `ℝ²` (typically `μ = volume.restrict Ω`). -/
abbrev H2 (μ : Measure E2) := MeasureTheory.Lp ℂ 2 μ

/-- Complex Banach space `L^∞(μ; ℂ)` of essentially bounded scatterers. -/
abbrev LInf (μ : Measure E2) := MeasureTheory.Lp ℂ ⊤ μ

/-- Real Banach space `L^∞(μ; ℝ)` of real-valued refractive-index perturbations. -/
abbrev LInfReal (μ : Measure E2) := MeasureTheory.Lp ℝ ⊤ μ

/-- Incident plane wave `u^i(x) = exp(i k ⟪d, x⟫)` with wavenumber `k` and direction `d`. -/
@[expose] def incidentPlaneWave (k : ℝ) (d x : E2) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (@inner ℝ E2 _ d x : ℂ))

/-- Definitional unfolding of `incidentPlaneWave`. -/
lemma incidentPlaneWave_def (k : ℝ) (d x : E2) :
    incidentPlaneWave k d x = Complex.exp (Complex.I * (k : ℂ) * (@inner ℝ E2 _ d x : ℂ)) :=
  rfl

/-- Two-dimensional outgoing Helmholtz Green's function
`G(x, y) = -(i / 4) H_0^{(1)}(k ‖x - y‖)` for `x ≠ y` (and `0` on the diagonal `x = y`). -/
@[expose] def helmholtzGreenKernel2D (k : ℝ) (x y : E2) : ℂ :=
  if x = y then 0 else -(Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖)

/-- Definitional unfolding of `helmholtzGreenKernel2D`. -/
lemma helmholtzGreenKernel2D_def (k : ℝ) (x y : E2) :
    helmholtzGreenKernel2D k x y =
      if x = y then 0 else -(Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖) :=
  rfl

/-- Off-diagonal evaluation of `helmholtzGreenKernel2D`. -/
@[simp, grind =]
theorem helmholtzGreenKernel2D_of_ne (k : ℝ) {x y : E2} (hxy : x ≠ y) :
    helmholtzGreenKernel2D k x y = -(Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖) :=
  ite_eq_right hxy

/-- Spatial symmetry `G(x, y) = G(y, x)` of the 2D Helmholtz Green's kernel. -/
theorem helmholtzGreenKernel2D_symm (k : ℝ) (x y : E2) :
    helmholtzGreenKernel2D k x y = helmholtzGreenKernel2D k y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [helmholtzGreenKernel2D_of_ne _ hxy, helmholtzGreenKernel2D_of_ne _ hyx,
      norm_sub_rev]

/-- Complex conjugation maps `G(x, y)` to `(i / 4) H_0^{(2)}(k ‖x - y‖)` off the diagonal. -/
theorem star_helmholtzGreenKernel2D (k : ℝ) (x y : E2) :
    star (helmholtzGreenKernel2D k x y) =
      if x = y then 0 else (Complex.I / 4) * Complex.hankelH2Int 0 (k * ‖x - y‖) := by
  by_cases hxy : x = y
  · subst hxy; simp [helmholtzGreenKernel2D]
  · simp only [helmholtzGreenKernel2D_of_ne _ hxy, ite_eq_right hxy, star_mul', star_neg,
      star_div₀, Complex.star_def, Complex.conj_I, star_ofNat, star_hankelH1Int]
    ring

/-! ### 2. Real/Imaginary Embeddings and Scatterer Multiplication on `L²` -/

section LInfAndMul

variable {μ : Measure E2}

/-- Canonical isometric embedding `L^∞(μ; ℝ) → L^∞(μ; ℂ)` sending real scatterers to complex
scatterers. -/
def ofRealLInf (q : LInfReal μ) : LInf μ :=
  Complex.ofRealCLM.compLp q

/-- Pointwise a.e. action of `ofRealLInf`. -/
theorem ofRealLInf_coeFn (q : LInfReal μ) :
    (ofRealLInf q : E2 → ℂ) =ᵐ[μ] fun x ↦ (q x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp q

/-- Additivity of `ofRealLInf`. -/
@[simp, grind =]
theorem ofRealLInf_add (q₁ q₂ : LInfReal μ) :
    ofRealLInf (q₁ + q₂) = ofRealLInf q₁ + ofRealLInf q₂ := by
  apply Lp.ext
  filter_upwards [ofRealLInf_coeFn (q₁ + q₂), Lp.coeFn_add (ofRealLInf q₁) (ofRealLInf q₂),
    ofRealLInf_coeFn q₁, ofRealLInf_coeFn q₂, Lp.coeFn_add q₁ q₂] with x hx1 hx2 hx3 hx4 hx5
  simp only [Pi.add_apply] at hx2 hx5 ⊢
  rw [hx1, hx2, hx3, hx4, hx5, Complex.ofReal_add]

/-- Real scalar multiplication compatibility of `ofRealLInf`. -/
@[simp, grind =]
theorem ofRealLInf_smul (c : ℝ) (q : LInfReal μ) :
    ofRealLInf (c • q) = (c : ℂ) • ofRealLInf q := by
  apply Lp.ext
  filter_upwards [ofRealLInf_coeFn (c • q), Lp.coeFn_smul (c : ℂ) (ofRealLInf q),
    ofRealLInf_coeFn q, Lp.coeFn_smul c q] with x hx1 hx2 hx3 hx4
  simp only [Pi.smul_apply, smul_eq_mul] at hx2 hx4 ⊢
  rw [hx1, hx2, hx3, hx4, Complex.ofReal_mul]

/-- Norm preservation `‖ofRealLInf q‖ = ‖q‖`. -/
@[simp, grind =]
theorem norm_ofRealLInf (q : LInfReal μ) : ‖ofRealLInf q‖ = ‖q‖ := by
  apply le_antisymm
  · simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (by
      filter_upwards [ofRealLInf_coeFn q] with x hx
      simp [hx])
  · simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (by
      filter_upwards [ofRealLInf_coeFn q] with x hx
      simp [hx])

/-- Pointwise real part `L^∞(μ; ℂ) → L^∞(μ; ℝ)`. -/
def reLInf (q : LInf μ) : LInfReal μ :=
  Complex.reCLM.compLp q

/-- Pointwise imaginary part `L^∞(μ; ℂ) → L^∞(μ; ℝ)`. -/
def imLInf (q : LInf μ) : LInfReal μ :=
  Complex.imCLM.compLp q

/-- Pointwise a.e. action of `reLInf`. -/
theorem reLInf_coeFn (q : LInf μ) : (reLInf q : E2 → ℝ) =ᵐ[μ] fun x ↦ (q x).re :=
  Complex.reCLM.coeFn_compLp q

/-- Pointwise a.e. action of `imLInf`. -/
theorem imLInf_coeFn (q : LInf μ) : (imLInf q : E2 → ℝ) =ᵐ[μ] fun x ↦ (q x).im :=
  Complex.imCLM.coeFn_compLp q

/-- Pointwise real part `L²(μ; ℂ) → L²(μ; ℝ)`. -/
def reH2 (f : H2 μ) : MeasureTheory.Lp ℝ 2 μ :=
  Complex.reCLM.compLp f

/-- Pointwise imaginary part `L²(μ; ℂ) → L²(μ; ℝ)`. -/
def imH2 (f : H2 μ) : MeasureTheory.Lp ℝ 2 μ :=
  Complex.imCLM.compLp f

/-- Embedding `L²(μ; ℝ) → L²(μ; ℂ)`. -/
def ofRealH2 (f : MeasureTheory.Lp ℝ 2 μ) : H2 μ :=
  Complex.ofRealCLM.compLp f

/-- Pointwise a.e. action of `reH2`. -/
theorem reH2_coeFn (f : H2 μ) : (reH2 f : E2 → ℝ) =ᵐ[μ] fun x ↦ (f x).re :=
  Complex.reCLM.coeFn_compLp f

/-- Pointwise a.e. action of `imH2`. -/
theorem imH2_coeFn (f : H2 μ) : (imH2 f : E2 → ℝ) =ᵐ[μ] fun x ↦ (f x).im :=
  Complex.imCLM.coeFn_compLp f

/-- Pointwise a.e. action of `ofRealH2`. -/
theorem ofRealH2_coeFn (f : MeasureTheory.Lp ℝ 2 μ) :
    (ofRealH2 f : E2 → ℂ) =ᵐ[μ] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

/-- Cartesian decomposition `f = ofRealH2 (reH2 f) + I • ofRealH2 (imH2 f)` in `L²(μ; ℂ)`. -/
theorem ofRealH2_re_add_I_mul_im (f : H2 μ) :
    ofRealH2 (reH2 f) + Complex.I • ofRealH2 (imH2 f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ofRealH2 (reH2 f)) (Complex.I • ofRealH2 (imH2 f)),
    ofRealH2_coeFn (reH2 f), Lp.coeFn_smul Complex.I (ofRealH2 (imH2 f)),
    ofRealH2_coeFn (imH2 f), reH2_coeFn f, imH2_coeFn f] with x hx1 hx2 hx3 hx4 hx5 hx6
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx3 ⊢
  rw [hx1, hx2, hx3, hx4, hx5, hx6]
  have hreim := Complex.re_add_im (f x)
  linear_combination hreim

private lemma ae_norm_le_LInf (q : LInf μ) : ∀ᵐ x ∂μ, ‖q x‖ ≤ ‖q‖ := by
  have h1 : ∀ᵐ x ∂μ, ‖q x‖ₑ ≤ eLpNormEssSup (q : E2 → ℂ) μ := ae_le_eLpNormEssSup
  have h2 : eLpNormEssSup (q : E2 → ℂ) μ = ENNReal.ofReal ‖q‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable q), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top q)]
  filter_upwards [h1] with x hx
  rw [h2, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg q)] at hx
  exact hx

private lemma memLp_mul_LInf_H2 (q : LInf μ) (f : H2 μ) :
    MemLp (fun x ↦ q x * f x) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := ‖q‖)
    ((Lp.aestronglyMeasurable q).mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_norm_le_LInf q] with x hqx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hqx (norm_nonneg _)

private def mulLinearMap (q : LInf μ) : H2 μ →ₗ[ℂ] H2 μ where
  toFun f := (memLp_mul_LInf_H2 q f).toLp (fun x ↦ q x * f x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_mul_LInf_H2 q (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_LInf_H2 q f).toLp _) ((memLp_mul_LInf_H2 q g).toLp _),
      (memLp_mul_LInf_H2 q f).coeFn_toLp, (memLp_mul_LInf_H2 q g).coeFn_toLp,
      Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_mul_LInf_H2 q (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mul_LInf_H2 q f).toLp _),
      (memLp_mul_LInf_H2 q f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 h4 ⊢
    rw [h1, h2, h3, h4]
    ring

/-- Pointwise multiplication operator `M_q : f ↦ q · f` on `L²(μ; ℂ)` induced by `q ∈ L^∞(μ; ℂ)`. -/
def mulOp (q : LInf μ) : H2 μ →L[ℂ] H2 μ :=
  LinearMap.mkContinuous (mulLinearMap q) ‖q‖ (fun f ↦ by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_mul_LInf_H2 q f).coeFn_toLp, ae_norm_le_LInf q] with x h1 h2
    change ‖(mulLinearMap q f) x‖ ≤ ‖q‖ * ‖f x‖
    rw [mulLinearMap, LinearMap.coe_mk, AddHom.coe_mk, h1, norm_mul]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- Pointwise a.e. evaluation of `mulOp q f`. -/
theorem mulOp_coeFn (q : LInf μ) (f : H2 μ) :
    (mulOp q f : E2 → ℂ) =ᵐ[μ] fun x ↦ q x * f x := by
  have happ : mulOp q f = (memLp_mul_LInf_H2 q f).toLp (fun x ↦ q x * f x) := rfl
  rw [happ]
  exact (memLp_mul_LInf_H2 q f).coeFn_toLp

/-- `L²` norm bound `‖mulOp q f‖ ≤ ‖q‖ * ‖f‖`. -/
theorem norm_mulOp_apply_le (q : LInf μ) (f : H2 μ) :
    ‖mulOp q f‖ ≤ ‖q‖ * ‖f‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) f

/-- Operator norm bound `‖mulOp q‖ ≤ ‖q‖`. -/
theorem norm_mulOp_le (q : LInf μ) : ‖mulOp q‖ ≤ ‖q‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- Commutativity `mulOp q₁ (mulOp q₂ f) = mulOp q₂ (mulOp q₁ f)`. -/
theorem mulOp_comm_apply (q₁ q₂ : LInf μ) (f : H2 μ) :
    mulOp q₁ (mulOp q₂ f) = mulOp q₂ (mulOp q₁ f) := by
  apply Lp.ext
  filter_upwards [mulOp_coeFn q₁ (mulOp q₂ f), mulOp_coeFn q₂ f,
    mulOp_coeFn q₂ (mulOp q₁ f), mulOp_coeFn q₁ f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

private def mulOpLinearMap : LInf μ →ₗ[ℂ] (H2 μ →L[ℂ] H2 μ) where
  toFun := mulOp
  map_add' q₁ q₂ := by
    ext f
    simp only [add_apply]
    filter_upwards [mulOp_coeFn (q₁ + q₂) f, Lp.coeFn_add q₁ q₂,
      Lp.coeFn_add (mulOp q₁ f) (mulOp q₂ f), mulOp_coeFn q₁ f, mulOp_coeFn q₂ f] with
      x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h3 ⊢
    rw [h1, h2, h3, h4, h5, add_mul]
  map_smul' c q := by
    ext f
    simp only [smul_apply, RingHom.id_apply]
    filter_upwards [mulOp_coeFn (c • q) f, Lp.coeFn_smul c q,
      Lp.coeFn_smul c (mulOp q f), mulOp_coeFn q f] with x h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
    rw [h1, h2, h3, h4]
    ring

/-- The map `q ↦ mulOp q` as a bounded `ℂ`-linear operator
`L^∞(μ; ℂ) →L[ℂ] (L²(μ; ℂ) →L[ℂ] L²(μ; ℂ))`. -/
def mulOpCLM : LInf μ →L[ℂ] (H2 μ →L[ℂ] H2 μ) :=
  LinearMap.mkContinuous mulOpLinearMap 1 (fun q ↦ by
    dsimp [mulOpLinearMap]
    simpa using norm_mulOp_le q)

/-- Evaluation of `mulOpCLM`. -/
@[simp, grind =]
theorem mulOpCLM_apply (q : LInf μ) : mulOpCLM q = mulOp q :=
  LinearMap.mkContinuous_apply _ _ _ q

end LInfAndMul

/-! ### 3. Complex-Conjugate Operators on `L²(μ; ℂ)` -/

section ConjOperator

variable {μ : Measure E2}

/-- Norm preservation of pointwise complex conjugation on `L²(μ; ℂ)`. -/
@[simp, grind =]
theorem norm_star_H2 (f : H2 μ) : ‖star f‖ = ‖f‖ := by
  apply le_antisymm
  · simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (by
      filter_upwards [Lp.coeFn_star f] with x hx
      simp [hx])
  · simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (by
      filter_upwards [Lp.coeFn_star f] with x hx
      simp [hx])

/-- Inner product identity `⟪star f, star g⟫_ℂ = ⟪g, f⟫_ℂ` on `L²(μ; ℂ)`. -/
theorem inner_star_star (f g : H2 μ) : ⟪star f, star g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f, Lp.coeFn_star g] with x hxf hxg
  simp [hxf, hxg, mul_comm]

/-- Physics-convention bilinear pairing identity `⟪star g, f⟫_ℂ = ∫ x, f x * g x ∂μ`. -/
theorem inner_star_left_eq_integral_mul (f g : H2 μ) :
    ⟪star g, f⟫_ℂ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star g] with x hxg
  simp [hxg]

/-- Pointwise complex conjugation commutes with `mulOp q` up to conjugating `q`:
`star (mulOp q f) = mulOp (star q) (star f)`. -/
theorem star_mulOp (q : LInf μ) (f : H2 μ) :
    star (mulOp q f) = mulOp (star q) (star f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (mulOp q f), mulOp_coeFn q f,
    mulOp_coeFn (star q) (star f), Lp.coeFn_star q, Lp.coeFn_star f] with x h1 h2 h3 h4 h5
  simp [h1, h2, h3, h4, h5]

private lemma star_add_H2 (f g : H2 μ) : star (f + g) = star f + star g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g,
    Lp.coeFn_add (star f) (star g), Lp.coeFn_star f, Lp.coeFn_star g] with x h1 h2 h3 h4 h5
  simp only [Pi.star_apply, Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5, star_add]

private lemma star_smul_H2 (c : ℂ) (f : H2 μ) : star (c • f) = star c • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_smul (star c) (star f), Lp.coeFn_star f] with x h1 h2 h3 h4
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4, star_mul']

private def conjLinearMap (A : H2 μ →L[ℂ] H2 μ) : H2 μ →ₗ[ℂ] H2 μ where
  toFun g := star (A (star g))
  map_add' g₁ g₂ := by
    rw [star_add_H2, map_add, star_add_H2]
  map_smul' c g := by
    rw [star_smul_H2, map_smul, star_smul_H2, star_star, RingHom.id_apply]

/-- Complex-conjugate operator `\overline{A}` acting by `g ↦ star (A (star g))`. Since complex
conjugation is applied both before and after `A`, `conjOp A` is `ℂ`-linear and bounded. -/
def conjOp (A : H2 μ →L[ℂ] H2 μ) : H2 μ →L[ℂ] H2 μ :=
  LinearMap.mkContinuous (conjLinearMap A) ‖A‖ (fun g ↦ by
    calc ‖conjLinearMap A g‖ = ‖A (star g)‖ := norm_star_H2 _
      _ ≤ ‖A‖ * ‖star g‖ := A.le_opNorm _
      _ = ‖A‖ * ‖g‖ := by rw [norm_star_H2])

/-- Evaluation of `conjOp A`. -/
@[simp, grind =]
theorem conjOp_apply (A : H2 μ →L[ℂ] H2 μ) (g : H2 μ) :
    conjOp A g = star (A (star g)) :=
  LinearMap.mkContinuous_apply _ _ _ g

/-- `conjOp` is an involution: `conjOp (conjOp A) = A`. -/
@[simp, grind =]
theorem conjOp_conjOp (A : H2 μ →L[ℂ] H2 μ) :
    conjOp (conjOp A) = A := by
  ext g
  simp

/-- `conjOp` fixes the identity operator. -/
@[simp, grind =]
theorem conjOp_one : conjOp (1 : H2 μ →L[ℂ] H2 μ) = 1 := by
  ext g
  simp

/-- `conjOp` distributes over operator addition. -/
@[simp, grind =]
theorem conjOp_add (A B : H2 μ →L[ℂ] H2 μ) :
    conjOp (A + B) = conjOp A + conjOp B := by
  ext g
  simp [star_add_H2]

/-- `conjOp` preserves operator composition: `conjOp (A ∘L B) = conjOp A ∘L conjOp B`. -/
@[simp, grind =]
theorem conjOp_comp (A B : H2 μ →L[ℂ] H2 μ) :
    conjOp (A ∘L B) = conjOp A ∘L conjOp B := by
  ext g
  simp

/-- `conjOp` commutes with multiplication by a real scatterer `ofRealLInf q`. -/
theorem conjOp_mulOp_ofReal (q : LInfReal μ) :
    conjOp (mulOp (ofRealLInf q)) = mulOp (ofRealLInf q) := by
  have hq : star (ofRealLInf q) = ofRealLInf q := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (ofRealLInf q), ofRealLInf_coeFn q] with x h1 h2
    simp only [Pi.star_apply] at h1
    rw [h1, h2, Complex.star_def, Complex.conj_ofReal]
  refine ContinuousLinearMap.ext fun g ↦ ?_
  rw [conjOp_apply, star_mulOp, star_star, hq]

end ConjOperator

/-! ### 4. Symmetric `L²` Integral Operators and Conjugate-Adjoint Identity -/

section SymmetricKernel

variable {μ : Measure E2}

private lemma integrable_norm_sq_of_memLp_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α} {f : α → E} (hf : MemLp f 2 ν) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma ae_memLp_kernel_slice [SFinite μ] {K : E2 × E2 → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun y ↦ K (x, y)) 2 μ := by
  have hK2 : Integrable (fun p : E2 × E2 ↦ ‖K p‖ ^ 2) (μ.prod μ) :=
    integrable_norm_sq_of_memLp_two hK
  have hae_meas : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun y ↦ K (x, y)) μ :=
    hK.aestronglyMeasurable.prodMk_left
  filter_upwards [hae_meas, hK2.prod_right_ae] with x hxm hxint
  rw [memLp_two_iff_integrable_sq_norm hxm]
  exact hxint

private lemma ae_integrable_kernel_mul [SFinite μ] {K : E2 × E2 → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (f : H2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * f y) μ := by
  filter_upwards [ae_memLp_kernel_slice hK] with x hKx
  exact hKx.integrable_mul (Lp.memLp f)

private lemma norm_integral_kernel_mul_sq_le {K : E2 × E2 → ℂ} {x : E2}
    (hKx : MemLp (fun y ↦ K (x, y)) 2 μ) (f : H2 μ) :
    ‖∫ y, K (x, y) * f y ∂μ‖ ^ 2 ≤ (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) * (∫ y, ‖f y‖ ^ 2 ∂μ) := by
  have h1 : ‖∫ y, K (x, y) * f y ∂μ‖ ≤ ∫ y, ‖K (x, y)‖ * ‖f y‖ ∂μ := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun y ↦ K (x, y) * f y)
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have hKx' : MemLp (fun y ↦ K (x, y)) (ENNReal.ofReal 2) μ := by rwa [htwo]
  have hf' : MemLp (f : E2 → ℂ) (ENNReal.ofReal 2) μ := by rw [htwo]; exact Lp.memLp f
  have h2 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hKx' hf'
  simp only [Real.rpow_two, one_div] at h2
  have hle : ‖∫ y, K (x, y) * f y ∂μ‖ ≤
      (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹) * (∫ y, ‖f y‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹) :=
    h1.trans h2
  have hnonnegA : 0 ≤ ∫ y, ‖K (x, y)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hnonnegB : 0 ≤ ∫ y, ‖f y‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  calc ‖∫ y, K (x, y) * f y ∂μ‖ ^ 2
      ≤ ((∫ y, ‖K (x, y)‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹) *
          (∫ y, ‖f y‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹)) ^ 2 := by
        gcongr
    _ = ((∫ y, ‖K (x, y)‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹)) ^ 2 *
          ((∫ y, ‖f y‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹)) ^ 2 := mul_pow _ _ _
    _ = (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) * (∫ y, ‖f y‖ ^ 2 ∂μ) := by
        rw [← Real.rpow_natCast ((∫ y, ‖K (x, y)‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹)) 2,
          ← Real.rpow_natCast ((∫ y, ‖f y‖ ^ 2 ∂μ) ^ ((2 : ℝ)⁻¹)) 2,
          ← Real.rpow_mul hnonnegA, ← Real.rpow_mul hnonnegB]
        norm_num

private lemma memLp_kernel_integral [SFinite μ] {K : E2 × E2 → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (f : H2 μ) :
    MemLp (fun x ↦ ∫ y, K (x, y) * f y ∂μ) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∫ y, K (x, y) * f y ∂μ) μ :=
    (hK.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : Integrable (fun x ↦ (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) * (∫ y, ‖f y‖ ^ 2 ∂μ)) μ :=
    ((integrable_norm_sq_of_memLp_two hK).integral_prod_left).mul_const _
  refine hdom.mono' (hmeas.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_memLp_kernel_slice hK] with x hKx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_integral_kernel_mul_sq_le hKx f

private lemma norm_sq_H2_eq_integral (g : H2 μ) : ‖g‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂μ := by
  have hre : (⟪g, g⟫_ℂ : ℂ).re = ‖g‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← hre, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma norm_toLp_kernel_integral_le [SFinite μ] {K : E2 × E2 → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (f : H2 μ) :
    ‖(memLp_kernel_integral hK f).toLp (fun x ↦ ∫ y, K (x, y) * f y ∂μ)‖ ≤
      √(∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ)) * ‖f‖ := by
  have hnonneg : 0 ≤ √(∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ)) * ‖f‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), norm_sq_H2_eq_integral,
    norm_sq_H2_eq_integral f]
  have hcongr : ∫ x, ‖(memLp_kernel_integral hK f).toLp (fun x ↦ ∫ y, K (x, y) * f y ∂μ) x‖ ^ 2 ∂μ =
      ∫ x, ‖∫ y, K (x, y) * f y ∂μ‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_kernel_integral hK f).coeFn_toLp] with x hx
    rw [hx]
  rw [hcongr]
  have hK_sq := integrable_norm_sq_of_memLp_two hK
  have hdom : Integrable (fun x ↦ (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) * (∫ y, ‖f y‖ ^ 2 ∂μ)) μ :=
    (hK_sq.integral_prod_left).mul_const _
  calc ∫ x, ‖∫ y, K (x, y) * f y ∂μ‖ ^ 2 ∂μ
      ≤ ∫ x, (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) * (∫ y, ‖f y‖ ^ 2 ∂μ) ∂μ := by
        refine integral_mono_ae (integrable_norm_sq_of_memLp_two (memLp_kernel_integral hK f))
          hdom ?_
        filter_upwards [ae_memLp_kernel_slice hK] with x hKx
        exact norm_integral_kernel_mul_sq_le hKx f
    _ = (∫ x, ∫ y, ‖K (x, y)‖ ^ 2 ∂μ ∂μ) * (∫ y, ‖f y‖ ^ 2 ∂μ) := integral_mul_const _ _
    _ = (∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ)) * (∫ y, ‖f y‖ ^ 2 ∂μ) := by
        rw [← integral_prod _ hK_sq]

private def symmKernelLinearMap [SFinite μ] (K : E2 × E2 → ℂ) (hK : MemLp K 2 (μ.prod μ)) :
    H2 μ →ₗ[ℂ] H2 μ where
  toFun f := (memLp_kernel_integral hK f).toLp (fun x ↦ ∫ y, K (x, y) * f y ∂μ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_kernel_integral hK (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_kernel_integral hK f).toLp _)
        ((memLp_kernel_integral hK g).toLp _),
      (memLp_kernel_integral hK f).coeFn_toLp, (memLp_kernel_integral hK g).coeFn_toLp,
      ae_integrable_kernel_mul hK f, ae_integrable_kernel_mul hK g] with
      x h1 h2 h3 h4 hif hig
    simp only [Pi.add_apply] at h2
    rw [h1, h2, h3, h4, ← integral_add hif hig]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with y hy
    simp only [Pi.add_apply] at hy
    rw [hy, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_kernel_integral hK (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_kernel_integral hK f).toLp _),
      (memLp_kernel_integral hK f).coeFn_toLp] with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 ⊢
    rw [h1, h2, h3, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with y hy
    simp only [Pi.smul_apply, smul_eq_mul] at hy
    rw [hy]
    ring

/-- Hilbert–Schmidt integral operator `(T_K f)(x) = ∫ y, K(x, y) f(y) ∂μ(y)` on `L²(μ; ℂ)`
induced by an `L²(μ ⊗ μ)` kernel `K`. -/
def symmKernelOp [SFinite μ] (K : E2 × E2 → ℂ) (hK : MemLp K 2 (μ.prod μ)) : H2 μ →L[ℂ] H2 μ :=
  LinearMap.mkContinuous (symmKernelLinearMap K hK) (√(∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ)))
    (norm_toLp_kernel_integral_le hK)

/-- Pointwise a.e. evaluation of `symmKernelOp K hK f`. -/
theorem symmKernelOp_coeFn [SFinite μ] (K : E2 × E2 → ℂ) (hK : MemLp K 2 (μ.prod μ)) (f : H2 μ) :
    (symmKernelOp K hK f : E2 → ℂ) =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * f y ∂μ := by
  have happ : symmKernelOp K hK f =
      (memLp_kernel_integral hK f).toLp (fun x ↦ ∫ y, K (x, y) * f y ∂μ) := rfl
  rw [happ]
  exact (memLp_kernel_integral hK f).coeFn_toLp

/-- Operator norm bound `‖symmKernelOp K hK‖ ≤ √(∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ))`. -/
theorem norm_symmKernelOp_le [SFinite μ] (K : E2 × E2 → ℂ) (hK : MemLp K 2 (μ.prod μ)) :
    ‖symmKernelOp K hK‖ ≤ √(∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

private lemma integrable_kernel_prod_mul {K : E2 × E2 → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (f g : H2 μ) :
    Integrable (fun p : E2 × E2 ↦ star (g p.1) * (K p * f p.2)) (μ.prod μ) := by
  have hg2 : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := integrable_norm_sq_of_memLp_two (Lp.memLp g)
  have hf2 : Integrable (fun y ↦ ‖f y‖ ^ 2) μ := integrable_norm_sq_of_memLp_two (Lp.memLp f)
  have hprod_sq : Integrable (fun p : E2 × E2 ↦ ‖star (g p.1) * f p.2‖ ^ 2) (μ.prod μ) := by
    have heq : (fun p : E2 × E2 ↦ ‖star (g p.1) * f p.2‖ ^ 2) =
        fun p : E2 × E2 ↦ ‖g p.1‖ ^ 2 * ‖f p.2‖ ^ 2 := by
      ext p; simp [mul_pow]
    rw [heq]
    exact hg2.mul_prod hf2
  have hmeas_gf : AEStronglyMeasurable (fun p : E2 × E2 ↦ star (g p.1) * f p.2) (μ.prod μ) :=
    ((Lp.aestronglyMeasurable g).star.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hmem_gf : MemLp (fun p : E2 × E2 ↦ star (g p.1) * f p.2) 2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hmeas_gf).mpr hprod_sq
  have hmul := hK.integrable_mul hmem_gf
  refine hmul.congr (.of_forall fun p ↦ ?_)
  simp only [Pi.mul_apply]
  ring

/-- Conjugate-adjoint symmetry `(T_K)† = conjOp T_K` for any symmetric `L²(μ ⊗ μ)` kernel
`K(x, y) = K(y, x)`. -/
theorem adjoint_symmKernelOp [SFinite μ] (K : E2 × E2 → ℂ) (hK : MemLp K 2 (μ.prod μ))
    (hK_symm : ∀ x y, K (x, y) = K (y, x)) :
    (symmKernelOp K hK)† = conjOp (symmKernelOp K hK) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  rw [conjOp_apply, inner_star_left_eq_integral_mul, L2.inner_def]
  have h1 : ∫ y, f y * symmKernelOp K hK (star g) y ∂μ =
      ∫ y, ∫ x, star (g x) * (K (x, y) * f y) ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [symmKernelOp_coeFn K hK (star g)] with y hy
    rw [hy, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star g] with x hx
    simp only [Pi.star_apply] at hx
    rw [hx, hK_symm y x]
    ring
  have h2 : ∫ x, ⟪g x, symmKernelOp K hK f x⟫_ℂ ∂μ =
      ∫ x, ∫ y, star (g x) * (K (x, y) * f y) ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [symmKernelOp_coeFn K hK f] with x hx
    simp only [RCLike.inner_apply, RCLike.star_def, hx, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    ring
  rw [h1, h2]
  exact integral_integral_swap (Integrable.swap (integrable_kernel_prod_mul hK f g))

/-- Constant-coefficient 2D Helmholtz integral operator `\hat{S}` (eq. `\eqref{integration}`):
`\hat{S}(f)(x) = -k^2 ∫ G(x, y) f(y) ∂μ(y)`. -/
def helmholtzBaseOp [SFinite μ] (k : ℝ)
    (hG : MemLp (fun p : E2 × E2 ↦ helmholtzGreenKernel2D k p.1 p.2) 2 (μ.prod μ)) :
    H2 μ →L[ℂ] H2 μ :=
  (-((k : ℂ) ^ 2)) • symmKernelOp (fun p : E2 × E2 ↦ helmholtzGreenKernel2D k p.1 p.2) hG

/-- Pointwise a.e. evaluation of `helmholtzBaseOp`: `\hat{S}(f)(x) = -k^2 ∫ G(x, y) f(y) ∂μ(y)`. -/
theorem helmholtzBaseOp_coeFn [SFinite μ] (k : ℝ)
    (hG : MemLp (fun p : E2 × E2 ↦ helmholtzGreenKernel2D k p.1 p.2) 2 (μ.prod μ)) (f : H2 μ) :
    (helmholtzBaseOp k hG f : E2 → ℂ) =ᵐ[μ]
      fun x ↦ -((k : ℂ) ^ 2) * ∫ y, helmholtzGreenKernel2D k x y * f y ∂μ := by
  filter_upwards [Lp.coeFn_smul (-((k : ℂ) ^ 2))
      (symmKernelOp (fun p : E2 × E2 ↦ helmholtzGreenKernel2D k p.1 p.2) hG f),
    symmKernelOp_coeFn (fun p : E2 × E2 ↦ helmholtzGreenKernel2D k p.1 p.2) hG f] with x h1 h2
  simp only [helmholtzBaseOp, smul_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [h1, h2]

/-- Conjugate-adjoint identity `\hat{S}† = conjOp \hat{S}` for the constant-coefficient 2D
Helmholtz integral operator (for every real wavenumber `k : ℝ`). -/
theorem adjoint_helmholtzBaseOp [SFinite μ] (k : ℝ)
    (hG : MemLp (fun p : E2 × E2 ↦ helmholtzGreenKernel2D k p.1 p.2) 2 (μ.prod μ)) :
    (helmholtzBaseOp k hG)† = conjOp (helmholtzBaseOp k hG) := by
  have hadj := adjoint_symmKernelOp (fun p : E2 × E2 ↦ helmholtzGreenKernel2D k p.1 p.2) hG
    (fun x y ↦ helmholtzGreenKernel2D_symm k x y)
  rw [helmholtzBaseOp, map_smulₛₗ, hadj]
  refine ContinuousLinearMap.ext fun g ↦ ?_
  simp only [smul_apply, conjOp_apply, star_smul_H2]
  simp

end SymmetricKernel

end Papers.arxiv_2409_09480
