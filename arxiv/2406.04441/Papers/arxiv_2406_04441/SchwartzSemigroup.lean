module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04441.Defs
public import PaperLib.Analysis.Fourier.ComplexGaussian
public import PaperLib.Analysis.Fourier.FresnelIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

/-!
# Schwartz-Space Schrödinger Semigroup, Fourier Representation, and Kernel Identities

Formalization of Section 2 (`\label{S:erwin}`) of Garofalo–Lunardi (`arXiv:2406.04441v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* **Proposition 2.2 (`\label{P:ftgaussian}`)**: `prop_ft_complexGaussian_general`,
  `prop_ft_complexGaussian_imag`.
* **Lemma 2.3 (`\label{L:complexG}`)**: `lemma_fresnel_quadratic`,
  `fresnel_phase_erratum_witness` (documenting the missing `π` in `\eqref{iG}`).
* **Schwartz semigroup (`\eqref{eccolina}`, `\eqref{eccola}`)**: `expDriftCLE`,
  `schrodingerMultiplier`, `schrodingerSemigroupSchwartz`, `fourier_schrodingerSemigroupSchwartz`,
  `fourier_schrodingerSemigroup`.
* **Lemmas/Propositions 2.5, 2.7, 2.8**: `fourier_schrodingerDriftOpSchwartz` (`\eqref{L}`),
  `schrodingerDriftOp_schrodingerSemigroup_comm` (`\label{L:mapTt}`),
  `schrodingerSemigroup_add` (`\label{P:sg}`), `tendsto_schrodingerKernel_integral_right`
  (`\eqref{S1}`), and `tendsto_schrodingerKernel_integral_left` (`\eqref{S2}`).
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace Matrix Matrix.Norms.Operator SchwartzMap

attribute [local instance] Matrix.linftyOpTopologicalSpace

private abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev SchwartzC (m : ℕ) := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)

section MatrixExpAndFlow

private noncomputable def mkRLM {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := hadd, map_smul' := hsmul }
private theorem hasDerivAt_exp_smul {m : ℕ} (B : MatR m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) (B * NormedSpace.exp (t • B)) t :=
  (((Commute.refl B).smul_left t).exp_left).eq ▸ hasDerivAt_exp_smul_const B t
private theorem continuous_exp_smul {m : ℕ} (B : MatR m) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • B)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul B t).continuousAt
private theorem exp_smul_transpose {m : ℕ} (B : MatR m) (s : ℝ) :
    (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) :=
  (Matrix.exp_transpose (s • B)).symm.trans (congrArg NormedSpace.exp (Matrix.transpose_smul s B))
private theorem det_exp_smul {m : ℕ} (B : MatR m) (t : ℝ) :
    (NormedSpace.exp (t • B)).det = Real.exp (t * B.trace) :=
  (Matrix.det_exp (t • B)).trans (by simp [Matrix.trace_smul, smul_eq_mul, ← Real.exp_eq_exp_ℝ])
private theorem exp_smul_mulVec_exp_neg_smul {m : ℕ} (B : MatR m) (t : ℝ) (v : Fin m → ℝ) :
    (NormedSpace.exp (t • B)).mulVec ((NormedSpace.exp ((-t) • B)).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← NormedSpace.exp_add_of_commute
    (((Commute.refl B).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mulVec]
private theorem exp_neg_smul_mulVec_exp_smul {m : ℕ} (B : MatR m) (t : ℝ) (v : Fin m → ℝ) :
    (NormedSpace.exp ((-t) • B)).mulVec ((NormedSpace.exp (t • B)).mulVec v) = v := by
  have h := exp_smul_mulVec_exp_neg_smul B (-t) v; rwa [neg_neg] at h
private theorem exp_add_smul_mulVec {m : ℕ} (B : MatR m) (s t : ℝ) (v : Fin m → ℝ) :
    (NormedSpace.exp ((s + t) • B)).mulVec v =
      (NormedSpace.exp (s • B)).mulVec ((NormedSpace.exp (t • B)).mulVec v) := by
  rw [Matrix.mulVec_mulVec, add_smul,
    NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left s).smul_right t)]
private theorem exp_smul_comm_mulVec {m : ℕ} (B : MatR m) (t : ℝ) (v : Fin m → ℝ) :
    (NormedSpace.exp (t • B)).mulVec (B.mulVec v) =
      B.mulVec ((NormedSpace.exp (t • B)).mulVec v) := by
  rw [Matrix.mulVec_mulVec, (((Commute.refl B).smul_left t).exp_left).eq, ← Matrix.mulVec_mulVec]
private noncomputable def coordRLM {m : ℕ} (i : Fin m) : ESp m →L[ℝ] ℝ :=
  mkRLM (fun v ↦ v.ofLp i) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private theorem coordRLM_apply {m : ℕ} (i : Fin m) (u : ESp m) : coordRLM i u = u.ofLp i := rfl
private noncomputable def mulVecCLM {m : ℕ} (M : MatR m) : ESp m →L[ℝ] ESp m :=
  mkRLM (fun v ↦ WithLp.toLp 2 (M.mulVec v.ofLp))
    (fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]) (fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul])

/-- The linear flow `x ↦ e^{tB} x` as a continuous linear equivalence on `ℝ^m`. -/
@[expose] noncomputable def expDriftCLE {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)
      invFun := fun x ↦ WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp)
      left_inv := fun x ↦ by ext i; exact congr_fun (exp_neg_smul_mulVec_exp_smul B t x.ofLp) i
      right_inv := fun x ↦ by ext i; exact congr_fun (exp_smul_mulVec_exp_neg_smul B t x.ofLp) i
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] }
@[simp] theorem expDriftCLE_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    expDriftCLE B t x = WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp) := rfl
@[simp] theorem expDriftCLE_symm_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (expDriftCLE B t).symm x = WithLp.toLp 2 ((NormedSpace.exp ((-t) • B)).mulVec x.ofLp) := rfl
theorem expDriftCLE_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : expDriftCLE B 0 x = x := by ext i; simp
/-- Time derivative of the linear flow `s ↦ expDriftCLE B s x`. -/
theorem hasDerivAt_expDriftCLE {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun s : ℝ ↦ expDriftCLE B s x)
      (WithLp.toLp 2 (B.mulVec (expDriftCLE B t x).ofLp)) t := by
  let L := mkRLM (fun M : MatR m ↦ WithLp.toLp 2 (M.mulVec x.ofLp))
    (fun _ _ ↦ by ext i; simp [Matrix.add_mulVec]) (fun _ _ ↦ by ext i; simp [Matrix.smul_mulVec])
  exact (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul B t)).congr_deriv
    (by ext i; simp [L, mkRLM, Matrix.mulVec_mulVec])
/-- Adjoint identity `⟪e^{tB} x, ξ⟫ = ⟪x, e^{tBᵀ} ξ⟫` for `expDriftCLE`. -/
theorem inner_expDriftCLE_left {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin m)) :
    ⟪expDriftCLE B t x, ξ⟫_ℝ = ⟪x, expDriftCLE Bᵀ t ξ⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, expDriftCLE_apply, star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, exp_smul_transpose]
/-- Uniform operator-norm bound for `expDriftCLE B s` on compact time intervals `[a, b]`. -/
theorem exists_opNorm_expDriftCLE_bound {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Set.Icc a b, ‖(expDriftCLE B s).toContinuousLinearMap‖ ≤ C := by
  let Φ := mkRLM (fun M : MatR m ↦ mulVecCLM M)
    (fun _ _ ↦ by ext v i; simp [mulVecCLM, mkRLM, Matrix.add_mulVec])
    (fun _ _ ↦ by ext v i; simp [mulVecCLM, mkRLM, Matrix.smul_mulVec])
  have hcont_op : Continuous (fun s : ℝ ↦ ‖(expDriftCLE B s).toContinuousLinearMap‖) := by
    have heq : (fun s : ℝ ↦ ‖(expDriftCLE B s).toContinuousLinearMap‖) =
        fun s ↦ ‖Φ (NormedSpace.exp (s • B))‖ := by funext s; congr 1
    rw [heq]; exact (Φ.continuous.comp (continuous_exp_smul B)).norm
  obtain ⟨s_max, _, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hcont_op.continuousOn
  exact ⟨max 1 ‖(expDriftCLE B s_max).toContinuousLinearMap‖, le_max_left _ _,
    fun s hs ↦ (hs_max hs).trans (le_max_right _ _)⟩
private theorem linearMap_det_expDriftCLE {m : ℕ} (B : MatR m) (t : ℝ) :
    LinearMap.det ((expDriftCLE B t).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m) =
      Real.exp (t * B.trace) := by
  let e : ESp m ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  have hconj : (e : ESp m →ₗ[ℝ] (Fin m → ℝ)).comp
      (((expDriftCLE B t).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m).comp
        (e.symm : (Fin m → ℝ) →ₗ[ℝ] ESp m)) = Matrix.toLin' (NormedSpace.exp (t • B)) := by
    ext v i; simp [e]
  rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_toLin', det_exp_smul]
private theorem integral_comp_expDriftCLE {m : ℕ} (B : MatR m) (t : ℝ) (g : ESp m → ℂ) :
    ∫ x : ESp m, g (expDriftCLE B t x) =
      ((Real.exp (-t * B.trace) : ℝ) : ℂ) * ∫ y : ESp m, g y := by
  have hdet :
      LinearMap.det ((expDriftCLE B t).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m) ≠ 0 := by
    rw [linearMap_det_expDriftCLE]; exact (Real.exp_pos _).ne'
  have hmap := (expDriftCLE B t).toHomeomorph.measurableEmbedding.integral_map g (μ := volume)
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at hmap; rw [← hmap]
  change (∫ y : ESp m, g y ∂Measure.map
    ((expDriftCLE B t).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m) volume) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ESp m)) hdet,
    integral_smul_measure, linearMap_det_expDriftCLE, abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
    ENNReal.toReal_ofReal (by positivity), ← Real.exp_neg, neg_mul, Complex.real_smul]
private theorem fourier_compCLM_expDriftCLE {m : ℕ} (B : MatR m) (t : ℝ)
    (ψ : SchwartzC m) (ξ : ESp m) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t) ψ)) ξ =
      ((Real.exp (-t * B.trace) : ℝ) : ℂ) * (𝓕 ψ) (expDriftCLE Bᵀ (-t) ξ) := by
  simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq',
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]
  have hinner : ∀ x : ESp m,
      ⟪x, ξ⟫_ℝ = ⟪expDriftCLE B t x, expDriftCLE Bᵀ (-t) ξ⟫_ℝ := fun x ↦ by
    rw [inner_expDriftCLE_left]; congr 1
    ext i; exact (congr_fun (exp_smul_mulVec_exp_neg_smul Bᵀ t ξ.ofLp) i).symm
  simp_rw [hinner]; exact integral_comp_expDriftCLE B t (fun y ↦
    Complex.exp (((-2 * Real.pi * ⟪y, expDriftCLE Bᵀ (-t) ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * ψ y)

end MatrixExpAndFlow

section ComplexGaussianAndFresnel

/-- Proposition 2.2 (`\label{P:ftgaussian}`, `\eqref{gengaussi2}`): distributional Fourier
transform for `Aᵀ = A`, `det A ≠ 0`, `Re A ≥ 0`. -/
theorem prop_ft_complexGaussian_general {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_det : A.det ≠ 0) (hA_re : (A.map Complex.re).PosSemidef)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin m),
      ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * (MeasureTheory.complexDetSqrt A)⁻¹ *
        Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
          A⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4) * (𝓕 φ) x =
    ∫ ξ : EuclideanSpace ℝ (Fin m),
      Complex.exp (-4 * Real.pi ^ 2 *
        ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) * φ ξ :=
  MeasureTheory.integral_complexGaussian_fourier_pairing_general hA_sym hA_det hA_re φ
/-- Proposition 2.2 (`\label{P:ftgaussian}`, `\eqref{imgaussian}`): purely imaginary case
`A = i A₀` for a real symmetric positive definite matrix `A₀`. -/
theorem prop_ft_complexGaussian_imag {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    (hA₀ : A₀.PosDef) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin m),
      ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * Complex.exp (-Complex.I * Real.pi * m / 4) *
        ((A₀.det.sqrt)⁻¹ : ℝ) *
        Complex.exp (Complex.I * ((star x.ofLp ⬝ᵥ A₀⁻¹.mulVec x.ofLp : ℝ) : ℂ) / 4) *
        (𝓕 φ) x =
    ∫ ξ : EuclideanSpace ℝ (Fin m),
      Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
        ((star ξ.ofLp ⬝ᵥ A₀.mulVec ξ.ofLp : ℝ) : ℂ)) * φ ξ :=
  MeasureTheory.integral_complexGaussian_fourier_pairing hA₀ φ
/-- Lemma 2.3 (`\label{L:complexG}`, `\eqref{iG}`): improper multidimensional Fresnel integral. -/
theorem lemma_fresnel_quadratic {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    Tendsto (fun R : ℝ ↦
      ∫ x in {x : EuclideanSpace ℝ (Fin m) | ∀ j, |⟪x, hA.1.eigenvectorBasis j⟫_ℝ| ≤ R},
        Complex.exp (Complex.I * ((star x.ofLp ⬝ᵥ A.mulVec x.ofLp : ℝ) : ℂ)))
      atTop
      (𝓝 (Complex.exp (Complex.I * (Real.pi * m / 4)) *
        ((Real.pi ^ m / A.det).sqrt : ℂ))) :=
  MeasureTheory.tendsto_setIntegral_cexp_I_mul_quadratic hA
/-- Erratum witness for Lemma 2.3 (`\label{L:complexG}`, `\eqref{iG}`): at `m = 1, A = 1`,
the Fresnel limit is `exp (I * π / 4) √π`, distinct from `exp (I / 4) √π`. -/
theorem fresnel_phase_erratum_witness :
    Complex.exp (Complex.I * (1 / 4)) * (Real.pi.sqrt : ℂ) ≠
      Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ) ∧
    ∃ h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef,
      Tendsto (fun R : ℝ ↦
        ∫ x in {x : EuclideanSpace ℝ (Fin 1) | ∀ j, |⟪x, h1.1.eigenvectorBasis j⟫_ℝ| ≤ R},
          Complex.exp (Complex.I *
            ((star x.ofLp ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x.ofLp : ℝ) : ℂ)))
        atTop (𝓝 (Complex.exp (Complex.I * (Real.pi / 4)) * (Real.pi.sqrt : ℂ))) :=
  MeasureTheory.fresnel_phase_sharpness_witness

end ComplexGaussianAndFresnel

section SchwartzRepresentation

/-- The Fourier-side oscillatory Gaussian multiplier `ξ ↦ exp(-4π² i ⟨Q(t) ξ, ξ⟩)`. -/
@[expose] noncomputable def schrodingerMultiplier {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) : ℂ :=
  Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
    ((star ξ.ofLp ⬝ᵥ (covMatrix Q B t).mulVec ξ.ofLp : ℝ) : ℂ))
/-- Definitional expansion of `schrodingerMultiplier`. -/
theorem schrodingerMultiplier_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    schrodingerMultiplier Q B t ξ = Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
      ((star ξ.ofLp ⬝ᵥ (covMatrix Q B t).mulVec ξ.ofLp : ℝ) : ℂ)) := rfl
@[simp] theorem schrodingerMultiplier_zero {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) : schrodingerMultiplier Q B 0 ξ = 1 := by
  simp [schrodingerMultiplier]
/-- Real quadratic forms `ξ ↦ ⟨M ξ, ξ⟩` have temperate growth. -/
theorem hasTemperateGrowth_quadForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Function.HasTemperateGrowth
      (fun ξ : EuclideanSpace ℝ (Fin m) ↦ star ξ.ofLp ⬝ᵥ M.mulVec ξ.ofLp) := by
  have heq : (fun ξ : ESp m ↦ star ξ.ofLp ⬝ᵥ M.mulVec ξ.ofLp) =
      fun ξ ↦ ∑ i : Fin m, ∑ j : Fin m, M i j * (ξ.ofLp i * ξ.ofLp j) := by
    ext ξ; simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact Function.HasTemperateGrowth.sum fun i _ ↦ Function.HasTemperateGrowth.sum fun j _ ↦
    (Function.HasTemperateGrowth.const (M i j)).mul
      ((coordRLM i).hasTemperateGrowth.mul (coordRLM j).hasTemperateGrowth)
/-- The oscillatory Gaussian multiplier `schrodingerMultiplier Q B t` has temperate growth. -/
theorem hasTemperateGrowth_schrodingerMultiplier {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) : Function.HasTemperateGrowth (schrodingerMultiplier Q B t) := by
  let q : ESp m → ℝ := fun ξ ↦ -4 * Real.pi ^ 2 * (star ξ.ofLp ⬝ᵥ (covMatrix Q B t).mulVec ξ.ofLp)
  have heq : schrodingerMultiplier Q B t = (fun r : ℝ ↦ Complex.exp (r * Complex.I)) ∘ q := by
    ext ξ; simp only [schrodingerMultiplier, q, Function.comp_apply, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_pow]; congr 1; ring
  rw [heq]; exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((Function.HasTemperateGrowth.const (-4 * Real.pi ^ 2)).mul
      (hasTemperateGrowth_quadForm (covMatrix Q B t)))
/-- Unimodularity of `schrodingerMultiplier`: `‖schrodingerMultiplier Q B s η‖ = 1`. -/
@[simp] theorem norm_schrodingerMultiplier {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ)
    (η : EuclideanSpace ℝ (Fin m)) : ‖schrodingerMultiplier Q B s η‖ = 1 := by
  have heq : schrodingerMultiplier Q B s η = Complex.exp
      (((-4 * Real.pi ^ 2 * (star η.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp) : ℝ) : ℂ) *
        Complex.I) := by
    simp only [schrodingerMultiplier, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_pow]; congr 1; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]
/-- The Schrödinger solution operator `𝒯(t) : 𝓢(ℝ^m, ℂ) →L[ℂ] 𝓢(ℝ^m, ℂ)` (`\eqref{eccolina}`). -/
noncomputable def schrodingerSemigroupSchwartz {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t) ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))) ∘L
    SchwartzMap.fourierTransformCLM ℂ ∘L SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B t) ∘L
    SchwartzMap.fourierTransformCLM ℂ
private theorem compCLM_neg_fourier {m : ℕ} (ψ : SchwartzC m) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))) (𝓕 ψ) = 𝓕⁻ ψ :=
  (SchwartzMap.fourierInv_apply_eq ψ).symm
@[simp] theorem schrodingerSemigroupSchwartz_zero {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : schrodingerSemigroupSchwartz Q B 0 φ = φ := by
  have hsmul : SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B 0) (𝓕 φ) = 𝓕 φ := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_schrodingerMultiplier Q B 0)]
    simp
  simp only [schrodingerSemigroupSchwartz, ContinuousLinearMap.comp_apply,
    SchwartzMap.fourierTransformCLM_apply, hsmul, compCLM_neg_fourier,
    FourierPair.fourierInv_fourier_eq]
  ext x; simp
/-- Integral representation of `schrodingerSemigroupSchwartz` via Fourier inversion. -/
theorem schrodingerSemigroupSchwartz_eq_integral {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerSemigroupSchwartz Q B s φ x = ∫ η : EuclideanSpace ℝ (Fin m),
      Complex.exp (((2 * Real.pi * ⟪η, expDriftCLE B s x⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        schrodingerMultiplier Q B s η * (𝓕 φ) η := by
  simp only [schrodingerSemigroupSchwartz, ContinuousLinearMap.comp_apply,
    SchwartzMap.fourierTransformCLM_apply, compCLM_neg_fourier,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul]
  refine integral_congr_ae (.of_forall fun η ↦ ?_); dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_schrodingerMultiplier Q B s)]
  simp only [smul_eq_mul, SchwartzMap.fourier_coe]; push_cast; ring
/-- On Schwartz functions and `t ≥ 0`, `schrodingerSemigroupSchwartz` agrees pointwise with
`schrodingerSemigroup`. -/
theorem schrodingerSemigroupSchwartz_apply {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 ≤ t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerSemigroupSchwartz Q B t φ x = schrodingerSemigroup Q B t ⇑φ x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [schrodingerSemigroup_pos Q B ht_pos]
    simp only [schrodingerSemigroupSchwartz, ContinuousLinearMap.comp_apply,
      SchwartzMap.fourierTransformCLM_apply, compCLM_neg_fourier,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      SchwartzMap.fourierInv_coe]
    have hfun :
        (⇑(SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B t) (𝓕 φ)) : ESp m → ℂ) =
          fun ξ ↦ Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
            ((star ξ.ofLp ⬝ᵥ (covMatrix Q B t).mulVec ξ.ofLp : ℝ) : ℂ)) * (𝓕 φ) ξ :=
      funext fun ξ ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_schrodingerMultiplier Q B t)]
        rfl
    rw [hfun, MeasureTheory.fourierInv_cexp_neg_four_pi_sq_I_mul_quadratic_mul_fourier
      (hH t ht_pos) φ (expDriftCLE B t x), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [expDriftCLE_apply]; rw [schrodingerKernel_apply]
    have hquad : star (y.ofLp - (NormedSpace.exp (t • B)).mulVec x.ofLp) ⬝ᵥ
        (covMatrix Q B t)⁻¹.mulVec (y.ofLp - (NormedSpace.exp (t • B)).mulVec x.ofLp) =
        star ((NormedSpace.exp (t • B)).mulVec x.ofLp - y.ofLp) ⬝ᵥ
          (covMatrix Q B t)⁻¹.mulVec ((NormedSpace.exp (t • B)).mulVec x.ofLp - y.ofLp) := by
      rw [show y.ofLp - (NormedSpace.exp (t • B)).mulVec x.ofLp =
        -((NormedSpace.exp (t • B)).mulVec x.ofLp - y.ofLp) from (neg_sub _ _).symm,
        star_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    have hphase : -Complex.I * (m : ℂ) * Real.pi / 4 = -Complex.I * Real.pi * m / 4 := by ring
    rw [hquad, hphase, Complex.ofReal_inv]; ring
/-- Spatial Fourier transform formula `\eqref{eccola}` on `schrodingerSemigroupSchwartz`. -/
theorem fourier_schrodingerSemigroupSchwartz {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (ξ : EuclideanSpace ℝ (Fin m)) :
    (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ = Real.exp (-t * B.trace) *
        (𝓕 ⇑φ) (WithLp.toLp 2 ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp)) *
        Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
          ((star ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp) ⬝ᵥ
            (covMatrix Q B t).mulVec
              ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp) : ℝ) : ℂ)) := by
  simp only [schrodingerSemigroupSchwartz, ContinuousLinearMap.comp_apply,
    SchwartzMap.fourierTransformCLM_apply, compCLM_neg_fourier]
  rw [fourier_compCLM_expDriftCLE, FourierInvPair.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_schrodingerMultiplier Q B t)]
  dsimp only [schrodingerMultiplier, expDriftCLE_apply, smul_eq_mul]
  rw [SchwartzMap.fourier_coe, mul_assoc, mul_comm (Complex.exp _), ← mul_assoc]
/-- Proposition 2.4 (`\eqref{eccola}`): spatial Fourier transform of `𝒯(t) φ` for `t > 0`. -/
theorem fourier_schrodingerSemigroup {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (ξ : EuclideanSpace ℝ (Fin m)) :
    𝓕 (schrodingerSemigroup Q B t ⇑φ) ξ = Real.exp (-t * B.trace) *
        (𝓕 ⇑φ) (WithLp.toLp 2 ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp)) *
        Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
          ((star ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp) ⬝ᵥ
            (covMatrix Q B t).mulVec
              ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp) : ℝ) : ℂ)) := by
  have heq : schrodingerSemigroup Q B t ⇑φ = ⇑(schrodingerSemigroupSchwartz Q B t φ) :=
    funext fun x ↦ (schrodingerSemigroupSchwartz_apply hH ht.le φ x).symm
  rw [heq, ← SchwartzMap.fourier_coe]; exact fourier_schrodingerSemigroupSchwartz Q B t φ ξ

end SchwartzRepresentation

section GeneratorCommutation

private theorem eq_of_fourier_eq {m : ℕ} {f g : SchwartzC m} (h : 𝓕 f = 𝓕 g) : f = g := by
  calc f = 𝓕⁻ (𝓕 f) := (FourierPair.fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ (𝓕 g) := by rw [h]
    _ = g := FourierPair.fourierInv_fourier_eq _
private theorem fourier_smul_inner_eq {m : ℕ} (g : SchwartzC m) (v ζ : ESp m) :
    -(2 * (Real.pi : ℂ) * Complex.I) *
        (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x ↦ ⟪x, v⟫_ℝ) g)) ζ =
      fderiv ℝ (fun z ↦ (𝓕 g) z) ζ v := by
  have hline := congrArg (fun h : SchwartzC m ↦ h ζ) (SchwartzMap.lineDerivOp_fourier_eq g v)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ) (-(2 * (Real.pi : ℂ) * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ ⟪x, v⟫_ℝ) g),
    (SchwartzMap.fourierTransformCLM ℂ).map_smul,
    SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), smul_apply, smul_eq_mul] at hline
  exact hline.symm
private noncomputable def quadFormFDerivCLM {m : ℕ} (M : MatR m) (η : ESp m) : ESp m →L[ℝ] ℝ :=
  mkRLM (fun v ↦ star η.ofLp ⬝ᵥ M.mulVec v.ofLp + star v.ofLp ⬝ᵥ M.mulVec η.ofLp)
    (fun _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add]; ring)
    (fun _ _ ↦ by simp only [star_trivial, WithLp.ofLp_smul, smul_eq_mul,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)
private theorem hasFDerivAt_quadForm {m : ℕ} (M : MatR m) (η : ESp m) :
    HasFDerivAt (fun u : ESp m ↦ star u.ofLp ⬝ᵥ M.mulVec u.ofLp) (quadFormFDerivCLM M η) η := by
  have heq : (fun u : ESp m ↦ star u.ofLp ⬝ᵥ M.mulVec u.ofLp) =
      fun u ↦ ∑ i : Fin m, ∑ j : Fin m, M i j * (coordRLM i u * coordRLM j u) := by
    ext u; simp only [coordRLM_apply, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]; refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    ((coordRLM i).hasFDerivAt.mul (coordRLM j).hasFDerivAt).const_mul (M i j)).congr_fderiv ?_
  ext v; dsimp only [quadFormFDerivCLM, mkRLM]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply, coordRLM_apply, smul_eq_mul,
    star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
private theorem sum_quad_two_pi_I {m : ℕ} (Q : MatR m) (w : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
      (2 * Real.pi * Complex.I * (w i : ℂ) * (2 * Real.pi * Complex.I * (w j : ℂ)))) =
    -4 * Real.pi ^ 2 * ((w ⬝ᵥ Q.mulVec w : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc (Q i j : ℂ) * (2 * Real.pi * Complex.I * (w i : ℂ) *
        (2 * Real.pi * Complex.I * (w j : ℂ)))
      = 4 * Real.pi ^ 2 * Complex.I ^ 2 * ((w i : ℂ) * ((Q i j : ℂ) * (w j : ℂ))) := by ring
    _ = -4 * Real.pi ^ 2 * ((w i : ℂ) * ((Q i j : ℂ) * (w j : ℂ))) := by rw [Complex.I_sq]; ring

/-- Fourier transform of the differential generator `𝓛 ψ` (`\eqref{L}`):
`𝓕(𝓛 ψ)(ξ) = -⟨Bᵀ ξ, ∇(𝓕 ψ)(ξ)⟩ - (4π² i ⟨Q ξ, ξ⟩ + tr B)(𝓕 ψ)(ξ)`. -/
theorem fourier_schrodingerDriftOpSchwartz {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (ξ : EuclideanSpace ℝ (Fin m)) :
    (𝓕 (schrodingerDriftOpSchwartz Q B ψ)) ξ =
      -(fderiv ℝ (fun ζ ↦ (𝓕 ψ) ζ) ξ (WithLp.toLp 2 (Bᵀ.mulVec ξ.ofLp)) +
        (4 * Real.pi ^ 2 * Complex.I * ((star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp : ℝ) : ℂ) +
          (B.trace : ℂ)) * (𝓕 ψ) ξ) := by
  have hF_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → SchwartzC m),
      (𝓕 (∑ i ∈ s, f i)) ξ = ∑ i ∈ s, (𝓕 (f i)) ξ := fun s f ↦ by
    simp_rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_sum, sum_apply]
  have hF_smul : ∀ (a : ℂ) (g : SchwartzC m), (𝓕 (a • g)) ξ = a * (𝓕 g) ξ := fun a g ↦ by
    simp_rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_smul, smul_apply, smul_eq_mul]
  have hpartial : ∀ (i : Fin m) (g : SchwartzC m) (η : ESp m),
      (𝓕 (partialDerivSchwartz m i g)) η =
        2 * Real.pi * Complex.I * (η.ofLp i : ℂ) * (𝓕 g) η := by
    intro i g η; have hline : partialDerivSchwartz m i g =
        LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) g := by
      ext x; rw [partialDerivSchwartz_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hinner : (fun x : ESp m ↦ ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) = coordRLM i := by
      ext x; simp [coordRLM_apply, EuclideanSpace.inner_single_right]
    rw [hline, SchwartzMap.fourier_lineDerivOp_eq, hinner, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (coordRLM i).hasTemperateGrowth, coordRLM_apply,
      smul_eq_mul, Complex.real_smul]; ring
  have hdiff_sum : (𝓕 ((Complex.I • ∑ i : Fin m, ∑ j : Fin m,
        (Q i j : ℂ) • (partialDerivSchwartz m i ∘L partialDerivSchwartz m j)) ψ)) ξ =
        -4 * Real.pi ^ 2 * Complex.I * ((star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp : ℝ) : ℂ) * (𝓕 ψ) ξ := by
    rw [smul_apply, hF_smul, sum_apply, hF_sum]
    simp_rw [sum_apply, hF_sum, smul_apply, hF_smul, ContinuousLinearMap.comp_apply, hpartial,
      show ∀ i j, (Q i j : ℂ) * (2 * Real.pi * Complex.I * (ξ.ofLp i : ℂ) *
        (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ) * (𝓕 ψ) ξ)) = ((Q i j : ℂ) *
        (2 * Real.pi * Complex.I * (ξ.ofLp i : ℂ) *
          (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)))) * (𝓕 ψ) ξ from fun _ _ ↦ by ring,
      ← Finset.sum_mul, sum_quad_two_pi_I]
    simp only [star_trivial]; ring
  have hdrift_term : ∀ i : Fin m, (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : ESp m ↦
        ((B.mulVec x.ofLp i : ℝ) : ℂ)) (partialDerivSchwartz m i ψ))) ξ =
        -((B i i : ℂ) * (𝓕 ψ) ξ +
          (ξ.ofLp i : ℂ) * fderiv ℝ (fun ζ ↦ (𝓕 ψ) ζ) ξ (WithLp.toLp 2 (B.row i))) := by
    intro i; let w : ESp m := WithLp.toLp 2 (B.row i)
    have hline_eval := fourier_smul_inner_eq (partialDerivSchwartz m i ψ) w ξ
    have hsmul_fn : SchwartzMap.smulLeftCLM ℂ (fun y ↦ ⟪y, w⟫_ℝ) (partialDerivSchwartz m i ψ) =
          SchwartzMap.smulLeftCLM ℂ (fun x : ESp m ↦ ((B.mulVec x.ofLp i : ℝ) : ℂ))
            (partialDerivSchwartz m i ψ) := by
      ext x; rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_driftCoeff B i),
        Complex.real_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [w, Matrix.row, star_trivial, dotProduct, Matrix.mulVec]
    rw [hsmul_fn] at hline_eval
    have hfderiv_prod : fderiv ℝ (fun ζ ↦ (𝓕 (partialDerivSchwartz m i ψ)) ζ) ξ w =
        2 * Real.pi * Complex.I * ((B i i : ℂ) * (𝓕 ψ) ξ +
          (ξ.ofLp i : ℂ) * fderiv ℝ (fun ζ ↦ (𝓕 ψ) ζ) ξ w) := by
      let coordCLM : ESp m →L[ℝ] ℂ := Complex.ofRealCLM ∘L coordRLM i
      have hmul' : HasFDerivAt (fun ζ ↦ (𝓕 (partialDerivSchwartz m i ψ)) ζ)
          ((2 * Real.pi * Complex.I * coordCLM ξ) • fderiv ℝ (fun ζ ↦ (𝓕 ψ) ζ) ξ +
            (𝓕 ψ) ξ • ((2 * Real.pi * Complex.I) • coordCLM)) ξ := by
        convert (coordCLM.hasFDerivAt.const_mul (2 * Real.pi * Complex.I)).mul
          ((𝓕 ψ).hasFDerivAt ξ) using 1
        ext η; dsimp only [Pi.mul_apply]; simp [hpartial, coordCLM, coordRLM_apply]
      have hval := congrArg (fun L : ESp m →L[ℝ] ℂ ↦ L w) hmul'.fderiv
      simp only [add_apply, smul_apply, coordCLM, ContinuousLinearMap.coe_comp,
        Function.comp_apply, Complex.ofRealCLM_apply, coordRLM_apply, w, Matrix.row_apply,
        smul_eq_mul] at hval
      rw [hval]; ring
    apply mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      -(2 * Real.pi * Complex.I) ≠ 0); rw [hline_eval, hfderiv_prod]; dsimp only [w]; ring
  have hdrift_sum : (𝓕 ((∑ i : Fin m, SchwartzMap.smulLeftCLM ℂ (fun x : ESp m ↦
          ((B.mulVec x.ofLp i : ℝ) : ℂ)) ∘L partialDerivSchwartz m i) ψ)) ξ =
        -(fderiv ℝ (fun ζ ↦ (𝓕 ψ) ζ) ξ (WithLp.toLp 2 (Bᵀ.mulVec ξ.ofLp)) +
          (B.trace : ℂ) * (𝓕 ψ) ξ) := by
    rw [sum_apply, hF_sum]; simp_rw [ContinuousLinearMap.comp_apply, hdrift_term]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]; congr 1; rw [add_comm]; congr 1
    · have hvec : (∑ i : Fin m, ξ.ofLp i • WithLp.toLp 2 (B.row i)) =
          WithLp.toLp 2 (Bᵀ.mulVec ξ.ofLp) := by
        ext j; simp [Matrix.row, Matrix.mulVec, dotProduct, mul_comm]
      rw [← hvec, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.map_smul, Complex.real_smul]
    · simp [Matrix.trace, Finset.sum_mul]
  rw [schrodingerDriftOpSchwartz_def, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
    map_add, SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
    SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), add_apply, hdiff_sum, hdrift_sum]; ring

/-- Lemma 2.5 (`\label{L:mapTt}`) on `𝓢(ℝ^m, ℂ)`: `𝓛 𝒯(t) φ = 𝒯(t) 𝓛 φ`. -/
theorem schrodingerDriftOpSchwartz_schrodingerSemigroupSchwartz_comm {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (t : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B t φ) =
      schrodingerSemigroupSchwartz Q B t (schrodingerDriftOpSchwartz Q B φ) := by
  refine eq_of_fourier_eq ?_; ext ξ
  let A_t : ESp m →L[ℝ] ESp m := (expDriftCLE Bᵀ (-t)).toContinuousLinearMap
  let η : ESp m := A_t ξ; let v : ESp m := WithLp.toLp 2 (Bᵀ.mulVec ξ.ofLp)
  let w : ESp m := WithLp.toLp 2 (Bᵀ.mulVec η.ofLp)
  have hAt_v : A_t v = w := by
    ext i; simp only [A_t, v, w, η, ContinuousLinearEquiv.coe_coe, expDriftCLE_apply,
      WithLp.ofLp_toLp]; rw [exp_smul_comm_mulVec]
  have hfderiv_ψ : fderiv ℝ (fun ζ ↦ (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ζ) ξ v =
        ((Real.exp (-t * B.trace) : ℝ) : ℂ) * schrodingerMultiplier Q B t η *
          (fderiv ℝ (fun ζ ↦ (𝓕 φ) ζ) η w + (-8 * Real.pi ^ 2 * Complex.I *
              ((star w.ofLp ⬝ᵥ (covMatrix Q B t).mulVec η.ofLp : ℝ) : ℂ)) * (𝓕 φ) η) := by
    let f₁ : ESp m → ℂ := fun ζ ↦ (𝓕 φ) (A_t ζ)
    have hf₁ : HasFDerivAt f₁ ((fderiv ℝ (fun ζ ↦ (𝓕 φ) ζ) η).comp A_t) ξ :=
      ((𝓕 φ).hasFDerivAt η).comp ξ A_t.hasFDerivAt
    have hmult_deriv : HasFDerivAt (schrodingerMultiplier Q B t)
          ((schrodingerMultiplier Q B t η * (-4 * Real.pi ^ 2 * Complex.I)) •
            (Complex.ofRealCLM ∘L quadFormFDerivCLM (covMatrix Q B t) η)) η := by
      have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp η
        (hasFDerivAt_quadForm (covMatrix Q B t) η)).const_mul
        (-4 * Real.pi ^ 2 * Complex.I)).cexp
      dsimp only [Function.comp] at hexp; convert hexp using 1
      · ext x; simp [schrodingerMultiplier]
      · rw [smul_smul]; congr 1
    have hprod := (hf₁.mul (hmult_deriv.comp ξ A_t.hasFDerivAt)).const_mul
      ((Real.exp (-t * B.trace) : ℝ) : ℂ)
    have hfun_eq : (fun ζ : ESp m ↦
        ((Real.exp (-t * B.trace) : ℝ) : ℂ) * (f₁ * (schrodingerMultiplier Q B t ∘ A_t)) ζ) =
        fun ζ ↦ (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ζ := by
      ext ζ; rw [fourier_schrodingerSemigroupSchwartz]
      dsimp only [Pi.mul_apply, Function.comp_apply, f₁, schrodingerMultiplier, A_t,
        ContinuousLinearEquiv.coe_coe, expDriftCLE_apply, Complex.ofRealCLM_apply]
      rw [SchwartzMap.fourier_coe]; simp only [mul_assoc]
    rw [hfun_eq] at hprod
    have hval := congrArg (fun L : ESp m →L[ℝ] ℂ ↦ L v) hprod.fderiv
    have hsymm : star η.ofLp ⬝ᵥ (covMatrix Q B t).mulVec w.ofLp =
        star w.ofLp ⬝ᵥ (covMatrix Q B t).mulVec η.ofLp := by
      have hH := (covMatrix_isHermitian (B := B) hQ.isHermitian t).eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH; simp only [star_trivial]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      hAt_v, f₁, smul_eq_mul, quadFormFDerivCLM, mkRLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Complex.ofRealCLM_apply] at hval
    rw [hval, hsymm]; push_cast; ring
  have hF_Lφ : ∀ ζ : ESp m, (𝓕 ⇑(schrodingerDriftOpSchwartz Q B φ)) ζ =
        (𝓕 (schrodingerDriftOpSchwartz Q B φ)) ζ :=
    fun ζ ↦ (congrFun (SchwartzMap.fourier_coe (schrodingerDriftOpSchwartz Q B φ)) ζ).symm
  rw [fourier_schrodingerDriftOpSchwartz Q B, fourier_schrodingerSemigroupSchwartz,
    fourier_schrodingerSemigroupSchwartz, hF_Lφ,
    fourier_schrodingerDriftOpSchwartz Q B, hfderiv_ψ]
  have move_left : ∀ (A : MatR m) (u₁ u₂ : Fin m → ℝ),
      (A.mulVec u₁) ⬝ᵥ u₂ = u₁ ⬝ᵥ (Aᵀ.mulVec u₂) := fun A u₁ u₂ ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hquad_id : η.ofLp ⬝ᵥ Q.mulVec η.ofLp = ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp -
      2 * (w.ofLp ⬝ᵥ (covMatrix Q B t).mulVec η.ofLp) := by
    have h1 : η.ofLp ⬝ᵥ Q.mulVec η.ofLp = ξ.ofLp ⬝ᵥ
        (NormedSpace.exp ((-t) • B) * Q * NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp := by
      simp only [η, A_t, ContinuousLinearEquiv.coe_coe, expDriftCLE_apply, WithLp.ofLp_toLp,
        ← Matrix.mulVec_mulVec]
      rw [move_left (NormedSpace.exp ((-t) • Bᵀ)), exp_smul_transpose Bᵀ (-t),
        Matrix.transpose_transpose]
    rw [h1, exp_neg_mul_cov_identity Q B t]; simp only [Matrix.sub_mulVec, dotProduct_sub]
    have hterm_a : ξ.ofLp ⬝ᵥ (B * NormedSpace.exp ((-t) • B) * covMatrix Q B t *
          NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp =
          w.ofLp ⬝ᵥ (covMatrix Q B t).mulVec η.ofLp := by
      simp only [w, η, A_t, ContinuousLinearEquiv.coe_coe, expDriftCLE_apply, WithLp.ofLp_toLp,
        ← Matrix.mulVec_mulVec]
      rw [dotProduct_comm, move_left B, move_left (NormedSpace.exp ((-t) • B)),
        exp_smul_transpose B (-t), exp_smul_comm_mulVec, dotProduct_comm]
    have hterm_b : ξ.ofLp ⬝ᵥ (NormedSpace.exp ((-t) • B) * covMatrix Q B t *
          NormedSpace.exp ((-t) • Bᵀ) * Bᵀ).mulVec ξ.ofLp =
          w.ofLp ⬝ᵥ (covMatrix Q B t).mulVec η.ofLp := by
      have hH := (covMatrix_isHermitian (B := B) hQ.isHermitian t).eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
      simp only [w, η, A_t, ContinuousLinearEquiv.coe_coe, expDriftCLE_apply, WithLp.ofLp_toLp,
        ← Matrix.mulVec_mulVec]
      rw [dotProduct_comm, move_left (NormedSpace.exp ((-t) • B)), exp_smul_transpose B (-t),
        exp_smul_comm_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hH, dotProduct_comm]
    rw [hterm_a, hterm_b]; ring
  dsimp only [schrodingerMultiplier, η, w, A_t, ContinuousLinearEquiv.coe_coe, expDriftCLE_apply,
    WithLp.ofLp_toLp] at hquad_id ⊢
  simp only [star_trivial, neg_smul, SchwartzMap.fourier_coe] at hquad_id ⊢
  rw [hquad_id]; push_cast; ring

/-- Lemma 2.5 (`\label{L:mapTt}`): `𝓛 𝒯(t) φ = 𝒯(t) 𝓛 φ` for `t > 0`. -/
theorem schrodingerDriftOp_schrodingerSemigroup_comm {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hH : HormanderCondition Q B)
    {t : ℝ} (ht : 0 < t) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerDriftOp Q B (schrodingerSemigroup Q B t ⇑φ) x =
      schrodingerSemigroup Q B t (schrodingerDriftOp Q B ⇑φ) x := by
  have h1 : schrodingerSemigroup Q B t ⇑φ = ⇑(schrodingerSemigroupSchwartz Q B t φ) :=
    funext fun y ↦ (schrodingerSemigroupSchwartz_apply hH ht.le φ y).symm
  have h2 : schrodingerDriftOp Q B ⇑φ = ⇑(schrodingerDriftOpSchwartz Q B φ) :=
    funext fun y ↦ (schrodingerDriftOpSchwartz_apply Q B φ y).symm
  rw [h1, h2, ← schrodingerDriftOpSchwartz_apply, ← schrodingerSemigroupSchwartz_apply hH ht.le,
    schrodingerDriftOpSchwartz_schrodingerSemigroupSchwartz_comm hQ t φ]

end GeneratorCommutation

section SemigroupLaw

/-- Proposition 2.7 (`\label{P:sg}`) on `𝓢(ℝ^m, ℂ)`: `𝒯(s + t) = 𝒯(s) ∘ 𝒯(t)`. -/
theorem schrodingerSemigroupSchwartz_add {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (s t : ℝ) :
    schrodingerSemigroupSchwartz Q B (s + t) =
      schrodingerSemigroupSchwartz Q B s ∘L schrodingerSemigroupSchwartz Q B t := by
  ext1 φ; refine eq_of_fourier_eq ?_; ext ξ
  rw [ContinuousLinearMap.comp_apply, fourier_schrodingerSemigroupSchwartz Q B (s + t),
    fourier_schrodingerSemigroupSchwartz Q B s,
    ← SchwartzMap.fourier_coe (schrodingerSemigroupSchwartz Q B t φ),
    fourier_schrodingerSemigroupSchwartz Q B t]
  let u_s : Fin m → ℝ := (NormedSpace.exp ((-s) • Bᵀ)).mulVec ξ.ofLp
  let ζ : Fin m → ℝ := (NormedSpace.exp ((-t) • Bᵀ)).mulVec u_s
  have hexp_vec : (NormedSpace.exp ((-(s + t)) • Bᵀ)).mulVec ξ.ofLp = ζ := by
    rw [show -(s + t) = -t + -s by ring]; exact exp_add_smul_mulVec Bᵀ (-t) (-s) ξ.ofLp
  have hcov_quad : star ((NormedSpace.exp ((-(s + t)) • Bᵀ)).mulVec ξ.ofLp) ⬝ᵥ
        (covMatrix Q B (s + t)).mulVec ((NormedSpace.exp ((-(s + t)) • Bᵀ)).mulVec ξ.ofLp) =
      star ζ ⬝ᵥ (covMatrix Q B t).mulVec ζ + star u_s ⬝ᵥ (covMatrix Q B s).mulVec u_s := by
    have hsplit : covMatrix Q B (s + t) = covMatrix Q B t +
        NormedSpace.exp (t • B) * covMatrix Q B s * NormedSpace.exp (t • Bᵀ) := by
      have hc := covMatrix_add Q B s t; rwa [add_comm t s] at hc
    rw [hexp_vec, hsplit, Matrix.add_mulVec, dotProduct_add]; congr 1
    simp only [star_trivial, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, exp_smul_transpose B t,
      exp_smul_mulVec_exp_neg_smul Bᵀ t _]
  have htr :
      Real.exp (-(s + t) * B.trace) = Real.exp (-s * B.trace) * Real.exp (-t * B.trace) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hcov_quad, hexp_vec, htr]; push_cast; rw [mul_add, Complex.exp_add]; ring

/-- Proposition 2.7 (`\label{P:sg}`): semigroup property `𝒯(s + t) φ = 𝒯(s) (𝒯(t) φ)` for
`s ≥ 0, t ≥ 0`. -/
theorem schrodingerSemigroup_add {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerSemigroup Q B (s + t) ⇑φ x =
      schrodingerSemigroup Q B s (schrodingerSemigroup Q B t ⇑φ) x := by
  have ht_fun : schrodingerSemigroup Q B t ⇑φ = ⇑(schrodingerSemigroupSchwartz Q B t φ) :=
    funext fun y ↦ (schrodingerSemigroupSchwartz_apply hH ht φ y).symm
  rw [← schrodingerSemigroupSchwartz_apply hH (add_nonneg hs ht), ht_fun,
    ← schrodingerSemigroupSchwartz_apply hH hs, schrodingerSemigroupSchwartz_add,
    ContinuousLinearMap.comp_apply]

end SemigroupLaw

section KernelNormalization

/-- The positive-definite matrix `(1/4) Q(t)⁻¹` in the oscillatory kernel `𝒮(x, y, t)`. -/
noncomputable def schrodingerInvQuadMatrix {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ := ((4 : ℝ)⁻¹) • (covMatrix Q B t)⁻¹
/-- Definitional expansion of `schrodingerInvQuadMatrix`. -/
theorem schrodingerInvQuadMatrix_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    schrodingerInvQuadMatrix Q B t = ((4 : ℝ)⁻¹) • (covMatrix Q B t)⁻¹ := by
  simp only [schrodingerInvQuadMatrix]
/-- Under the Hörmander condition, `(1/4) Q(t)⁻¹` is positive definite for all `t > 0`. -/
theorem schrodingerInvQuadMatrix_posDef {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) :
    (schrodingerInvQuadMatrix Q B t).PosDef := by
  have hM : (covMatrix Q B t).PosDef := hH t ht
  have hdet_inv : (covMatrix Q B t)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hM.det_pos.ne'
  have hconj : (covMatrix Q B t)⁻¹ᴴ * covMatrix Q B t * (covMatrix Q B t)⁻¹ =
      (covMatrix Q B t)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hM.isHermitian.eq, mul_assoc,
      Matrix.mul_nonsing_inv _ hM.det_pos.ne'.isUnit, mul_one]
  exact (hconj ▸ (Matrix.IsUnit.posDef_star_left_conjugate_iff
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet_inv.isUnit)).mpr hM).smul (by norm_num)
private theorem measurableSet_eigencube_comp {m : ℕ} {f : ESp m → ESp m} (hf : Continuous f)
    (b : Fin m → ESp m) (R : ℝ) : MeasurableSet {z : ESp m | ∀ j, |⟪f z, b j⟫_ℝ| ≤ R} := by
  rw [show {z : ESp m | ∀ j, |⟪f z, b j⟫_ℝ| ≤ R} =
    ⋂ j : Fin m, {z : ESp m | |⟪f z, b j⟫_ℝ| ≤ R} by ext z; simp]
  exact MeasurableSet.iInter fun j ↦
    (isClosed_le (hf.inner continuous_const).abs continuous_const).measurableSet
private theorem schrodingerKernel_sub_symm {m : ℕ} (Q B : MatR m) (u v : ESp m) (t : ℝ) :
    schrodingerKernel Q B u v t = schrodingerKernel Q B 0 (v - u) t := by
  rw [schrodingerKernel_apply, schrodingerKernel_apply]; congr 1
  exact congrArg (fun w : Fin m → ℝ ↦ Complex.exp (Complex.I *
    ((star w ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec w : ℝ) : ℂ) / 4))
    (by ext i; simp [sub_eq_add_neg, add_comm])
private theorem setIntegral_eigencube_congr {m : ℕ} {f : ESp m → ESp m} (hf : Continuous f)
    (b : Fin m → ESp m) (R : ℝ) (g k : ESp m → ℂ) (hgk : ∀ x, g x = k (f x)) :
    (∫ x in {x : ESp m | ∀ j, |⟪f x, b j⟫_ℝ| ≤ R}, g x) =
      ∫ x : ESp m, {z : ESp m | ∀ j, |⟪z, b j⟫_ℝ| ≤ R}.indicator k (f x) := by
  rw [← integral_indicator (measurableSet_eigencube_comp hf b R)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  by_cases hx : ∀ j, |⟪f x, b j⟫_ℝ| ≤ R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hgk]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
private theorem tendsto_schrodingerKernel_integral_zero {m : ℕ} {Q B : MatR m}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ ∫ z in {z : ESp m |
        ∀ j, |⟪z, (schrodingerInvQuadMatrix_posDef hH ht).1.eigenvectorBasis j⟫_ℝ| ≤ R},
        schrodingerKernel Q B 0 z t) atTop (𝓝 1) := by
  let c₀ : ℂ := (((4 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
    ((Real.sqrt (covMatrix Q B t).det : ℝ) : ℂ)⁻¹
  have hker : ∀ z : ESp m, schrodingerKernel Q B 0 z t = c₀ * Complex.exp (Complex.I *
      ((star z.ofLp ⬝ᵥ (schrodingerInvQuadMatrix Q B t).mulVec z.ofLp : ℝ) : ℂ)) := fun z ↦ by
    rw [schrodingerKernel_apply, schrodingerInvQuadMatrix_apply]; dsimp only [c₀]
    simp only [WithLp.ofLp_zero, sub_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv]; congr 2; ring
  simp_rw [hker, integral_const_mul]
  convert (MeasureTheory.tendsto_setIntegral_cexp_I_mul_quadratic
    (schrodingerInvQuadMatrix_posDef hH ht)).const_mul c₀ using 2; symm
  have hdetA : (schrodingerInvQuadMatrix Q B t).det =
      ((4 : ℝ)⁻¹) ^ m * (covMatrix Q B t).det⁻¹ := by
    rw [schrodingerInvQuadMatrix_apply, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
  have hsqrt : ((Real.pi ^ m / (schrodingerInvQuadMatrix Q B t).det).sqrt : ℂ) =
      (((4 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((covMatrix Q B t).det.sqrt : ℂ) := by
    rw [hdetA, div_eq_mul_inv, mul_inv, inv_inv, inv_pow, inv_inv, ← mul_assoc, ← mul_pow,
      mul_comm Real.pi 4, Real.sqrt_mul (by positivity), Complex.ofReal_mul]
    congr 2; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (4 * Real.pi) m,
      ← Real.rpow_mul (by positivity)]; congr 1; ring
  have h4pi : (4 * Real.pi) ^ (-(m : ℝ) / 2) * (4 * Real.pi) ^ ((m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
  have hexp : Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
      Complex.exp (Complex.I * (Real.pi * m / 4)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * (m : ℂ) * Real.pi / 4 +
      Complex.I * (Real.pi * m / 4) = 0 by ring, Complex.exp_zero]
  have hdet : ((covMatrix Q B t).det.sqrt)⁻¹ * (covMatrix Q B t).det.sqrt = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hH t ht).det_pos)
  rw [hsqrt]; dsimp only [c₀]
  calc (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ↑m * ↑Real.pi / 4) *
        (((covMatrix Q B t).det.sqrt)⁻¹ : ℂ) * (Complex.exp (Complex.I * (↑Real.pi * ↑m / 4)) *
          ((((4 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((covMatrix Q B t).det.sqrt : ℂ)))
      = (((4 * Real.pi) ^ (-(m : ℝ) / 2) * (4 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ↑m * ↑Real.pi / 4) *
            Complex.exp (Complex.I * (↑Real.pi * ↑m / 4))) *
          ((((covMatrix Q B t).det.sqrt)⁻¹ * (covMatrix Q B t).det.sqrt : ℝ) : ℂ) := by
        push_cast; ring
    _ = 1 := by rw [h4pi, hexp, hdet, Complex.ofReal_one, mul_one, mul_one]

/-- Proposition 2.8 (`\eqref{S1}`): along translated principal-axis cubes of `Q(t)⁻¹`,
`∫_{S_R(x)} 𝒮(e^{tB} x, y, t) dy → 1` as `R → ∞`. -/
theorem tendsto_schrodingerKernel_integral_right {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun R : ℝ ↦ ∫ y in {y : EuclideanSpace ℝ (Fin m) |
        ∀ j, |⟪y - WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp),
          (schrodingerInvQuadMatrix_posDef hH ht).1.eigenvectorBasis j⟫_ℝ| ≤ R},
        schrodingerKernel Q B (WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)) y t)
      atTop (𝓝 1) := by
  let x_t : ESp m := WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)
  let b := (schrodingerInvQuadMatrix_posDef hH ht).1.eigenvectorBasis
  have heq : ∀ R : ℝ, (∫ y in {y : ESp m | ∀ j, |⟪y - x_t, b j⟫_ℝ| ≤ R},
        schrodingerKernel Q B x_t y t) =
      ∫ z in {z : ESp m | ∀ j, |⟪z, b j⟫_ℝ| ≤ R}, schrodingerKernel Q B 0 z t := fun R ↦ by
    rw [setIntegral_eigencube_congr (f := fun y : ESp m ↦ y - x_t)
      (continuous_id.sub continuous_const) b R _ (fun z ↦ schrodingerKernel Q B 0 z t)
      (fun y ↦ schrodingerKernel_sub_symm Q B x_t y t),
      ← integral_indicator
        (measurableSet_eigencube_comp (f := fun z : ESp m ↦ z) continuous_id b R)]
    exact MeasureTheory.integral_sub_right_eq_self _ x_t (μ := volume)
  rw [funext heq]; exact tendsto_schrodingerKernel_integral_zero hH ht

/-- Proposition 2.8 (`\eqref{S2}`): along pulled-back principal-axis cubes of `Q(t)⁻¹`,
`∫_{S'_R(y)} 𝒮(e^{tB} x, y, t) dx → e^{-t tr B}` as `R → ∞`. -/
theorem tendsto_schrodingerKernel_integral_left {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B)
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun R : ℝ ↦ ∫ x in {x : EuclideanSpace ℝ (Fin m) |
        ∀ j, |⟪y - WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp),
          (schrodingerInvQuadMatrix_posDef hH ht).1.eigenvectorBasis j⟫_ℝ| ≤ R},
        schrodingerKernel Q B (WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)) y t)
      atTop (𝓝 ((Real.exp (-t * B.trace) : ℝ) : ℂ)) := by
  let b := (schrodingerInvQuadMatrix_posDef hH ht).1.eigenvectorBasis
  have heq : ∀ R : ℝ, (∫ x in {x : ESp m |
          ∀ j, |⟪y - WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp), b j⟫_ℝ| ≤ R},
        schrodingerKernel Q B (WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)) y t) =
      ((Real.exp (-t * B.trace) : ℝ) : ℂ) *
        ∫ z in {z : ESp m | ∀ j, |⟪z, b j⟫_ℝ| ≤ R}, schrodingerKernel Q B 0 z t := fun R ↦ by
    change (∫ x in {x : ESp m | ∀ j, |⟪y - expDriftCLE B t x, b j⟫_ℝ| ≤ R},
      schrodingerKernel Q B (expDriftCLE B t x) y t) = _
    rw [setIntegral_eigencube_congr (f := fun x : ESp m ↦ y - expDriftCLE B t x)
      (continuous_const.sub (expDriftCLE B t).continuous) b R _
      (fun z ↦ schrodingerKernel Q B 0 z t)
      (fun x ↦ schrodingerKernel_sub_symm Q B (expDriftCLE B t x) y t),
      ← integral_indicator
        (measurableSet_eigencube_comp (f := fun z : ESp m ↦ z) continuous_id b R),
      integral_comp_expDriftCLE B t (fun w ↦ {z | ∀ j, |⟪z, b j⟫_ℝ| ≤ R}.indicator
        (fun z ↦ schrodingerKernel Q B 0 z t) (y - w))]
    congr 1; exact MeasureTheory.integral_sub_left_eq_self
      (fun z : ESp m ↦ {z | ∀ j, |⟪z, b j⟫_ℝ| ≤ R}.indicator
        (fun u ↦ schrodingerKernel Q B 0 u t) z) volume y
  rw [funext heq]; simpa only [mul_one] using
    (tendsto_schrodingerKernel_integral_zero hH ht).const_mul ((Real.exp (-t * B.trace) : ℝ) : ℂ)

end KernelNormalization

end Papers.arxiv_2406_04441
