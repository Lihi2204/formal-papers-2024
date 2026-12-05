module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.PositiveOperators
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Schwartz-Space PT-Symmetric Examples and the Berry–Keating Dilation Group

Formalization of the Schwartz-space examples and Section 4.1 in Bagarello–Kużel, *"On Positive
Vectors in Indefinite Inner Product Spaces"* (`arXiv:2411.04247v1`), under standard Lean axioms.

## Main declarations

- **PT-symmetric indefinite inner product on $\mathcal{S}(\mathbb{R}, \mathbb{C})$**:
  `paritySchwartzCLM`, `paritySchwartz`, `ptSchwartzForm`, `ptSchwartzForm_eq_l2_inner_parity`,
  `ptSchwartzForm_isSymm`, `ptSchwartzForm_isIndefinite`, `ptSchwartzForm_isNondegenerate`.
- **Example `ex4`**: `scaleSchwartzCLM`, `scaleSchwartz`, `ptSchwartzForm_scaleSchwartz`,
  `scaleSchwartz_bijOn_posVecSet`, `posScale_scaleSchwartz`.
- **Example `uman10`**: `dilSemigroup`, `dilSemigroup_bijOn_posVecSet`, `posScale_dilSemigroup`,
  `dilGroup`, `dilGroup_zero`, `dilGroup_add`, `dilGroup_isFormUnitary`,
  `unitaryGroupOfSemigroup_dilSemigroup_eq_dilGroup`.
- **Section 4.1 (even/odd decomposition, $L^2(\mathbb{R})$ extension, Berry–Keating generator)**:
  `schwartzEvenSub`, `schwartzOddSub`, `ptSchwartzDecomp`, `ptSchwartzDecomp_toSymm`,
  `ptSchwartzDecomp_decompInner`, `dilGroup_mem_schwartzEvenSub`, `dilGroup_mem_schwartzOddSub`,
  `dilL2Group`, `dilL2Group_isUnitary`, `dilL2Group_toLp`, `denseRange_schwartzToLp`,
  `posSchwartzOp`, `momSchwartzOp`, `dilSchwartzGen`, `berryKeatingSchwartzOp`,
  `hasDerivAt_dilL2Group_toLp`, `berryKeatingSchwartzOp_toLp_eq_I_smul_generator`,
  `berryKeatingSchwartzOp_toLp_eq_neg_stoneGenerator`, `isSelfAdjoint_stoneGenerator_dilL2Group`.

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`):
- Equation `\label{uman4}` (`L147-151`): PT-symmetric inner product `[f, g]`.
- Example `\label{ex4}` (`L394-406`): scaling `f(rx)` on `posVecSet` with `θ = |r|⁻¹`.
- Example `\label{uman10}` (`L503-520`): dilation semigroup `W(t)f(x) = f(e^t x)`
  (`θ(t) = e^{-t}`, `α = -1`) and unitary dilation group `U(t)f(x) = e^{t/2} f(e^t x)`.
- Subsection `\label{s4.1}` (`L1004-1035`): even/odd fundamental decomposition `J_L = P`,
  `⟨·, ·⟩_L = ⟨·, ·⟩_{L²}`, invariance under `U(t)`, extension `U_ext` to `L²(ℝ)`, and the
  Berry–Keating Hamiltonian `(-1/2)(X P + P X) = i U_ext'(0) = -U_ext.stoneGenerator`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology NNReal ENNReal SchwartzMap

namespace Papers.arxiv_2411_04247

section PTSchwartzSpace

/-- The parity reflection `(P f)(x) = f(-x)` as a continuous `ℂ`-linear map on `𝓢(ℝ, ℂ)`. -/
def paritySchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

theorem paritySchwartzCLM_def :
    paritySchwartzCLM =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) := by
  rw [paritySchwartzCLM]

@[simp]
theorem paritySchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    paritySchwartzCLM f x = f (-x) := by
  rw [paritySchwartzCLM_def, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rfl

@[simp]
theorem paritySchwartzCLM_involutive (f : 𝓢(ℝ, ℂ)) :
    paritySchwartzCLM (paritySchwartzCLM f) = f := by
  ext x
  simp

@[simp]
theorem paritySchwartzCLM_comp_self :
    paritySchwartzCLM.comp paritySchwartzCLM = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  simp

/-- The parity reflection `(P f)(x) = f(-x)` as a `ℂ`-linear equivalence on `𝓢(ℝ, ℂ)`. -/
def paritySchwartz : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toLinearMap := paritySchwartzCLM.toLinearMap
  invFun := paritySchwartzCLM
  left_inv := paritySchwartzCLM_involutive
  right_inv := paritySchwartzCLM_involutive

theorem paritySchwartz_def :
    (paritySchwartz : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) = paritySchwartzCLM.toLinearMap := by
  rw [paritySchwartz]

@[simp]
theorem paritySchwartz_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    paritySchwartz f x = f (-x) :=
  paritySchwartzCLM_apply f x

@[simp]
theorem paritySchwartz_symm :
    paritySchwartz.symm = paritySchwartz := by
  ext f x
  rfl

@[simp]
theorem paritySchwartz_involutive (f : 𝓢(ℝ, ℂ)) :
    paritySchwartz (paritySchwartz f) = f :=
  paritySchwartzCLM_involutive f

private theorem integrable_conj_mul_schwartz (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) (volume : Measure ℝ) := by
  have hbound : ∀ x : ℝ,
      ‖starRingEnd ℂ (f x) * g x‖ ≤ SchwartzMap.seminorm ℝ 0 0 f * ‖g x‖ := fun x ↦ by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f x) (norm_nonneg _)
  refine (g.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 f)).mono' ?_
    (Eventually.of_forall hbound)
  exact ((Complex.continuous_conj.comp f.continuous).mul g.continuous).aestronglyMeasurable

/-- The $\mathcal{PT}$-symmetric indefinite inner product on `𝓢(ℝ, ℂ)`,
`[f, g] = ∫ x : ℝ, starRingEnd ℂ (f (-x)) * g x` (`\label{uman4}`, `main.tex:148`). -/
def ptSchwartzForm : 𝓢(ℝ, ℂ) →ₗ⋆[ℂ] 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun f g ↦ ∫ x : ℝ, starRingEnd ℂ (f (-x)) * g x)
    (fun f₁ f₂ g ↦ by
      have h1 := integrable_conj_mul_schwartz (paritySchwartz f₁) g
      have h2 := integrable_conj_mul_schwartz (paritySchwartz f₂) g
      simp only [add_apply, map_add, add_mul]
      exact integral_add h1 h2)
    (fun c f g ↦ by
      simp only [smul_apply, smul_eq_mul, map_mul, mul_assoc]
      exact integral_const_mul (starRingEnd ℂ c) _)
    (fun f g₁ g₂ ↦ by
      have h1 := integrable_conj_mul_schwartz (paritySchwartz f) g₁
      have h2 := integrable_conj_mul_schwartz (paritySchwartz f) g₂
      simp only [add_apply, mul_add]
      exact integral_add h1 h2)
    (fun c f g ↦ by
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
      have hmul : (fun x : ℝ ↦ starRingEnd ℂ (f (-x)) * (c * g x)) =
          fun x : ℝ ↦ c * (starRingEnd ℂ (f (-x)) * g x) := funext fun x ↦ by ring
      rw [hmul, integral_const_mul])

theorem ptSchwartzForm_def :
    ptSchwartzForm =
      LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
        (fun f g ↦ ∫ x : ℝ, starRingEnd ℂ (f (-x)) * g x)
        (fun f₁ f₂ g ↦ by
          have h1 := integrable_conj_mul_schwartz (paritySchwartz f₁) g
          have h2 := integrable_conj_mul_schwartz (paritySchwartz f₂) g
          simp only [add_apply, map_add, add_mul]
          exact integral_add h1 h2)
        (fun c f g ↦ by
          simp only [smul_apply, smul_eq_mul, map_mul, mul_assoc]
          exact integral_const_mul (starRingEnd ℂ c) _)
        (fun f g₁ g₂ ↦ by
          have h1 := integrable_conj_mul_schwartz (paritySchwartz f) g₁
          have h2 := integrable_conj_mul_schwartz (paritySchwartz f) g₂
          simp only [add_apply, mul_add]
          exact integral_add h1 h2)
        (fun c f g ↦ by
          simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
          have hmul : (fun x : ℝ ↦ starRingEnd ℂ (f (-x)) * (c * g x)) =
              fun x : ℝ ↦ c * (starRingEnd ℂ (f (-x)) * g x) := funext fun x ↦ by ring
          rw [hmul, integral_const_mul]) := by
  rw [ptSchwartzForm]

@[simp]
theorem ptSchwartzForm_apply (f g : 𝓢(ℝ, ℂ)) :
    ptSchwartzForm f g = ∫ x : ℝ, starRingEnd ℂ (f (-x)) * g x := by
  rw [ptSchwartzForm]; rfl

/-- `[f, g] = ⟪(paritySchwartz f).toLp 2, g.toLp 2⟫_ℂ` in `L²(ℝ; ℂ)`. -/
theorem ptSchwartzForm_eq_l2_inner_parity (f g : 𝓢(ℝ, ℂ)) :
    ptSchwartzForm f g =
      ⟪(paritySchwartz f).toLp 2 (volume : Measure ℝ), g.toLp 2 (volume : Measure ℝ)⟫_ℂ := by
  rw [ptSchwartzForm_apply,
    SchwartzMap.inner_toL2_toL2_eq (paritySchwartz f) g (volume : Measure ℝ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, paritySchwartz_apply, mul_comm]

/-- Symmetry (Hermiticity) of `ptSchwartzForm`: `starRingEnd ℂ [f, g] = [g, f]`. -/
theorem ptSchwartzForm_isSymm : ptSchwartzForm.IsSymm := ⟨fun f g ↦ by
  rw [ptSchwartzForm_apply, ptSchwartzForm_apply, ← integral_conj]
  have hcov :=
    Measure.integral_comp_mul_left (fun y : ℝ ↦ starRingEnd ℂ (g (-y)) * f y) (-1)
  simp only [neg_one_mul, abs_inv, abs_neg, abs_one, inv_one, one_smul] at hcov
  rw [← hcov]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [neg_neg, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]⟩

/-- The `n`th normalized Hermite function viewed as a complex Schwartz function in `𝓢(ℝ, ℂ)`. -/
def hermiteComplexSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) :=
  (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM

theorem hermiteComplexSchwartz_def (n : ℕ) :
    hermiteComplexSchwartz n = (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM := by
  rw [hermiteComplexSchwartz]

@[simp]
theorem hermiteComplexSchwartz_apply (n : ℕ) (x : ℝ) :
    hermiteComplexSchwartz n x = ((TauCeti.hermiteFunction n x : ℝ) : ℂ) := by
  rw [hermiteComplexSchwartz_def, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    TauCeti.hermiteSchwartzMap_apply]

theorem paritySchwartz_hermiteComplexSchwartz (n : ℕ) :
    paritySchwartz (hermiteComplexSchwartz n) = ((-1 : ℂ) ^ n) • hermiteComplexSchwartz n := by
  ext x
  rw [paritySchwartz_apply, smul_apply, smul_eq_mul, hermiteComplexSchwartz_apply,
    hermiteComplexSchwartz_apply, TauCeti.hermiteFunction_neg]
  push_cast
  ring

theorem hermiteComplexSchwartz_toLp (n : ℕ) :
    (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ) = TauCeti.hermiteFunctionLp ℂ n := by
  ext1
  filter_upwards [(hermiteComplexSchwartz n).coeFn_toLp 2 volume,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x hx₁ hx₂
  rw [hx₁, hx₂, hermiteComplexSchwartz_apply]
  rfl

theorem ptSchwartzForm_hermiteComplexSchwartz (m n : ℕ) :
    ptSchwartzForm (hermiteComplexSchwartz m) (hermiteComplexSchwartz n) =
      if m = n then (-1 : ℂ) ^ m else 0 := by
  rw [ptSchwartzForm_eq_l2_inner_parity, paritySchwartz_hermiteComplexSchwartz,
    ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume),
    map_smul, SchwartzMap.toLpCLM_apply, inner_smul_left,
    hermiteComplexSchwartz_toLp, hermiteComplexSchwartz_toLp, TauCeti.inner_hermiteFunctionLp]
  split_ifs with h
  · have hconj : starRingEnd ℂ ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by
      rw [map_pow, map_neg, map_one]
    rw [hconj, mul_one]
  · simp

/-- The zeroth Hermite function lies in `posVecSet ptSchwartzForm`. -/
theorem hermite0_mem_posVecSet : hermiteComplexSchwartz 0 ∈ posVecSet ptSchwartzForm := by
  rw [mem_posVecSet_iff, ptSchwartzForm_hermiteComplexSchwartz]
  simp

/-- `ptSchwartzForm` is indefinite (`hermiteComplexSchwartz 0 ∈ F_{++}`,
`hermiteComplexSchwartz 1 ∈ F_{--}`). -/
theorem ptSchwartzForm_isIndefinite : IsIndefiniteForm ptSchwartzForm := by
  rw [isIndefiniteForm_iff]
  refine ⟨⟨hermiteComplexSchwartz 0, hermite0_mem_posVecSet⟩, ⟨hermiteComplexSchwartz 1, ?_⟩⟩
  rw [mem_negVecSet_iff, ptSchwartzForm_hermiteComplexSchwartz]
  simp

end PTSchwartzSpace

section ExampleEx4

/-- Dilation/scaling operator `(W f)(x) = f(r * x)` on `𝓢(ℝ, ℂ)` for `r ≠ 0`, as a continuous
`ℂ`-linear map (`Example ex4`, `main.tex:394-406`). -/
def scaleSchwartzCLM {r : ℝ} (hr : r ≠ 0) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr))

theorem scaleSchwartzCLM_def {r : ℝ} (hr : r ≠ 0) :
    scaleSchwartzCLM hr =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)) := by
  rw [scaleSchwartzCLM]

@[simp]
theorem scaleSchwartzCLM_apply {r : ℝ} (hr : r ≠ 0) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    scaleSchwartzCLM hr f x = f (r * x) := by
  rw [scaleSchwartzCLM_def, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rfl

/-- Dilation/scaling operator `(W f)(x) = f(r * x)` on `𝓢(ℝ, ℂ)` as a `ℂ`-linear map. -/
def scaleSchwartz {r : ℝ} (hr : r ≠ 0) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  (scaleSchwartzCLM hr).toLinearMap

theorem scaleSchwartz_def {r : ℝ} (hr : r ≠ 0) :
    scaleSchwartz hr = (scaleSchwartzCLM hr).toLinearMap := by
  rw [scaleSchwartz]

@[simp]
theorem scaleSchwartz_apply {r : ℝ} (hr : r ≠ 0) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    scaleSchwartz hr f x = f (r * x) :=
  scaleSchwartzCLM_apply hr f x

theorem scaleSchwartz_one : scaleSchwartz one_ne_zero = LinearMap.id := by
  ext f x
  simp

theorem scaleSchwartz_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    scaleSchwartz (mul_ne_zero hr hs) = (scaleSchwartz hs).comp (scaleSchwartz hr) := by
  ext f x
  simp [mul_assoc]

theorem scaleSchwartz_comp_inv {r : ℝ} (hr : r ≠ 0) :
    (scaleSchwartz hr).comp (scaleSchwartz (inv_ne_zero hr)) = LinearMap.id := by
  ext f x
  simp [hr]

theorem scaleSchwartz_inv_comp {r : ℝ} (hr : r ≠ 0) :
    (scaleSchwartz (inv_ne_zero hr)).comp (scaleSchwartz hr) = LinearMap.id := by
  ext f x
  simp [hr]

/-- Scaling identity `[W f, W g] = |r|⁻¹ [f, g]` for `W f(x) = f(r * x)` (`main.tex:403`). -/
theorem ptSchwartzForm_scaleSchwartz {r : ℝ} (hr : r ≠ 0) (f g : 𝓢(ℝ, ℂ)) :
    ptSchwartzForm (scaleSchwartz hr f) (scaleSchwartz hr g) =
      ((|r|⁻¹ : ℝ) : ℂ) * ptSchwartzForm f g := by
  rw [ptSchwartzForm_apply, ptSchwartzForm_apply]
  have hcomp :
      (∫ x : ℝ, starRingEnd ℂ ((scaleSchwartz hr f) (-x)) * (scaleSchwartz hr g) x) =
        ∫ x : ℝ, starRingEnd ℂ (f (-(r * x))) * g (r * x) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [scaleSchwartz_apply, scaleSchwartz_apply, mul_neg]
  rw [hcomp, Measure.integral_comp_mul_left (fun y : ℝ ↦ starRingEnd ℂ (f (-y)) * g y) r,
    abs_inv, Complex.real_smul]

theorem scaleSchwartz_mapsTo_posVecSet {r : ℝ} (hr : r ≠ 0) :
    Set.MapsTo (scaleSchwartz hr) (posVecSet ptSchwartzForm) (posVecSet ptSchwartzForm) := by
  intro f hf
  rw [mem_posVecSet_iff] at hf ⊢
  rw [ptSchwartzForm_scaleSchwartz hr, Complex.re_ofReal_mul]
  exact mul_pos (inv_pos.mpr (abs_pos.mpr hr)) hf

theorem scaleSchwartz_isLinearOnPos {r : ℝ} (hr : r ≠ 0) :
    IsLinearOnPos ptSchwartzForm (scaleSchwartz hr) :=
  isLinearOnPos_iff.mpr ⟨fun c _ f _ ↦ map_smul _ c f, fun f _ g _ _ ↦ map_add _ f g⟩

/-- Example `ex4` (`main.tex:394-406`): `scaleSchwartz hr` bijects `posVecSet ptSchwartzForm`
onto itself with inverse `scaleSchwartz (inv_ne_zero hr)`. -/
theorem scaleSchwartz_bijOn_posVecSet {r : ℝ} (hr : r ≠ 0) :
    Set.BijOn (scaleSchwartz hr) (posVecSet ptSchwartzForm) (posVecSet ptSchwartzForm) := by
  refine ⟨scaleSchwartz_mapsTo_posVecSet hr, fun f _ g _ hfg ↦ ?_, fun y hy ↦ ?_⟩
  · have h := congrArg (scaleSchwartz (inv_ne_zero hr)) hfg
    simpa only [← LinearMap.comp_apply, scaleSchwartz_inv_comp hr, LinearMap.id_apply] using h
  · refine ⟨scaleSchwartz (inv_ne_zero hr) y, scaleSchwartz_mapsTo_posVecSet (inv_ne_zero hr) hy,
      ?_⟩
    simp only [← LinearMap.comp_apply, scaleSchwartz_comp_inv hr, LinearMap.id_apply]

/-- Scaling parameter `θ = posScale ptSchwartzForm (scaleSchwartz hr) = |r|⁻¹` (`main.tex:405`).
-/
theorem posScale_scaleSchwartz {r : ℝ} (hr : r ≠ 0) :
    posScale ptSchwartzForm (scaleSchwartz hr) = |r|⁻¹ := by
  obtain ⟨u₀, hu₀⟩ := (isIndefiniteForm_iff.mp ptSchwartzForm_isIndefinite).1
  rw [← ups30_ratio_eq_posScale ptSchwartzForm ptSchwartzForm_isSymm ptSchwartzForm_isIndefinite
    (scaleSchwartz_isLinearOnPos hr) (scaleSchwartz_bijOn_posVecSet hr) u₀ hu₀,
    ptSchwartzForm_scaleSchwartz hr, Complex.re_ofReal_mul,
    mul_div_cancel_right₀ _ ((mem_posVecSet_iff ptSchwartzForm).mp hu₀).ne']

end ExampleEx4

section ExampleUman10

/-- The dilation semigroup `(W(t) f)(x) = f(e^t x)` on `𝓢(ℝ, ℂ)` for `t : ℝ≥0` (`Example uman10`,
`main.tex:503-515`). -/
def dilSemigroup (t : ℝ≥0) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  scaleSchwartz (Real.exp_ne_zero (t : ℝ))

theorem dilSemigroup_def (t : ℝ≥0) :
    dilSemigroup t = scaleSchwartz (Real.exp_ne_zero (t : ℝ)) := by
  rw [dilSemigroup]

@[simp]
theorem dilSemigroup_apply (t : ℝ≥0) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilSemigroup t f x = f (Real.exp (t : ℝ) * x) :=
  scaleSchwartz_apply (Real.exp_ne_zero (t : ℝ)) f x

theorem dilSemigroup_zero : dilSemigroup 0 = LinearMap.id := by
  ext f x
  simp

theorem dilSemigroup_add (s t : ℝ≥0) :
    dilSemigroup (s + t) = (dilSemigroup s).comp (dilSemigroup t) := by
  ext f x
  simp [Real.exp_add, mul_assoc, mul_comm (Real.exp (s : ℝ)) (Real.exp (t : ℝ))]

theorem dilSemigroup_isLinearOnPos (t : ℝ≥0) :
    IsLinearOnPos ptSchwartzForm (dilSemigroup t) :=
  scaleSchwartz_isLinearOnPos (Real.exp_ne_zero (t : ℝ))

theorem dilSemigroup_bijOn_posVecSet (t : ℝ≥0) :
    Set.BijOn (dilSemigroup t) (posVecSet ptSchwartzForm) (posVecSet ptSchwartzForm) :=
  scaleSchwartz_bijOn_posVecSet (Real.exp_ne_zero (t : ℝ))

/-- Scaling function `θ(t) = posScale ptSchwartzForm (dilSemigroup t) = e^{-t}` (`α = -1` in
`thm1`, `main.tex:514-515`). -/
theorem posScale_dilSemigroup (t : ℝ≥0) :
    posScale ptSchwartzForm (dilSemigroup t) = Real.exp (-(t : ℝ)) := by
  rw [dilSemigroup_def, posScale_scaleSchwartz, abs_of_pos (Real.exp_pos _), Real.exp_neg]

theorem continuous_ptSchwartzForm_dilSemigroup (f : 𝓢(ℝ, ℂ)) :
    Continuous (fun t : ℝ≥0 ↦
      (ptSchwartzForm (dilSemigroup t f) (dilSemigroup t f)).re) := by
  have hfun : (fun t : ℝ≥0 ↦ (ptSchwartzForm (dilSemigroup t f) (dilSemigroup t f)).re) =
      fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * (ptSchwartzForm f f).re := by
    ext t
    rw [dilSemigroup_def, ptSchwartzForm_scaleSchwartz, Complex.re_ofReal_mul,
      abs_of_pos (Real.exp_pos _), Real.exp_neg]
  rw [hfun]
  exact (Real.continuous_exp.comp (NNReal.continuous_coe.neg)).mul continuous_const

theorem semigroupExpRate_dilSemigroup :
    semigroupExpRate ptSchwartzForm ptSchwartzForm_isSymm ptSchwartzForm_isIndefinite
      (fun t f ↦ dilSemigroup t f)
      (funext fun f ↦ by simp [dilSemigroup_zero])
      (fun s t ↦ funext fun f ↦ by simp [dilSemigroup_add])
      dilSemigroup_isLinearOnPos dilSemigroup_bijOn_posVecSet
      ⟨hermiteComplexSchwartz 0, hermite0_mem_posVecSet,
        continuous_ptSchwartzForm_dilSemigroup _⟩ = -1 := by
  have hspec := posScale_eq_exp_semigroupExpRate ptSchwartzForm ptSchwartzForm_isSymm
    ptSchwartzForm_isIndefinite (fun t f ↦ dilSemigroup t f)
    (funext fun f ↦ by simp [dilSemigroup_zero])
    (fun s t ↦ funext fun f ↦ by simp [dilSemigroup_add])
    dilSemigroup_isLinearOnPos dilSemigroup_bijOn_posVecSet
    ⟨hermiteComplexSchwartz 0, hermite0_mem_posVecSet,
      continuous_ptSchwartzForm_dilSemigroup _⟩ 1
  rw [posScale_dilSemigroup 1, NNReal.coe_one, mul_one, Real.exp_eq_exp] at hspec
  linarith

/-- The `PT`-unitary dilation group `(U(t) f)(x) = e^{t/2} f(e^t x)` on `𝓢(ℝ, ℂ)` as a continuous
`ℂ`-linear map (`Example uman10`, `main.tex:515-520`). -/
def dilGroupCLM (t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.exp (t / 2) : ℝ) : ℂ) • scaleSchwartzCLM (Real.exp_ne_zero t)

theorem dilGroupCLM_def (t : ℝ) :
    dilGroupCLM t = ((Real.exp (t / 2) : ℝ) : ℂ) • scaleSchwartzCLM (Real.exp_ne_zero t) := by
  rw [dilGroupCLM]

@[simp]
theorem dilGroupCLM_apply (t : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilGroupCLM t f x = ((Real.exp (t / 2) : ℝ) : ℂ) * f (Real.exp t * x) := by
  rw [dilGroupCLM_def, smul_apply, smul_apply, smul_eq_mul, scaleSchwartzCLM_apply]

/-- The `PT`-unitary one-parameter dilation group `U(t) : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] 𝓢(ℝ, ℂ)` defined by
`(U(t) f)(x) = e^{t/2} f(e^t x)` (`Example uman10`, `main.tex:515-520`). -/
def dilGroup (t : ℝ) : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toLinearMap := (dilGroupCLM t).toLinearMap
  invFun := dilGroupCLM (-t)
  left_inv f := by
    change dilGroupCLM (-t) (dilGroupCLM t f) = f
    ext x
    rw [dilGroupCLM_apply, dilGroupCLM_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -t / 2 + t / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul,
      ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  right_inv f := by
    change dilGroupCLM t (dilGroupCLM (-t) f) = f
    ext x
    rw [dilGroupCLM_apply, dilGroupCLM_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem dilGroup_def (t : ℝ) :
    (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) = (dilGroupCLM t).toLinearMap := by
  rw [dilGroup]

@[simp]
theorem dilGroup_apply (t : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilGroup t f x = ((Real.exp (t / 2) : ℝ) : ℂ) * f (Real.exp t * x) :=
  dilGroupCLM_apply t f x

theorem dilGroup_zero : dilGroup 0 = 1 := by
  ext f x
  simp

theorem dilGroup_add (s t : ℝ) : dilGroup (s + t) = dilGroup s * dilGroup t := by
  ext f x
  simp only [mul_apply_eq_comp, dilGroup_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show (s + t) / 2 = s / 2 + t / 2 by ring, ← mul_assoc, ← Real.exp_add, add_comm t s]

theorem dilGroup_neg (t : ℝ) : dilGroup (-t) = (dilGroup t)⁻¹ := by
  ext f x
  rfl

theorem dilGroup_isFormUnitary (t : ℝ) :
    IsFormUnitary ptSchwartzForm (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) := by
  rw [isFormUnitary_iff]
  refine ⟨(dilGroup t).bijective, fun f g ↦ ?_⟩
  have hmul : (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) =
      ((Real.exp (t / 2) : ℝ) : ℂ) • scaleSchwartz (Real.exp_ne_zero t) := by
    ext u x
    simp
  rw [hmul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Complex.conj_ofReal,
    ptSchwartzForm_scaleSchwartz, abs_of_pos (Real.exp_pos t)]
  have hexp : ((Real.exp (t / 2) : ℝ) : ℂ) *
      (((Real.exp (t / 2) : ℝ) : ℂ) * (((Real.exp t)⁻¹ : ℝ) : ℂ)) = 1 := by
    norm_cast
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
      show t / 2 + (t / 2 + -t) = 0 by ring, Real.exp_zero]
  linear_combination (ptSchwartzForm f g) * hexp

theorem unitaryGroupOfSemigroup_dilSemigroup_eq_dilGroup (t : ℝ) :
    unitaryGroupOfSemigroup ptSchwartzForm ptSchwartzForm_isSymm ptSchwartzForm_isIndefinite
      (fun s f ↦ dilSemigroup s f)
      (funext fun f ↦ by simp [dilSemigroup_zero])
      (fun s₁ s₂ ↦ funext fun f ↦ by simp [dilSemigroup_add])
      dilSemigroup_isLinearOnPos dilSemigroup_bijOn_posVecSet
      ⟨hermiteComplexSchwartz 0, hermite0_mem_posVecSet,
        continuous_ptSchwartzForm_dilSemigroup _⟩ t = dilGroup t := by
  let W : NNReal → 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ) := fun s f ↦ dilSemigroup s f
  have hW0 : W 0 = id := funext fun f ↦ by simp [W, dilSemigroup_zero]
  have hWadd : ∀ s₁ s₂ : NNReal, W (s₁ + s₂) = W s₁ ∘ W s₂ :=
    fun s₁ s₂ ↦ funext fun f ↦ by simp [W, dilSemigroup_add]
  have hcont : ∃ f ∈ posVecSet ptSchwartzForm,
      Continuous (fun s : NNReal ↦ (ptSchwartzForm (W s f) (W s f)).re) :=
    ⟨hermiteComplexSchwartz 0, hermite0_mem_posVecSet, continuous_ptSchwartzForm_dilSemigroup _⟩
  have hrate : semigroupExpRate ptSchwartzForm ptSchwartzForm_isSymm ptSchwartzForm_isIndefinite
      W hW0 hWadd dilSemigroup_isLinearOnPos dilSemigroup_bijOn_posVecSet hcont = -1 :=
    semigroupExpRate_dilSemigroup
  have hnonneg : ∀ (s : NNReal) (f : 𝓢(ℝ, ℂ)),
      unitaryGroupOfSemigroup ptSchwartzForm ptSchwartzForm_isSymm ptSchwartzForm_isIndefinite
        W hW0 hWadd dilSemigroup_isLinearOnPos dilSemigroup_bijOn_posVecSet hcont s f =
      dilGroup (s : ℝ) f := by
    intro s f
    rw [unitaryGroupOfSemigroup_nonneg_apply, hrate]
    ext x
    have hlin : linearExtSemigroup ptSchwartzForm ptSchwartzForm_isSymm
        ptSchwartzForm_isIndefinite W dilSemigroup_isLinearOnPos s = dilSemigroup s := by
      apply linearMap_eq_of_eqOn_posVecSet ptSchwartzForm ptSchwartzForm_isSymm
        (isIndefiniteForm_iff.mp ptSchwartzForm_isIndefinite).1
      intro u hu
      exact linearExtSemigroup_apply_mem ptSchwartzForm ptSchwartzForm_isSymm
        ptSchwartzForm_isIndefinite W dilSemigroup_isLinearOnPos s hu
    rw [hlin, smul_apply, smul_eq_mul, dilSemigroup_apply, dilGroup_apply]
    ring_nf
  ext f x
  by_cases ht : 0 ≤ t
  · have h := hnonneg t.toNNReal f
    rw [Real.coe_toNNReal t ht] at h
    rw [h]
  · have hnt : 0 ≤ -t := by linarith
    have hinv := unitaryGroupOfSemigroup_neg ptSchwartzForm ptSchwartzForm_isSymm
      ptSchwartzForm_isIndefinite W hW0 hWadd dilSemigroup_isLinearOnPos
      dilSemigroup_bijOn_posVecSet hcont (-t)
    rw [neg_neg] at hinv
    rw [hinv]
    have hpos : unitaryGroupOfSemigroup ptSchwartzForm ptSchwartzForm_isSymm
        ptSchwartzForm_isIndefinite W hW0 hWadd dilSemigroup_isLinearOnPos
        dilSemigroup_bijOn_posVecSet hcont (-t) = dilGroup (-t) := by
      ext u y
      have h := hnonneg (-t).toNNReal u
      rw [Real.coe_toNNReal (-t) hnt] at h
      rw [h]
    rw [hpos, dilGroup_neg, inv_inv]

end ExampleUman10

section DilationDecompositionAndL2

/-- The subspace $\mathcal{L}_+ \subseteq \mathcal{S}(\mathbb{R}, \mathbb{C})$ of even Schwartz
functions (`main.tex:1013-1015`). -/
def schwartzEvenSub : Submodule ℂ 𝓢(ℝ, ℂ) :=
  LinearMap.ker (LinearMap.id - (paritySchwartz : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)))

/-- The subspace $\mathcal{L}_- \subseteq \mathcal{S}(\mathbb{R}, \mathbb{C})$ of odd Schwartz
functions (`main.tex:1013-1015`). -/
def schwartzOddSub : Submodule ℂ 𝓢(ℝ, ℂ) :=
  LinearMap.ker (LinearMap.id + (paritySchwartz : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)))

theorem schwartzEvenSub_def :
    schwartzEvenSub =
      LinearMap.ker (LinearMap.id - (paritySchwartz : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ))) := by
  rw [schwartzEvenSub]

theorem schwartzOddSub_def :
    schwartzOddSub =
      LinearMap.ker (LinearMap.id + (paritySchwartz : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ))) := by
  rw [schwartzOddSub]

@[simp]
theorem mem_schwartzEvenSub_iff (f : 𝓢(ℝ, ℂ)) :
    f ∈ schwartzEvenSub ↔ paritySchwartz f = f := by
  rw [schwartzEvenSub_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, sub_eq_zero, eq_comm]

@[simp]
theorem mem_schwartzOddSub_iff (f : 𝓢(ℝ, ℂ)) :
    f ∈ schwartzOddSub ↔ paritySchwartz f = -f := by
  rw [schwartzOddSub_def, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, add_eq_zero_iff_eq_neg]
  exact eq_comm.trans neg_eq_iff_eq_neg

theorem mem_schwartzEvenSub_iff_apply (f : 𝓢(ℝ, ℂ)) :
    f ∈ schwartzEvenSub ↔ ∀ x : ℝ, f (-x) = f x := by
  rw [mem_schwartzEvenSub_iff, SchwartzMap.ext_iff]
  simp only [paritySchwartz_apply]

theorem mem_schwartzOddSub_iff_apply (f : 𝓢(ℝ, ℂ)) :
    f ∈ schwartzOddSub ↔ ∀ x : ℝ, f (-x) = -f x := by
  rw [mem_schwartzOddSub_iff, SchwartzMap.ext_iff]
  simp only [paritySchwartz_apply, neg_apply]

/-- The fundamental decomposition `𝓢(ℝ, ℂ) = L_+ [⊕] L_-` into even and odd Schwartz functions
(`main.tex:1012-1018`). -/
def ptSchwartzDecomp : FundamentalDecomp ptSchwartzForm where
  posSub := schwartzEvenSub
  negSub := schwartzOddSub
  pos_pos := by
    rw [isPositiveSubspace_iff]
    rintro f hf hne
    rw [mem_schwartzEvenSub_iff] at hf
    rw [ptSchwartzForm_eq_l2_inner_parity, hf, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hfl2 : f.toLp 2 (volume : Measure ℝ) ≠ 0 := by
      intro h0
      exact hne ((SchwartzMap.injective_toLp 2 (volume : Measure ℝ))
        (h0.trans (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ))).symm))
    exact sq_pos_of_pos (norm_pos_iff.mpr hfl2)
  neg_neg := by
    rw [isNegativeSubspace_iff]
    rintro f hf hne
    rw [mem_schwartzOddSub_iff] at hf
    rw [ptSchwartzForm_eq_l2_inner_parity, hf,
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume),
      map_neg, SchwartzMap.toLpCLM_apply, inner_neg_left, Complex.neg_re,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hfl2 : f.toLp 2 (volume : Measure ℝ) ≠ 0 := by
      intro h0
      exact hne ((SchwartzMap.injective_toLp 2 (volume : Measure ℝ))
        (h0.trans (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ))).symm))
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hfl2))
  ortho := by
    intro f hf g hg
    rw [mem_schwartzEvenSub_iff_apply] at hf
    rw [mem_schwartzOddSub_iff_apply] at hg
    have hneg : ptSchwartzForm f g = -ptSchwartzForm f g := by
      rw [ptSchwartzForm_apply, ← integral_neg]
      have hcov :=
        Measure.integral_comp_mul_left (fun y : ℝ ↦ starRingEnd ℂ (f (-y)) * g y) (-1)
      simp only [neg_one_mul, abs_inv, abs_neg, abs_one, inv_one, one_smul] at hcov
      rw [← hcov]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [neg_neg, hf x, hg x, mul_neg]
    have h2 : (2 : ℂ) * ptSchwartzForm f g = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  compl := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro f ⟨hfe, hfo⟩
      rw [SetLike.mem_coe, mem_schwartzEvenSub_iff] at hfe
      rw [SetLike.mem_coe, mem_schwartzOddSub_iff] at hfo
      have h2 : (2 : ℂ) • f = 0 := by
        rw [two_smul]
        calc f + f = paritySchwartz f + f := by rw [hfe]
          _ = -f + f := by rw [hfo]
          _ = 0 := neg_add_cancel f
      exact smul_eq_zero.mp h2 |>.resolve_left (by norm_num)
    · rw [eq_top_iff]
      intro f _
      rw [Submodule.mem_sup]
      refine ⟨(1 / 2 : ℂ) • (f + paritySchwartz f), ?_,
        (1 / 2 : ℂ) • (f - paritySchwartz f), ?_, ?_⟩
      · rw [mem_schwartzEvenSub_iff, map_smul, map_add, paritySchwartz_involutive, add_comm]
      · rw [mem_schwartzOddSub_iff, map_smul, map_sub, paritySchwartz_involutive, ← smul_neg,
          neg_sub]
      · rw [← smul_add, show (f + paritySchwartz f) + (f - paritySchwartz f) = (2 : ℂ) • f by
          rw [two_smul]; abel, smul_smul]
        norm_num

theorem ptSchwartzDecomp_posSub : ptSchwartzDecomp.posSub = schwartzEvenSub := by
  rw [ptSchwartzDecomp]

theorem ptSchwartzDecomp_negSub : ptSchwartzDecomp.negSub = schwartzOddSub := by
  rw [ptSchwartzDecomp]

/-- `ptSchwartzForm` is non-degenerate (`main.tex:148`). -/
theorem ptSchwartzForm_isNondegenerate : IsNondegenerateForm ptSchwartzForm :=
  FundamentalDecomp.isNondegenerateForm_of_decomp ptSchwartzForm_isSymm ptSchwartzDecomp

/-- The fundamental symmetry of `ptSchwartzDecomp` is the parity operator `P`
(`main.tex:1015-1016`). -/
theorem ptSchwartzDecomp_toSymm :
    ptSchwartzDecomp.toSymm = (paritySchwartz : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) := by
  ext1 f
  have hpos : ptSchwartzDecomp.posProj f ∈ schwartzEvenSub := ptSchwartzDecomp.posProj_mem f
  have hneg : ptSchwartzDecomp.negProj f ∈ schwartzOddSub := ptSchwartzDecomp.negProj_mem f
  rw [mem_schwartzEvenSub_iff] at hpos
  rw [mem_schwartzOddSub_iff] at hneg
  rw [ptSchwartzDecomp.toSymm_apply]
  calc ptSchwartzDecomp.posProj f - ptSchwartzDecomp.negProj f
      = paritySchwartz (ptSchwartzDecomp.posProj f) +
          paritySchwartz (ptSchwartzDecomp.negProj f) := by
          rw [hpos, hneg, sub_eq_add_neg]
    _ = paritySchwartz (ptSchwartzDecomp.posProj f + ptSchwartzDecomp.negProj f) :=
        (map_add _ _ _).symm
    _ = paritySchwartz f := by rw [ptSchwartzDecomp.posProj_add_negProj]

/-- The definite inner product of `ptSchwartzDecomp` coincides with the $L^2(\mathbb{R})$ inner
product (`main.tex:1016-1017`). -/
theorem ptSchwartzDecomp_decompInner (f g : 𝓢(ℝ, ℂ)) :
    ptSchwartzDecomp.decompInner f g =
      ⟪f.toLp 2 (volume : Measure ℝ), g.toLp 2 (volume : Measure ℝ)⟫_ℂ := by
  rw [FundamentalDecomp.decompInner_def, ptSchwartzDecomp_toSymm, LinearEquiv.coe_coe,
    ptSchwartzForm_eq_l2_inner_parity, paritySchwartz_involutive]

theorem ptSchwartzDecomp_decompNorm (f : 𝓢(ℝ, ℂ)) :
    ptSchwartzDecomp.decompNorm f = ‖f.toLp 2 (volume : Measure ℝ)‖ := by
  rw [FundamentalDecomp.decompNorm_def, ptSchwartzDecomp_decompInner, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _)]

theorem paritySchwartz_dilGroup (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    paritySchwartz (dilGroup t f) = dilGroup t (paritySchwartz f) := by
  ext x
  simp only [paritySchwartz_apply, dilGroup_apply, mul_neg]

theorem dilGroup_mem_schwartzEvenSub (t : ℝ) {f : 𝓢(ℝ, ℂ)} (hf : f ∈ schwartzEvenSub) :
    dilGroup t f ∈ schwartzEvenSub := by
  rw [mem_schwartzEvenSub_iff] at hf ⊢
  rw [paritySchwartz_dilGroup, hf]

theorem dilGroup_mem_schwartzOddSub (t : ℝ) {f : 𝓢(ℝ, ℂ)} (hf : f ∈ schwartzOddSub) :
    dilGroup t f ∈ schwartzOddSub := by
  rw [mem_schwartzOddSub_iff] at hf ⊢
  rw [paritySchwartz_dilGroup, hf, map_neg]

theorem map_dilGroup_schwartzEvenSub (t : ℝ) :
    Submodule.map (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) schwartzEvenSub = schwartzEvenSub := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact dilGroup_mem_schwartzEvenSub t hf
  · intro f hf
    refine ⟨dilGroup (-t) f, dilGroup_mem_schwartzEvenSub (-t) hf, ?_⟩
    change dilGroup t (dilGroup (-t) f) = f
    rw [← mul_apply_eq_comp (dilGroup t) (dilGroup (-t)) f, ← dilGroup_add, add_neg_cancel,
      dilGroup_zero]
    rfl

theorem map_dilGroup_schwartzOddSub (t : ℝ) :
    Submodule.map (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) schwartzOddSub = schwartzOddSub := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact dilGroup_mem_schwartzOddSub t hf
  · intro f hf
    refine ⟨dilGroup (-t) f, dilGroup_mem_schwartzOddSub (-t) hf, ?_⟩
    change dilGroup t (dilGroup (-t) f) = f
    rw [← mul_apply_eq_comp (dilGroup t) (dilGroup (-t)) f, ← dilGroup_add, add_neg_cancel,
      dilGroup_zero]
    rfl

/-- Since `dilGroup t` preserves `schwartzEvenSub` and `schwartzOddSub`, any evolved fundamental
decomposition coincides with `ptSchwartzDecomp`, has symmetry `paritySchwartz`, and is bounded
with constant `c = 1` (`main.tex:1021-1024`). -/
theorem evolved_ptSchwartzDecomp_eq (t : ℝ) (Lt : FundamentalDecomp ptSchwartzForm)
    (hpos : Lt.posSub =
      Submodule.map (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) ptSchwartzDecomp.posSub)
    (hneg : Lt.negSub =
      Submodule.map (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) ptSchwartzDecomp.negSub) :
    Lt = ptSchwartzDecomp ∧ Lt.toSymm = (paritySchwartz : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) ∧
      ∀ f : 𝓢(ℝ, ℂ), ptSchwartzDecomp.decompNorm (Lt.toSymm f) =
        1 * ptSchwartzDecomp.decompNorm f := by
  have heq : Lt = ptSchwartzDecomp := by
    ext f
    · rw [hpos, ptSchwartzDecomp_posSub, map_dilGroup_schwartzEvenSub]
    · rw [hneg, ptSchwartzDecomp_negSub, map_dilGroup_schwartzOddSub]
  refine ⟨heq, by rw [heq, ptSchwartzDecomp_toSymm], fun f ↦ ?_⟩
  rw [heq, one_mul, ptSchwartzDecomp.decompNorm_toSymm ptSchwartzForm_isSymm]

theorem ptSchwartzDecomp_decompInner_dilGroup (t : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ptSchwartzDecomp.decompInner (dilGroup t f) (dilGroup t g) =
      ptSchwartzDecomp.decompInner f g := by
  rw [FundamentalDecomp.decompInner_def, ptSchwartzDecomp_toSymm, LinearEquiv.coe_coe,
    paritySchwartz_dilGroup]
  have hu := (isFormUnitary_iff.mp (dilGroup_isFormUnitary t)).2 (paritySchwartz f) g
  simp only [LinearEquiv.coe_coe] at hu
  rw [hu]
  change ptSchwartzForm ((paritySchwartz : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) f) g = _
  rw [← ptSchwartzDecomp_toSymm, ← FundamentalDecomp.decompInner_def]

theorem ptSchwartzDecomp_decompNorm_dilGroup (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ptSchwartzDecomp.decompNorm (dilGroup t f) = ptSchwartzDecomp.decompNorm f := by
  rw [FundamentalDecomp.decompNorm_def, ptSchwartzDecomp_decompInner_dilGroup,
    FundamentalDecomp.decompNorm_def]

/-- Norm preservation of `dilGroup t` in `L²(ℝ; ℂ)`. -/
theorem norm_dilGroup_toLp (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖(dilGroup t f).toLp 2 (volume : Measure ℝ)‖ = ‖f.toLp 2 (volume : Measure ℝ)‖ := by
  rw [← ptSchwartzDecomp_decompNorm, ptSchwartzDecomp_decompNorm_dilGroup,
    ptSchwartzDecomp_decompNorm]

/-- Schwartz functions `𝓢(ℝ, ℂ)` have dense range in `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem denseRange_schwartzToLp :
    DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)) := by
  simpa only [DenseRange, Set.range, SchwartzMap.toLpCLM_apply] using
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := (volume : Measure ℝ))
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))

/-- The complex span of the embedded Hermite Schwartz functions is dense in `L²(ℝ; ℂ)` via
`TauCeti.hermiteHilbertBasis`. -/
theorem dense_span_hermiteComplexSchwartz_toLp :
    Dense ((Submodule.span ℂ (Set.range fun n : ℕ ↦
      (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ)) :
      Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hrange : (Set.range fun n : ℕ ↦ (hermiteComplexSchwartz n).toLp 2 (volume : Measure ℝ)) =
      Set.range (TauCeti.hermiteHilbertBasis ℂ) := by
    ext u
    simp only [Set.mem_range, hermiteComplexSchwartz_toLp, TauCeti.coe_hermiteHilbertBasis]
  rw [hrange]
  exact (TauCeti.hermiteHilbertBasis ℂ).dense_span

/-- Each `dilGroup t` extends uniquely to a `ℂ`-linear isometry on `Lp ℂ 2 (volume : Measure ℝ)`.
-/
def dilL2Iso (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap.comp
      (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ))).extendOfIsometry
    denseRange_schwartzToLp
    (fun f ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply,
        LinearEquiv.coe_coe]
      exact norm_dilGroup_toLp t f)

theorem dilL2Iso_def (t : ℝ) :
    dilL2Iso t =
      ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap.comp
          (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ))).extendOfIsometry
        denseRange_schwartzToLp
        (fun f ↦ by
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply,
            LinearEquiv.coe_coe]
          exact norm_dilGroup_toLp t f) := by
  rw [dilL2Iso]

@[simp]
theorem dilL2Iso_toLp (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    dilL2Iso t (f.toLp 2 (volume : Measure ℝ)) = (dilGroup t f).toLp 2 (volume : Measure ℝ) := by
  rw [dilL2Iso_def]
  have h := LinearMap.extendOfIsometry_eq
    ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap.comp
      (dilGroup t : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)))
    denseRange_schwartzToLp
    (fun g ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply,
        LinearEquiv.coe_coe]
      exact norm_dilGroup_toLp t g)
    f
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply,
    LinearEquiv.coe_coe] using h

/-- Position operator `(X f)(x) = x f(x)` on `𝓢(ℝ, ℂ)`. -/
def posSchwartzOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

theorem posSchwartzOp_def :
    posSchwartzOp = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) := by
  rw [posSchwartzOp]

@[simp]
theorem posSchwartzOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    posSchwartzOp f x = (x : ℂ) * f x := by
  have hx : Function.HasTemperateGrowth (fun y : ℝ ↦ (y : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp Function.HasTemperateGrowth.id
  rw [posSchwartzOp_def, SchwartzMap.smulLeftCLM_apply_apply hx, smul_eq_mul]

/-- Momentum operator `(P f)(x) = -i f'(x)` on `𝓢(ℝ, ℂ)`. -/
def momSchwartzOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ

theorem momSchwartzOp_def :
    momSchwartzOp = (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ := by
  rw [momSchwartzOp]

@[simp]
theorem momSchwartzOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    momSchwartzOp f x = -Complex.I * deriv f x := by
  rw [momSchwartzOp_def, smul_apply, smul_apply, SchwartzMap.derivCLM_apply, smul_eq_mul]

/-- Formal $L^2$-symmetry of `posSchwartzOp` on `𝓢(ℝ, ℂ)`. -/
theorem inner_posSchwartzOp_symm (f g : 𝓢(ℝ, ℂ)) :
    ⟪(posSchwartzOp f).toLp 2 (volume : Measure ℝ), g.toLp 2 (volume : Measure ℝ)⟫_ℂ =
      ⟪f.toLp 2 (volume : Measure ℝ), (posSchwartzOp g).toLp 2 (volume : Measure ℝ)⟫_ℂ := by
  rw [SchwartzMap.inner_toL2_toL2_eq (posSchwartzOp f) g (volume : Measure ℝ),
    SchwartzMap.inner_toL2_toL2_eq f (posSchwartzOp g) (volume : Measure ℝ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, posSchwartzOp_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Formal $L^2$-symmetry of `momSchwartzOp` on `𝓢(ℝ, ℂ)`. -/
theorem inner_momSchwartzOp_symm (f g : 𝓢(ℝ, ℂ)) :
    ⟪(momSchwartzOp f).toLp 2 (volume : Measure ℝ), g.toLp 2 (volume : Measure ℝ)⟫_ℂ =
      ⟪f.toLp 2 (volume : Measure ℝ), (momSchwartzOp g).toLp 2 (volume : Measure ℝ)⟫_ℂ := by
  rw [SchwartzMap.inner_toL2_toL2_eq (momSchwartzOp f) g (volume : Measure ℝ),
    SchwartzMap.inner_toL2_toL2_eq f (momSchwartzOp g) (volume : Measure ℝ)]
  let fc : 𝓢(ℝ, ℂ) := f.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hibp := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul fc g
  have hfc : ∀ x : ℝ, deriv fc x = starRingEnd ℂ (deriv f x) := fun x ↦ by
    have hfun : (fc : ℝ → ℂ) = (Complex.conjCLE.toContinuousLinearMap : ℂ → ℂ) ∘ f := by
      ext y; rfl
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (f.hasDerivAt x)).deriv
    rw [hfun, h]
    rfl
  have hL : (∫ x : ℝ, ⟪momSchwartzOp f x, g x⟫_ℂ) =
      Complex.I * ∫ x : ℝ, deriv fc x * g x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, momSchwartzOp_apply, hfc x]
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg]
    ring
  have hR : (∫ x : ℝ, ⟪f x, momSchwartzOp g x⟫_ℂ) =
      (-Complex.I) * ∫ x : ℝ, fc x * deriv g x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, momSchwartzOp_apply]
    simp only [fc, SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply]
    ring
  rw [hL, hR, hibp]
  ring

/-- The infinitesimal generator of `dilGroup` on `𝓢(ℝ, ℂ)`, `f ↦ (1/2) f + x f'`. -/
def dilSchwartzGen : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) +
    posSchwartzOp.comp (SchwartzMap.derivCLM ℂ ℂ)

theorem dilSchwartzGen_def :
    dilSchwartzGen =
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) +
        posSchwartzOp.comp (SchwartzMap.derivCLM ℂ ℂ) := by
  rw [dilSchwartzGen]

@[simp]
theorem dilSchwartzGen_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilSchwartzGen f x = (1 / 2 : ℂ) * f x + (x : ℂ) * deriv f x := by
  rw [dilSchwartzGen_def, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, posSchwartzOp_apply,
    SchwartzMap.derivCLM_apply]

/-- The Berry–Keating Hamiltonian `H_BK = (-1/2)(X P + P X)` on `𝓢(ℝ, ℂ)` (`main.tex:1032`). -/
def berryKeatingSchwartzOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-1 / 2 : ℂ) • (posSchwartzOp.comp momSchwartzOp + momSchwartzOp.comp posSchwartzOp)

theorem berryKeatingSchwartzOp_def :
    berryKeatingSchwartzOp =
      (-1 / 2 : ℂ) • (posSchwartzOp.comp momSchwartzOp + momSchwartzOp.comp posSchwartzOp) := by
  rw [berryKeatingSchwartzOp]

@[simp]
theorem berryKeatingSchwartzOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    berryKeatingSchwartzOp f x =
      (-1 / 2 : ℂ) *
        (posSchwartzOp (momSchwartzOp f) x + momSchwartzOp (posSchwartzOp f) x) := by
  rw [berryKeatingSchwartzOp_def, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, smul_apply, add_apply, smul_eq_mul]

/-- Algebraic Berry–Keating identity on `𝓢(ℝ, ℂ)`: `(-1/2)(X P + P X) f = i ((1/2) f + x f')`. -/
theorem berryKeatingSchwartzOp_eq (f : 𝓢(ℝ, ℂ)) :
    berryKeatingSchwartzOp f = Complex.I • dilSchwartzGen f := by
  ext x
  rw [berryKeatingSchwartzOp_apply, smul_apply, smul_eq_mul, dilSchwartzGen_apply,
    posSchwartzOp_apply, momSchwartzOp_apply, momSchwartzOp_apply]
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
    change HasDerivAt (fun y : ℝ ↦ Complex.ofRealCLM y) (Complex.ofRealCLM 1) x
    exact Complex.ofRealCLM.hasDerivAt
  have hprod : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x :=
    hx.mul (f.hasDerivAt x)
  have hfun : (⇑(posSchwartzOp f) : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * f y :=
    funext fun y ↦ posSchwartzOp_apply f y
  rw [hfun, hprod.deriv, one_mul]
  ring

private theorem hasDerivAt_dil_pointwise (f : 𝓢(ℝ, ℂ)) (x s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ((Real.exp (r / 2) : ℝ) : ℂ) * f (Real.exp r * x))
      (((Real.exp (s / 2) / 2 : ℝ) : ℂ) * f (Real.exp s * x) +
        ((Real.exp (s / 2) : ℝ) : ℂ) * ((Real.exp s * x : ℝ) • deriv f (Real.exp s * x))) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ ((Real.exp (r / 2) : ℝ) : ℂ))
      ((Real.exp (s / 2) / 2 : ℝ) : ℂ) s := by
    have hr : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) (Real.exp (s / 2) / 2) s := by
      have hc := ((hasDerivAt_id s).div_const 2).exp
      simpa only [id_eq, mul_one_div] using hc
    exact hr.ofReal_comp
  have h2 : HasDerivAt (fun r : ℝ ↦ f (Real.exp r * x))
      ((Real.exp s * x : ℝ) • deriv f (Real.exp s * x)) s := by
    have harg : HasDerivAt (fun r : ℝ ↦ Real.exp r * x) (Real.exp s * x) s :=
      (Real.hasDerivAt_exp s).mul_const x
    exact (f.hasDerivAt (Real.exp s * x)).scomp s harg
  exact h1.mul h2

private theorem hasDerivAt_dilGroup_toLp (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun t : ℝ ↦ (dilGroup t f).toLp 2 (volume : Measure ℝ))
      ((dilSchwartzGen f).toLp 2 (volume : Measure ℝ)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  let e := Real.exp 1
  let A : ℝ := SchwartzMap.seminorm ℝ 0 0 f + e * SchwartzMap.seminorm ℝ 1 0 f
  let B : ℝ := SchwartzMap.seminorm ℝ 1 1 f + e * SchwartzMap.seminorm ℝ 2 1 f
  let M : ℝ := e * (A / 2 + B)
  have h_pt_bound : ∀ (x s : ℝ), |s| ≤ 1 →
      ‖((Real.exp (s / 2) / 2 : ℝ) : ℂ) * f (Real.exp s * x) +
        ((Real.exp (s / 2) : ℝ) : ℂ) * ((Real.exp s * x : ℝ) • deriv f (Real.exp s * x))‖ ≤
        M / (1 + |x|) := fun x s hs ↦ by
    have hs1 : s ≤ 1 := (abs_le.mp hs).2
    have hns1 : -1 ≤ s := (abs_le.mp hs).1
    have hes2 : Real.exp (s / 2) ≤ e := Real.exp_le_exp.mpr (by linarith)
    have hxes : |x| ≤ e * |Real.exp s * x| := by
      have h1 : Real.exp (-s) ≤ e := Real.exp_le_exp.mpr (by linarith)
      calc |x| = Real.exp (-s) * |Real.exp s * x| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos s), ← mul_assoc, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ e * |Real.exp s * x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    set y := Real.exp s * x
    have hf0 : ‖f y‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := SchwartzMap.norm_le_seminorm ℝ f y
    have hf1 : |y| * ‖f y‖ ≤ SchwartzMap.seminorm ℝ 1 0 f := by
      simpa only [pow_one, Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ f 1 y
    have hdf1 : |y| * ‖deriv f y‖ ≤ SchwartzMap.seminorm ℝ 1 1 f := by
      simpa only [pow_one, iteratedDeriv_one] using SchwartzMap.le_seminorm' ℝ 1 1 f y
    have hdf2 : |y| ^ 2 * ‖deriv f y‖ ≤ SchwartzMap.seminorm ℝ 2 1 f := by
      simpa only [iteratedDeriv_one] using SchwartzMap.le_seminorm' ℝ 2 1 f y
    have hterm1 : (1 + |x|) * ‖f y‖ ≤ A := by
      calc (1 + |x|) * ‖f y‖ = ‖f y‖ + |x| * ‖f y‖ := by ring
        _ ≤ SchwartzMap.seminorm ℝ 0 0 f + (e * |y|) * ‖f y‖ :=
            add_le_add hf0 (mul_le_mul_of_nonneg_right hxes (norm_nonneg _))
        _ = SchwartzMap.seminorm ℝ 0 0 f + e * (|y| * ‖f y‖) := by ring
        _ ≤ A := add_le_add le_rfl (mul_le_mul_of_nonneg_left hf1 (Real.exp_pos _).le)
    have hterm2 : (1 + |x|) * (|y| * ‖deriv f y‖) ≤ B := by
      calc (1 + |x|) * (|y| * ‖deriv f y‖)
          = |y| * ‖deriv f y‖ + |x| * (|y| * ‖deriv f y‖) := by ring
        _ ≤ SchwartzMap.seminorm ℝ 1 1 f + (e * |y|) * (|y| * ‖deriv f y‖) :=
            add_le_add hdf1 (mul_le_mul_of_nonneg_right hxes (by positivity))
        _ = SchwartzMap.seminorm ℝ 1 1 f + e * (|y| ^ 2 * ‖deriv f y‖) := by ring
        _ ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdf2 (Real.exp_pos _).le)
    have h1x : 0 < 1 + |x| := by positivity
    rw [le_div_iff₀ h1x, mul_comm _ (1 + |x|)]
    calc (1 + |x|) * ‖((Real.exp (s / 2) / 2 : ℝ) : ℂ) * f y +
          ((Real.exp (s / 2) : ℝ) : ℂ) * ((y : ℝ) • deriv f y)‖
        ≤ (1 + |x|) * (‖((Real.exp (s / 2) / 2 : ℝ) : ℂ) * f y‖ +
            ‖((Real.exp (s / 2) : ℝ) : ℂ) * ((y : ℝ) • deriv f y)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) h1x.le
      _ = (Real.exp (s / 2) / 2) * ((1 + |x|) * ‖f y‖) +
            Real.exp (s / 2) * ((1 + |x|) * (|y| * ‖deriv f y‖)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            norm_smul, Real.norm_eq_abs]
          ring
      _ ≤ (e / 2) * A + e * B := by
          gcongr
      _ = M := by dsimp [M]; ring
  let err : ℝ → 𝓢(ℝ, ℂ) := fun t ↦ (t⁻¹ : ℂ) • (dilGroup t f - f) - dilSchwartzGen f
  have herr_eq : ∀ t : ℝ,
      slope (fun s : ℝ ↦ (dilGroup s f).toLp 2 (volume : Measure ℝ)) 0 t -
        (dilSchwartzGen f).toLp 2 (volume : Measure ℝ) =
      (err t).toLp 2 (volume : Measure ℝ) := fun t ↦ by
    rw [slope_def_module, sub_zero, dilGroup_zero, one_apply_eq_self]
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume)]
    change (t⁻¹ : ℝ) • (SchwartzMap.toLpCLM ℂ ℂ 2 volume (dilGroup t f) -
        SchwartzMap.toLpCLM ℂ ℂ 2 volume f) -
        SchwartzMap.toLpCLM ℂ ℂ 2 volume (dilSchwartzGen f) =
      SchwartzMap.toLpCLM ℂ ℂ 2 volume ((t⁻¹ : ℂ) • (dilGroup t f - f) - dilSchwartzGen f)
    rw [← IsScalarTower.algebraMap_smul ℂ t⁻¹, Complex.coe_algebraMap,
      ← map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)),
      ← map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)),
      ← map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ))]
    push_cast
    rfl
  have hsq_tendsto :
      Tendsto (fun t : ℝ ↦ ∫ x : ℝ, ‖err t x‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hF_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        AEStronglyMeasurable (fun x : ℝ ↦ ‖err t x‖ ^ 2) (volume : Measure ℝ) :=
      Eventually.of_forall fun t ↦ ((err t).continuous.norm.pow 2).aestronglyMeasurable
    have h_bound_int : Integrable (fun x : ℝ ↦ (4 * M ^ 2) * (1 + x ^ 2)⁻¹)
        (volume : Measure ℝ) :=
      integrable_inv_one_add_sq.const_mul (4 * M ^ 2)
    have h_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
        ‖‖err t x‖ ^ 2‖ ≤ (4 * M ^ 2) * (1 + x ^ 2)⁻¹ := by
      have hIoo : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hIoo, self_mem_nhdsWithin] with t htIoo htne
      refine Eventually.of_forall fun x ↦ ?_
      let φ : ℝ → ℂ := fun s ↦ ((Real.exp (s / 2) : ℝ) : ℂ) * f (Real.exp s * x)
      have hmvt := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hasDerivAt_dil_pointwise f x s).hasDerivWithinAt)
        (fun s hs ↦ h_pt_bound x s (abs_le.mpr hs))
        (by simp : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (Set.Ioo_subset_Icc_self htIoo)
      have hφ0 : φ 0 = f x := by simp [φ]
      have hφt : φ t = dilGroup t f x := (dilGroup_apply t f x).symm
      have herr_pt : err t x = (t⁻¹ : ℂ) * (φ t - φ 0) -
          ((1 / 2 : ℂ) * f x + (x : ℂ) * deriv f x) := by
        simp only [err, sub_apply, smul_apply, smul_eq_mul, dilSchwartzGen_apply, hφt, hφ0]
      have h0bnd := h_pt_bound x 0 (by simp)
      have h0eq : ((Real.exp (0 / 2) / 2 : ℝ) : ℂ) * f (Real.exp 0 * x) +
          ((Real.exp (0 / 2) : ℝ) : ℂ) * ((Real.exp 0 * x : ℝ) • deriv f (Real.exp 0 * x)) =
          (1 / 2 : ℂ) * f x + (x : ℂ) * deriv f x := by
        simp [Complex.real_smul]
      rw [h0eq] at h0bnd
      have h1x : 0 < 1 + |x| := by positivity
      have hslope_bnd : ‖(t⁻¹ : ℂ) * (φ t - φ 0)‖ ≤ M / (1 + |x|) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        calc |t|⁻¹ * ‖φ t - φ 0‖
            ≤ |t|⁻¹ * (M / (1 + |x|) * ‖t - 0‖) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))
          _ = M / (1 + |x|) := by
              rw [sub_zero, Real.norm_eq_abs, mul_left_comm,
                inv_mul_cancel₀ (abs_ne_zero.mpr htne), mul_one]
      have herr_bnd : ‖err t x‖ ≤ 2 * M / (1 + |x|) := by
        rw [herr_pt]
        calc ‖(t⁻¹ : ℂ) * (φ t - φ 0) - ((1 / 2 : ℂ) * f x + (x : ℂ) * deriv f x)‖
            ≤ ‖(t⁻¹ : ℂ) * (φ t - φ 0)‖ + ‖(1 / 2 : ℂ) * f x + (x : ℂ) * deriv f x‖ :=
              norm_sub_le _ _
          _ ≤ M / (1 + |x|) + M / (1 + |x|) := add_le_add hslope_bnd h0bnd
          _ = 2 * M / (1 + |x|) := by ring
      have hsq_le : ‖err t x‖ ^ 2 ≤ (4 * M ^ 2) * ((1 + |x|) ^ 2)⁻¹ := by
        calc ‖err t x‖ ^ 2 ≤ (2 * M / (1 + |x|)) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (err t x)]) herr_bnd
          _ = (4 * M ^ 2) * ((1 + |x|) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; ring
      have hinv_le : ((1 + |x|) ^ 2)⁻¹ ≤ (1 + x ^ 2)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        have h2 : (1 + |x|) ^ 2 = 1 + 2 * |x| + x ^ 2 := by
          rw [add_sq, one_pow, mul_one, sq_abs]
        linarith [abs_nonneg x]
      have hM_nonneg : 0 ≤ M := by
        have h00 := h_pt_bound 0 0 (by simp)
        simp only [zero_div, Real.exp_zero, mul_zero, abs_zero, add_zero, div_one,
          zero_smul] at h00
        exact (norm_nonneg _).trans h00
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq_le.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
    have h_lim : ∀ᵐ x ∂(volume : Measure ℝ),
        Tendsto (fun t : ℝ ↦ ‖err t x‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine Eventually.of_forall fun x ↦ ?_
      have hderiv := (hasDerivAt_dil_pointwise f x 0).tendsto_slope_zero
      have hzero : ((Real.exp (0 / 2) / 2 : ℝ) : ℂ) * f (Real.exp 0 * x) +
          ((Real.exp (0 / 2) : ℝ) : ℂ) * ((Real.exp 0 * x : ℝ) • deriv f (Real.exp 0 * x)) =
          (1 / 2 : ℂ) * f x + (x : ℂ) * deriv f x := by
        simp [Complex.real_smul]
      rw [hzero] at hderiv
      have herr_lim : Tendsto (fun t : ℝ ↦ err t x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hsub := hderiv.sub_const ((1 / 2 : ℂ) * f x + (x : ℂ) * deriv f x)
        rw [sub_self] at hsub
        refine hsub.congr fun t ↦ ?_
        simp only [err, sub_apply, smul_apply, smul_eq_mul, dilGroup_apply, dilSchwartzGen_apply,
          Complex.real_smul]
        simp
      simpa using (herr_lim.norm.pow 2)
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ (4 * M ^ 2) * (1 + x ^ 2)⁻¹)
        hF_meas h_bound h_bound_int h_lim
  have hnorm_sq : ∀ t : ℝ,
      ‖(err t).toLp 2 (volume : Measure ℝ)‖ ^ 2 = ∫ x : ℝ, ‖err t x‖ ^ 2 := fun t ↦ by
    have hint : Integrable (fun x : ℝ ↦ ⟪err t x, err t x⟫_ℂ) (volume : Measure ℝ) := by
      simpa only [RCLike.inner_apply, mul_comm] using integrable_conj_mul_schwartz (err t) (err t)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),
      SchwartzMap.inner_toL2_toL2_eq (err t) (err t) (volume : Measure ℝ), ← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (err t x)).symm
  have hnorm_tendsto :
      Tendsto (fun t : ℝ ↦ ‖(err t).toLp 2 (volume : Measure ℝ)‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t ↦ ?_
    rw [Function.comp_apply, ← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
  exact hnorm_tendsto.congr fun t ↦ by rw [herr_eq t]

private theorem dilL2Iso_zero_apply (u : Lp ℂ 2 (volume : Measure ℝ)) :
    dilL2Iso 0 u = u := by
  refine denseRange_schwartzToLp.induction ?_
    (isClosed_eq (dilL2Iso 0).continuous continuous_id) u
  rintro _ ⟨f, rfl⟩
  simp only [SchwartzMap.toLpCLM_apply, dilL2Iso_toLp, dilGroup_zero, one_apply_eq_self]

/-- The $L^2(\mathbb{R})$ dilation group `U_ext` extending `dilGroup` by continuity from
`𝓢(ℝ, ℂ)` to `Lp ℂ 2 (volume : Measure ℝ)` (`main.tex:1026-1031`). -/
def dilL2Group :
    TauCeti.Semigroups.StronglyContinuousGroup (Lp ℂ 2 (volume : Measure ℝ)) where
  toFun t := (dilL2Iso t).toContinuousLinearMap.restrictScalars ℝ
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.id_apply,
      dilL2Iso_zero_apply]
  map_add' s t := by
    apply ContinuousLinearMap.ext
    intro u
    refine denseRange_schwartzToLp.induction ?_
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) u
    rintro _ ⟨f, rfl⟩
    simp only [ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.comp_apply,
      SchwartzMap.toLpCLM_apply, dilL2Iso_toLp, dilGroup_add, mul_apply_eq_comp]
  continuousAt_zero' u := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hmem : u ∈ closure (Set.range (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ))) :=
      denseRange_schwartzToLp.closure_range ▸ Set.mem_univ u
    obtain ⟨_, ⟨f, rfl⟩, hfdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
    have hcont : ContinuousAt (fun t : ℝ ↦ (dilGroup t f).toLp 2 (volume : Measure ℝ)) 0 :=
      (hasDerivAt_dilGroup_toLp f).continuousAt
    obtain ⟨δ, hδ, hδdist⟩ := Metric.continuousAt_iff.mp hcont (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    have h0 : (dilGroup 0 f).toLp 2 (volume : Measure ℝ) = f.toLp 2 (volume : Measure ℝ) := by
      rw [dilGroup_zero]; rfl
    have hft : dist ((dilGroup t f).toLp 2 (volume : Measure ℝ)) (f.toLp 2 (volume : Measure ℝ)) <
        ε / 3 := by
      simpa only [h0] using hδdist ht
    have hiso : dist (dilL2Iso t u) (dilL2Iso t (f.toLp 2 (volume : Measure ℝ))) =
        dist u (f.toLp 2 (volume : Measure ℝ)) :=
      (dilL2Iso t).isometry.dist_eq u _
    have htri := dist_triangle4 (dilL2Iso t u) (dilL2Iso t (f.toLp 2 (volume : Measure ℝ)))
      (f.toLp 2 (volume : Measure ℝ)) u
    simp only [ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, dilL2Iso_zero_apply]
    rw [dilL2Iso_toLp] at htri hiso
    have hfdist' : dist (f.toLp 2 (volume : Measure ℝ)) u < ε / 3 := by
      simpa only [dist_comm, SchwartzMap.toLpCLM_apply] using hfdist
    rw [dist_comm u (f.toLp 2 (volume : Measure ℝ))] at hiso
    linarith

theorem dilL2Group_apply (t : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    dilL2Group t u = dilL2Iso t u := by
  rw [dilL2Group]
  rfl

@[simp]
theorem dilL2Group_toLp (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    dilL2Group t (f.toLp 2 (volume : Measure ℝ)) =
      (dilGroup t f).toLp 2 (volume : Measure ℝ) := by
  rw [dilL2Group_apply, dilL2Iso_toLp]

/-- `dilL2Group` is a unitary strongly continuous group on `L²(ℝ; ℂ)`. -/
theorem dilL2Group_isUnitary : dilL2Group.IsUnitary :=
  TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t u v ↦ by
    change ⟪dilL2Iso t u, dilL2Iso t v⟫_ℂ = ⟪u, v⟫_ℂ
    exact (dilL2Iso t).inner_map_map u v

/-- Uniqueness of continuous extension: any bounded `ℝ`-linear operator on `L²(ℝ; ℂ)` agreeing
with `dilGroup t` on `𝓢(ℝ, ℂ)` equals `dilL2Group t`. -/
theorem dilL2Group_eq_of_eqOn_schwartz (t : ℝ)
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ))
    (hT : ∀ f : 𝓢(ℝ, ℂ),
      T (f.toLp 2 (volume : Measure ℝ)) = (dilGroup t f).toLp 2 (volume : Measure ℝ)) :
    T = dilL2Group t := by
  apply ContinuousLinearMap.ext
  intro u
  refine denseRange_schwartzToLp.induction ?_
    (isClosed_eq T.continuous (dilL2Group t).continuous) u
  rintro _ ⟨f, rfl⟩
  simp only [SchwartzMap.toLpCLM_apply, dilL2Group_toLp, hT f]

/-- Differentiability at `0` of the `dilL2Group` orbit of any Schwartz function. -/
theorem hasDerivAt_dilL2Group_toLp (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun t : ℝ ↦ dilL2Group t (f.toLp 2 (volume : Measure ℝ)))
      ((dilSchwartzGen f).toLp 2 (volume : Measure ℝ)) 0 := by
  simpa only [dilL2Group_toLp] using hasDerivAt_dilGroup_toLp f

theorem toLp_mem_dilL2Group_domain (f : 𝓢(ℝ, ℂ)) :
    f.toLp 2 (volume : Measure ℝ) ∈ dilL2Group.domain :=
  dilL2Group.mem_domain_of_hasDerivAt_zero (hasDerivAt_dilL2Group_toLp f)

theorem toLp_mem_complexGenerator_domain (f : 𝓢(ℝ, ℂ)) :
    f.toLp 2 (volume : Measure ℝ) ∈
      (dilL2Group.complexGenerator dilL2Group_isUnitary).domain := by
  rw [dilL2Group.complexGenerator_domain, dilL2Group.mem_complexDomain_iff]
  exact toLp_mem_dilL2Group_domain f

theorem toLp_mem_stoneGenerator_domain (f : 𝓢(ℝ, ℂ)) :
    f.toLp 2 (volume : Measure ℝ) ∈
      (dilL2Group.stoneGenerator dilL2Group_isUnitary).domain := by
  rw [dilL2Group.stoneGenerator_domain, dilL2Group.mem_complexDomain_iff]
  exact toLp_mem_dilL2Group_domain f

theorem dilL2Group_generator_toLp (f : 𝓢(ℝ, ℂ)) :
    dilL2Group.generator
        ⟨f.toLp 2 (volume : Measure ℝ), by
          rw [dilL2Group.generator_domain]; exact toLp_mem_dilL2Group_domain f⟩ =
      (dilSchwartzGen f).toLp 2 (volume : Measure ℝ) :=
  dilL2Group.generator_eq_of_hasDerivAt_zero (hasDerivAt_dilL2Group_toLp f)

theorem dilL2Group_complexGenerator_toLp (f : 𝓢(ℝ, ℂ)) :
    dilL2Group.complexGenerator dilL2Group_isUnitary
        ⟨f.toLp 2 (volume : Measure ℝ), toLp_mem_complexGenerator_domain f⟩ =
      (dilSchwartzGen f).toLp 2 (volume : Measure ℝ) := by
  rw [dilL2Group.complexGenerator_apply]
  exact dilL2Group_generator_toLp f

theorem dilL2Group_stoneGenerator_toLp (f : 𝓢(ℝ, ℂ)) :
    dilL2Group.stoneGenerator dilL2Group_isUnitary
        ⟨f.toLp 2 (volume : Measure ℝ), toLp_mem_stoneGenerator_domain f⟩ =
      (-Complex.I) • (dilSchwartzGen f).toLp 2 (volume : Measure ℝ) := by
  rw [dilL2Group.stoneGenerator_apply]
  congr 1
  exact dilL2Group_complexGenerator_toLp f

/-- Berry–Keating generator identity (`main.tex:1031-1033`): on Schwartz functions,
`((-1/2)(X P + P X) f).toLp 2 = i • dilL2Group.generator (f.toLp 2)`. -/
theorem berryKeatingSchwartzOp_toLp_eq_I_smul_generator (f : 𝓢(ℝ, ℂ)) :
    (berryKeatingSchwartzOp f).toLp 2 (volume : Measure ℝ) =
      Complex.I • dilL2Group.generator
        ⟨f.toLp 2 (volume : Measure ℝ), by
          rw [dilL2Group.generator_domain]; exact toLp_mem_dilL2Group_domain f⟩ := by
  rw [berryKeatingSchwartzOp_eq,
    ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume),
    map_smul, SchwartzMap.toLpCLM_apply, dilL2Group_generator_toLp]

/-- Berry–Keating Hamiltonian as `-stoneGenerator` of `dilL2Group` (`main.tex:1031-1033`). -/
theorem berryKeatingSchwartzOp_toLp_eq_neg_stoneGenerator (f : 𝓢(ℝ, ℂ)) :
    (berryKeatingSchwartzOp f).toLp 2 (volume : Measure ℝ) =
      -(dilL2Group.stoneGenerator dilL2Group_isUnitary
        ⟨f.toLp 2 (volume : Measure ℝ), toLp_mem_stoneGenerator_domain f⟩) := by
  rw [berryKeatingSchwartzOp_eq,
    ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume),
    map_smul, SchwartzMap.toLpCLM_apply, dilL2Group_stoneGenerator_toLp,
    neg_smul, neg_neg]

/-- The Stone generator of `dilL2Group` is self-adjoint in `L²(ℝ; ℂ)` (`main.tex:1031-1032`). -/
theorem isSelfAdjoint_stoneGenerator_dilL2Group :
    IsSelfAdjoint (dilL2Group.stoneGenerator dilL2Group_isUnitary) :=
  TauCeti.Semigroups.StronglyContinuousGroup.isSelfAdjoint_stoneGenerator
    dilL2Group dilL2Group_isUnitary

/-- The Berry–Keating operator `i • dilL2Group.complexGenerator` is self-adjoint in `L²(ℝ; ℂ)`. -/
theorem isSelfAdjoint_I_smul_complexGenerator_dilL2Group :
    IsSelfAdjoint (Complex.I • dilL2Group.complexGenerator dilL2Group_isUnitary) :=
  LinearPMap.isSelfAdjoint_smul_of_adjoint_eq_neg Complex.I_re Complex.I_ne_zero
    dilL2Group_isUnitary.complexGenerator_adjoint_eq_neg

end DilationDecompositionAndL2

end Papers.arxiv_2411_04247

