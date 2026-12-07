module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxing He, Bingzhe Hou, Tieru Wu, Yue Xin,
   "Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology Detects Digital
   Images", arXiv:2401.04332 (v3), https://arxiv.org/abs/2401.04332v3. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04332.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Plane Convolutional GENEOs and Radial Gaussian Filtrations

Continuous radial convolutional GENEO constructions on `ℝ²` from Jiaxing He, Bingzhe Hou, Tieru
Wu, and Yue Xin, *Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology Detects
Digital Images* (`arXiv:2401.04332v3`), with genuine-carrier counterexamples and sharp repairs,
formalized under standard Lean axioms.

## Main declarations

- `Plane`, `PlaneIsometry`, `planeIsometryToHomeomorph`, `planeIsometrySubgroup`,
  `bcfPlanePerceptionPair`, `compactSupportPlanePerceptionPair`, `compactToBCFGroupHom`: `ℝ²`,
  affine isometries `I`, and perception pairs `(C_b(ℝ², ℝ), I)` and `(C_c(ℝ², ℝ), I)`.
- `gaussian1D`, `compiledKernel1D`, `gaussianParamSet`, `radialGaussianKernel`,
  `radialCompiledKernel`, `integrable_radialGaussianKernel`, `integrable_radialCompiledKernel`:
  Gaussian and literal exponential radial kernels, parameter set `S`, and `L¹`-integrability.
- `exists_mem_gaussianParamSet_kernel_eq_zero`,
  `exists_compactSupport_not_hasCompactSupport_normalizedConv`: counterexamples for vanishing `L¹`
  norm in `S` and non-compact support of `F_p^i(φ)` on `C_c(ℝ², ℝ)`.
- `normalizedConv`, `normalizedConvBCF`, `radialConvLinearGENEO`,
  `radialConvCompactToBCFLinearGENEO`, `radialGaussianMultiGENEO`,
  `radialGaussianCompactMultiGENEO`, `radialGaussianCompactMultiDGENEO`,
  `radialGaussianCompactMixGENEO`: repaired radial `L¹`-convolutional `LinearGENEO`s and Gaussian
  `MultiGENEO`, `MultiDGENEO`, and `MixGENEO` operators on `ℝ²`.

## Source correspondence

- `sn-article_Mix.tex` (`arXiv:2401.04332v3`), Section 3.2
  ("Representation on Discrete Function Spaces", lines 473–486).

## Formalization Notes

Section 3.2 (`arXiv:2401.04332v3`, lines 475–486) has three statement discrepancies:
1. Line 476 omits the square on `t - \tau^i` in `g_{\tau^i}(t)` (and line 479 omits superscript
   `i` on `a_j^i`); both `gaussian1D` and `compiledKernel1D` are formalized and proved integrable.
2. Line 483 divides by `\|G_p^i\|_{L^1}` for `p_i \in S` without `\|G_p^i\|_{L^1} \neq 0`;
   `p = ((1, 1), (-1, 1)) \in S` gives `G_p^i = 0` (`exists_mem_gaussianParamSet_kernel_eq_zero`).
3. Lines 481–485 claim `F_p^i(\varphi) \in C_c(\mathbb{R}^2, \mathbb{R})` for `\varphi \in
   C_c(\mathbb{R}^2, \mathbb{R})`; for `\sigma = 1`, `p = ((1, 1)) \in S` and nonzero `\varphi \ge
   0`, `F_p^i(\varphi) > 0` on all of `ℝ²`
   (`exists_compactSupport_not_hasCompactSupport_normalizedConv`), repaired by codomain
   `(C_b(\mathbb{R}^2, \mathbb{R}), I)`.
-/

public section

namespace Papers.arxiv_2401_04332
open MeasureTheory

/-! ### Euclidean plane and isometry perception pairs -/

/-- The Euclidean plane `ℝ²`, modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)
/-- Coordinate formula `‖z‖ = √(z 0 ^ 2 + z 1 ^ 2)` on `Plane`. -/
lemma plane_norm_eq_sqrt (z : Plane) : ‖z‖ = √(z 0 ^ 2 + z 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
/-- The group of Euclidean affine isometries `ℝ² ≃ᵃⁱ[ℝ] ℝ²`. -/
abbrev PlaneIsometry : Type := Plane ≃ᵃⁱ[ℝ] Plane

/-- Canonical group homomorphism embedding `PlaneIsometry` into `Plane ≃ₜ Plane`. -/
noncomputable def planeIsometryToHomeomorph : PlaneIsometry →* (Plane ≃ₜ Plane) where
  toFun g := g.toIsometryEquiv.toHomeomorph
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
lemma planeIsometryToHomeomorph_def (g : PlaneIsometry) :
    planeIsometryToHomeomorph g = g.toIsometryEquiv.toHomeomorph := by rfl
@[simp, grind =] lemma planeIsometryToHomeomorph_apply (g : PlaneIsometry) (x : Plane) :
    planeIsometryToHomeomorph g x = g x := by rfl
@[simp, grind =] lemma planeIsometryToHomeomorph_symm_apply (g : PlaneIsometry) (x : Plane) :
    (planeIsometryToHomeomorph g).symm x = g.symm x := by rfl

/-- The subgroup `I ≤ Homeo(ℝ²)` of Euclidean plane isometries. -/
noncomputable def planeIsometrySubgroup : Subgroup (Plane ≃ₜ Plane) :=
  planeIsometryToHomeomorph.range
lemma planeIsometrySubgroup_def :
    planeIsometrySubgroup = planeIsometryToHomeomorph.range := by rfl
@[simp, grind =] lemma mem_planeIsometrySubgroup_iff {h : Plane ≃ₜ Plane} :
    h ∈ planeIsometrySubgroup ↔ ∃ g : PlaneIsometry, planeIsometryToHomeomorph g = h := by rfl

private noncomputable def mkPlanePerceptionPair (S : Submodule ℝ (BoundedFun Plane))
    (hS : ∀ (h : Plane ≃ₜ Plane), ∀ φ ∈ S, compHomeomorph h φ ∈ S) : LinearPerceptionPair Plane :=
  { submodule := S, group := planeIsometrySubgroup
    group_le_preserving g _ := by
      rw [mem_preservingHomeomorphSubgroup_iff, isPreservingHomeomorph_iff]
      exact fun φ hφ ↦ ⟨hS g φ hφ, hS g⁻¹ φ hφ⟩ }

/-- The linear perception pair `(C_b(ℝ², ℝ), I)` of bounded continuous functions on `Plane`. -/
noncomputable def bcfPlanePerceptionPair : LinearPerceptionPair Plane :=
  mkPlanePerceptionPair (LinearMap.range (boundedFunOfBCF Plane).toLinearMap) fun h _ hφ ↦ by
    rcases hφ with ⟨f, rfl⟩; exact ⟨f.compContinuous ⟨h, h.continuous⟩, by ext x; simp⟩
@[simp, grind =] lemma bcfPlanePerceptionPair_submodule :
    bcfPlanePerceptionPair.submodule = LinearMap.range (boundedFunOfBCF Plane).toLinearMap := by
  rfl
@[simp, grind =] lemma bcfPlanePerceptionPair_group :
    bcfPlanePerceptionPair.group = planeIsometrySubgroup := by rfl

/-- Linear perception pair `(C_c(ℝ², ℝ), I)` of compactly supported continuous maps on `ℝ²`. -/
noncomputable def compactSupportPlanePerceptionPair : LinearPerceptionPair Plane :=
  mkPlanePerceptionPair (LinearMap.range (boundedFunOfCompactSupport Plane)) fun h _ hφ ↦ by
    rcases hφ with ⟨f, rfl⟩
    refine ⟨⟨⟨fun x ↦ f (h x), f.continuous.comp h.continuous⟩,
      HasCompactSupport.intro (f.hasCompactSupport.image h.symm.continuous) fun x hx ↦
        not_not.mp fun hfx ↦ hx ⟨h x, subset_tsupport f hfx, by simp⟩⟩, by ext x; simp⟩
@[simp, grind =] lemma compactSupportPlanePerceptionPair_submodule :
    compactSupportPlanePerceptionPair.submodule =
      LinearMap.range (boundedFunOfCompactSupport Plane) := by rfl
@[simp, grind =] lemma compactSupportPlanePerceptionPair_group :
    compactSupportPlanePerceptionPair.group = planeIsometrySubgroup := by rfl

/-- Identity group homomorphism `I →* I` from `(C_c(ℝ², ℝ), I)` to `(C_b(ℝ², ℝ), I)`. -/
noncomputable def compactToBCFGroupHom :
    compactSupportPlanePerceptionPair.group →* bcfPlanePerceptionPair.group :=
  MonoidHom.id planeIsometrySubgroup
@[simp, grind =] lemma compactToBCFGroupHom_coe (g : compactSupportPlanePerceptionPair.group) :
    (compactToBCFGroupHom g : Plane ≃ₜ Plane) = (g : Plane ≃ₜ Plane) := by rfl

/-! ### One-dimensional kernels, parameter set `S`, and radial 2D kernels -/

/-- One-dimensional Gaussian kernel `t ↦ exp(-(t - τ)^2 / (2 * σ^2))`. -/
noncomputable def gaussian1D (σ τ t : ℝ) : ℝ := Real.exp (-(t - τ) ^ 2 / (2 * σ ^ 2))
lemma gaussian1D_def (σ τ t : ℝ) :
    gaussian1D σ τ t = Real.exp (-(t - τ) ^ 2 / (2 * σ ^ 2)) := by rfl
private lemma gaussian1D_pos (σ τ t : ℝ) : 0 < gaussian1D σ τ t := Real.exp_pos _

/-- Literal exponential kernel `t ↦ exp(-(t - τ) / (2 * σ^2))` from the source display formula. -/
noncomputable def compiledKernel1D (σ τ t : ℝ) : ℝ := Real.exp (-(t - τ) / (2 * σ ^ 2))
lemma compiledKernel1D_def (σ τ t : ℝ) :
    compiledKernel1D σ τ t = Real.exp (-(t - τ) / (2 * σ ^ 2)) := by rfl
private lemma compiledKernel1D_pos (σ τ t : ℝ) : 0 < compiledKernel1D σ τ t := Real.exp_pos _

/-- Balanced-norm parameter set `S = {p : Fin k → ℝ × ℝ | ∑ j, (p j).1^2 = ∑ j, (p j).2^2}`. -/
def gaussianParamSet (k : ℕ) : Set (Fin k → ℝ × ℝ) := {p | ∑ j, (p j).1 ^ 2 = ∑ j, (p j).2 ^ 2}
lemma gaussianParamSet_def (k : ℕ) :
    gaussianParamSet k = {p | ∑ j, (p j).1 ^ 2 = ∑ j, (p j).2 ^ 2} := by rfl
@[simp, grind =] lemma mem_gaussianParamSet_iff {k : ℕ} {p : Fin k → ℝ × ℝ} :
    p ∈ gaussianParamSet k ↔ ∑ j, (p j).1 ^ 2 = ∑ j, (p j).2 ^ 2 := by rfl

/-- Radial 2D Gaussian superposition kernel `z ↦ ∑ j, a_j * gaussian1D σ τ_j ‖z‖` on `Plane`. -/
noncomputable def radialGaussianKernel (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) (z : Plane) : ℝ :=
  ∑ j : Fin k, (p j).1 * gaussian1D σ (p j).2 ‖z‖
lemma radialGaussianKernel_def (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) :
    radialGaussianKernel σ p = fun z ↦ ∑ j : Fin k, (p j).1 * gaussian1D σ (p j).2 ‖z‖ := by rfl
@[simp, grind =] lemma radialGaussianKernel_apply (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ)
    (z : Plane) :
    radialGaussianKernel σ p z = ∑ j : Fin k, (p j).1 * gaussian1D σ (p j).2 ‖z‖ := by rfl
/-- Radial invariance of `radialGaussianKernel`. -/
theorem radialGaussianKernel_radial (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) {x y : Plane}
    (hxy : ‖x‖ = ‖y‖) : radialGaussianKernel σ p x = radialGaussianKernel σ p y := by simp [hxy]

/-- Radial 2D superposition kernel `z ↦ ∑ j, a_j * compiledKernel1D σ τ_j ‖z‖` on `Plane`. -/
noncomputable def radialCompiledKernel (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) (z : Plane) : ℝ :=
  ∑ j : Fin k, (p j).1 * compiledKernel1D σ (p j).2 ‖z‖
lemma radialCompiledKernel_def (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) :
    radialCompiledKernel σ p = fun z ↦ ∑ j : Fin k, (p j).1 * compiledKernel1D σ (p j).2 ‖z‖ := by
  rfl
@[simp, grind =] lemma radialCompiledKernel_apply (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ)
    (z : Plane) :
    radialCompiledKernel σ p z = ∑ j : Fin k, (p j).1 * compiledKernel1D σ (p j).2 ‖z‖ := by rfl
/-- Radial invariance of `radialCompiledKernel`. -/
theorem radialCompiledKernel_radial (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) {x y : Plane}
    (hxy : ‖x‖ = ‖y‖) : radialCompiledKernel σ p x = radialCompiledKernel σ p y := by simp [hxy]

private lemma continuous_radialGaussianKernel (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) :
    Continuous (radialGaussianKernel σ p) := by
  rw [radialGaussianKernel_def]; simp only [gaussian1D_def]; fun_prop
private lemma continuous_radialCompiledKernel (σ : ℝ) {k : ℕ} (p : Fin k → ℝ × ℝ) :
    Continuous (radialCompiledKernel σ p) := by
  rw [radialCompiledKernel_def]; simp only [compiledKernel1D_def]; fun_prop
private lemma integrable_sum_univ {k : ℕ} {f : Fin k → Plane → ℝ}
    (hf : ∀ j, Integrable (f j) volume) : Integrable (fun z ↦ ∑ j : Fin k, f j z) volume :=
  (Finset.sum_induction f (fun g ↦ Integrable g volume) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    (integrable_zero _ _ _) (s := Finset.univ) fun j _ ↦ hf j).congr
    (Filter.Eventually.of_forall fun z ↦ Finset.sum_apply z Finset.univ f)

/-- Every radial Gaussian superposition kernel `radialGaussianKernel σ p` is `L¹`-integrable on
`Plane` when `0 < σ`. -/
theorem integrable_radialGaussianKernel {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (p : Fin k → ℝ × ℝ) :
    Integrable (radialGaussianKernel σ p) volume := by
  refine integrable_sum_univ fun j ↦ Integrable.const_mul ?_ _
  have ha : 0 < 1 / (2 * σ ^ 2) := by positivity
  refine ((TauCeti.integrable_exp_neg_mul_norm volume ha).const_mul
    (Real.exp (((p j).2 + 1 / 4) / (2 * σ ^ 2)))).mono'
      (by simp only [gaussian1D_def]; fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (gaussian1D_pos σ (p j).2 ‖z‖).le, gaussian1D_def, ← Real.exp_add]
  have hdiv : -(‖z‖ - (p j).2) ^ 2 / (2 * σ ^ 2) ≤ ((p j).2 + 1 / 4 - ‖z‖) / (2 * σ ^ 2) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖z‖ - (p j).2 - 1 / 2)]) (by positivity)
  exact Real.exp_le_exp.mpr (hdiv.trans_eq (by ring))

/-- Every radial kernel `radialCompiledKernel σ p` is `L¹`-integrable on `Plane` when `0 < σ`. -/
theorem integrable_radialCompiledKernel {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (p : Fin k → ℝ × ℝ) :
    Integrable (radialCompiledKernel σ p) volume := by
  refine integrable_sum_univ fun j ↦ Integrable.const_mul ?_ _
  have ha : 0 < 1 / (2 * σ ^ 2) := by positivity
  refine ((TauCeti.integrable_exp_neg_mul_norm volume ha).const_mul
    (Real.exp ((p j).2 / (2 * σ ^ 2)))).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [compiledKernel1D_def, ← Real.exp_add]; congr 1; ring

private lemma integral_pos_of_continuous_nonneg_pos {f : Plane → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) {x₀ : Plane} (hx₀ : 0 < f x₀) :
    0 < ∫ x : Plane, f x :=
  (MeasureTheory.integral_pos_iff_support_of_nonneg hf_nonneg hf_int).mpr
    (hf_cont.isOpen_support.measure_pos volume ⟨x₀, hx₀.ne'⟩)

/-- Strict positivity of `∫ z, |radialGaussianKernel σ p z|` when `0 < σ`, `0 < k`, and all
weights `(p j).1` are positive. -/
theorem integral_abs_radialGaussianKernel_pos_of_pos_weights {σ : ℝ} (hσ : 0 < σ) {k : ℕ}
    (hk : 0 < k) {p : Fin k → ℝ × ℝ} (ha : ∀ j : Fin k, 0 < (p j).1) :
    0 < ∫ z : Plane, |radialGaussianKernel σ p z| :=
  integral_pos_of_continuous_nonneg_pos (continuous_radialGaussianKernel σ p).abs
    (fun _ ↦ abs_nonneg _) (integrable_radialGaussianKernel hσ p).abs
    ((Finset.sum_pos (fun j _ ↦ mul_pos (ha j) (gaussian1D_pos σ (p j).2 ‖(0 : Plane)‖))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩).trans_le (le_abs_self _))

/-- For `k = 1`, any `(p 0).1 ≠ 0` and `0 < σ` yield `∫ z, |radialGaussianKernel σ p z| ≠ 0`. -/
theorem integral_abs_radialGaussianKernel_ne_zero_of_single {σ : ℝ} (hσ : 0 < σ)
    {p : Fin 1 → ℝ × ℝ} (ha : (p 0).1 ≠ 0) :
    (∫ z : Plane, |radialGaussianKernel σ p z|) ≠ 0 := by
  refine (integral_pos_of_continuous_nonneg_pos (continuous_radialGaussianKernel σ p).abs
    (fun _ ↦ abs_nonneg _) (integrable_radialGaussianKernel hσ p).abs (x₀ := 0) ?_).ne'
  rw [radialGaussianKernel_apply, Fin.sum_univ_one, abs_mul]
  exact mul_pos (abs_pos.mpr ha) (abs_pos.mpr (gaussian1D_pos σ (p 0).2 ‖(0 : Plane)‖).ne')

/-! ### Normalized convolution and compiling errata counterexamples -/

/-- `L¹`-normalized convolution `(φ * (K / ∫ |K|))(x) = ∫ y, φ(y) * (K(x - y) / ∫ z, |K(z)|)` on
`Plane`. -/
noncomputable def normalizedConv (K : Plane → ℝ) (φ : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y : Plane, φ y * (K (x - y) / ∫ z : Plane, |K z|)
lemma normalizedConv_def (K : Plane → ℝ) (φ : Plane → ℝ) :
    normalizedConv K φ = fun x ↦ ∫ y : Plane, φ y * (K (x - y) / ∫ z : Plane, |K z|) := by rfl
@[simp, grind =] lemma normalizedConv_apply (K : Plane → ℝ) (φ : Plane → ℝ) (x : Plane) :
    normalizedConv K φ x = ∫ y : Plane, φ y * (K (x - y) / ∫ z : Plane, |K z|) := by rfl

/-- Counterexample in `gaussianParamSet 2` where both `radialGaussianKernel` and
`radialCompiledKernel` vanish identically on `Plane`. -/
theorem exists_mem_gaussianParamSet_kernel_eq_zero (σ : ℝ) :
    ∃ p ∈ gaussianParamSet 2, radialGaussianKernel σ p = 0 ∧ radialCompiledKernel σ p = 0 ∧
      (∫ z : Plane, |radialGaussianKernel σ p z|) = 0 ∧
      (∫ z : Plane, |radialCompiledKernel σ p z|) = 0 := by
  let p : Fin 2 → ℝ × ℝ := ![(1, 1), (-1, 1)]
  have hG : radialGaussianKernel σ p = 0 := by ext z; simp [Fin.sum_univ_two, p]
  have hC : radialCompiledKernel σ p = 0 := by ext z; simp [Fin.sum_univ_two, p]
  exact ⟨p, by rw [mem_gaussianParamSet_iff, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [p],
    hG, hC, by rw [hG]; simp, by rw [hC]; simp⟩

private noncomputable def tentBump : CompactlySupportedContinuousMap Plane ℝ where
  toFun z := max 0 (1 - ‖z‖)
  continuous_toFun := continuous_const.max (continuous_const.sub continuous_norm)
  hasCompactSupport' := HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 1) fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact max_eq_left (by linarith)
private lemma not_hasCompactSupport_of_forall_pos {f : Plane → ℝ} (hf : ∀ x : Plane, 0 < f x) :
    ¬ HasCompactSupport f := fun hcomp ↦ not_compactSpace_iff.mpr inferInstance ⟨by
  simpa only [HasCompactSupport, tsupport,
    Set.eq_univ_of_forall (s := Function.support f) fun x ↦ (hf x).ne', closure_univ] using hcomp⟩
private lemma normalizedConv_tentBump_pos {K : Plane → ℝ} (hK_cont : Continuous K)
    (hK_int : Integrable K volume) (hK_pos : ∀ z : Plane, 0 < K z) :
    (0 < ∫ z : Plane, |K z|) ∧ ∀ x : Plane, 0 < normalizedConv K tentBump x := by
  have hL1 : 0 < ∫ z : Plane, |K z| := integral_pos_of_continuous_nonneg_pos hK_cont.abs
    (fun _ ↦ abs_nonneg _) hK_int.abs (abs_pos.mpr (hK_pos 0).ne')
  refine ⟨hL1, fun x ↦ ?_⟩
  have hg : Continuous (fun y : Plane ↦ tentBump y * (K (x - y) / ∫ z : Plane, |K z|)) :=
    tentBump.continuous.mul ((hK_cont.comp (continuous_const.sub continuous_id)).div_const _)
  have ht0 : tentBump 0 = 1 := by change max (0 : ℝ) (1 - ‖(0 : Plane)‖) = 1; norm_num
  exact integral_pos_of_continuous_nonneg_pos hg
    (fun y ↦ mul_nonneg (le_max_left 0 (1 - ‖y‖)) (div_nonneg (hK_pos (x - y)).le hL1.le))
    (hg.integrable_of_hasCompactSupport
      (tentBump.hasCompactSupport.mono fun _ hy ↦ left_ne_zero_of_mul hy))
    (x₀ := 0) (by rw [ht0, one_mul]; exact div_pos (hK_pos (x - 0)) hL1)

/-- Counterexample for `σ = 1`, `p = ![(1, 1)] ∈ gaussianParamSet 1`, and nonzero `φ ≥ 0` in
`C_c(ℝ², ℝ)`: both kernels have positive `L¹` norm yet `normalizedConv _ φ > 0` everywhere, so
neither convolution has compact support. -/
theorem exists_compactSupport_not_hasCompactSupport_normalizedConv :
    ∃ (p : Fin 1 → ℝ × ℝ) (φ : CompactlySupportedContinuousMap Plane ℝ),
      p ∈ gaussianParamSet 1 ∧ φ ≠ 0 ∧ (∀ x, 0 ≤ φ x) ∧
      0 < (∫ z : Plane, |radialGaussianKernel 1 p z|) ∧
      0 < (∫ z : Plane, |radialCompiledKernel 1 p z|) ∧
      (∀ x : Plane, 0 < normalizedConv (radialGaussianKernel 1 p) φ x) ∧
      (∀ x : Plane, 0 < normalizedConv (radialCompiledKernel 1 p) φ x) ∧
      ¬ HasCompactSupport (normalizedConv (radialGaussianKernel 1 p) φ) ∧
      ¬ HasCompactSupport (normalizedConv (radialCompiledKernel 1 p) φ) := by
  let p : Fin 1 → ℝ × ℝ := ![(1, 1)]
  have hφ_ne : tentBump ≠ 0 := fun h0 ↦ by
    have hval : tentBump 0 = 0 := by simp [h0]
    change max (0 : ℝ) (1 - ‖(0 : Plane)‖) = 0 at hval; norm_num at hval
  obtain ⟨hG_L1, hG⟩ := normalizedConv_tentBump_pos (continuous_radialGaussianKernel 1 p)
    (integrable_radialGaussianKernel zero_lt_one p) fun z ↦ by
      simpa [Fin.sum_univ_one, p] using gaussian1D_pos 1 1 ‖z‖
  obtain ⟨hC_L1, hC⟩ := normalizedConv_tentBump_pos (continuous_radialCompiledKernel 1 p)
    (integrable_radialCompiledKernel zero_lt_one p) fun z ↦ by
      simpa [Fin.sum_univ_one, p] using compiledKernel1D_pos 1 1 ‖z‖
  exact ⟨p, tentBump, by rw [mem_gaussianParamSet_iff, Fin.sum_univ_one, Fin.sum_univ_one]; rfl,
    hφ_ne, fun x ↦ le_max_left 0 (1 - ‖x‖), hG_L1, hC_L1, hG, hC,
    not_hasCompactSupport_of_forall_pos hG, not_hasCompactSupport_of_forall_pos hC⟩

/-! ### Repaired radial convolutional `LinearGENEO`s on `Plane` -/

private lemma integrable_shift_kernel {K : Plane → ℝ} (hInt : Integrable K volume) (x : Plane) :
    Integrable (fun y : Plane ↦ K (x - y)) volume :=
  (AffineIsometryEquiv.measurePreserving
    (AffineIsometryEquiv.constVSub ℝ x)).integrable_comp_of_integrable hInt
private lemma bcf_abs_le_norm (φ : BoundedContinuousFunction Plane ℝ) (x : Plane) :
    |φ x| ≤ ‖φ‖ := by
  simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm φ x
private lemma integrable_bcf_mul_shift {K : Plane → ℝ} (hInt : Integrable K volume)
    (φ : BoundedContinuousFunction Plane ℝ) (x : Plane) :
    Integrable (fun y : Plane ↦ φ y * (K (x - y) / ∫ z : Plane, |K z|)) volume := by
  have hK := (integrable_shift_kernel hInt x).div_const (∫ z : Plane, |K z|)
  refine (hK.norm.const_mul ‖φ‖).mono' (φ.continuous.aestronglyMeasurable.mul
    hK.aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (bcf_abs_le_norm φ y) (norm_nonneg _)
private lemma continuous_normalizedConv_bcf {K : Plane → ℝ} (hInt : Integrable K volume)
    (φ : BoundedContinuousFunction Plane ℝ) : Continuous (normalizedConv K φ) := by
  have hbdd : BddAbove (Set.range fun x : Plane ↦ ‖φ x‖) :=
    ⟨‖φ‖, by rintro _ ⟨x, rfl⟩; exact BoundedContinuousFunction.norm_coe_le_norm φ x⟩
  exact hbdd.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
    φ.continuous (hInt.div_const _)
private lemma abs_normalizedConv_bcf_le_mul_div {K : Plane → ℝ} (hInt : Integrable K volume)
    (φ : BoundedContinuousFunction Plane ℝ) (x : Plane) :
    |normalizedConv K φ x| ≤ ‖φ‖ * ((∫ z : Plane, |K z|) / abs (∫ z : Plane, |K z|)) := by
  let L1 : ℝ := ∫ z : Plane, |K z|
  calc
    |normalizedConv K φ x| = ‖∫ y : Plane, φ y * (K (x - y) / L1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : Plane, ‖φ y * (K (x - y) / L1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Plane, ‖φ‖ * (|K (x - y)| / |L1|) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((integrable_shift_kernel hInt x).abs.div_const |L1|).const_mul ‖φ‖)
          (Filter.Eventually.of_forall fun y ↦ by
            dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
            exact mul_le_mul_of_nonneg_right (bcf_abs_le_norm φ y) (by positivity))
    _ = ‖φ‖ * ((∫ y : Plane, |K (x - y)|) / |L1|) := by rw [integral_const_mul, integral_div]
    _ = ‖φ‖ * (L1 / |L1|) := by rw [integral_sub_left_eq_self (fun z : Plane ↦ |K z|) volume x]

/-- Equivariance `normalizedConv K (φ ∘ g) x = normalizedConv K φ (g x)` for radial `K`. -/
theorem normalizedConv_comp_planeIsometry (K : Plane → ℝ)
    (hRad : ∀ x y : Plane, ‖x‖ = ‖y‖ → K x = K y) (g : PlaneIsometry) (φ : Plane → ℝ)
    (x : Plane) : normalizedConv K (fun y ↦ φ (g y)) x = normalizedConv K φ (g x) := by
  rw [normalizedConv_apply, normalizedConv_apply,
    ← (AffineIsometryEquiv.measurePreserving g.symm).integral_comp
      g.symm.toIsometryEquiv.toHomeomorph.isClosedEmbedding.measurableEmbedding]
  congr 1; ext u; rw [g.apply_symm_apply, hRad _ _]
  rw [← dist_eq_norm, ← g.dist_map x (g.symm u), g.apply_symm_apply, dist_eq_norm]
section NormalizedConvBCF
variable (K : Plane → ℝ) (hInt : Integrable K volume)
/-- `L¹`-normalized convolution as an `ℝ`-linear map on `BoundedContinuousFunction Plane ℝ`. -/
noncomputable def normalizedConvBCF :
    BoundedContinuousFunction Plane ℝ →ₗ[ℝ] BoundedContinuousFunction Plane ℝ where
  toFun φ := BoundedContinuousFunction.ofNormedAddCommGroup (normalizedConv K φ)
    (continuous_normalizedConv_bcf hInt φ)
    (‖φ‖ * ((∫ z : Plane, |K z|) / abs (∫ z : Plane, |K z|))) fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_normalizedConv_bcf_le_mul_div hInt φ x
  map_add' φ₁ φ₂ := by
    ext x; simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_apply,
      normalizedConv_apply, add_mul]
    exact integral_add (integrable_bcf_mul_shift hInt φ₁ x) (integrable_bcf_mul_shift hInt φ₂ x)
  map_smul' c φ := by
    ext x; simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply, smul_eq_mul,
      RingHom.id_apply, normalizedConv_apply, mul_assoc]; exact integral_const_mul c _
@[simp, grind =] lemma normalizedConvBCF_apply (φ : BoundedContinuousFunction Plane ℝ)
    (x : Plane) :
    normalizedConvBCF K hInt φ x = normalizedConv K φ x := by simp [normalizedConvBCF]

/-- Operator-norm bound `‖normalizedConvBCF K hInt φ‖ ≤ ‖φ‖` when `∫ z, |K z| ≠ 0`. -/
theorem norm_normalizedConvBCF_le (hL1 : (∫ z : Plane, |K z|) ≠ 0)
    (φ : BoundedContinuousFunction Plane ℝ) : ‖normalizedConvBCF K hInt φ‖ ≤ ‖φ‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg φ)).mpr fun x ↦ by
    rw [Real.norm_eq_abs, normalizedConvBCF_apply]
    exact (abs_normalizedConv_bcf_le_mul_div hInt φ x).trans_eq <| by
      rw [abs_of_pos (lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) hL1.symm),
        div_self hL1, mul_one]

/-- Non-expansiveness of `normalizedConvBCF K hInt` when `∫ z, |K z| ≠ 0`. -/
theorem dist_normalizedConvBCF_le (hL1 : (∫ z : Plane, |K z|) ≠ 0)
    (φ₁ φ₂ : BoundedContinuousFunction Plane ℝ) :
    dist (normalizedConvBCF K hInt φ₁) (normalizedConvBCF K hInt φ₂) ≤ dist φ₁ φ₂ := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_normalizedConvBCF_le K hInt hL1 (φ₁ - φ₂)
end NormalizedConvBCF

section RadialConvBuilder
variable (P : LinearPerceptionPair Plane) (T : P.group →* bcfPlanePerceptionPair.group)
  (hcont : ∀ φ ∈ P.submodule, Continuous (φ : Plane → ℝ))
  (hgrp : ∀ g : P.group, (T g : Plane ≃ₜ Plane) = (g : Plane ≃ₜ Plane) ∧
    ∃ iso : PlaneIsometry, planeIsometryToHomeomorph iso = (g : Plane ≃ₜ Plane))
  (K : Plane → ℝ) (hInt : Integrable K volume)
  (hRad : ∀ x y : Plane, ‖x‖ = ‖y‖ → K x = K y) (hL1 : (∫ z : Plane, |K z|) ≠ 0)

private noncomputable def bcfOfSubmodule :
    P.submodule →ₗ[ℝ] BoundedContinuousFunction Plane ℝ where
  toFun φ := BoundedContinuousFunction.ofNormedAddCommGroup φ.1 (hcont φ.1 φ.2) ‖φ.1‖ fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_apply_le_norm φ.1 x
  map_add' _ _ := by ext x; simp [BoundedContinuousFunction.coe_ofNormedAddCommGroup]; rfl
  map_smul' _ _ := by ext x; simp [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
@[simp] private lemma bcfOfSubmodule_coe (φ : P.submodule) :
    (bcfOfSubmodule P hcont φ : Plane → ℝ) = φ.1 := by ext x; simp [bcfOfSubmodule]

private noncomputable def mkRadialConvLinearGENEO : LinearGENEO P bcfPlanePerceptionPair T where
  toLinearMap := ((boundedFunOfBCF Plane).toLinearMap.rangeRestrict).comp
    ((normalizedConvBCF K hInt).comp (bcfOfSubmodule P hcont))
  equivariant' := by
    rw [isGroupEquivariant_iff]; intro φ g; obtain ⟨hTg, iso, hiso⟩ := hgrp g; ext x
    change boundedFunOfBCF Plane (normalizedConvBCF K hInt
        (bcfOfSubmodule P hcont ⟨(P.toPerceptionPair.act φ g).1, _⟩)) x =
      (bcfPlanePerceptionPair.toPerceptionPair.act ⟨boundedFunOfBCF Plane
        (normalizedConvBCF K hInt (bcfOfSubmodule P hcont ⟨φ.1, φ.2⟩)), _⟩ (T g) :
          BoundedFun Plane) x
    rw [PerceptionPair.act_apply]
    simp only [boundedFunOfBCF_apply, normalizedConvBCF_apply, bcfOfSubmodule_coe,
      hTg, ← hiso, planeIsometryToHomeomorph_apply]
    have hact : ((P.toPerceptionPair.act φ g : BoundedFun Plane) : Plane → ℝ) =
        fun y ↦ φ.1 (iso y) := by
      ext y; rw [PerceptionPair.act_apply, ← hiso, planeIsometryToHomeomorph_apply]
    rw [hact]; exact normalizedConv_comp_planeIsometry K hRad iso φ.1 x
  norm_le' φ := by
    change ‖boundedFunOfBCF Plane (normalizedConvBCF K hInt (bcfOfSubmodule P hcont φ))‖ ≤ ‖φ.1‖
    rw [(boundedFunOfBCF Plane).norm_map]
    refine (norm_normalizedConvBCF_le K hInt hL1 _).trans
      ((BoundedContinuousFunction.norm_le (norm_nonneg φ.1)).mpr fun x ↦ ?_)
    simp only [bcfOfSubmodule_coe, Real.norm_eq_abs]; exact abs_apply_le_norm φ.1 x

private lemma mkRadialConvLinearGENEO_apply (φ : P.toPerceptionPair) (x : Plane) :
    (((mkRadialConvLinearGENEO P T hcont hgrp K hInt hRad hL1).toGENEO φ : BoundedFun Plane) x) =
      normalizedConv K (φ : BoundedFun Plane) x := by
  rw [congrArg (· x) (LinearGENEO.coe_toGENEO_apply _ φ)]
  change boundedFunOfBCF Plane (normalizedConvBCF K hInt (bcfOfSubmodule P hcont _)) x = _; simp
end RadialConvBuilder

section RadialConvPublic
variable (K : Plane → ℝ) (hInt : Integrable K volume)
  (hRad : ∀ x y : Plane, ‖x‖ = ‖y‖ → K x = K y) (hL1 : (∫ z : Plane, |K z|) ≠ 0)

/-- Any radial integrable kernel `K : Plane → ℝ` with `∫ z, |K z| ≠ 0` induces a `LinearGENEO` on
`(C_b(ℝ², ℝ), I)`. -/
noncomputable def radialConvLinearGENEO :
    LinearGENEO bcfPlanePerceptionPair bcfPlanePerceptionPair
      (MonoidHom.id bcfPlanePerceptionPair.group) :=
  mkRadialConvLinearGENEO bcfPlanePerceptionPair (MonoidHom.id _)
    (fun _ ⟨f, hf⟩ ↦ by
      have hfun : (⇑(boundedFunOfBCF Plane f) : Plane → ℝ) = f := funext (boundedFunOfBCF_apply f)
      simpa only [← hf, LinearMap.coe_mk, AddHom.coe_mk] using hfun ▸ f.continuous)
    (fun g ↦ ⟨rfl, g.2⟩) K hInt hRad hL1
@[grind =] lemma radialConvLinearGENEO_apply
    (φ : bcfPlanePerceptionPair.toPerceptionPair) (x : Plane) :
    (((radialConvLinearGENEO K hInt hRad hL1).toGENEO φ : BoundedFun Plane) x) =
      normalizedConv K (φ : BoundedFun Plane) x :=
  mkRadialConvLinearGENEO_apply _ _ _ _ K hInt hRad hL1 φ x

/-- Sharp repair of the continuous convolutional operator on `C_c(ℝ², ℝ)`: any radial integrable
kernel `K : Plane → ℝ` with `∫ z, |K z| ≠ 0` induces a `LinearGENEO` from `(C_c(ℝ², ℝ), I)` to
`(C_b(ℝ², ℝ), I)` associated with `compactToBCFGroupHom`. -/
noncomputable def radialConvCompactToBCFLinearGENEO :
    LinearGENEO compactSupportPlanePerceptionPair bcfPlanePerceptionPair compactToBCFGroupHom :=
  mkRadialConvLinearGENEO compactSupportPlanePerceptionPair compactToBCFGroupHom
    (fun _ ⟨f, hf⟩ ↦ by
      have hfun : (⇑(boundedFunOfCompactSupport Plane f) : Plane → ℝ) = f :=
        funext (boundedFunOfCompactSupport_apply f)
      simpa only [← hf] using hfun ▸ f.continuous)
    (fun g ↦ ⟨rfl, g.2⟩) K hInt hRad hL1
@[grind =] lemma radialConvCompactToBCFLinearGENEO_apply
    (φ : compactSupportPlanePerceptionPair.toPerceptionPair) (x : Plane) :
    (((radialConvCompactToBCFLinearGENEO K hInt hRad hL1).toGENEO φ : BoundedFun Plane) x) =
      normalizedConv K (φ : BoundedFun Plane) x :=
  mkRadialConvLinearGENEO_apply _ _ _ _ K hInt hRad hL1 φ x
end RadialConvPublic

/-! ### Radial Gaussian `GENEO`, `MultiGENEO`, `MultiDGENEO`, and `MixGENEO` on `Plane` -/

section RadialGaussianSingle
variable {n k : ℕ} (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i) (p : Fin n → Fin k → ℝ × ℝ)
  (hL1 : ∀ i, (∫ z : Plane, |radialGaussianKernel (σ i) (p i) z|) ≠ 0)

/-- `n`-parameter radial Gaussian `MultiGENEO` on `(C_b(ℝ², ℝ), I)`. -/
noncomputable def radialGaussianMultiGENEO :
    MultiGENEO n bcfPlanePerceptionPair.toPerceptionPair bcfPlanePerceptionPair.toPerceptionPair
      (MonoidHom.id bcfPlanePerceptionPair.group) := fun i ↦
  (radialConvLinearGENEO (radialGaussianKernel (σ i) (p i))
    (integrable_radialGaussianKernel (hσ i) (p i))
    (fun _ _ hxy ↦ radialGaussianKernel_radial (σ i) (p i) hxy) (hL1 i)).toGENEO
@[grind =] lemma radialGaussianMultiGENEO_eval_apply
    (φ : bcfPlanePerceptionPair.toPerceptionPair) (x : Plane) (i : Fin n) :
    (radialGaussianMultiGENEO σ hσ p hL1).eval φ x i =
      normalizedConv (radialGaussianKernel (σ i) (p i)) (φ : BoundedFun Plane) x := by
  simpa [MultiGENEO.eval_apply, radialGaussianMultiGENEO] using
    radialConvLinearGENEO_apply (radialGaussianKernel (σ i) (p i))
      (integrable_radialGaussianKernel (hσ i) (p i))
      (fun _ _ hxy ↦ radialGaussianKernel_radial (σ i) (p i) hxy) (hL1 i) φ x

/-- `n`-parameter radial Gaussian `MultiGENEO` from `(C_c(ℝ², ℝ), I)` to `(C_b(ℝ², ℝ), I)`. -/
noncomputable def radialGaussianCompactMultiGENEO :
    MultiGENEO n compactSupportPlanePerceptionPair.toPerceptionPair
      bcfPlanePerceptionPair.toPerceptionPair compactToBCFGroupHom := fun i ↦
  (radialConvCompactToBCFLinearGENEO (radialGaussianKernel (σ i) (p i))
    (integrable_radialGaussianKernel (hσ i) (p i))
    (fun _ _ hxy ↦ radialGaussianKernel_radial (σ i) (p i) hxy) (hL1 i)).toGENEO
@[grind =] lemma radialGaussianCompactMultiGENEO_eval_apply
    (φ : compactSupportPlanePerceptionPair.toPerceptionPair) (x : Plane) (i : Fin n) :
    (radialGaussianCompactMultiGENEO σ hσ p hL1).eval φ x i =
      normalizedConv (radialGaussianKernel (σ i) (p i)) (φ : BoundedFun Plane) x := by
  simpa [MultiGENEO.eval_apply, radialGaussianCompactMultiGENEO] using
    radialConvCompactToBCFLinearGENEO_apply (radialGaussianKernel (σ i) (p i))
      (integrable_radialGaussianKernel (hσ i) (p i))
      (fun _ _ hxy ↦ radialGaussianKernel_radial (σ i) (p i) hxy) (hL1 i) φ x
end RadialGaussianSingle

section RadialGaussianMix
variable {n k₁ k₂ : ℕ} (σ₁ σ₂ : Fin n → ℝ) (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i)
  (p₁ : Fin n → Fin k₁ → ℝ × ℝ) (p₂ : Fin n → Fin k₂ → ℝ × ℝ)
  (hL1₁ : ∀ i, (∫ z : Plane, |radialGaussianKernel (σ₁ i) (p₁ i) z|) ≠ 0)
  (hL1₂ : ∀ i, (∫ z : Plane, |radialGaussianKernel (σ₂ i) (p₂ i) z|) ≠ 0)

/-- `n`-parameter radial Gaussian `MultiDGENEO` from `(C_c(ℝ², ℝ), I)` to `(C_b(ℝ², ℝ), I)`. -/
noncomputable def radialGaussianCompactMultiDGENEO :
    MultiDGENEO n compactSupportPlanePerceptionPair.toPerceptionPair
      bcfPlanePerceptionPair.toPerceptionPair compactToBCFGroupHom := fun i ↦
  ⟨radialGaussianCompactMultiGENEO σ₁ hσ₁ p₁ hL1₁ i,
    radialGaussianCompactMultiGENEO σ₂ hσ₂ p₂ hL1₂ i⟩
@[grind =] lemma radialGaussianCompactMultiDGENEO_eval_apply
    (φ : compactSupportPlanePerceptionPair.toPerceptionPair) (x : Plane) (i : Fin n) :
    (radialGaussianCompactMultiDGENEO σ₁ σ₂ hσ₁ hσ₂ p₁ p₂ hL1₁ hL1₂).eval φ x i =
      normalizedConv (radialGaussianKernel (σ₁ i) (p₁ i)) (φ : BoundedFun Plane) x -
      normalizedConv (radialGaussianKernel (σ₂ i) (p₂ i)) (φ : BoundedFun Plane) x := by
  rw [MultiDGENEO.eval_apply, DGENEO.evalBoundedFun_apply, radialGaussianCompactMultiDGENEO,
    ← MultiGENEO.eval_apply, ← MultiGENEO.eval_apply,
    radialGaussianCompactMultiGENEO_eval_apply, radialGaussianCompactMultiGENEO_eval_apply]

/-- `n`-parameter radial Gaussian `MixGENEO` from `(C_c(ℝ², ℝ), I)` to `(C_b(ℝ², ℝ), I)`. -/
noncomputable def radialGaussianCompactMixGENEO (sel : Fin n → Bool) :
    MixGENEO n compactSupportPlanePerceptionPair.toPerceptionPair
      bcfPlanePerceptionPair.toPerceptionPair compactToBCFGroupHom := fun i ↦
  if sel i then MixCoord.geneo (radialGaussianCompactMultiGENEO σ₁ hσ₁ p₁ hL1₁ i)
  else MixCoord.dgeneo (radialGaussianCompactMultiDGENEO σ₁ σ₂ hσ₁ hσ₂ p₁ p₂ hL1₁ hL1₂ i)
@[grind =] lemma radialGaussianCompactMixGENEO_eval_apply (sel : Fin n → Bool)
    (φ : compactSupportPlanePerceptionPair.toPerceptionPair) (x : Plane) (i : Fin n) :
    (radialGaussianCompactMixGENEO σ₁ σ₂ hσ₁ hσ₂ p₁ p₂ hL1₁ hL1₂ sel).eval φ x i =
      if sel i then normalizedConv (radialGaussianKernel (σ₁ i) (p₁ i)) (φ : BoundedFun Plane) x
      else normalizedConv (radialGaussianKernel (σ₁ i) (p₁ i)) (φ : BoundedFun Plane) x -
        normalizedConv (radialGaussianKernel (σ₂ i) (p₂ i)) (φ : BoundedFun Plane) x := by
  rw [MixGENEO.eval_apply, radialGaussianCompactMixGENEO]; split_ifs
  · rw [MixCoord.evalBoundedFun_geneo, ← MultiGENEO.eval_apply,
      radialGaussianCompactMultiGENEO_eval_apply]
  · rw [MixCoord.evalBoundedFun_dgeneo, ← MultiDGENEO.eval_apply,
      radialGaussianCompactMultiDGENEO_eval_apply]
end RadialGaussianMix

/-- Joint satisfiability of `p i ∈ gaussianParamSet k` and
`∫ z, |radialGaussianKernel (σ i) (p i) z| ≠ 0` for any `0 < k` and positive widths `σ i`. -/
theorem exists_mem_gaussianParamSet_radialGaussianKernel_ne_zero {n k : ℕ} (hk : 0 < k)
    (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i) :
    ∃ p : Fin n → Fin k → ℝ × ℝ, (∀ i, p i ∈ gaussianParamSet k) ∧
      (∀ i, (∫ z : Plane, |radialGaussianKernel (σ i) (p i) z|) ≠ 0) :=
  ⟨fun _ _ ↦ (1, 1), fun _ ↦ by simp [gaussianParamSet_def], fun i ↦
    (integral_abs_radialGaussianKernel_pos_of_pos_weights (hσ i) hk
      (p := fun _ : Fin k ↦ ((1 : ℝ), (1 : ℝ))) fun _ ↦ zero_lt_one).ne'⟩

end Papers.arxiv_2401_04332
