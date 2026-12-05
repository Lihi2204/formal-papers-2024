module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Gavrilyuk, Mario Ricchiuto, "A
   geometrical Green-Naghdi type system for dispersive-like waves in prismatic channels",
   arXiv:2408.08625 (v1), https://arxiv.org/abs/2408.08625v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundational Carriers, Transverse Averaging, and Prismatic Channel Geometry

Core 1D differential/variational operators, transverse and Favre averaging operators, and
prismatic bathymetry coefficients for `arXiv:2408.08625v1` (*A geometrical Green-Naghdi type
system for dispersive-like waves in prismatic channels*, Sergey Gavrilyuk and Mario Ricchiuto),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08625.partialT`, `Papers.arxiv_2408_08625.partialX`,
  `Papers.arxiv_2408_08625.materialDeriv1D`, `Papers.arxiv_2408_08625.invDepth`,
  `Papers.arxiv_2408_08625.variationalDerivTau`,
  `Papers.arxiv_2408_08625.IsSimplifiedGGNSolution`: 1D differential, material, and variational
  operators and the simplified geometrical Green-Naghdi PDE system.
* `Papers.arxiv_2408_08625.transverseAvg`, `Papers.arxiv_2408_08625.favreAvg`:
  transverse section average $\overline{f}$ and depth-weighted Favre average $\langle f \rangle$
  across $[0, l]$.
* `Papers.arxiv_2408_08625.favreAvg_variance_decomp`: exact Favre momentum-flux identity
  $\overline{h u^2} = \overline{h (u - \langle u \rangle)^2} + \overline{h} \langle u \rangle^2$.
* `Papers.arxiv_2408_08625.bathyPrimitiveS`, `Papers.arxiv_2408_08625.bathySigma`,
  `Papers.arxiv_2408_08625.dispersionChi`: geometrical primitive $S(y)$, centered function
  $\sigma(y) = \overline{S} - S(y)$, and geometrical dispersion coefficient
  $\chi = \overline{S^2} - \overline{S}^2 = \overline{\sigma^2}$.
* `Papers.arxiv_2408_08625.transverseAvg_bathyPrimitiveS_eq_zero_of_symmetric`: symmetry theorem
  $\overline{S} = 0$ for symmetric channel cross-sections $b(y) = b(l - y)$.

## Source correspondence

* Section 2.1, eqs. (246), (251), and `\eqref{estimation}`: `transverseAvg`, `favreAvg`,
  `favreAvg_variance_decomp`.
* Section 2.1–2.2, line 316, `\eqref{dispersion_coeffs1}`, `\eqref{eq.sigma}`, `\eqref{eq.chi}`,
  `\eqref{eq:4a}`–`\eqref{dispersion3}`: `bathyPrimitiveS`, `bathySigma`, `dispersionChi`,
  `IsSimplifiedGGNSolution`.
* Appendix A (`\label{app:geo1}`, lines 1797–1816): `IsSymmetricBathymetry`,
  `transverseAvg_bathyPrimitiveS_eq_zero_of_symmetric`, `symmetric_bathySigma_endpoints_and_chi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08625

open MeasureTheory Set

/-! ### 1. Differential Operators for 1D Fields -/

/-- Partial time derivative $\partial_t f(t, x)$ of a 1D spacetime scalar field $f(t, x)$. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ f s x) t

theorem partialT_def (f : ℝ → ℝ → ℝ) :
    partialT f = fun t x ↦ deriv (fun s ↦ f s x) t := by rfl

@[simp]
theorem partialT_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    partialT f t x = deriv (fun s ↦ f s x) t := by rfl

/-- Partial spatial derivative $\partial_x f(t, x)$ of a 1D spacetime scalar field $f(t, x)$. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y ↦ f t y) x

theorem partialX_def (f : ℝ → ℝ → ℝ) :
    partialX f = fun t x ↦ deriv (fun y ↦ f t y) x := by rfl

@[simp]
theorem partialX_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    partialX f t x = deriv (fun y ↦ f t y) x := by rfl

/-- Longitudinal 1D material derivative $\dot{f} = \partial_t f + u \partial_x f$. -/
noncomputable def materialDeriv1D (u f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  partialT f t x + u t x * partialX f t x

theorem materialDeriv1D_def (u f : ℝ → ℝ → ℝ) :
    materialDeriv1D u f = fun t x ↦ partialT f t x + u t x * partialX f t x := by rfl

@[simp]
theorem materialDeriv1D_apply (u f : ℝ → ℝ → ℝ) (t x : ℝ) :
    materialDeriv1D u f t x = partialT f t x + u t x * partialX f t x := by rfl

/-- Inverse section-averaged depth $\tau(t, x) = (h(t, x))^{-1}$. -/
noncomputable def invDepth (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (h t x)⁻¹

theorem invDepth_def (h : ℝ → ℝ → ℝ) :
    invDepth h = fun t x ↦ (h t x)⁻¹ := by rfl

@[simp]
theorem invDepth_apply (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    invDepth h t x = (h t x)⁻¹ := by rfl

/-- Partial derivative $\partial_\tau \mathcal{L}(\tau, \dot{\tau})$ with respect to the first
argument of a Lagrangian potential $\mathcal{L}(\tau, \dot{\tau})$. -/
noncomputable def lagrangianPartialTau (L : ℝ → ℝ → ℝ) (τ dτ : ℝ) : ℝ :=
  deriv (fun r ↦ L r dτ) τ

theorem lagrangianPartialTau_def (L : ℝ → ℝ → ℝ) :
    lagrangianPartialTau L = fun τ dτ ↦ deriv (fun r ↦ L r dτ) τ := by rfl

@[simp]
theorem lagrangianPartialTau_apply (L : ℝ → ℝ → ℝ) (τ dτ : ℝ) :
    lagrangianPartialTau L τ dτ = deriv (fun r ↦ L r dτ) τ := by rfl

/-- Partial derivative $\partial_{\dot{\tau}} \mathcal{L}(\tau, \dot{\tau})$ with respect to the
second argument of a Lagrangian potential $\mathcal{L}(\tau, \dot{\tau})$. -/
noncomputable def lagrangianPartialDotTau (L : ℝ → ℝ → ℝ) (τ dτ : ℝ) : ℝ :=
  deriv (fun r ↦ L τ r) dτ

theorem lagrangianPartialDotTau_def (L : ℝ → ℝ → ℝ) :
    lagrangianPartialDotTau L = fun τ dτ ↦ deriv (fun r ↦ L τ r) dτ := by rfl

@[simp]
theorem lagrangianPartialDotTau_apply (L : ℝ → ℝ → ℝ) (τ dτ : ℝ) :
    lagrangianPartialDotTau L τ dτ = deriv (fun r ↦ L τ r) dτ := by rfl

/-- Variational derivative
$\frac{\delta \mathcal{L}}{\delta \tau} = \frac{\partial \mathcal{L}}{\partial \tau}
- \frac{D}{Dt}\left(\frac{\partial \mathcal{L}}{\partial \dot{\tau}}\right)$
of a Lagrangian potential $\mathcal{L}(\tau, \dot{\tau})$ along a velocity field $u$ and
trajectory $\tau(t, x)$. -/
noncomputable def variationalDerivTau (L : ℝ → ℝ → ℝ) (u τ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  lagrangianPartialTau L (τ t x) (materialDeriv1D u τ t x) -
    materialDeriv1D u
      (fun s y ↦ lagrangianPartialDotTau L (τ s y) (materialDeriv1D u τ s y)) t x

theorem variationalDerivTau_def (L : ℝ → ℝ → ℝ) (u τ : ℝ → ℝ → ℝ) :
    variationalDerivTau L u τ = fun t x ↦
      lagrangianPartialTau L (τ t x) (materialDeriv1D u τ t x) -
        materialDeriv1D u
          (fun s y ↦ lagrangianPartialDotTau L (τ s y) (materialDeriv1D u τ s y)) t x := by rfl

@[simp]
theorem variationalDerivTau_apply (L : ℝ → ℝ → ℝ) (u τ : ℝ → ℝ → ℝ) (t x : ℝ) :
    variationalDerivTau L u τ t x =
      lagrangianPartialTau L (τ t x) (materialDeriv1D u τ t x) -
        materialDeriv1D u
          (fun s y ↦ lagrangianPartialDotTau L (τ s y) (materialDeriv1D u τ s y)) t x := by rfl

/-- Simplified geometrical Green-Naghdi system in dimensional variables: positive depth $h > 0$,
mass conservation $h_t + (h u)_x = 0$, and momentum conservation
$(h u)_t + (h u^2 + g h^2 / 2 - \chi \ddot{\tau})_x = 0$ with $\tau = 1 / h$. -/
def IsSimplifiedGGNSolution (g χ : ℝ) (h u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, 0 < h t x) ∧
    (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
    (∀ t x,
      partialT (fun s y ↦ h s y * u s y) t x +
        partialX (fun s y ↦
          h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 -
            χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y) t x = 0)

@[simp]
theorem isSimplifiedGGNSolution_iff (g χ : ℝ) (h u : ℝ → ℝ → ℝ) :
    IsSimplifiedGGNSolution g χ h u ↔
      (∀ t x, 0 < h t x) ∧
        (∀ t x, partialT h t x + partialX (fun s y ↦ h s y * u s y) t x = 0) ∧
        (∀ t x,
          partialT (fun s y ↦ h s y * u s y) t x +
            partialX (fun s y ↦
              h s y * (u s y) ^ 2 + g * (h s y) ^ 2 / 2 -
                χ * materialDeriv1D u (materialDeriv1D u (invDepth h)) s y) t x = 0) := by rfl

/-! ### 2. Transverse and Favre Averaging Operators -/

/-- Transverse section average $\overline{f} = \frac{1}{l} \int_0^l f(y)\,dy$ across $[0, l]$. -/
noncomputable def transverseAvg (l : ℝ) (f : ℝ → ℝ) : ℝ :=
  l⁻¹ * ∫ y in (0 : ℝ)..l, f y

theorem transverseAvg_def (l : ℝ) (f : ℝ → ℝ) :
    transverseAvg l f = l⁻¹ * ∫ y in (0 : ℝ)..l, f y := by rfl

/-- Depth-weighted Favre average
$\langle f \rangle = \frac{1}{l \overline{h}} \int_0^l h(y) f(y)\,dy$ across $[0, l]$. -/
noncomputable def favreAvg (l : ℝ) (h f : ℝ → ℝ) : ℝ :=
  (l * transverseAvg l h)⁻¹ * ∫ y in (0 : ℝ)..l, h y * f y

theorem favreAvg_def (l : ℝ) (h f : ℝ → ℝ) :
    favreAvg l h f = (l * transverseAvg l h)⁻¹ * ∫ y in (0 : ℝ)..l, h y * f y := by rfl

@[simp]
theorem transverseAvg_const {l : ℝ} (hl : l ≠ 0) (c : ℝ) :
    transverseAvg l (fun _ ↦ c) = c := by
  rw [transverseAvg_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    ← mul_assoc, inv_mul_cancel₀ hl, one_mul]

@[simp]
theorem transverseAvg_zero (l : ℝ) :
    transverseAvg l (fun _ ↦ 0) = 0 := by
  simp [transverseAvg_def]

theorem transverseAvg_smul (l c : ℝ) (f : ℝ → ℝ) :
    transverseAvg l (fun y ↦ c * f y) = c * transverseAvg l f := by
  rw [transverseAvg_def, transverseAvg_def, intervalIntegral.integral_const_mul]
  ring

theorem transverseAvg_add {l : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 l) (hg : IntervalIntegrable g volume 0 l) :
    transverseAvg l (fun y ↦ f y + g y) = transverseAvg l f + transverseAvg l g := by
  rw [transverseAvg_def, transverseAvg_def, transverseAvg_def,
    intervalIntegral.integral_add hf hg, mul_add]

theorem transverseAvg_sub {l : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 l) (hg : IntervalIntegrable g volume 0 l) :
    transverseAvg l (fun y ↦ f y - g y) = transverseAvg l f - transverseAvg l g := by
  rw [transverseAvg_def, transverseAvg_def, transverseAvg_def,
    intervalIntegral.integral_sub hf hg, mul_sub]

/-- Centering a function by its transverse average yields zero transverse average. -/
theorem transverseAvg_sub_self {l : ℝ} (hl : l ≠ 0) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 l) :
    transverseAvg l (fun y ↦ f y - transverseAvg l f) = 0 := by
  rw [transverseAvg_sub hf intervalIntegrable_const, transverseAvg_const hl, sub_self]

/-- Product identity $\overline{h} \langle f \rangle = \overline{h f}$ for Favre averaging. -/
theorem mul_favreAvg_eq_transverseAvg (l : ℝ) {h : ℝ → ℝ}
    (hh : transverseAvg l h ≠ 0) (f : ℝ → ℝ) :
    transverseAvg l h * favreAvg l h f = transverseAvg l (fun y ↦ h y * f y) := by
  rw [favreAvg_def, transverseAvg_def (l := l) (f := fun y ↦ h y * f y), mul_inv]
  have hbar : transverseAvg l h * (transverseAvg l h)⁻¹ = 1 := mul_inv_cancel₀ hh
  calc
    transverseAvg l h * (l⁻¹ * (transverseAvg l h)⁻¹ * ∫ y in (0 : ℝ)..l, h y * f y)
      = l⁻¹ * (transverseAvg l h * (transverseAvg l h)⁻¹) * ∫ y in (0 : ℝ)..l, h y * f y := by ring
    _ = l⁻¹ * ∫ y in (0 : ℝ)..l, h y * f y := by rw [hbar, mul_one]

@[simp]
theorem favreAvg_const (l : ℝ) {h : ℝ → ℝ} (hh : transverseAvg l h ≠ 0) (c : ℝ) :
    favreAvg l h (fun _ ↦ c) = c := by
  apply mul_left_cancel₀ hh
  rw [mul_favreAvg_eq_transverseAvg l hh]
  simp only [mul_comm _ c]
  rw [transverseAvg_smul, mul_comm]

/-- Exact Favre variance decomposition of the quadratic momentum flux:
$\overline{h u^2} = \overline{h (u - \langle u \rangle)^2} + \overline{h} \langle u \rangle^2$. -/
theorem favreAvg_variance_decomp (l : ℝ) {h u : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume 0 l)
    (hhu_int : IntervalIntegrable (fun y ↦ h y * u y) volume 0 l)
    (hhu2_int : IntervalIntegrable (fun y ↦ h y * (u y) ^ 2) volume 0 l)
    (hh : transverseAvg l h ≠ 0) :
    transverseAvg l (fun y ↦ h y * (u y) ^ 2) =
      transverseAvg l (fun y ↦ h y * (u y - favreAvg l h u) ^ 2) +
        transverseAvg l h * (favreAvg l h u) ^ 2 := by
  set U := favreAvg l h u
  have hdecomp : (fun y ↦ h y * (u y - U) ^ 2) =
      fun y ↦ (h y * (u y) ^ 2 - 2 * U * (h y * u y)) + U ^ 2 * h y := by
    ext y; ring
  have h1 : IntervalIntegrable (fun y ↦ 2 * U * (h y * u y)) volume 0 l :=
    hhu_int.const_mul (2 * U)
  have h2 : IntervalIntegrable (fun y ↦ U ^ 2 * h y) volume 0 l :=
    hh_int.const_mul (U ^ 2)
  rw [hdecomp, transverseAvg_add (hhu2_int.sub h1) h2, transverseAvg_sub hhu2_int h1,
    transverseAvg_smul, transverseAvg_smul, ← mul_favreAvg_eq_transverseAvg l hh u]
  ring

/-! ### 3. Prismatic Bathymetry Functions $S(y)$, $\sigma(y)$, $\chi$, and Symmetry -/

/-- Integrated bathymetric deviation $S(y) = \int_0^y (\overline{b} - b(s))\,ds$. -/
noncomputable def bathyPrimitiveS (l : ℝ) (b : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, (transverseAvg l b - b s)

theorem bathyPrimitiveS_def (l : ℝ) (b : ℝ → ℝ) :
    bathyPrimitiveS l b = fun y ↦ ∫ s in (0 : ℝ)..y, (transverseAvg l b - b s) := by rfl

@[simp]
theorem bathyPrimitiveS_apply (l : ℝ) (b : ℝ → ℝ) (y : ℝ) :
    bathyPrimitiveS l b y = ∫ s in (0 : ℝ)..y, (transverseAvg l b - b s) := by rfl

/-- Centered bathymetric primitive $\sigma(y) = \overline{S} - S(y)$. -/
noncomputable def bathySigma (l : ℝ) (b : ℝ → ℝ) (y : ℝ) : ℝ :=
  transverseAvg l (bathyPrimitiveS l b) - bathyPrimitiveS l b y

theorem bathySigma_def (l : ℝ) (b : ℝ → ℝ) :
    bathySigma l b = fun y ↦ transverseAvg l (bathyPrimitiveS l b) - bathyPrimitiveS l b y := by
  rfl

@[simp]
theorem bathySigma_apply (l : ℝ) (b : ℝ → ℝ) (y : ℝ) :
    bathySigma l b y = transverseAvg l (bathyPrimitiveS l b) - bathyPrimitiveS l b y := by rfl

/-- Geometrical dispersion coefficient $\chi = \overline{S^2} - \overline{S}^2$. -/
noncomputable def dispersionChi (l : ℝ) (b : ℝ → ℝ) : ℝ :=
  transverseAvg l (fun y ↦ (bathyPrimitiveS l b y) ^ 2) -
    (transverseAvg l (bathyPrimitiveS l b)) ^ 2

theorem dispersionChi_def (l : ℝ) (b : ℝ → ℝ) :
    dispersionChi l b =
      transverseAvg l (fun y ↦ (bathyPrimitiveS l b y) ^ 2) -
        (transverseAvg l (bathyPrimitiveS l b)) ^ 2 := by rfl

/-- Vanishing left-endpoint property $S(0) = 0$. -/
theorem bathyPrimitiveS_zero (l : ℝ) (b : ℝ → ℝ) :
    bathyPrimitiveS l b 0 = 0 := by
  simp

/-- Vanishing right-endpoint property $S(l) = 0$. -/
theorem bathyPrimitiveS_self {l : ℝ} (hl : l ≠ 0) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) :
    bathyPrimitiveS l b l = 0 := by
  rw [bathyPrimitiveS_apply, intervalIntegral.integral_sub intervalIntegrable_const hb,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, transverseAvg_def]
  have hlinv : l * l⁻¹ = 1 := mul_inv_cancel₀ hl
  linear_combination (∫ y in (0 : ℝ)..l, b y) * hlinv

/-- Left-endpoint identity $\sigma(0) = \overline{S}$. -/
theorem bathySigma_zero (l : ℝ) (b : ℝ → ℝ) :
    bathySigma l b 0 = transverseAvg l (bathyPrimitiveS l b) := by
  simp

/-- Right-endpoint identity $\sigma(l) = \overline{S}$. -/
theorem bathySigma_self {l : ℝ} (hl : l ≠ 0) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) :
    bathySigma l b l = transverseAvg l (bathyPrimitiveS l b) := by
  rw [bathySigma_apply, bathyPrimitiveS_self hl hb, sub_zero]

theorem continuous_bathyPrimitiveS {l : ℝ} {b : ℝ → ℝ} (hb : Continuous b) :
    Continuous (bathyPrimitiveS l b) := by
  rw [bathyPrimitiveS_def]
  exact intervalIntegral.continuous_primitive
    (fun a c ↦ (continuous_const.sub hb).intervalIntegrable (μ := volume) a c) 0

theorem continuousOn_bathyPrimitiveS {l : ℝ} (hl : 0 ≤ l) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) :
    ContinuousOn (bathyPrimitiveS l b) (Icc 0 l) := by
  have hint : IntervalIntegrable (fun s ↦ transverseAvg l b - b s) volume 0 l :=
    intervalIntegrable_const.sub hb
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rwa [uIcc_of_le hl] at hprim

theorem continuousOn_bathySigma {l : ℝ} (hl : 0 ≤ l) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) :
    ContinuousOn (bathySigma l b) (Icc 0 l) :=
  continuousOn_const.sub (continuousOn_bathyPrimitiveS hl hb)

/-- Zero-mean property $\overline{\sigma} = 0$ of $\sigma(y) = \overline{S} - S(y)$. -/
theorem transverseAvg_bathySigma {l : ℝ} (hl : 0 < l) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) :
    transverseAvg l (bathySigma l b) = 0 := by
  have hS_cont : ContinuousOn (bathyPrimitiveS l b) (uIcc 0 l) := by
    rw [uIcc_of_le hl.le]
    exact continuousOn_bathyPrimitiveS hl.le hb
  have hS_int : IntervalIntegrable (bathyPrimitiveS l b) volume 0 l :=
    hS_cont.intervalIntegrable
  rw [bathySigma_def, transverseAvg_sub intervalIntegrable_const hS_int,
    transverseAvg_const hl.ne', sub_self]

/-- Derivative relation $S'(y) = \overline{b} - b(y)$ for continuous bathymetry $b$. -/
theorem hasDerivAt_bathyPrimitiveS {l : ℝ} {b : ℝ → ℝ} (hb : Continuous b) (y : ℝ) :
    HasDerivAt (bathyPrimitiveS l b) (transverseAvg l b - b y) y := by
  have hcont : Continuous (fun s ↦ transverseAvg l b - b s) := continuous_const.sub hb
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 y) (hcont.stronglyMeasurableAtFilter volume (nhds y))
    hcont.continuousAt

/-- Derivative relation $\sigma'(y) = b(y) - \overline{b}$ for continuous bathymetry $b$. -/
theorem hasDerivAt_bathySigma {l : ℝ} {b : ℝ → ℝ} (hb : Continuous b) (y : ℝ) :
    HasDerivAt (bathySigma l b) (b y - transverseAvg l b) y := by
  have h := (hasDerivAt_const y (transverseAvg l (bathyPrimitiveS l b))).sub
    (hasDerivAt_bathyPrimitiveS (l := l) hb y)
  have hval : 0 - (transverseAvg l b - b y) = b y - transverseAvg l b := by ring
  rw [hval] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

theorem deriv_bathySigma {l : ℝ} {b : ℝ → ℝ} (hb : Continuous b) (y : ℝ) :
    deriv (bathySigma l b) y = b y - transverseAvg l b :=
  (hasDerivAt_bathySigma hb y).deriv

/-- Zero-mean derivative identity $\overline{\sigma'} = 0$ for continuous bathymetry $b$. -/
theorem transverseAvg_deriv_bathySigma {l : ℝ} (hl : l ≠ 0) {b : ℝ → ℝ} (hb : Continuous b) :
    transverseAvg l (deriv (bathySigma l b)) = 0 := by
  have heq : deriv (bathySigma l b) = fun y ↦ b y - transverseAvg l b := by
    ext y; exact deriv_bathySigma hb y
  rw [heq]
  exact transverseAvg_sub_self hl (hb.intervalIntegrable 0 l)

/-- Variance identity $\overline{\sigma^2} = \overline{S^2} - \overline{S}^2 = \chi$. -/
theorem transverseAvg_bathySigma_sq {l : ℝ} (hl : 0 < l) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) :
    transverseAvg l (fun y ↦ (bathySigma l b y) ^ 2) = dispersionChi l b := by
  have hS_cont : ContinuousOn (bathyPrimitiveS l b) (uIcc 0 l) := by
    rw [uIcc_of_le hl.le]
    exact continuousOn_bathyPrimitiveS hl.le hb
  have hS_int : IntervalIntegrable (bathyPrimitiveS l b) volume 0 l :=
    hS_cont.intervalIntegrable
  have hS2_int : IntervalIntegrable (fun y ↦ (bathyPrimitiveS l b y) ^ 2) volume 0 l :=
    (hS_cont.pow 2).intervalIntegrable
  set Sbar := transverseAvg l (bathyPrimitiveS l b)
  have hexp : (fun y ↦ (bathySigma l b y) ^ 2) =
      fun y ↦ (Sbar ^ 2 - 2 * Sbar * bathyPrimitiveS l b y) + (bathyPrimitiveS l b y) ^ 2 := by
    ext y; simp only [bathySigma_apply]; ring
  rw [hexp, transverseAvg_add (intervalIntegrable_const.sub (hS_int.const_mul (2 * Sbar))) hS2_int,
    transverseAvg_sub intervalIntegrable_const (hS_int.const_mul (2 * Sbar)),
    transverseAvg_const hl.ne', transverseAvg_smul, dispersionChi_def]
  ring

/-- Nonnegativity $\chi \ge 0$ of the geometrical dispersion coefficient. -/
theorem dispersionChi_nonneg {l : ℝ} (hl : 0 < l) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) :
    0 ≤ dispersionChi l b := by
  rw [← transverseAvg_bathySigma_sq hl hb, transverseAvg_def]
  exact mul_nonneg (inv_nonneg.mpr hl.le)
    (intervalIntegral.integral_nonneg hl.le fun y _ ↦ sq_nonneg _)

/-- Strict positivity $\chi > 0$ whenever a continuous bathymetry $b$ is non-constant on
$[0, l]$. -/
theorem dispersionChi_pos_of_nonconst {l : ℝ} (hl : 0 < l) {b : ℝ → ℝ}
    (hb : Continuous b) (hnonconst : ∃ y₁ ∈ Icc 0 l, ∃ y₂ ∈ Icc 0 l, b y₁ ≠ b y₂) :
    0 < dispersionChi l b := by
  have hb_int := hb.intervalIntegrable (μ := volume) 0 l
  rw [← transverseAvg_bathySigma_sq hl hb_int]
  by_contra hnotpos
  have hchi_zero : transverseAvg l (fun y ↦ (bathySigma l b y) ^ 2) = 0 :=
    le_antisymm (not_lt.mp hnotpos)
      (by rw [transverseAvg_bathySigma_sq hl hb_int]; exact dispersionChi_nonneg hl hb_int)
  have hint_zero : ∫ y in (0 : ℝ)..l, (bathySigma l b y) ^ 2 = 0 := by
    rw [transverseAvg_def] at hchi_zero
    exact (mul_eq_zero.mp hchi_zero).resolve_left (inv_ne_zero hl.ne')
  have hcont_sigma : Continuous (bathySigma l b) :=
    continuous_const.sub (continuous_bathyPrimitiveS hb)
  have hcont_sq : Continuous (fun s ↦ (bathySigma l b s) ^ 2) := hcont_sigma.pow 2
  set G : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, (bathySigma l b s) ^ 2
  have hG_zero_on : ∀ y ∈ Icc 0 l, G y = 0 := by
    intro y hy
    have hnonneg1 : 0 ≤ G y :=
      intervalIntegral.integral_nonneg hy.1 fun s _ ↦ sq_nonneg _
    have hnonneg2 : 0 ≤ ∫ s in y..l, (bathySigma l b s) ^ 2 :=
      intervalIntegral.integral_nonneg hy.2 fun s _ ↦ sq_nonneg _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (μ := volume) 0 y)
      (hcont_sq.intervalIntegrable (μ := volume) y l)
    linarith [hint_zero, hsplit]
  have hsigma_zero : ∀ y ∈ Icc 0 l, bathySigma l b y = 0 := by
    intro y hy
    have hdG : HasDerivWithinAt G ((bathySigma l b y) ^ 2) (Icc 0 l) y :=
      (intervalIntegral.integral_hasDerivAt_right (hcont_sq.intervalIntegrable (μ := volume) 0 y)
        (hcont_sq.stronglyMeasurableAtFilter volume (nhds y))
        hcont_sq.continuousAt).hasDerivWithinAt
    have hd0 : HasDerivWithinAt G 0 (Icc 0 l) y :=
      (hasDerivWithinAt_const y (Icc 0 l) (0 : ℝ)).congr hG_zero_on (hG_zero_on y hy)
    have heq : (1 : ℝ) • (bathySigma l b y) ^ 2 = (1 : ℝ) • (0 : ℝ) :=
      congrArg (fun L ↦ L 1) (UniqueDiffWithinAt.eq (uniqueDiffOn_Icc hl y hy) hdG hd0)
    simp only [one_smul] at heq
    exact sq_eq_zero_iff.mp heq
  have hb_const : ∀ y ∈ Icc 0 l, b y = transverseAvg l b := by
    intro y hy
    have hd1 : HasDerivWithinAt (bathySigma l b) (b y - transverseAvg l b) (Icc 0 l) y :=
      (hasDerivAt_bathySigma hb y).hasDerivWithinAt
    have hd0 : HasDerivWithinAt (bathySigma l b) 0 (Icc 0 l) y :=
      (hasDerivWithinAt_const y (Icc 0 l) (0 : ℝ)).congr hsigma_zero (hsigma_zero y hy)
    have heq : (1 : ℝ) • (b y - transverseAvg l b) = (1 : ℝ) • (0 : ℝ) :=
      congrArg (fun L ↦ L 1) (UniqueDiffWithinAt.eq (uniqueDiffOn_Icc hl y hy) hd1 hd0)
    simp only [one_smul] at heq
    linarith
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hnonconst
  exact hne ((hb_const y₁ hy₁).trans (hb_const y₂ hy₂).symm)

/-- Symmetric channel bathymetry condition $b(y) = b(l - y)$ across $[0, l]$. -/
def IsSymmetricBathymetry (l : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc 0 l, b y = b (l - y)

@[simp]
theorem isSymmetricBathymetry_iff (l : ℝ) (b : ℝ → ℝ) :
    IsSymmetricBathymetry l b ↔ ∀ y ∈ Icc 0 l, b y = b (l - y) := by rfl

/-- Symmetry theorem: for any symmetric channel cross-section satisfying $b(y) = b(l - y)$ on
$[0, l]$, the average of $S$ vanishes: $\overline{S} = 0$. -/
theorem transverseAvg_bathyPrimitiveS_eq_zero_of_symmetric {l : ℝ} (hl : 0 < l) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) (hsym : IsSymmetricBathymetry l b) :
    transverseAvg l (bathyPrimitiveS l b) = 0 := by
  set g : ℝ → ℝ := fun s ↦ transverseAvg l b - b s
  have hg_int : IntervalIntegrable g volume 0 l := intervalIntegrable_const.sub hb
  have hS_refl : ∀ y ∈ uIcc 0 l, bathyPrimitiveS l b (l - y) = -bathyPrimitiveS l b y := by
    intro y hy
    rw [uIcc_of_le hl.le] at hy
    have hg1 : IntervalIntegrable g volume 0 (l - y) :=
      hg_int.mono_set (by
        rw [uIcc_of_le hl.le, uIcc_of_le (by linarith [hy.2])]
        exact Icc_subset_Icc_right (by linarith [hy.1]))
    have hg2 : IntervalIntegrable g volume (l - y) l :=
      hg_int.mono_set (by
        rw [uIcc_of_le hl.le, uIcc_of_le (by linarith [hy.1])]
        exact Icc_subset_Icc_left (by linarith [hy.2]))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
    have htot : ∫ s in (0 : ℝ)..l, g s = 0 := bathyPrimitiveS_self hl.ne' hb
    rw [htot] at hsplit
    have hsub_change : ∫ s in l - y..l, g s = ∫ u in (0 : ℝ)..y, g u := by
      have hcomp := intervalIntegral.integral_comp_sub_left g l (a := (0 : ℝ)) (b := y)
      have hsymm := intervalIntegral.integral_symm (μ := volume) (l - y) l (f := g)
      rw [sub_zero] at hcomp
      have h1 : ∫ s in l - y..l, g s = ∫ u in (0 : ℝ)..y, g (l - u) := by
        linarith [hcomp, hsymm]
      rw [h1]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hy.1] at hu
      have hu_Icc : u ∈ Icc 0 l := ⟨hu.1, hu.2.trans hy.2⟩
      dsimp only [g]
      rw [← hsym u hu_Icc]
    rw [bathyPrimitiveS_apply, bathyPrimitiveS_apply]
    dsimp only [g] at hsplit hsub_change
    linarith [hsplit, hsub_change]
  have h_comp := intervalIntegral.integral_comp_sub_left
    (bathyPrimitiveS l b) l (a := (0 : ℝ)) (b := l)
  rw [sub_self, sub_zero] at h_comp
  have h_symm := intervalIntegral.integral_symm (μ := volume) 0 l (f := bathyPrimitiveS l b)
  have h_neg : ∫ y in (0 : ℝ)..l, bathyPrimitiveS l b (l - y) =
      -∫ y in (0 : ℝ)..l, bathyPrimitiveS l b y := by
    rw [intervalIntegral.integral_congr hS_refl, intervalIntegral.integral_neg]
  have hint_zero : ∫ y in (0 : ℝ)..l, bathyPrimitiveS l b y = 0 := by
    linarith [h_comp, h_symm, h_neg]
  rw [transverseAvg_def, hint_zero, mul_zero]

/-- For symmetric channel cross-sections, $\sigma(0) = 0$, $\sigma(l) = 0$, and
$\chi = \overline{S^2}$. -/
theorem symmetric_bathySigma_endpoints_and_chi {l : ℝ} (hl : 0 < l) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 l) (hsym : IsSymmetricBathymetry l b) :
    bathySigma l b 0 = 0 ∧ bathySigma l b l = 0 ∧
      dispersionChi l b = transverseAvg l (fun y ↦ (bathyPrimitiveS l b y) ^ 2) := by
  have hSbar := transverseAvg_bathyPrimitiveS_eq_zero_of_symmetric hl hb hsym
  refine ⟨by rw [bathySigma_zero, hSbar], by rw [bathySigma_self hl.ne' hb, hSbar], ?_⟩
  rw [dispersionChi_def, hSbar, sq, mul_zero, sub_zero]

end Papers.arxiv_2408_08625
