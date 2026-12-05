module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S. Feinler, Bernadette N. Hahn,
   "GAN-based iterative motion estimation in HASTE MRI", arXiv:2404.07576,
   https://arxiv.org/abs/2404.07576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mathias S. Feinler and Bernadette N. Hahn,
"GAN-based iterative motion estimation in HASTE MRI", arXiv:2404.07576 (arXiv:2404.07576v1),
https://arxiv.org/abs/2404.07576v1. Original paper copyright (c) 2024 Mathias S. Feinler and
Bernadette N. Hahn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2404_07576/README.md.
-/

public import Papers.arxiv_2404_07576.ForwardModel
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Synthetic Motion Models for Brain and Abdominal HASTE MRI

Lean 4 formalization of the synthetic dynamic motion generators from Sections 3.6.1 and 3.6.2 of
Mathias S. Feinler and Bernadette N. Hahn, *GAN-based iterative motion estimation in HASTE MRI*
(`arXiv:2404.07576v1`).

## Main declarations

* **Synthetic brain MRI rigid motion model (Section 3.6.1)**:
  `Papers.arxiv_2404_07576.fBar`, `Papers.arxiv_2404_07576.abs_fBar_le_one`,
  `Papers.arxiv_2404_07576.MotionCurveParams`, `Papers.arxiv_2404_07576.fTimeDep`,
  `Papers.arxiv_2404_07576.fTimeDep_zero`, `Papers.arxiv_2404_07576.abs_fTimeDep_le_two`,
  `Papers.arxiv_2404_07576.BrainMotionParams`, `Papers.arxiv_2404_07576.IsValidCurveParams`,
  `Papers.arxiv_2404_07576.IsValidBrainParams`,
  `Papers.arxiv_2404_07576.exists_isValidBrainParams_nontrivial`,
  `Papers.arxiv_2404_07576.rotMatrix2D`, `Papers.arxiv_2404_07576.rotMatrix2D_zero`,
  `Papers.arxiv_2404_07576.rotMatrix2D_add`, `Papers.arxiv_2404_07576.rotMatrix2D_symm`,
  `Papers.arxiv_2404_07576.brainRigidTransform`, `Papers.arxiv_2404_07576.brainRigidWarp`,
  `Papers.arxiv_2404_07576.brainRigidTransform_zero`,
  `Papers.arxiv_2404_07576.brainRigidWarp_zero`,
  `Papers.arxiv_2404_07576.brainRigidTransformInv`,
  `Papers.arxiv_2404_07576.brainRigidTransformEquiv`,
  `Papers.arxiv_2404_07576.warpImage_brainRigidTransformInv_brainRigidWarp`,
  `Papers.arxiv_2404_07576.measurePreserving_brainRigidTransform`
* **Synthetic abdominal MRI elastic Navier–Cauchy motion model (Section 3.6.2)**:
  `Papers.arxiv_2404_07576.vecDivergence2D`, `Papers.arxiv_2404_07576.scalarGradient2D`,
  `Papers.arxiv_2404_07576.vecLaplacian2D`, `Papers.arxiv_2404_07576.navierCauchyOp`,
  `Papers.arxiv_2404_07576.cauchyStrain2D`,
  `Papers.arxiv_2404_07576.navierCauchyEnergyDensity`,
  `Papers.arxiv_2404_07576.vecDivergence2D_add`, `Papers.arxiv_2404_07576.vecDivergence2D_smul`,
  `Papers.arxiv_2404_07576.scalarGradient2D_add`,
  `Papers.arxiv_2404_07576.scalarGradient2D_smul`,
  `Papers.arxiv_2404_07576.vecLaplacian2D_add`, `Papers.arxiv_2404_07576.vecLaplacian2D_smul`,
  `Papers.arxiv_2404_07576.navierCauchyOp_add`, `Papers.arxiv_2404_07576.navierCauchyOp_smul`,
  `Papers.arxiv_2404_07576.navierCauchyEnergyDensity_nonneg`,
  `Papers.arxiv_2404_07576.navierCauchyEnergyDensity_pos_of_cauchyStrain2D_ne_zero`,
  `Papers.arxiv_2404_07576.SatisfiesFreeSlipBC`,
  `Papers.arxiv_2404_07576.abdominalDeformation`,
  `Papers.arxiv_2404_07576.abdominalDeformation_zero`,
  `Papers.arxiv_2404_07576.navierCauchyOp_quasistatic_scale`,
  `Papers.arxiv_2404_07576.satisfiesFreeSlipBC_quasistatic_scale`,
  `Papers.arxiv_2404_07576.exists_shearField_navierCauchy_zero_energy_pos`

## Source correspondence

* `templateArxiv.tex` (`arXiv:2404.07576v1`):
  - Section 3.6.1 (`lines 372–404`): `fBar`, `MotionCurveParams`,
    `fTimeDep`, `BrainMotionParams`, `IsValidCurveParams`, `IsValidBrainParams`, `rotMatrix2D`,
    `brainRigidTransform`, `brainRigidWarp`, `brainRigidTransformInv`,
    `measurePreserving_brainRigidTransform`.
  - Section 3.6.2 (`lines 1007–1017`): `vecDivergence2D`,
    `scalarGradient2D`, `vecLaplacian2D`, `navierCauchyOp`, `cauchyStrain2D`,
    `navierCauchyEnergyDensity`, `SatisfiesFreeSlipBC`, `abdominalDeformation`,
    `abdominalDeformation_zero`, `navierCauchyOp_quasistatic_scale`,
    `satisfiesFreeSlipBC_quasistatic_scale`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Real RealInnerProductSpace

namespace Papers.arxiv_2404_07576

/-! ### 1. Synthetic Brain MRI Rigid Motion Model -/

section BrainRigidMotion

/-- Raw parameterized temporal modulation curve
$\bar{f}(t, a, b, p, q, C) = \mathrm{sign}(p)\bigl(2|\mathrm{sign}(p)\sin(a + C b
(t/T)^q)/2 + 1/2|^{1 + |p|} - 1\bigr)$ over acquisition duration $T$. -/
noncomputable def fBar (t T a b p q C : ℝ) : ℝ :=
  Real.sign p *
    (2 * |Real.sign p * Real.sin (a + C * b * (t / T) ^ q) / 2 + 1 / 2| ^ (1 + |p|) - 1)

/-- Definitional formula for `fBar`. -/
theorem fBar_def (t T a b p q C : ℝ) :
    fBar t T a b p q C =
      Real.sign p *
        (2 * |Real.sign p * Real.sin (a + C * b * (t / T) ^ q) / 2 + 1 / 2| ^ (1 + |p|) - 1) := by
  rfl

/-- At $p = 0$, `fBar` vanishes identically. -/
@[simp]
theorem fBar_zero_p (t T a b q C : ℝ) : fBar t T a b 0 q C = 0 := by simp [fBar_def]

private lemma abs_sign_le_one (p : ℝ) : |Real.sign p| ≤ 1 := by
  rcases Real.sign_apply_eq p with h | h | h <;> simp [h]

/-- Global uniform bound $|\bar{f}(t, a, b, p, q, C)| \le 1$ for all real parameters. -/
theorem abs_fBar_le_one (t T a b p q C : ℝ) : |fBar t T a b p q C| ≤ 1 := by
  rw [fBar_def, abs_mul]
  set u : ℝ := |Real.sign p * Real.sin (a + C * b * (t / T) ^ q) / 2 + 1 / 2|
  have hprod : |Real.sign p * Real.sin (a + C * b * (t / T) ^ q)| ≤ 1 := by
    rw [abs_mul]
    calc |Real.sign p| * |Real.sin (a + C * b * (t / T) ^ q)|
        ≤ 1 * 1 := mul_le_mul (abs_sign_le_one p) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hu_le : u ≤ 1 := by rw [abs_le] at hprod ⊢; constructor <;> linarith
  have hpow_nonneg : 0 ≤ u ^ (1 + |p|) := Real.rpow_nonneg (abs_nonneg _) _
  have hpow_le : u ^ (1 + |p|) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hu_le (by positivity)
  have hinner : |2 * u ^ (1 + |p|) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc |Real.sign p| * |2 * u ^ (1 + |p|) - 1|
      ≤ 1 * 1 := mul_le_mul (abs_sign_le_one p) hinner (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Parameters $K = (a, b, p, q, C)$ for a single synthetic motion time-dependence curve. -/
@[ext]
structure MotionCurveParams where
  /-- Initial phase offset $a$. -/ a : ℝ
  /-- Frequency multiplier $b$. -/ b : ℝ
  /-- Shape exponent $p$. -/ p : ℝ
  /-- Time-warping exponent $q$. -/ q : ℝ
  /-- Fixed temporal scaling constant $C$. -/ C : ℝ

/-- Initial-value-centered temporal motion curve $f(t, K) = \bar{f}(t, K) - \bar{f}(0, K)$
satisfying $f(0, K) = 0$. -/
noncomputable def fTimeDep (t T : ℝ) (K : MotionCurveParams) : ℝ :=
  fBar t T K.a K.b K.p K.q K.C - fBar 0 T K.a K.b K.p K.q K.C

/-- Definitional formula for `fTimeDep`. -/
theorem fTimeDep_def (t T : ℝ) (K : MotionCurveParams) :
    fTimeDep t T K = fBar t T K.a K.b K.p K.q K.C - fBar 0 T K.a K.b K.p K.q K.C := by rfl

/-- At acquisition start $t = 0$, the centered time-dependence curve vanishes: $f(0, K) = 0$. -/
@[simp, grind =]
theorem fTimeDep_zero (T : ℝ) (K : MotionCurveParams) : fTimeDep 0 T K = 0 := sub_self _

/-- Global uniform amplitude bound $|f(t, K)| \le 2$ for all $t, T \in \mathbb{R}$. -/
theorem abs_fTimeDep_le_two (t T : ℝ) (K : MotionCurveParams) : |fTimeDep t T K| ≤ 2 := by
  rw [fTimeDep_def]
  calc |fBar t T K.a K.b K.p K.q K.C - fBar 0 T K.a K.b K.p K.q K.C|
      ≤ |fBar t T K.a K.b K.p K.q K.C| + |fBar 0 T K.a K.b K.p K.q K.C| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_fBar_le_one t T K.a K.b K.p K.q K.C)
        (abs_fBar_le_one 0 T K.a K.b K.p K.q K.C)
    _ = 2 := by norm_num

/-- Parameter bundle $(K_1, K_2, K_3, d_x, d_y, \alpha)$ specifying synthetic two-dimensional
rigid brain motion trajectories. -/
@[ext]
structure BrainMotionParams where
  /-- Modulation curve for horizontal shift $d_x$. -/ K₁ : MotionCurveParams
  /-- Modulation curve for vertical shift $d_y$. -/ K₂ : MotionCurveParams
  /-- Modulation curve for in-plane rotation $\alpha$. -/ K₃ : MotionCurveParams
  /-- Horizontal shift amplitude $d_x$. -/ dx : ℝ
  /-- Vertical shift amplitude $d_y$. -/ dy : ℝ
  /-- In-plane rotation angle amplitude $\alpha$ (radians). -/ α : ℝ

/-- Support predicate for the uniform parameter distributions of a motion curve $K$:
$q \in [1/1.3, 1.3]$, $p \in [-4, 4]$, $a \in [0, 2\pi]$, $b \in [0.5, 2]$, and $C = 1.5$. -/
def IsValidCurveParams (K : MotionCurveParams) : Prop :=
  K.q ∈ Set.Icc (1 / 1.3 : ℝ) 1.3 ∧ K.p ∈ Set.Icc (-4 : ℝ) 4 ∧
    K.a ∈ Set.Icc 0 (2 * Real.pi) ∧ K.b ∈ Set.Icc (0.5 : ℝ) 2 ∧ K.C = 1.5

/-- Definitional equivalence for `IsValidCurveParams`. -/
@[simp, grind =]
theorem isValidCurveParams_iff (K : MotionCurveParams) :
    IsValidCurveParams K ↔
      K.q ∈ Set.Icc (1 / 1.3 : ℝ) 1.3 ∧ K.p ∈ Set.Icc (-4 : ℝ) 4 ∧
        K.a ∈ Set.Icc 0 (2 * Real.pi) ∧ K.b ∈ Set.Icc (0.5 : ℝ) 2 ∧ K.C = 1.5 := by rfl

/-- Support predicate for the synthetic brain MRI rigid motion parameter distributions:
$\alpha \in [-\pi/36, \pi/36]$, $d_x, d_y \in [-3, 3]$, and $K_1, K_2, K_3$ satisfy
`IsValidCurveParams`. -/
def IsValidBrainParams (P : BrainMotionParams) : Prop :=
  P.α ∈ Set.Icc (-Real.pi / 36) (Real.pi / 36) ∧
    P.dx ∈ Set.Icc (-3 : ℝ) 3 ∧ P.dy ∈ Set.Icc (-3 : ℝ) 3 ∧
    IsValidCurveParams P.K₁ ∧ IsValidCurveParams P.K₂ ∧ IsValidCurveParams P.K₃

/-- Definitional equivalence for `IsValidBrainParams`. -/
@[simp, grind =]
theorem isValidBrainParams_iff (P : BrainMotionParams) :
    IsValidBrainParams P ↔
      P.α ∈ Set.Icc (-Real.pi / 36) (Real.pi / 36) ∧
        P.dx ∈ Set.Icc (-3 : ℝ) 3 ∧ P.dy ∈ Set.Icc (-3 : ℝ) 3 ∧
        IsValidCurveParams P.K₁ ∧ IsValidCurveParams P.K₂ ∧ IsValidCurveParams P.K₃ := by rfl

/-- Non-vacuity of `IsValidBrainParams`: there exists a valid brain motion parameter configuration
with strictly non-zero rotation and shifts. -/
theorem exists_isValidBrainParams_nontrivial :
    ∃ P : BrainMotionParams, IsValidBrainParams P ∧ P.α ≠ 0 ∧ P.dx ≠ 0 ∧ P.dy ≠ 0 := by
  let K₀ : MotionCurveParams := ⟨1, 1, 1, 1, 1.5⟩
  have hK₀ : IsValidCurveParams K₀ :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨zero_le_one, by linarith [Real.two_le_pi]⟩, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨⟨K₀, K₀, K₀, 1, -1, Real.pi / 72⟩,
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hK₀, hK₀, hK₀⟩,
    by positivity, one_ne_zero, neg_ne_zero.mpr one_ne_zero⟩

/-- Two-dimensional counterclockwise rotation $R^\theta$ by angle $\theta$ on
`EuclideanSpace ℝ (Fin 2)` as a linear isometry equivalence:
$(x_0, x_1) \mapsto (\cos\theta\,x_0 - \sin\theta\,x_1,\; \sin\theta\,x_0 + \cos\theta\,x_1)$. -/
noncomputable def rotMatrix2D (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  invFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1]
  left_inv x := by
    ext i; fin_cases i
    · simp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ
    · simp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ
  right_inv x := by
    ext i; fin_cases i
    · simp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ
    · simp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ
  norm_map' x := by
    dsimp only
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    congr 1; simp; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- First coordinate of `rotMatrix2D θ x`. -/
@[simp, grind =]
theorem rotMatrix2D_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotMatrix2D θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by rfl

/-- Second coordinate of `rotMatrix2D θ x`. -/
@[simp, grind =]
theorem rotMatrix2D_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotMatrix2D θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

/-- First coordinate of `(rotMatrix2D θ).symm x`. -/
theorem rotMatrix2D_symm_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotMatrix2D θ).symm x 0 = Real.cos θ * x 0 + Real.sin θ * x 1 := by rfl

/-- Second coordinate of `(rotMatrix2D θ).symm x`. -/
theorem rotMatrix2D_symm_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotMatrix2D θ).symm x 1 = -Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

/-- Rotation by angle $0$ is the identity isometry equivalence. -/
@[simp, grind =]
theorem rotMatrix2D_zero :
    rotMatrix2D 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i; fin_cases i <;> simp

/-- Composition law for two-dimensional rotations: $R^{\theta_1 + \theta_2} = R^{\theta_1} \circ
R^{\theta_2}$. -/
theorem rotMatrix2D_add (θ₁ θ₂ : ℝ) :
    rotMatrix2D (θ₁ + θ₂) = (rotMatrix2D θ₂).trans (rotMatrix2D θ₁) := by
  ext x i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- The inverse of `rotMatrix2D θ` is `rotMatrix2D (-θ)`. -/
@[simp]
theorem rotMatrix2D_symm (θ : ℝ) : (rotMatrix2D θ).symm = rotMatrix2D (-θ) := by
  ext x i; fin_cases i <;>
    simp [rotMatrix2D_symm_apply_zero, rotMatrix2D_symm_apply_one, sub_eq_add_neg]

/-- Rotation by $\pi / 2$ agrees with `rot90CLE` as a continuous linear equivalence. -/
theorem rotMatrix2D_pi_div_two_toContinuousLinearEquiv :
    (rotMatrix2D (Real.pi / 2)).toContinuousLinearEquiv = rot90CLE := by
  ext x i; fin_cases i <;> simp

/-- Time-dependent 2D translation vector $(f(t, K_1) d_x,\; f(t, K_2) d_y)$ for synthetic brain
motion. -/
noncomputable def brainTranslationVec (P : BrainMotionParams) (t T : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![fTimeDep t T P.K₁ * P.dx, fTimeDep t T P.K₂ * P.dy]

/-- At $t = 0$, the synthetic brain translation vector vanishes. -/
@[simp]
theorem brainTranslationVec_zero (P : BrainMotionParams) (T : ℝ) :
    brainTranslationVec P 0 T = 0 := by ext i; fin_cases i <;> simp [brainTranslationVec]

/-- Spatial coordinate transformation underlying the synthetic brain rigid deformation
$U_t[s] = T_t[R_t[s]]$, mapping $x \mapsto R^{f(t, K_3)\alpha}(x + (f(t, K_1)d_x,
f(t, K_2)d_y))$. -/
noncomputable def brainRigidTransform (P : BrainMotionParams) (t T : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  rotMatrix2D (fTimeDep t T P.K₃ * P.α) (x + brainTranslationVec P t T)

/-- Definitional formula for `brainRigidTransform`. -/
theorem brainRigidTransform_def (P : BrainMotionParams) (t T : ℝ) :
    brainRigidTransform P t T =
      fun x ↦ rotMatrix2D (fTimeDep t T P.K₃ * P.α) (x + brainTranslationVec P t T) := by rfl

/-- Pointwise evaluation of `brainRigidTransform`. -/
theorem brainRigidTransform_apply (P : BrainMotionParams) (t T : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    brainRigidTransform P t T x =
      rotMatrix2D (fTimeDep t T P.K₃ * P.α) (x + brainTranslationVec P t T) := by rfl

/-- Pullback image deformation $U_t[s] = T_t[R_t[s]]$ for synthetic brain MRI rigid motion. -/
noncomputable def brainRigidWarp (P : BrainMotionParams) (t T : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  warpImage (brainRigidTransform P t T) s

/-- Function-level definitional formula for `brainRigidWarp`. -/
theorem brainRigidWarp_def (P : BrainMotionParams) (t T : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) :
    brainRigidWarp P t T s = warpImage (brainRigidTransform P t T) s := by rfl

/-- Pointwise evaluation of `brainRigidWarp`. -/
@[simp, grind =]
theorem brainRigidWarp_apply (P : BrainMotionParams) (t T : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    brainRigidWarp P t T s x = s (brainRigidTransform P t T x) := warpImage_apply _ _ _

/-- At acquisition start $t = 0$, `brainRigidTransform` equals the identity map. -/
@[simp, grind =]
theorem brainRigidTransform_zero (P : BrainMotionParams) (T : ℝ) :
    brainRigidTransform P 0 T = id := by ext x; simp [brainRigidTransform_apply]

/-- At acquisition start $t = 0$, `brainRigidWarp` leaves every reference image $s$ unchanged. -/
@[simp, grind =]
theorem brainRigidWarp_zero (P : BrainMotionParams) (T : ℝ) (s : EuclideanSpace ℝ (Fin 2) → ℂ) :
    brainRigidWarp P 0 T s = s := by
  rw [brainRigidWarp_def, brainRigidTransform_zero, warpImage_id]

/-- Explicit spatial inverse of `brainRigidTransform`:
$y \mapsto (R^{f(t, K_3)\alpha})^{-1}(y) - (f(t, K_1)d_x, f(t, K_2)d_y)$. -/
noncomputable def brainRigidTransformInv (P : BrainMotionParams) (t T : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (rotMatrix2D (fTimeDep t T P.K₃ * P.α)).symm y - brainTranslationVec P t T

/-- Definitional formula for `brainRigidTransformInv`. -/
theorem brainRigidTransformInv_def (P : BrainMotionParams) (t T : ℝ) :
    brainRigidTransformInv P t T =
      fun y ↦ (rotMatrix2D (fTimeDep t T P.K₃ * P.α)).symm y - brainTranslationVec P t T := by
  rfl

/-- Pointwise evaluation of `brainRigidTransformInv`. -/
theorem brainRigidTransformInv_apply (P : BrainMotionParams) (t T : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    brainRigidTransformInv P t T y =
      (rotMatrix2D (fTimeDep t T P.K₃ * P.α)).symm y - brainTranslationVec P t T := by rfl

/-- Left inverse identity: `brainRigidTransformInv P t T (brainRigidTransform P t T x) = x`. -/
theorem brainRigidTransform_left_inv (P : BrainMotionParams) (t T : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    brainRigidTransformInv P t T (brainRigidTransform P t T x) = x := by
  rw [brainRigidTransformInv_apply, brainRigidTransform_apply,
    LinearIsometryEquiv.symm_apply_apply, add_sub_cancel_right]

/-- Right inverse identity: `brainRigidTransform P t T (brainRigidTransformInv P t T y) = y`. -/
theorem brainRigidTransform_right_inv (P : BrainMotionParams) (t T : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    brainRigidTransform P t T (brainRigidTransformInv P t T y) = y := by
  rw [brainRigidTransformInv_apply, brainRigidTransform_apply, sub_add_cancel,
    LinearIsometryEquiv.apply_symm_apply]

/-- `brainRigidTransform P t T` packaged as an explicit bijection on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def brainRigidTransformEquiv (P : BrainMotionParams) (t T : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) where
  toFun := brainRigidTransform P t T
  invFun := brainRigidTransformInv P t T
  left_inv := brainRigidTransform_left_inv P t T
  right_inv := brainRigidTransform_right_inv P t T

/-- Warping by `brainRigidTransformInv` recovers any image $s$ from `brainRigidWarp P t T s`. -/
@[simp]
theorem warpImage_brainRigidTransformInv_brainRigidWarp (P : BrainMotionParams) (t T : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) :
    warpImage (brainRigidTransformInv P t T) (brainRigidWarp P t T s) = s := by
  ext x; rw [warpImage_apply, brainRigidWarp_apply, brainRigidTransform_right_inv]

/-- Applying `brainRigidWarp` after `warpImage (brainRigidTransformInv P t T)` recovers $s$. -/
@[simp]
theorem brainRigidWarp_warpImage_brainRigidTransformInv (P : BrainMotionParams) (t T : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) :
    brainRigidWarp P t T (warpImage (brainRigidTransformInv P t T) s) = s := by
  ext y; rw [brainRigidWarp_apply, warpImage_apply, brainRigidTransform_left_inv]

/-- Every rigid brain transformation `brainRigidTransform P t T` preserves Lebesgue volume on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_brainRigidTransform (P : BrainMotionParams) (t T : ℝ) :
    MeasurePreserving (brainRigidTransform P t T) volume volume :=
  (rotMatrix2D (fTimeDep t T P.K₃ * P.α)).measurePreserving.comp
    (measurePreserving_add_right volume (brainTranslationVec P t T))

end BrainRigidMotion

/-! ### 2. Synthetic Abdominal MRI Elastic Navier–Cauchy Motion Model -/

section AbdominalNavierCauchyMotion

/-- Two-dimensional divergence $\nabla \cdot \vec{u} = \partial_0 u_0 + \partial_1 u_1$ of a
vector field $\vec{u} \colon \mathbb{R}^2 \to \mathbb{R}^2$. -/
noncomputable def vecDivergence2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single 0 1) 0 + fderiv ℝ u x (EuclideanSpace.single 1 1) 1

/-- Definitional formula for `vecDivergence2D`. -/
theorem vecDivergence2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vecDivergence2D u x =
      fderiv ℝ u x (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ u x (EuclideanSpace.single 1 1) 1 := by rfl

/-- Two-dimensional gradient $\nabla \varphi = (\partial_0 \varphi, \partial_1 \varphi)$ of a
scalar field $\varphi \colon \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def scalarGradient2D (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![fderiv ℝ φ x (EuclideanSpace.single 0 1), fderiv ℝ φ x (EuclideanSpace.single 1 1)]

/-- Definitional formula for `scalarGradient2D`. -/
theorem scalarGradient2D_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarGradient2D φ x =
      WithLp.toLp 2
        ![fderiv ℝ φ x (EuclideanSpace.single 0 1), fderiv ℝ φ x (EuclideanSpace.single 1 1)] := by
  rfl

/-- First coordinate of `scalarGradient2D φ x`. -/
@[simp, grind =]
theorem scalarGradient2D_apply_zero (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarGradient2D φ x 0 = fderiv ℝ φ x (EuclideanSpace.single 0 1) := by rfl

/-- Second coordinate of `scalarGradient2D φ x`. -/
@[simp, grind =]
theorem scalarGradient2D_apply_one (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarGradient2D φ x 1 = fderiv ℝ φ x (EuclideanSpace.single 1 1) := by rfl

/-- Two-dimensional vector Laplacian $\Delta \vec{u} = \partial_0^2 \vec{u} + \partial_1^2 \vec{u}$
of a vector field $\vec{u} \colon \mathbb{R}^2 \to \mathbb{R}^2$. -/
noncomputable def vecLaplacian2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)

/-- Definitional formula for `vecLaplacian2D`. -/
theorem vecLaplacian2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vecLaplacian2D u x =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) := by rfl

/-- Static two-dimensional Navier–Cauchy differential operator
$\mathcal{L}_{\mu, \lambda}(\vec{u}) = \mu \Delta \vec{u} + (\lambda + \mu)\nabla(\nabla \cdot
\vec{u})$ with Lamé parameters $(\mu, \lambda)$. -/
noncomputable def navierCauchyOp (μ lam : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  μ • vecLaplacian2D u x + (lam + μ) • scalarGradient2D (vecDivergence2D u) x

/-- Definitional formula for `navierCauchyOp`. -/
theorem navierCauchyOp_def (μ lam : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    navierCauchyOp μ lam u x =
      μ • vecLaplacian2D u x + (lam + μ) • scalarGradient2D (vecDivergence2D u) x := by rfl

/-- Linearized Cauchy strain tensor components
$\varepsilon_{i, j}(\vec{u})(x) = \frac{1}{2}(\partial_j u_i(x) + \partial_i u_j(x))$. -/
noncomputable def cauchyStrain2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : ℝ :=
  (fderiv ℝ u x (EuclideanSpace.single j 1) i + fderiv ℝ u x (EuclideanSpace.single i 1) j) / 2

/-- Definitional formula for `cauchyStrain2D`. -/
theorem cauchyStrain2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    cauchyStrain2D u x i j =
      (fderiv ℝ u x (EuclideanSpace.single j 1) i +
        fderiv ℝ u x (EuclideanSpace.single i 1) j) / 2 := by rfl

/-- Symmetry of the linearized Cauchy strain tensor: $\varepsilon_{i,j}(\vec{u}) =
\varepsilon_{j,i}(\vec{u})$. -/
theorem cauchyStrain2D_symm (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    cauchyStrain2D u x i j = cauchyStrain2D u x j i := by simp [cauchyStrain2D_def, add_comm]

/-- Linear elastic strain energy density
$W_{\mu, \lambda}(\vec{u})(x) = 2\mu \sum_{i, j} \varepsilon_{i,j}(\vec{u})(x)^2 +
\lambda (\nabla \cdot \vec{u}(x))^2$. -/
noncomputable def navierCauchyEnergyDensity (μ lam : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * μ * ∑ i : Fin 2, ∑ j : Fin 2, (cauchyStrain2D u x i j) ^ 2 +
    lam * (vecDivergence2D u x) ^ 2

/-- Definitional formula for `navierCauchyEnergyDensity`. -/
theorem navierCauchyEnergyDensity_def (μ lam : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    navierCauchyEnergyDensity μ lam u x =
      2 * μ * ∑ i : Fin 2, ∑ j : Fin 2, (cauchyStrain2D u x i j) ^ 2 +
        lam * (vecDivergence2D u x) ^ 2 := by rfl

private lemma contDiff_one_fderiv_apply
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ 2 u) (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y v) :=
  (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).contDiff.comp
    (hu.fderiv_right (m := 1) (by norm_num))

private lemma differentiable_vecDivergence2D
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (vecDivergence2D u) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable.comp
    ((contDiff_one_fderiv_apply hu (EuclideanSpace.single 0 1)).differentiable one_ne_zero)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).differentiable.comp
      ((contDiff_one_fderiv_apply hu (EuclideanSpace.single 1 1)).differentiable one_ne_zero))

/-- Additivity of `vecDivergence2D` for $C^2$ vector fields. -/
theorem vecDivergence2D_add {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (x : EuclideanSpace ℝ (Fin 2)) :
    vecDivergence2D (u₁ + u₂) x = vecDivergence2D u₁ x + vecDivergence2D u₂ x := by
  have hd₁ : DifferentiableAt ℝ u₁ x := (hu₁.differentiable (by norm_num)).differentiableAt
  have hd₂ : DifferentiableAt ℝ u₂ x := (hu₂.differentiable (by norm_num)).differentiableAt
  simp only [vecDivergence2D_def, fderiv_add hd₁ hd₂, add_apply, PiLp.add_apply]; ring

/-- Scalar homogeneity of `vecDivergence2D`. -/
theorem vecDivergence2D_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vecDivergence2D (r • u) x = r * vecDivergence2D u x := by
  simp only [vecDivergence2D_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Additivity of `scalarGradient2D` for differentiable scalar fields. -/
theorem scalarGradient2D_add {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hφ₁ : DifferentiableAt ℝ φ₁ x) (hφ₂ : DifferentiableAt ℝ φ₂ x) :
    scalarGradient2D (φ₁ + φ₂) x = scalarGradient2D φ₁ x + scalarGradient2D φ₂ x := by
  ext i; fin_cases i <;> simp [scalarGradient2D_def, fderiv_add hφ₁ hφ₂]

/-- Scalar homogeneity of `scalarGradient2D`. -/
theorem scalarGradient2D_smul (r : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarGradient2D (r • φ) x = r • scalarGradient2D φ x := by
  ext i; fin_cases i <;> simp [scalarGradient2D_def, fderiv_const_smul_field]

/-- Additivity of `vecLaplacian2D` for $C^2$ vector fields. -/
theorem vecLaplacian2D_add {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (x : EuclideanSpace ℝ (Fin 2)) :
    vecLaplacian2D (u₁ + u₂) x = vecLaplacian2D u₁ x + vecLaplacian2D u₂ x := by
  have hd₁ : Differentiable ℝ u₁ := hu₁.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ u₂ := hu₂.differentiable (by norm_num)
  have hfun (v : EuclideanSpace ℝ (Fin 2)) :
      (fun y ↦ fderiv ℝ (u₁ + u₂) y v) =
        (fun y ↦ fderiv ℝ u₁ y v) + (fun y ↦ fderiv ℝ u₂ y v) := by
    ext y; simp [fderiv_add (hd₁ y) (hd₂ y)]
  have h01 := ((contDiff_one_fderiv_apply hu₁ (EuclideanSpace.single 0 1)).differentiable
    one_ne_zero) x
  have h02 := ((contDiff_one_fderiv_apply hu₂ (EuclideanSpace.single 0 1)).differentiable
    one_ne_zero) x
  have h11 := ((contDiff_one_fderiv_apply hu₁ (EuclideanSpace.single 1 1)).differentiable
    one_ne_zero) x
  have h12 := ((contDiff_one_fderiv_apply hu₂ (EuclideanSpace.single 1 1)).differentiable
    one_ne_zero) x
  rw [vecLaplacian2D_def, hfun (EuclideanSpace.single 0 1), hfun (EuclideanSpace.single 1 1),
    fderiv_add h01 h02, fderiv_add h11 h12, add_apply, add_apply,
    vecLaplacian2D_def, vecLaplacian2D_def]
  abel

/-- Scalar homogeneity of `vecLaplacian2D`. -/
theorem vecLaplacian2D_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vecLaplacian2D (r • u) x = r • vecLaplacian2D u x := by
  have hfun (v : EuclideanSpace ℝ (Fin 2)) :
      (fun y ↦ fderiv ℝ (r • u) y v) = r • (fun y ↦ fderiv ℝ u y v) := by
    ext y; simp [fderiv_const_smul_field]
  rw [vecLaplacian2D_def, hfun, hfun, fderiv_const_smul_field, fderiv_const_smul_field,
    Pi.smul_apply, Pi.smul_apply, smul_apply, smul_apply, ← smul_add, vecLaplacian2D_def]

/-- Additivity of the Navier–Cauchy differential operator `navierCauchyOp` for $C^2$ vector
fields. -/
theorem navierCauchyOp_add (μ lam : ℝ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (x : EuclideanSpace ℝ (Fin 2)) :
    navierCauchyOp μ lam (u₁ + u₂) x = navierCauchyOp μ lam u₁ x + navierCauchyOp μ lam u₂ x := by
  have hdiv : vecDivergence2D (u₁ + u₂) = vecDivergence2D u₁ + vecDivergence2D u₂ :=
    funext (vecDivergence2D_add hu₁ hu₂)
  rw [navierCauchyOp_def, vecLaplacian2D_add hu₁ hu₂ x, hdiv,
    scalarGradient2D_add ((differentiable_vecDivergence2D hu₁) x)
      ((differentiable_vecDivergence2D hu₂) x),
    smul_add, smul_add, navierCauchyOp_def, navierCauchyOp_def]
  abel

/-- Scalar homogeneity of the Navier–Cauchy differential operator `navierCauchyOp`. -/
theorem navierCauchyOp_smul (μ lam r : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    navierCauchyOp μ lam (r • u) x = r • navierCauchyOp μ lam u x := by
  have hdiv : vecDivergence2D (r • u) = r • vecDivergence2D u :=
    funext (vecDivergence2D_smul r u)
  rw [navierCauchyOp_def, vecLaplacian2D_smul r u x, hdiv, scalarGradient2D_smul,
    smul_comm μ r, smul_comm (lam + μ) r, ← smul_add, navierCauchyOp_def]

/-- Nonnegativity of `navierCauchyEnergyDensity` whenever $\mu \ge 0$ and $\lambda \ge 0$. -/
theorem navierCauchyEnergyDensity_nonneg {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ navierCauchyEnergyDensity μ lam u x := by
  rw [navierCauchyEnergyDensity_def]
  have hsum : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, (cauchyStrain2D u x i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Strict positivity of `navierCauchyEnergyDensity` whenever $\mu > 0$, $\lambda \ge 0$, and the
Cauchy strain tensor `cauchyStrain2D u x` is nonzero. -/
theorem navierCauchyEnergyDensity_pos_of_cauchyStrain2D_ne_zero {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hstrain : cauchyStrain2D u x ≠ 0) :
    0 < navierCauchyEnergyDensity μ lam u x := by
  have hex : ∃ i j : Fin 2, cauchyStrain2D u x i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hstrain (funext fun i ↦ funext fun j ↦ hall i j)
  rcases hex with ⟨i₀, j₀, hij⟩
  have hsum_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2, (cauchyStrain2D u x i j) ^ 2 := by
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hij) (le_trans ?_
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i₀)))
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (cauchyStrain2D u x i₀ j)) (Finset.mem_univ j₀)
  rw [navierCauchyEnergyDensity_def]
  have h1 : 0 < 2 * μ * ∑ i : Fin 2, ∑ j : Fin 2, (cauchyStrain2D u x i j) ^ 2 := by positivity
  have h2 : 0 ≤ lam * (vecDivergence2D u x) ^ 2 := by positivity
  linarith

/-- Free-slip boundary condition on $\partial\Omega = \mathrm{frontier}\,\Omega$:
$\vec{n}(x) \cdot \vec{u}(x) = 0$ and $\partial_{\vec{n}} \vec{u}(x) = D\vec{u}(x)\vec{n}(x) = 0$
for all $x \in \mathrm{frontier}\,\Omega$. -/
def SatisfiesFreeSlipBC (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x ∈ frontier Ω, inner ℝ (n x) (u x) = 0 ∧ fderiv ℝ u x (n x) = 0

/-- Definitional formula for `SatisfiesFreeSlipBC`. -/
theorem satisfiesFreeSlipBC_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesFreeSlipBC Ω n u ↔
      ∀ x ∈ frontier Ω, inner ℝ (n x) (u x) = 0 ∧ fderiv ℝ u x (n x) = 0 := by rfl

/-- Free-slip boundary conditions are preserved under addition of boundary-differentiable fields. -/
theorem SatisfiesFreeSlipBC.add {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {n u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hd₁ : ∀ x ∈ frontier Ω, DifferentiableAt ℝ u₁ x)
    (hd₂ : ∀ x ∈ frontier Ω, DifferentiableAt ℝ u₂ x)
    (h₁ : SatisfiesFreeSlipBC Ω n u₁) (h₂ : SatisfiesFreeSlipBC Ω n u₂) :
    SatisfiesFreeSlipBC Ω n (u₁ + u₂) := by
  intro x hx
  rcases h₁ x hx with ⟨hin₁, hder₁⟩; rcases h₂ x hx with ⟨hin₂, hder₂⟩
  exact ⟨by simp [inner_add_right, hin₁, hin₂],
    by simp [fderiv_add (hd₁ x hx) (hd₂ x hx), hder₁, hder₂]⟩

/-- Free-slip boundary conditions are preserved under scalar multiplication. -/
theorem SatisfiesFreeSlipBC.smul {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {n u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (r : ℝ) (hu : SatisfiesFreeSlipBC Ω n u) :
    SatisfiesFreeSlipBC Ω n (r • u) := by
  intro x hx; rcases hu x hx with ⟨hin, hder⟩
  exact ⟨by simp [inner_smul_right, hin], by simp [fderiv_const_smul_field, hder]⟩

/-- Synthetic abdominal MRI deformation map combining quasistatic elastic Navier–Cauchy
displacement $(c \, f(t, K_4)) \vec{u}_0(x)$ with $0.5$-weighted global rigid brain motion
$\frac{1}{2}(U_t^{\mathrm{rigid}}(x) - x)$. -/
noncomputable def abdominalDeformation
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (K₄ : MotionCurveParams) (P : BrainMotionParams)
    (t T : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + (c * fTimeDep t T K₄) • u₀ x + (1 / 2 : ℝ) • (brainRigidTransform P t T x - x)

/-- Function-level definitional formula for `abdominalDeformation`. -/
theorem abdominalDeformation_def
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (K₄ : MotionCurveParams) (P : BrainMotionParams) (t T : ℝ) :
    abdominalDeformation u₀ c K₄ P t T =
      fun x ↦ x + (c * fTimeDep t T K₄) • u₀ x +
        (1 / 2 : ℝ) • (brainRigidTransform P t T x - x) := by rfl

/-- Pointwise evaluation of `abdominalDeformation`. -/
theorem abdominalDeformation_apply
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (K₄ : MotionCurveParams) (P : BrainMotionParams)
    (t T : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    abdominalDeformation u₀ c K₄ P t T x =
      x + (c * fTimeDep t T K₄) • u₀ x + (1 / 2 : ℝ) • (brainRigidTransform P t T x - x) := by rfl

/-- At acquisition start $t = 0$, the synthetic abdominal deformation equals the identity map. -/
@[simp, grind =]
theorem abdominalDeformation_zero
    (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (K₄ : MotionCurveParams) (P : BrainMotionParams) (T : ℝ) :
    abdominalDeformation u₀ c K₄ P 0 T = id := by ext x; simp [abdominalDeformation_apply]

/-- Quasistatic Navier–Cauchy PDE scaling: if $\vec{u}_0$ solves
$\mathcal{L}_{\mu, \lambda}(\vec{u}_0) + \vec{k} = 0$ on $\Omega$, then the time-modulated
elastic displacement $\vec{u}_t = (c \, f(t, K_4)) \vec{u}_0$ solves
$\mathcal{L}_{\mu, \lambda}(\vec{u}_t) + (c \, f(t, K_4)) \vec{k} = 0$ on $\Omega$. -/
theorem navierCauchyOp_quasistatic_scale {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {μ lam c t T : ℝ} {K₄ : MotionCurveParams}
    {u₀ k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hpde : ∀ x ∈ Ω, navierCauchyOp μ lam u₀ x + k x = 0) :
    ∀ x ∈ Ω,
      navierCauchyOp μ lam (fun y ↦ (c * fTimeDep t T K₄) • u₀ y) x +
        (c * fTimeDep t T K₄) • k x = 0 := by
  intro x hx
  have hscale : (fun y ↦ (c * fTimeDep t T K₄) • u₀ y) = (c * fTimeDep t T K₄) • u₀ := rfl
  rw [hscale, navierCauchyOp_smul, ← smul_add, hpde x hx, smul_zero]

/-- Quasistatic preservation of free-slip boundary conditions: if $\vec{u}_0$ satisfies
`SatisfiesFreeSlipBC Ω n u₀`, then $\vec{u}_t = (c \, f(t, K_4)) \vec{u}_0$ satisfies
`SatisfiesFreeSlipBC Ω n u_t` at every time $t$. -/
theorem satisfiesFreeSlipBC_quasistatic_scale {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {n u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (c : ℝ) (K₄ : MotionCurveParams) (t T : ℝ)
    (hbc : SatisfiesFreeSlipBC Ω n u₀) :
    SatisfiesFreeSlipBC Ω n (fun y ↦ (c * fTimeDep t T K₄) • u₀ y) :=
  hbc.smul (c * fTimeDep t T K₄)

/-- Non-vacuity witness for the 2D Navier–Cauchy operators: the pure-shear linear field
$\vec{u}_0(x_0, x_1) = (x_1, x_0)$ is $C^\infty$, divergence-free, harmonic, solves the
homogeneous Navier–Cauchy equation $\mathcal{L}_{\mu, \lambda}(\vec{u}_0) = 0$, and has
strictly positive elastic strain energy density for every $\mu > 0$ and $\lambda \ge 0$. -/
theorem exists_shearField_navierCauchy_zero_energy_pos :
    ∃ u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 2 u₀ ∧
      (∀ x, vecDivergence2D u₀ x = 0) ∧
      (∀ μ lam x, navierCauchyOp μ lam u₀ x = 0) ∧
      (∀ μ lam x, 0 < μ → 0 ≤ lam → 0 < navierCauchyEnergyDensity μ lam u₀ x) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  refine ⟨L, L.contDiff.of_le le_top, ?_, ?_, ?_⟩
  · intro x; rw [vecDivergence2D_def, L.fderiv]; simp [L]
  · intro μ lam x
    have hdiv : vecDivergence2D L = 0 := funext fun y ↦ by
      rw [vecDivergence2D_def, L.fderiv]; simp [L]
    have hlap : vecLaplacian2D L x = 0 := by
      have h0 : (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 0 1)) =
          fun _ ↦ L (EuclideanSpace.single 0 1) := by ext y; rw [L.fderiv]
      have h1 : (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 1 1)) =
          fun _ ↦ L (EuclideanSpace.single 1 1) := by ext y; rw [L.fderiv]
      rw [vecLaplacian2D_def, h0, h1, fderiv_const_apply, fderiv_const_apply]; simp
    rw [navierCauchyOp_def, hlap, hdiv]
    ext i; fin_cases i <;> simp [scalarGradient2D_def]
  · intro μ lam x hμ hlam
    refine navierCauchyEnergyDensity_pos_of_cauchyStrain2D_ne_zero hμ hlam fun hzero ↦ ?_
    have h01 := congrFun (congrFun hzero 0) 1
    rw [cauchyStrain2D_def, L.fderiv] at h01
    simp [L] at h01

end AbdominalNavierCauchyMotion

end Papers.arxiv_2404_07576
