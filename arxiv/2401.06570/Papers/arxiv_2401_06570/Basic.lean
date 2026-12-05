module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AxisAngle
public import PaperLib.Algebra.Quaternion.Biquaternion
public import PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
public import Mathlib.Analysis.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Algebra.Quaternion.ComplexSubfield
import TauCeti.Analysis.Normed.Module.Ball.Action

/-!
# Quaternionic Cross-Ratios, Projective Lines, and Discrete Connections

Foundational definitions and algebraic lemmas for Joseph Cho, Katrin Leschke, and Yuta Ogata,
*Discrete constant mean curvature cylinders and isothermic tori* (`arXiv:2401.06570v1`,
`CLO_discTori.tex`, Section 2.1–2.2).

## Main declarations

- `quatI`, `quatJ`, `quatK`, `imagSpace`: standard imaginary unit quaternions in `ℍ` and the
  pure-imaginary subspace `\mathrm{Im}\,\mathbb{H} \cong \mathbb{R}^3`.
- `quatCrossRatio`: non-commutative cross-ratio `(a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹`
  over any `DivisionRing`, together with central-value symmetries and algebraic identities
  (`divisionRing_isothermic_identities`).
- `HP1`, `toHP1`, `hp1FromVec`, `actHP1`, `frameMat`, `frameMatInv`, `pairProj`: lifts of
  quaternions into the canonical projective line `TauCeti.QuaternionicProjectiveSpace 1` (`HP¹`),
  left matrix actions on `HP¹`, gauge frames `G = (e \; \psi)`, and pair projections `\pi_{a,b}`.
- `DiscreteConnection`, `gaugeAction`, `gaugeActionHP1`, `IsFlatMatrixQuad`, `IsFlatHP1Quad`,
  `IsParallelSurfaceSection`, `IsParallelCurveSection`, `gaugeAction_isFlatMatrixQuad`,
  `gaugeActionHP1_isFlatHP1Quad`, `gaugeActionHP1_isParallelSurfaceSection`: discrete connections
  on `ℤ × ℤ` and `ℤ`, gauge transformations, flatness on elementary quadrilaterals, and parallel
  sections.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`):
  - Section 2.1 (lines 262–316, Figure ): discrete bundles, discrete
    connections, gauge actions, flatness on elementary quadrilaterals, and parallel sections.
  - Section 2.2 (lines 431–486, , , ):
    quaternionic cross-ratio, projective lift `f \mapsto [f : 1] \in \mathbb{HP}^1`, frame
    matrices `G = (e \; \psi)`, and projective transformations induced by `M₂(ℍ)`.

## Formalization Notes

None in this foundational module.
-/

@[expose] public section

open Metric MulOpposite
open scoped Quaternion RightActions

namespace Papers.arxiv_2401_06570

/-! ### 1. Quaternionic basis elements and pure imaginary space -/

section QuatHelpers

/-- Standard quaternion imaginary unit `i`. -/
def quatI : ℍ := ⟨0, 1, 0, 0⟩

/-- Standard quaternion imaginary unit `j`. -/
def quatJ : ℍ := ⟨0, 0, 1, 0⟩

/-- Standard quaternion imaginary unit `k = i * j`. -/
def quatK : ℍ := ⟨0, 0, 0, 1⟩

@[simp] theorem quatI_re : quatI.re = 0 := rfl
@[simp] theorem quatI_imI : quatI.imI = 1 := rfl
@[simp] theorem quatI_imJ : quatI.imJ = 0 := rfl
@[simp] theorem quatI_imK : quatI.imK = 0 := rfl
@[simp] theorem quatJ_re : quatJ.re = 0 := rfl
@[simp] theorem quatJ_imI : quatJ.imI = 0 := rfl
@[simp] theorem quatJ_imJ : quatJ.imJ = 1 := rfl
@[simp] theorem quatJ_imK : quatJ.imK = 0 := rfl
@[simp] theorem quatK_re : quatK.re = 0 := rfl
@[simp] theorem quatK_imI : quatK.imI = 0 := rfl
@[simp] theorem quatK_imJ : quatK.imJ = 0 := rfl
@[simp] theorem quatK_imK : quatK.imK = 1 := rfl
@[simp] theorem quatI_normSq : quatI.normSq = 1 := by simp [Quaternion.normSq_def', quatI]
@[simp] theorem quatJ_normSq : quatJ.normSq = 1 := by simp [Quaternion.normSq_def', quatJ]
@[simp] theorem quatK_normSq : quatK.normSq = 1 := by simp [Quaternion.normSq_def', quatK]

/-- Squaring `i` gives `-1`. -/
@[simp, grind =]
theorem quatI_sq : quatI * quatI = -1 := by ext <;> simp [quatI]

/-- Squaring `j` gives `-1`. -/
@[simp, grind =]
theorem quatJ_sq : quatJ * quatJ = -1 := by ext <;> simp [quatJ]

/-- Squaring `k` gives `-1`. -/
@[simp, grind =]
theorem quatK_sq : quatK * quatK = -1 := by ext <;> simp [quatK]

/-- `i * j = k`. -/
@[simp, grind =]
theorem quatI_mul_quatJ : quatI * quatJ = quatK := by ext <;> simp [quatI, quatJ, quatK]

/-- `j * i = -k`. -/
@[simp, grind =]
theorem quatJ_mul_quatI : quatJ * quatI = -quatK := by ext <;> simp [quatI, quatJ, quatK]

/-- `j * k = i`. -/
@[simp, grind =]
theorem quatJ_mul_quatK : quatJ * quatK = quatI := by ext <;> simp [quatI, quatJ, quatK]

/-- `k * j = -i`. -/
@[simp, grind =]
theorem quatK_mul_quatJ : quatK * quatJ = -quatI := by ext <;> simp [quatI, quatJ, quatK]

/-- `k * i = j`. -/
@[simp, grind =]
theorem quatK_mul_quatI : quatK * quatI = quatJ := by ext <;> simp [quatI, quatJ, quatK]

/-- `i * k = -j`. -/
@[simp, grind =]
theorem quatI_mul_quatK : quatI * quatK = -quatJ := by ext <;> simp [quatI, quatJ, quatK]

/-- `i ≠ 0` in `ℍ`. -/
@[simp]
theorem quatI_ne_zero : quatI ≠ 0 := by
  intro h; have := congrArg QuaternionAlgebra.imI h; simp [quatI] at this

/-- `j ≠ 0` in `ℍ`. -/
@[simp]
theorem quatJ_ne_zero : quatJ ≠ 0 := by
  intro h; have := congrArg QuaternionAlgebra.imJ h; simp [quatJ] at this

/-- `k ≠ 0` in `ℍ`. -/
@[simp]
theorem quatK_ne_zero : quatK ≠ 0 := by
  intro h; have := congrArg QuaternionAlgebra.imK h; simp [quatK] at this

/-- Coercion of `Complex.I` into `ℍ` agrees with `quatI`. -/
theorem coeComplex_quatI : ((Complex.I : ℂ) : ℍ) = quatI := by ext <;> simp [quatI]

/-- Conjugation law for moving a complex quaternion past `j`: `z * j = j * conj z`. -/
theorem coeComplex_mul_quatJ (z : ℂ) : (z : ℍ) * quatJ = quatJ * (star z : ℂ) := by
  ext <;> simp [quatJ]

/-- Conjugation law `j * z = conj z * j` for complex `z`. -/
theorem quatJ_mul_coeComplex (z : ℂ) : quatJ * (z : ℍ) = (star z : ℂ) * quatJ := by
  ext <;> simp [quatJ]

/-- Inversion commutes with the embedding `ℂ → ℍ`. -/
theorem inv_coeComplex (z : ℂ) : ((z : ℍ))⁻¹ = ((z⁻¹ : ℂ) : ℍ) := by
  by_cases hz : z = 0
  · simp [hz]
  · apply inv_eq_of_mul_eq_one_right
    rw [← Quaternion.coeComplex_mul, mul_inv_cancel₀ hz, Quaternion.coeComplex_one]

/-- The quaternionic norm restricts to the complex norm on `ℂ ↪ ℍ`. -/
theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  have hns : Quaternion.normSq (z : ℍ) = Complex.normSq z := by
    simp [Quaternion.normSq_def', Complex.normSq_apply, sq]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← Quaternion.normSq_eq_norm_mul_self, hns, Complex.normSq_eq_norm_sq, sq]

/-- Pure imaginary quaternions `\mathrm{Im}\,\mathbb{H} \cong \mathbb{R}^3`. -/
def imagSpace : Set ℍ := {q : ℍ | q.IsPure}

/-- Membership in `imagSpace` is equivalent to `q.re = 0`. -/
theorem mem_imagSpace_iff {q : ℍ} : q ∈ imagSpace ↔ q.re = 0 :=
  Quaternion.isPure_iff

/-- `i ∈ imagSpace`. -/
@[simp]
theorem quatI_mem_imagSpace : quatI ∈ imagSpace := by simp [mem_imagSpace_iff, quatI]

/-- `j ∈ imagSpace`. -/
@[simp]
theorem quatJ_mem_imagSpace : quatJ ∈ imagSpace := by simp [mem_imagSpace_iff, quatJ]

/-- `k ∈ imagSpace`. -/
@[simp]
theorem quatK_mem_imagSpace : quatK ∈ imagSpace := by simp [mem_imagSpace_iff, quatK]

/-- Squared Euclidean distance of pure imaginary quaternions expressed as `-(p - q)^2`. -/
theorem normSq_sub_eq_sq_neg_of_pure {p q : ℍ} (hp : p.IsPure) (hq : q.IsPure) :
    ((p - q).normSq : ℍ) = -((p - q) ^ 2) := by
  have hpq : (p - q).IsPure := hp.sub hq
  rw [hpq.sq_eq_neg_normSq, neg_neg]

/-- Inverse of a pure imaginary quaternion: `q⁻¹ = -q / |q|²`. -/
theorem inv_eq_neg_div_normSq_of_pure {q : ℍ} (hq : q.IsPure) :
    q⁻¹ = -((q.normSq)⁻¹ • q) := by
  by_cases h0 : q = 0
  · simp [h0]
  · have hns : q.normSq ≠ 0 := mt Quaternion.normSq_eq_zero.mp h0
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, mul_smul_comm, ← sq, hq.sq_eq_neg_normSq, smul_neg, neg_neg,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, inv_mul_cancel₀ hns,
      Quaternion.coe_one]

/-- Inverse of a difference of pure imaginary quaternions. -/
theorem inv_sub_eq_neg_div_normSq_of_pure {p q : ℍ} (hp : p.IsPure) (hq : q.IsPure) :
    (p - q)⁻¹ = -(((p - q).normSq)⁻¹ • (p - q)) :=
  inv_eq_neg_div_normSq_of_pure (hp.sub hq)

/-- General quaternionic inverse `q⁻¹ = star q / |q|²`. -/
theorem inv_eq_star_div_normSq (q : ℍ) : q⁻¹ = (q.normSq)⁻¹ • star q := by
  by_cases h0 : q = 0
  · simp [h0]
  · have hns : q.normSq ≠ 0 := mt Quaternion.normSq_eq_zero.mp h0
    have hms : q * star q = (q.normSq : ℍ) := by
      ext <;> simp [Quaternion.normSq_def', sq] <;> ring
    apply inv_eq_of_mul_eq_one_right
    rw [mul_smul_comm, hms, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
      inv_mul_cancel₀ hns, Quaternion.coe_one]

/-- Characterization of `S³` (`Metric.sphere 0 1`) via unit norm-squared. -/
theorem normSq_eq_one_iff_mem_sphere {q : ℍ} :
    q.normSq = 1 ↔ q ∈ sphere (0 : ℍ) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg q) zero_le_one, one_pow,
    sq, Quaternion.normSq_eq_norm_mul_self]

end QuatHelpers

/-! ### 2. Non-commutative cross-ratio over division rings -/

section CrossRatio

variable {D : Type*} [DivisionRing D]

/-- Non-commutative cross-ratio `(a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹`. -/
def quatCrossRatio (a b c d : D) : D :=
  (a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹

theorem quatCrossRatio_def (a b c d : D) :
    quatCrossRatio a b c d = (a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹ :=
  rfl

private theorem inv_commutes_of_commutes {r : D} (hrz : ∀ z : D, r * z = z * r) (hr : r ≠ 0)
    (z : D) : r⁻¹ * z = z * r⁻¹ := by
  have := congrArg (fun w ↦ r⁻¹ * w * r⁻¹) (hrz z).symm
  simpa [mul_assoc, hr] using this

/-- Cyclic shift by two pairs preserves central cross-ratios. -/
theorem quatCrossRatio_swap_pairs_of_central {a b c d r : D}
    (hrz : ∀ z : D, r * z = z * r) (hr : r ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hcr : quatCrossRatio a b c d = r) :
    quatCrossRatio c d a b = r := by
  have h0 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h2 : c - d ≠ 0 := sub_ne_zero.mpr hcd
  have h3 : d - a ≠ 0 := sub_ne_zero.mpr hda
  have hinv_rev : (d - a) * (c - d)⁻¹ * (b - c) * (a - b)⁻¹ = r⁻¹ := by
    have hinv := congrArg (·⁻¹) hcr
    simpa [quatCrossRatio_def, mul_inv_rev, mul_assoc] using hinv
  have hstep : (c - d) * (d - a)⁻¹ = (b - c) * (a - b)⁻¹ * r := by
    have hmul := congrArg (fun x ↦ (c - d) * (d - a)⁻¹ * x * r) hinv_rev
    have hl : (c - d) * (d - a)⁻¹ * ((d - a) * (c - d)⁻¹ * (b - c) * (a - b)⁻¹) * r =
        (b - c) * (a - b)⁻¹ * r := by
      calc
        (c - d) * (d - a)⁻¹ * ((d - a) * (c - d)⁻¹ * (b - c) * (a - b)⁻¹) * r
          = (c - d) * ((d - a)⁻¹ * (d - a)) * (c - d)⁻¹ * (b - c) * (a - b)⁻¹ * r := by
            simp only [mul_assoc]
        _ = (c - d) * (c - d)⁻¹ * (b - c) * (a - b)⁻¹ * r := by
            rw [inv_mul_cancel₀ h3, mul_one]
        _ = (b - c) * (a - b)⁻¹ * r := by
            rw [mul_inv_cancel₀ h2, one_mul, mul_assoc]
    have hrr : (c - d) * (d - a)⁻¹ * r⁻¹ * r = (c - d) * (d - a)⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
    exact hrr.symm.trans (hmul.symm.trans hl)
  calc
    quatCrossRatio c d a b
      = (c - d) * (d - a)⁻¹ * (a - b) * (b - c)⁻¹ := rfl
    _ = ((b - c) * (a - b)⁻¹ * r) * (a - b) * (b - c)⁻¹ := by rw [hstep]
    _ = (b - c) * ((a - b)⁻¹ * (r * (a - b))) * (b - c)⁻¹ := by simp only [mul_assoc]
    _ = (b - c) * (((a - b)⁻¹ * (a - b)) * r) * (b - c)⁻¹ := by
        rw [hrz (a - b)]; simp only [mul_assoc]
    _ = (b - c) * r * (b - c)⁻¹ := by rw [inv_mul_cancel₀ h0, one_mul]
    _ = (b - c) * (b - c)⁻¹ * r := by rw [mul_assoc, hrz (b - c)⁻¹, ← mul_assoc]
    _ = r := by rw [mul_inv_cancel₀ h1, one_mul]

/-- Swapping `b` and `d` inverts the cross-ratio. -/
theorem quatCrossRatio_swap_bd {a b c d r : D} (hcr : quatCrossRatio a b c d = r) :
    quatCrossRatio a d c b = r⁻¹ := by
  have hmul : (d - a) * (c - d)⁻¹ * (b - c) * (a - b)⁻¹ = r⁻¹ := by
    have hinv := congrArg (·⁻¹) hcr
    simpa [quatCrossRatio_def, mul_inv_rev, mul_assoc] using hinv
  calc
    quatCrossRatio a d c b
      = (a - d) * (d - c)⁻¹ * (c - b) * (b - a)⁻¹ := rfl
    _ = (d - a) * (c - d)⁻¹ * (b - c) * (a - b)⁻¹ := by
        rw [← neg_sub d a, ← neg_sub c d, ← neg_sub b c, ← neg_sub a b]
        simp only [inv_neg, neg_mul, mul_neg, neg_neg]
    _ = r⁻¹ := hmul

/-- Key algebraic lemma for isothermic quadrilaterals in any division ring:
if `x + y + z + w = 0` with nonzero edges and central `x * y⁻¹ * z * w⁻¹ = a⁻¹ * b`, then the dual
edges `ωij = a⁻¹ * x⁻¹`, `ωjk = b⁻¹ * y⁻¹`, `ωkl = a⁻¹ * z⁻¹`, `ωli = b⁻¹ * w⁻¹` satisfy closure,
both flatness identities, and the same cross-ratio `a⁻¹ * b`. -/
theorem divisionRing_isothermic_identities {x y z w a b : D}
    (ha_z : ∀ u : D, a * u = u * a) (hb_z : ∀ u : D, b * u = u * b)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hsum : x + y + z + w = 0)
    (hcr : x * y⁻¹ * z * w⁻¹ = a⁻¹ * b) :
    let ωij := a⁻¹ * x⁻¹
    let ωjk := b⁻¹ * y⁻¹
    let ωkl := a⁻¹ * z⁻¹
    let ωli := b⁻¹ * w⁻¹
    (ωij + ωjk + ωkl + ωli = 0) ∧
    (y * ωij = z * ωli) ∧
    (ωjk * x = ωkl * w) ∧
    (ωij * ωjk⁻¹ * ωkl * ωli⁻¹ = a⁻¹ * b) := by
  intro ωij ωjk ωkl ωli
  have hai_z : ∀ u : D, a⁻¹ * u = u * a⁻¹ := inv_commutes_of_commutes ha_z ha
  have hbi_z : ∀ u : D, b⁻¹ * u = u * b⁻¹ := inv_commutes_of_commutes hb_z hb
  set r := a⁻¹ * b
  have hr_z : ∀ u : D, r * u = u * r := fun u ↦ by
    simp only [r, mul_assoc, hb_z u, ← mul_assoc (a⁻¹) u b, hai_z u]
  have hr0 : r ≠ 0 := mul_ne_zero (inv_ne_zero ha) hb
  have hy_z_w : y * ωij = z * ωli := by
    have hmul := congrArg (fun u ↦ y * x⁻¹ * u) hcr
    have hl : y * x⁻¹ * (x * y⁻¹ * z * w⁻¹) = z * w⁻¹ := by
      simp only [mul_assoc]
      rw [inv_mul_cancel_left₀ hx, mul_inv_cancel_left₀ hy]
    rw [hl] at hmul
    have hmul2 := congrArg (b⁻¹ * ·) hmul
    calc
      y * ωij
        = y * (a⁻¹ * x⁻¹) := rfl
      _ = b⁻¹ * (b * (y * (a⁻¹ * x⁻¹))) := by rw [inv_mul_cancel_left₀ hb]
      _ = b⁻¹ * (y * x⁻¹ * (a⁻¹ * b)) := by
          congr 1
          calc
            b * (y * (a⁻¹ * x⁻¹))
              = (b * y) * (a⁻¹ * x⁻¹) := by rw [← mul_assoc]
            _ = (y * b) * (a⁻¹ * x⁻¹) := by rw [hb_z y]
            _ = y * (b * (a⁻¹ * x⁻¹)) := by rw [mul_assoc]
            _ = y * ((a⁻¹ * x⁻¹) * b) := by rw [hb_z (a⁻¹ * x⁻¹)]
            _ = y * ((x⁻¹ * a⁻¹) * b) := by rw [hai_z x⁻¹]
            _ = y * x⁻¹ * (a⁻¹ * b) := by simp only [mul_assoc]
      _ = b⁻¹ * (z * w⁻¹) := hmul2.symm
      _ = z * (b⁻¹ * w⁻¹) := by rw [← mul_assoc, hbi_z z, mul_assoc]
  set t := y⁻¹ * z
  have h1 : y⁻¹ * x + 1 + t + y⁻¹ * w = 0 := by
    have h := congrArg (y⁻¹ * ·) hsum
    simpa [mul_add, inv_mul_cancel₀ hy, t] using h
  have h2 : y⁻¹ * x * t = r * (y⁻¹ * w) := by
    have hmul := congrArg (fun u ↦ y⁻¹ * u * w) hcr
    have hl : y⁻¹ * (x * y⁻¹ * z * w⁻¹) * w = y⁻¹ * x * t := by
      simp only [mul_assoc]
      rw [inv_mul_cancel₀ hw, mul_one]
    have hrw : y⁻¹ * (r * w) = r * (y⁻¹ * w) := by
      rw [← mul_assoc, ← hr_z y⁻¹, mul_assoc]
    have hmul' : y⁻¹ * (x * y⁻¹ * z * w⁻¹) * w = y⁻¹ * r * w := hmul
    have hrw' : y⁻¹ * r * w = r * (y⁻¹ * w) := by rw [mul_assoc]; exact hrw
    exact hl.symm.trans (hmul'.trans hrw')
  have hlin : (y⁻¹ * x) * (t + r) = -(r * (1 + t)) := by
    have hwx : y⁻¹ * w = -(1 + t) - y⁻¹ * x := by
      have := eq_neg_of_add_eq_zero_right h1
      calc
        y⁻¹ * w = -(y⁻¹ * x + 1 + t) := this
        _ = -(1 + t) - y⁻¹ * x := by abel
    rw [hwx, mul_sub, mul_neg] at h2
    have hleft : y⁻¹ * x * (t + r) = y⁻¹ * x * t + r * (y⁻¹ * x) := by
      rw [mul_add, hr_z (y⁻¹ * x)]
    rw [hleft, h2]
    abel
  by_cases htr : t + r = 0
  · rw [htr, mul_zero] at hlin
    have ht1 : 1 + t = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hlin.symm)).resolve_left hr0
    have ht_neg1 : t = -1 := eq_neg_of_add_eq_zero_right ht1
    have hr_one : r = 1 := by
      have htmp := htr
      rw [ht_neg1] at htmp
      have hneg := eq_neg_of_add_eq_zero_right htmp
      rw [neg_neg] at hneg
      exact hneg
    have hab_eq : a = b := by
      have : a * (a⁻¹ * b) = a * 1 := congrArg (a * ·) hr_one
      simpa [ha] using this.symm
    have hz_eq : z = -y := by
      have := congrArg (y * ·) ht_neg1
      simpa [t, mul_assoc, hy] using this
    have hw_eq : w = -x := by
      rw [hz_eq, add_neg_cancel_right] at hsum
      calc
        w = (x + w) - x := by abel
        _ = 0 - x := by rw [hsum]
        _ = -x := by abel
    subst hab_eq hz_eq hw_eq
    refine ⟨?_, hy_z_w, ?_, ?_⟩
    · simp only [ωij, ωjk, ωkl, ωli, inv_neg, mul_neg]
      abel
    · simp only [ωjk, ωkl, inv_neg, mul_neg, neg_mul, neg_neg]
    · simp only [ωij, ωjk, ωkl, ωli, inv_neg, mul_neg, neg_mul, neg_neg, mul_inv_rev, inv_inv]
      calc
        a⁻¹ * x⁻¹ * (y * a) * (a⁻¹ * y⁻¹) * (x * a)
          = a⁻¹ * x⁻¹ * (y * (a * a⁻¹) * y⁻¹) * (x * a) := by simp only [mul_assoc]
        _ = a⁻¹ * x⁻¹ * (y * y⁻¹) * (x * a) := by rw [mul_inv_cancel₀ ha, mul_one]
        _ = a⁻¹ * (x⁻¹ * x) * a := by rw [mul_inv_cancel₀ hy, mul_one]; simp only [mul_assoc]
        _ = a⁻¹ * a := by rw [inv_mul_cancel₀ hx, mul_one]
  · have hx_rat : y⁻¹ * x = -(r * (1 + t) * (t + r)⁻¹) := by
      have := congrArg (· * (t + r)⁻¹) hlin
      simpa [mul_assoc, htr] using this
    have hw_rat : y⁻¹ * w = -(t * (1 + t) * (t + r)⁻¹) := by
      have hwx : y⁻¹ * w = -(1 + t) - y⁻¹ * x := by
        have := eq_neg_of_add_eq_zero_right h1
        calc
          y⁻¹ * w = -(y⁻¹ * x + 1 + t) := this
          _ = -(1 + t) - y⁻¹ * x := by abel
      rw [hwx, hx_rat, sub_neg_eq_add]
      have hsub : -(1 + t) = -((1 + t) * (t + r) * (t + r)⁻¹) := by
        rw [mul_assoc, mul_inv_cancel₀ htr, mul_one]
      rw [hsub]
      have hnum : -((1 + t) * (t + r)) + r * (1 + t) = -(t * (1 + t)) := by
        rw [mul_add, ← hr_z (1 + t)]
        noncomm_ring
      calc
        -((1 + t) * (t + r) * (t + r)⁻¹) + r * (1 + t) * (t + r)⁻¹
          = (-((1 + t) * (t + r)) + r * (1 + t)) * (t + r)⁻¹ := by
              simp only [neg_mul, add_mul, mul_assoc]
        _ = -(t * (1 + t)) * (t + r)⁻¹ := by rw [hnum]
        _ = -(t * (1 + t) * (t + r)⁻¹) := by rw [neg_mul]
    have ht1 : 1 + t ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul, neg_zero] at hx_rat
      have : x = 0 := by
        have := congrArg (y * ·) hx_rat
        simpa [mul_assoc, hy] using this
      exact hx this
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero hy) hz
    have hcomm_t_tr : t * (t + r) = (t + r) * t := by
      rw [mul_add, add_mul, hr_z t]
    have hcomm_t_tr_inv : (t + r) * t⁻¹ = t⁻¹ * (t + r) := by
      have := congrArg (fun u ↦ t⁻¹ * u * t⁻¹) hcomm_t_tr.symm
      simpa [mul_assoc, ht0] using this.symm
    have hcomm_t_1t : t * (1 + t) = (1 + t) * t := by noncomm_ring
    have hcomm_inv_1t : t⁻¹ * (1 + t)⁻¹ = (1 + t)⁻¹ * t⁻¹ := by
      have := congrArg (·⁻¹) hcomm_t_1t
      simpa [mul_inv_rev] using this.symm
    have hri_all : ∀ u : D, r⁻¹ * u = u * r⁻¹ := inv_commutes_of_commutes hr_z hr0
    have hxy_inv : x⁻¹ * y = -(r⁻¹ * (t + r) * (1 + t)⁻¹) := by
      have hinv := congrArg (·⁻¹) hx_rat
      rw [mul_inv_rev, inv_inv] at hinv
      rw [hinv, inv_neg, mul_inv_rev, mul_inv_rev, inv_inv, neg_inj]
      simp only [mul_assoc]
      rw [← hri_all (1 + t)⁻¹, ← mul_assoc (t + r) r⁻¹ _, ← hri_all (t + r), mul_assoc]
    have hzw_inv : w⁻¹ * y = -(t⁻¹ * (t + r) * (1 + t)⁻¹) := by
      have hinv := congrArg (·⁻¹) hw_rat
      rw [mul_inv_rev, inv_inv] at hinv
      rw [hinv, inv_neg, mul_inv_rev, mul_inv_rev, inv_inv, neg_inj]
      calc
        (t + r) * ((1 + t)⁻¹ * t⁻¹)
          = (t + r) * t⁻¹ * (1 + t)⁻¹ := by rw [← hcomm_inv_1t, mul_assoc]
        _ = t⁻¹ * ((t + r) * (1 + t)⁻¹) := by rw [hcomm_t_tr_inv, mul_assoc]
        _ = t⁻¹ * (t + r) * (1 + t)⁻¹ := by rw [mul_assoc]
    have hzy_inv : z⁻¹ * y = t⁻¹ := by
      simp [t, mul_inv_rev]
    have hsum_ω : ωij + ωjk + ωkl + ωli = 0 := by
      have hmul : b * (ωij + ωjk + ωkl + ωli) * y = 0 := by
        have hba : b * a⁻¹ = r := by rw [hb_z a⁻¹]
        simp only [mul_add, add_mul, ωij, ωjk, ωkl, ωli]
        have term1 : b * (a⁻¹ * x⁻¹) * y = r * (x⁻¹ * y) := by
          rw [← mul_assoc b a⁻¹ x⁻¹, hba, mul_assoc]
        have term2 : b * (b⁻¹ * y⁻¹) * y = 1 := by
          rw [← mul_assoc b b⁻¹ y⁻¹, mul_inv_cancel₀ hb, one_mul, inv_mul_cancel₀ hy]
        have term3 : b * (a⁻¹ * z⁻¹) * y = r * (z⁻¹ * y) := by
          rw [← mul_assoc b a⁻¹ z⁻¹, hba, mul_assoc]
        have term4 : b * (b⁻¹ * w⁻¹) * y = w⁻¹ * y := by
          rw [← mul_assoc b b⁻¹ w⁻¹, mul_inv_cancel₀ hb, one_mul]
        rw [term1, term2, term3, term4, hxy_inv, hzy_inv, hzw_inv]
        have hr1 : r * -(r⁻¹ * (t + r) * (1 + t)⁻¹) = -((t + r) * (1 + t)⁻¹) := by
          rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
        rw [hr1]
        have hrt : r * t⁻¹ = t⁻¹ * r := hr_z t⁻¹
        have h1_eq : (1 : D) = (1 + t) * (1 + t)⁻¹ := (mul_inv_cancel₀ ht1).symm
        have hrt_eq : r * t⁻¹ = t⁻¹ * r * (1 + t) * (1 + t)⁻¹ := by
          rw [mul_assoc (t⁻¹ * r), mul_inv_cancel₀ ht1, mul_one, hrt]
        rw [hrt_eq]
        have hnum_zero : -(t + r) + (1 + t) + t⁻¹ * r * (1 + t) - t⁻¹ * (t + r) = 0 := by
          have hr_conj : t⁻¹ * r * t = r := by
            rw [← hr_z t⁻¹, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
          have htt : t⁻¹ * (t + r) = 1 + t⁻¹ * r := by
            rw [mul_add, inv_mul_cancel₀ ht0]
          calc
            -(t + r) + (1 + t) + t⁻¹ * r * (1 + t) - t⁻¹ * (t + r)
              = -(t + r) + (1 + t) + (t⁻¹ * r + t⁻¹ * r * t) - (1 + t⁻¹ * r) := by
                rw [mul_add, mul_one, htt]
            _ = -(t + r) + (1 + t) + (t⁻¹ * r + r) - (1 + t⁻¹ * r) := by rw [hr_conj]
            _ = 0 := by abel
        calc
          -((t + r) * (1 + t)⁻¹) + 1 + t⁻¹ * r * (1 + t) * (1 + t)⁻¹ +
              -(t⁻¹ * (t + r) * (1 + t)⁻¹)
            = -((t + r) * (1 + t)⁻¹) + (1 + t) * (1 + t)⁻¹ +
                t⁻¹ * r * (1 + t) * (1 + t)⁻¹ + -(t⁻¹ * (t + r) * (1 + t)⁻¹) := by
                  rw [← h1_eq]
          _ = (-(t + r) + (1 + t) + t⁻¹ * r * (1 + t) - t⁻¹ * (t + r)) * (1 + t)⁻¹ := by
                simp only [add_mul, sub_mul, neg_mul]
                abel
          _ = 0 * (1 + t)⁻¹ := by rw [hnum_zero]
          _ = 0 := zero_mul _
      have hm1 := congrArg (b⁻¹ * · * y⁻¹) hmul
      simpa [mul_assoc, hb, hy] using hm1
    have hjk_kl : ωjk * x = ωkl * w := by
      have hl : ωjk * x = b⁻¹ * (y⁻¹ * x) := by simp [ωjk, mul_assoc]
      have hzw : z⁻¹ * w = -((1 + t) * (t + r)⁻¹) := by
        calc
          z⁻¹ * w = (z⁻¹ * y) * (y⁻¹ * w) := by simp [mul_assoc, hy]
          _ = t⁻¹ * -(t * (1 + t) * (t + r)⁻¹) := by rw [hzy_inv, hw_rat]
          _ = -((t⁻¹ * t) * ((1 + t) * (t + r)⁻¹)) := by simp [mul_assoc]
          _ = -((1 + t) * (t + r)⁻¹) := by rw [inv_mul_cancel₀ ht0, one_mul]
      calc
        ωjk * x
          = b⁻¹ * -(r * (1 + t) * (t + r)⁻¹) := by rw [hl, hx_rat]
        _ = -(b⁻¹ * (a⁻¹ * b) * ((1 + t) * (t + r)⁻¹)) := by
            simp only [mul_neg, r, mul_assoc]
        _ = -(a⁻¹ * ((1 + t) * (t + r)⁻¹)) := by
            rw [← mul_assoc b⁻¹ a⁻¹ b, hbi_z a⁻¹, mul_assoc a⁻¹ b⁻¹ b,
              inv_mul_cancel₀ hb, mul_one]
        _ = a⁻¹ * -((1 + t) * (t + r)⁻¹) := (mul_neg _ _).symm
        _ = a⁻¹ * (z⁻¹ * w) := by rw [hzw]
        _ = ωkl * w := by simp [ωkl, mul_assoc]
    have hcr_dual : ωij * ωjk⁻¹ * ωkl * ωli⁻¹ = a⁻¹ * b := by
      have hxyzw : x⁻¹ * y * z⁻¹ * w = r⁻¹ := by
        calc
          x⁻¹ * y * z⁻¹ * w
            = (x⁻¹ * y) * (z⁻¹ * y) * (y⁻¹ * w) := by simp [mul_assoc, hy]
          _ = -(r⁻¹ * (t + r) * (1 + t)⁻¹) * t⁻¹ * -(t * (1 + t) * (t + r)⁻¹) := by
              rw [hxy_inv, hzy_inv, hw_rat]
          _ = r⁻¹ * ((t + r) * ((1 + t)⁻¹ * (t⁻¹ * t) * (1 + t)) * (t + r)⁻¹) := by
              simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
          _ = r⁻¹ * ((t + r) * (t + r)⁻¹) := by
              rw [inv_mul_cancel₀ ht0, mul_one, inv_mul_cancel₀ ht1, mul_one]
          _ = r⁻¹ := by rw [mul_inv_cancel₀ htr, mul_one]
      have hpow : a⁻¹ * (b * (a⁻¹ * b)) * r⁻¹ = a⁻¹ * b := by
        have hrr : a⁻¹ * (b * (a⁻¹ * b)) = r * r := by
          calc
            a⁻¹ * (b * (a⁻¹ * b)) = (a⁻¹ * b) * (a⁻¹ * b) := by simp only [mul_assoc]
            _ = r * r := rfl
        rw [hrr, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
      calc
        ωij * ωjk⁻¹ * ωkl * ωli⁻¹
          = (a⁻¹ * x⁻¹) * (y * b) * (a⁻¹ * z⁻¹) * (w * b) := by
              simp [ωij, ωjk, ωkl, ωli, mul_inv_rev]
        _ = a⁻¹ * (x⁻¹ * y * (b * a⁻¹ * z⁻¹ * w * b)) := by simp only [mul_assoc]
        _ = a⁻¹ * (b * (a⁻¹ * b)) * (x⁻¹ * y * z⁻¹ * w) := by
            have hb1 : b * a⁻¹ * z⁻¹ * w * b = b * (a⁻¹ * b) * (z⁻¹ * w) := by
              have hz1 : z⁻¹ * w * b = b * (z⁻¹ * w) := (hb_z (z⁻¹ * w)).symm
              calc
                b * a⁻¹ * z⁻¹ * w * b
                  = b * a⁻¹ * (z⁻¹ * w * b) := by simp only [mul_assoc]
                _ = b * a⁻¹ * (b * (z⁻¹ * w)) := by rw [hz1]
                _ = b * (a⁻¹ * b) * (z⁻¹ * w) := by simp only [mul_assoc]
            rw [hb1]
            have hxyb : x⁻¹ * y * (b * (a⁻¹ * b) * (z⁻¹ * w)) =
                b * (a⁻¹ * b) * (x⁻¹ * y * (z⁻¹ * w)) := by
              have hcomm_ab : (b * (a⁻¹ * b)) * (x⁻¹ * y) = (x⁻¹ * y) * (b * (a⁻¹ * b)) := by
                calc
                  (b * (a⁻¹ * b)) * (x⁻¹ * y)
                    = b * (a⁻¹ * (b * (x⁻¹ * y))) := by simp only [mul_assoc]
                  _ = b * (a⁻¹ * ((x⁻¹ * y) * b)) := by rw [hb_z (x⁻¹ * y)]
                  _ = b * ((x⁻¹ * y) * a⁻¹ * b) := by
                        rw [← mul_assoc a⁻¹ (x⁻¹ * y) b, hai_z (x⁻¹ * y)]
                  _ = (b * (x⁻¹ * y)) * (a⁻¹ * b) := by simp only [mul_assoc]
                  _ = ((x⁻¹ * y) * b) * (a⁻¹ * b) := by rw [hb_z (x⁻¹ * y)]
                  _ = (x⁻¹ * y) * (b * (a⁻¹ * b)) := by simp only [mul_assoc]
              rw [← mul_assoc (x⁻¹ * y), hcomm_ab.symm, mul_assoc (b * (a⁻¹ * b))]
            rw [hxyb]
            simp only [mul_assoc]
        _ = a⁻¹ * b := by rw [hxyzw, hpow]
    exact ⟨hsum_ω, hy_z_w, hjk_kl, hcr_dual⟩

/-- Reversing `(a, b, c, d) ↦ (b, a, d, c)` preserves central nonzero cross-ratios. -/
theorem quatCrossRatio_reverse_of_central {a b c d r : D}
    (hrz : ∀ z : D, r * z = z * r) (hr : r ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hcr : quatCrossRatio a b c d = r) :
    quatCrossRatio b a d c = r := by
  have hx : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hy : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hz : c - d ≠ 0 := sub_ne_zero.mpr hcd
  have hw : d - a ≠ 0 := sub_ne_zero.mpr hda
  have hsum : (a - b) + (b - c) + (c - d) + (d - a) = 0 := by abel
  have hcr' : (a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹ = 1⁻¹ * r := by
    simpa [quatCrossRatio_def] using hcr
  have h3 : r⁻¹ * (b - c)⁻¹ * (a - b) = (c - d)⁻¹ * (d - a) := by
    obtain ⟨_, _, hjk_kl, _⟩ := divisionRing_isothermic_identities (fun _ ↦ by simp) hrz
      one_ne_zero hr hx hy hz hw hsum hcr'
    simpa [inv_one, one_mul, mul_assoc] using hjk_kl
  have h3_inv : (a - b)⁻¹ * (b - c) * r = (d - a)⁻¹ * (c - d) := by
    have hinv := congrArg (·⁻¹) h3
    simpa [mul_inv_rev, mul_assoc] using hinv
  have hmul3 := congrArg (fun u ↦ (a - b) * u * (b - c)⁻¹) h3_inv
  calc
    quatCrossRatio b a d c
      = (b - a) * (a - d)⁻¹ * (d - c) * (c - b)⁻¹ := rfl
    _ = (a - b) * (d - a)⁻¹ * (c - d) * (b - c)⁻¹ := by
        rw [← neg_sub a b, ← neg_sub d a, ← neg_sub c d, ← neg_sub b c]
        simp only [inv_neg, neg_mul, mul_neg, neg_neg]
    _ = (a - b) * ((d - a)⁻¹ * (c - d)) * (b - c)⁻¹ := by simp only [mul_assoc]
    _ = (a - b) * ((a - b)⁻¹ * (b - c) * r) * (b - c)⁻¹ := hmul3.symm
    _ = ((a - b) * (a - b)⁻¹) * (b - c) * r * (b - c)⁻¹ := by simp only [mul_assoc]
    _ = (b - c) * r * (b - c)⁻¹ := by rw [mul_inv_cancel₀ hx, one_mul]
    _ = (b - c) * (b - c)⁻¹ * r := by rw [mul_assoc, hrz (b - c)⁻¹, ← mul_assoc]
    _ = r := by rw [mul_inv_cancel₀ hy, one_mul]

/-- Cyclic shift by one vertex inverts central nonzero cross-ratios:
`cr(b, c, d, a) = cr(a, b, c, d)⁻¹`. -/
theorem quatCrossRatio_cyclic_of_central {a b c d r : D}
    (hrz : ∀ z : D, r * z = z * r) (hr : r ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hcr : quatCrossRatio a b c d = r) :
    quatCrossRatio b c d a = r⁻¹ :=
  quatCrossRatio_swap_bd (quatCrossRatio_reverse_of_central hrz hr hab hbc hcd hda hcr)

end CrossRatio

/-! ### 3. Quaternionic projective line `HP¹`, 2×2 matrices, and projections -/

section ProjectiveLine

/-- Canonical `HP¹` carrier from `TauCeti.QuaternionicProjectiveSpace 1`. -/
abbrev HP1 : Type := TauCeti.QuaternionicProjectiveSpace 1

/-- An element of `Fin 2 → ℍ` is nonzero iff its `PiLp 2` image is nonzero. -/
lemma withLp_ne_zero_of_ne_zero {v : Fin 2 → ℍ} (hv : v ≠ 0) :
    (WithLp.toLp 2 v : PiLp 2 fun _ : Fin 2 ↦ ℍ) ≠ 0 := by
  intro h
  exact hv ((WithLp.toLp_eq_zero 2).1 h)

/-- Canonical point `[v 0 : v 1] ∈ HP¹` of any nonzero vector `v : Fin 2 → ℍ`. -/
noncomputable def hp1FromVec (v : Fin 2 → ℍ) (hv : v ≠ 0) : HP1 :=
  TauCeti.QuaternionicProjectiveSpace.mk 1
    ⟨NormedSpace.normalize (WithLp.toLp 2 v),
      mem_sphere_zero_iff_norm.2
        (NormedSpace.norm_normalize (withLp_ne_zero_of_ne_zero hv))⟩

/-- Standard lift `ℍ → HP¹`, `f ↦ [f : 1]` (`\psi = (f, 1)^T` in Section 2.2). -/
noncomputable def toHP1 (f : ℍ) : HP1 :=
  hp1FromVec ![f, 1] (fun h ↦ one_ne_zero (congrFun h 1))

/-- Characterization of equality in `HP¹` via right quaternionic scaling. -/
theorem hp1FromVec_eq_iff (u v : Fin 2 → ℍ) (hu : u ≠ 0) (hv : v ≠ 0) :
    hp1FromVec u hu = hp1FromVec v hv ↔ ∃ c : ℍ, c ≠ 0 ∧ ∀ i, v i * c = u i := by
  rw [hp1FromVec, hp1FromVec, TauCeti.QuaternionicProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨q, hq⟩
    have hnu : ‖WithLp.toLp 2 u‖ ≠ 0 :=
      norm_ne_zero_iff.2 (withLp_ne_zero_of_ne_zero hu)
    have hnv : ‖WithLp.toLp 2 v‖ ≠ 0 :=
      norm_ne_zero_iff.2 (withLp_ne_zero_of_ne_zero hv)
    let c : ℍ := ‖WithLp.toLp 2 v‖⁻¹ • (q.1 * ‖WithLp.toLp 2 u‖)
    have hc : c ≠ 0 := by
      simp only [c, smul_ne_zero_iff]
      refine ⟨inv_ne_zero hnv, mul_ne_zero ?_ ?_⟩
      · exact norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 q.2]; exact one_ne_zero)
      · exact mt Quaternion.coe_inj.mp (by simpa using hnu)
    refine ⟨c, hc, fun i ↦ ?_⟩
    have hqi := congrArg (fun x : sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ) 1 ↦ x.1 i) hq
    simp only [TauCeti.Sphere.coe_op_sphere_smul, PiLp.smul_apply,
      NormedSpace.normalize] at hqi
    have hqi' := congrArg (· * (‖WithLp.toLp 2 u‖ : ℍ)) hqi
    have hsm : (‖WithLp.toLp 2 u‖⁻¹ • u i) * (‖WithLp.toLp 2 u‖ : ℍ) = u i := by
      rw [Algebra.smul_mul_assoc, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul,
        smul_smul, inv_mul_cancel₀ hnu, one_smul]
    have hqi_u : (‖WithLp.toLp 2 u‖⁻¹ • u i) * (‖WithLp.toLp 2 u‖ : ℍ) =
        ((‖WithLp.toLp 2 v‖⁻¹ • v i) * q.1) * (‖WithLp.toLp 2 u‖ : ℍ) := by
      simpa [op_smul_eq_mul] using hqi'.symm
    have hsm2 : (‖WithLp.toLp 2 v‖⁻¹ • v i) * q.1 * (‖WithLp.toLp 2 u‖ : ℍ) = v i * c := by
      simp only [c, mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    exact hsm2.symm.trans (hqi_u.symm.trans hsm)
  · rintro ⟨c, hc, hvc⟩
    have hnu : ‖WithLp.toLp 2 u‖ ≠ 0 :=
      norm_ne_zero_iff.2 (withLp_ne_zero_of_ne_zero hu)
    have hnv : ‖WithLp.toLp 2 v‖ ≠ 0 :=
      norm_ne_zero_iff.2 (withLp_ne_zero_of_ne_zero hv)
    have hnorm_eq : ‖WithLp.toLp 2 u‖ = ‖WithLp.toLp 2 v‖ * ‖c‖ := by
      have hvc_lp : WithLp.toLp 2 v <• c = WithLp.toLp 2 u :=
        PiLp.ext fun i ↦ by simpa [op_smul_eq_mul] using hvc i
      rw [← hvc_lp]
      have : ‖WithLp.toLp 2 v <• c‖ = ‖c‖ * ‖WithLp.toLp 2 v‖ := by
        simpa [norm_op] using norm_smul (op c) (WithLp.toLp 2 v)
      rw [this, mul_comm]
    let qval : ℍ := ‖WithLp.toLp 2 u‖⁻¹ • (‖WithLp.toLp 2 v‖ • c)
    have hq_norm : qval ∈ sphere (0 : ℍ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hnn : 0 ≤ ‖WithLp.toLp 2 v‖ * ‖c‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      simp only [qval, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg _), hnorm_eq, abs_of_nonneg hnn]
      have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
      field_simp [hnv, hc0]
    refine ⟨⟨qval, hq_norm⟩, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    simp only [TauCeti.Sphere.coe_op_sphere_smul, PiLp.smul_apply, unop_op,
      NormedSpace.normalize, op_smul_eq_mul, qval]
    have hmul_lhs : (‖WithLp.toLp 2 v‖⁻¹ • v i) *
        (‖WithLp.toLp 2 u‖⁻¹ • (‖WithLp.toLp 2 v‖ • c)) =
        ‖WithLp.toLp 2 u‖⁻¹ • (v i * c) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul,
        smul_smul, mul_comm (‖WithLp.toLp 2 v‖⁻¹), mul_assoc (‖WithLp.toLp 2 u‖⁻¹),
        inv_mul_cancel₀ hnv, mul_one]
    rw [hmul_lhs, hvc i]

/-- Equality of projective lifts `toHP1` reduces to equality in `ℍ`. -/
@[simp, grind =]
theorem toHP1_inj {f g : ℍ} : toHP1 f = toHP1 g ↔ f = g := by
  constructor
  · intro h
    obtain ⟨c, -, hc⟩ := (hp1FromVec_eq_iff _ _ _ _).1 h
    have h1 := hc 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at h1
    have h0 := hc 0
    simp only [Matrix.cons_val_zero] at h0
    rw [h1, mul_one] at h0
    exact h0.symm
  · rintro rfl; rfl

/-- Injectivity of the projective lift `toHP1 : ℍ → HP1`. -/
theorem toHP1_injective : Function.Injective toHP1 := fun _ _ ↦ toHP1_inj.1

/-- Right scaling by a nonzero quaternion leaves `hp1FromVec` invariant. -/
@[simp]
theorem hp1FromVec_const_right {v : Fin 2 → ℍ} (hv : v ≠ 0) {c : ℍ} (hc : c ≠ 0) :
    hp1FromVec (fun i ↦ v i * c) (fun h ↦ hv (funext fun i ↦
      (mul_eq_zero.1 (congrFun h i)).resolve_right hc)) = hp1FromVec v hv :=
  (hp1FromVec_eq_iff _ _ _ _).2 ⟨c, hc, fun _ ↦ rfl⟩

/-- Any vector with nonzero second component represents `toHP1 (v 0 * (v 1)⁻¹)`. -/
theorem hp1FromVec_eq_toHP1_of_ne_zero {v : Fin 2 → ℍ} (hv1 : v 1 ≠ 0) :
    hp1FromVec v (fun h ↦ hv1 (congrFun h 1)) = toHP1 (v 0 * (v 1)⁻¹) := by
  apply (hp1FromVec_eq_iff _ _ _ _).2
  refine ⟨v 1, hv1, fun i ↦ ?_⟩
  fin_cases i
  · simp [inv_mul_cancel_right₀ hv1]
  · simp

/-- Every point of `HP¹` is either `toHP1 f` or `[1 : 0]`. -/
theorem hp1_eq_toHP1_or_infty (p : HP1) :
    (∃ f : ℍ, p = toHP1 f) ∨
      p = hp1FromVec ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0)) := by
  induction p using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  have hmk : TauCeti.QuaternionicProjectiveSpace.mk 1 v =
      hp1FromVec (WithLp.ofLp v.1) (fun h ↦ by
        have hv1 : v.1 = 0 := (WithLp.ofLp_eq_zero 2).1 h
        simpa [hv1] using mem_sphere_zero_iff_norm.1 v.2) := by
    have hnorm1 : ‖(WithLp.toLp 2 (WithLp.ofLp v.1) : PiLp 2 fun _ : Fin 2 ↦ ℍ)‖ = 1 :=
      mem_sphere_zero_iff_norm.1 v.2
    simp [hp1FromVec, NormedSpace.normalize, hnorm1]
  rw [hmk]
  by_cases hv1 : v.1 1 = 0
  · right
    have hv0 : v.1 0 ≠ 0 := by
      intro h0
      have hv00 : v.1 = 0 := PiLp.ext fun i ↦ by fin_cases i <;> assumption
      simpa [hv00] using mem_sphere_zero_iff_norm.1 v.2
    apply (hp1FromVec_eq_iff _ _ _ _).2
    refine ⟨v.1 0, hv0, fun i ↦ ?_⟩
    fin_cases i <;> simp [hv1]
  · left
    exact ⟨v.1 0 * (v.1 1)⁻¹, hp1FromVec_eq_toHP1_of_ne_zero hv1⟩

/-- Action of a left-invertible `2 × 2` quaternionic matrix `A : Matrix (Fin 2) (Fin 2) ℍ` on
`HP¹` via `(A *ᵥ v)`. Here `hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → A *ᵥ v ≠ 0`. -/
noncomputable def actHP1 (A : Matrix (Fin 2) (Fin 2) ℍ)
    (hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0) : HP1 → HP1 :=
  TauCeti.QuaternionicProjectiveSpace.lift 1
    (fun v ↦ hp1FromVec (Matrix.mulVec A (WithLp.ofLp v.1))
      (hA _ (fun h ↦ by
        have hv0 : v.1 = 0 := (WithLp.ofLp_eq_zero 2).1 h
        simpa [hv0] using mem_sphere_zero_iff_norm.1 v.2)))
    (fun q v ↦ by
      have hvec : Matrix.mulVec A (WithLp.ofLp (v <• q).1) =
          fun i ↦ (Matrix.mulVec A (WithLp.ofLp v.1)) i * q.1 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          TauCeti.Sphere.coe_op_sphere_smul, PiLp.smul_apply, unop_op, op_smul_eq_mul,
          add_mul, mul_assoc]
      have hq0 : q.1 ≠ 0 := norm_ne_zero_iff.1 (by
        rw [mem_sphere_zero_iff_norm.1 q.2]; exact one_ne_zero)
      simp only [hvec]
      exact hp1FromVec_const_right _ hq0)

/-- Action of a matrix on a representative vector in `HP¹`. -/
theorem actHP1_hp1FromVec (A : Matrix (Fin 2) (Fin 2) ℍ)
    (hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0) (v : Fin 2 → ℍ) (hv : v ≠ 0) :
    actHP1 A hA (hp1FromVec v hv) = hp1FromVec (Matrix.mulVec A v) (hA v hv) := by
  rw [hp1FromVec, actHP1, TauCeti.QuaternionicProjectiveSpace.lift_mk]
  have hnv : ‖WithLp.toLp 2 v‖ ≠ 0 := norm_ne_zero_iff.2 (withLp_ne_zero_of_ne_zero hv)
  have hvec : Matrix.mulVec A (WithLp.ofLp (NormedSpace.normalize (WithLp.toLp 2 v))) =
      fun i ↦ (Matrix.mulVec A v) i * (‖WithLp.toLp 2 v‖ : ℍ)⁻¹ := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, NormedSpace.normalize,
      PiLp.smul_apply]
    change A i 0 * (‖WithLp.toLp 2 v‖⁻¹ • v 0) + A i 1 * (‖WithLp.toLp 2 v‖⁻¹ • v 1) =
      (A i 0 * v 0 + A i 1 * v 1) * (‖WithLp.toLp 2 v‖ : ℍ)⁻¹
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← Quaternion.coe_mul_eq_smul,
      Quaternion.coe_commutes, Quaternion.coe_inv]
  have hne : (‖WithLp.toLp 2 v‖ : ℍ)⁻¹ ≠ 0 := inv_ne_zero (mt Quaternion.coe_inj.mp hnv)
  simp only [hvec]
  exact hp1FromVec_const_right (hA v hv) hne

/-- Action of a matrix on the lift `toHP1 f`. -/
theorem actHP1_toHP1 (A : Matrix (Fin 2) (Fin 2) ℍ)
    (hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0) (f : ℍ) :
    actHP1 A hA (toHP1 f) =
      hp1FromVec (Matrix.mulVec A ![f, 1]) (hA ![f, 1] (fun h ↦ one_ne_zero (congrFun h 1))) :=
  actHP1_hp1FromVec A hA ![f, 1] _

/-- Multiplicativity of the projective matrix action on `HP¹`. -/
theorem actHP1_mul (A B : Matrix (Fin 2) (Fin 2) ℍ)
    (hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0)
    (hB : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec B v ≠ 0)
    (hAB : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (A * B) v ≠ 0) (p : HP1) :
    actHP1 (A * B) hAB p = actHP1 A hA (actHP1 B hB p) := by
  induction p using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  have hv0 : WithLp.ofLp v.1 ≠ 0 := fun h ↦ by
    have hv1 : v.1 = 0 := (WithLp.ofLp_eq_zero 2).1 h
    simpa [hv1] using mem_sphere_zero_iff_norm.1 v.2
  have hmk : TauCeti.QuaternionicProjectiveSpace.mk 1 v = hp1FromVec (WithLp.ofLp v.1) hv0 := by
    have hnorm1 : ‖(WithLp.toLp 2 (WithLp.ofLp v.1) : PiLp 2 fun _ : Fin 2 ↦ ℍ)‖ = 1 :=
      mem_sphere_zero_iff_norm.1 v.2
    simp [hp1FromVec, NormedSpace.normalize, hnorm1]
  rw [hmk, actHP1_hp1FromVec, actHP1_hp1FromVec, actHP1_hp1FromVec]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul,
    mul_assoc]
  abel

/-- Any matrix with a left inverse maps nonzero vectors to nonzero vectors. -/
theorem mulVec_ne_zero_of_mul_eq_one {A B : Matrix (Fin 2) (Fin 2) ℍ} (h : B * A = 1) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0 := by
  intro v hv hAv
  have h1 : Matrix.mulVec B (Matrix.mulVec A v) = Matrix.mulVec (B * A) v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul,
      mul_assoc]
    abel
  rw [h, Matrix.one_mulVec, hAv, Matrix.mulVec_zero] at h1
  exact hv h1.symm

/-- Gauge frame matrix `G = (e \; \psi) = \begin{pmatrix} 1 & f \\ 0 & 1 \end{pmatrix}` from
equation `(2.4)`. -/
def frameMat (f : ℍ) : Matrix (Fin 2) (Fin 2) ℍ :=
  Matrix.of ![![1, f], ![0, 1]]

/-- Inverse gauge frame `G⁻¹ = \begin{pmatrix} 1 & -f \\ 0 & 1 \end{pmatrix}`. -/
def frameMatInv (f : ℍ) : Matrix (Fin 2) (Fin 2) ℍ :=
  Matrix.of ![![1, -f], ![0, 1]]

/-- Unfolding equation for `frameMat`. -/
theorem frameMat_apply (f : ℍ) : frameMat f = Matrix.of ![![1, f], ![0, 1]] := rfl

/-- Unfolding equation for `frameMatInv`. -/
theorem frameMatInv_apply (f : ℍ) : frameMatInv f = Matrix.of ![![1, -f], ![0, 1]] := rfl

@[simp] theorem frameMat_00 (f : ℍ) : frameMat f 0 0 = 1 := rfl
@[simp] theorem frameMat_01 (f : ℍ) : frameMat f 0 1 = f := rfl
@[simp] theorem frameMat_10 (f : ℍ) : frameMat f 1 0 = 0 := rfl
@[simp] theorem frameMat_11 (f : ℍ) : frameMat f 1 1 = 1 := rfl
@[simp] theorem frameMatInv_00 (f : ℍ) : frameMatInv f 0 0 = 1 := rfl
@[simp] theorem frameMatInv_01 (f : ℍ) : frameMatInv f 0 1 = -f := rfl
@[simp] theorem frameMatInv_10 (f : ℍ) : frameMatInv f 1 0 = 0 := rfl
@[simp] theorem frameMatInv_11 (f : ℍ) : frameMatInv f 1 1 = 1 := rfl

/-- Right inverse identity `G * G⁻¹ = 1` for `frameMat`. -/
@[simp, grind =]
theorem frameMat_mul_frameMatInv (f : ℍ) : frameMat f * frameMatInv f = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [frameMat, frameMatInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left inverse identity `G⁻¹ * G = 1` for `frameMat`. -/
@[simp, grind =]
theorem frameMatInv_mul_frameMat (f : ℍ) : frameMatInv f * frameMat f = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [frameMat, frameMatInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Frame matrix `frameMat f` preserves nonzero vectors. -/
theorem frameMat_mulVec_ne_zero (f : ℍ) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (frameMat f) v ≠ 0 :=
  mulVec_ne_zero_of_mul_eq_one (frameMatInv_mul_frameMat f)

/-- Inverse frame matrix `frameMatInv f` preserves nonzero vectors. -/
theorem frameMatInv_mulVec_ne_zero (f : ℍ) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (frameMatInv f) v ≠ 0 :=
  mulVec_ne_zero_of_mul_eq_one (frameMat_mul_frameMatInv f)

/-- The splitting projection `\pi_{a,b}` onto `[a : 1]` along `[b : 1]` for `a \neq b`:
entries `[a (a - b)⁻¹, -(a (a - b)⁻¹ b)]`, `[(a - b)⁻¹, -((a - b)⁻¹ b)]`. -/
noncomputable def pairProj (a b : ℍ) : Matrix (Fin 2) (Fin 2) ℍ :=
  Matrix.of
    ![![a * (a - b)⁻¹, -(a * (a - b)⁻¹ * b)],
      ![(a - b)⁻¹, -((a - b)⁻¹ * b)]]

/-- Complementary pair projections sum to the identity: `\pi_{a,b} + \pi_{b,a} = 1`. -/
theorem pairProj_add_symm {a b : ℍ} (hab : a ≠ b) :
    pairProj a b + pairProj b a = 1 := by
  have h : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hneg : b - a = -(a - b) := (neg_sub a b).symm
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp only [pairProj, Matrix.add_apply, Matrix.of_apply,
      Matrix.one_apply_eq, hneg, inv_neg]
    change a * (a - b)⁻¹ + b * -(a - b)⁻¹ = 1
    rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, mul_inv_cancel₀ h]
  · simp only [pairProj, Matrix.add_apply, Matrix.of_apply, hneg, inv_neg, mul_neg, neg_mul,
      neg_neg]
    change -(a * (a - b)⁻¹ * b) + b * (a - b)⁻¹ * a = 0
    calc
      -(a * (a - b)⁻¹ * b) + b * (a - b)⁻¹ * a
        = -((a - b) * (a - b)⁻¹ * b + b * (a - b)⁻¹ * b) + b * (a - b)⁻¹ * a := by
          rw [sub_mul, sub_mul]; abel
      _ = -b + b * (a - b)⁻¹ * (a - b) := by
          rw [mul_inv_cancel₀ h, one_mul, mul_sub, mul_assoc b (a - b)⁻¹ a,
            mul_assoc b (a - b)⁻¹ b]
          abel
      _ = 0 := by rw [mul_assoc, inv_mul_cancel₀ h, mul_one, neg_add_cancel]
  · simp only [pairProj, Matrix.add_apply, Matrix.of_apply, hneg, inv_neg]
    change (a - b)⁻¹ + -(a - b)⁻¹ = 0
    rw [add_neg_cancel]
  · simp only [pairProj, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_eq, hneg, inv_neg,
      neg_mul, neg_neg]
    change -((a - b)⁻¹ * b) + (a - b)⁻¹ * a = 1
    rw [neg_add_eq_sub, ← mul_sub, inv_mul_cancel₀ h]

/-- `pairProj a b` fixes the column vector `(a, 1)^T`. -/
theorem pairProj_mulVec_left {a b : ℍ} (hab : a ≠ b) :
    Matrix.mulVec (pairProj a b) ![a, 1] = ![a, 1] := by
  have h : a - b ≠ 0 := sub_ne_zero.mpr hab
  funext i
  fin_cases i
  · simp only [pairProj, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    calc
      a * (a - b)⁻¹ * a + -(a * (a - b)⁻¹ * b)
        = a * (a - b)⁻¹ * a - a * (a - b)⁻¹ * b := (sub_eq_add_neg _ _).symm
      _ = a * ((a - b)⁻¹ * a - (a - b)⁻¹ * b) := by rw [mul_sub, mul_assoc, mul_assoc]
      _ = a * ((a - b)⁻¹ * (a - b)) := by rw [← mul_sub]
      _ = a := by rw [inv_mul_cancel₀ h, mul_one]
  · simp only [pairProj, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, mul_one]
    calc
      (a - b)⁻¹ * a + -((a - b)⁻¹ * b)
        = (a - b)⁻¹ * a - (a - b)⁻¹ * b := (sub_eq_add_neg _ _).symm
      _ = (a - b)⁻¹ * (a - b) := (mul_sub _ _ _).symm
      _ = 1 := inv_mul_cancel₀ h

/-- `pairProj a b` annihilates the column vector `(b, 1)^T`. -/
theorem pairProj_mulVec_right (a b : ℍ) :
    Matrix.mulVec (pairProj a b) ![b, 1] = 0 := by
  funext i
  fin_cases i <;> simp [pairProj, Matrix.mulVec, dotProduct, mul_assoc]

/-- `pairProj a b` is idempotent. -/
theorem pairProj_idem {a b : ℍ} (hab : a ≠ b) :
    pairProj a b * pairProj a b = pairProj a b := by
  have h : a - b ≠ 0 := sub_ne_zero.mpr hab
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [pairProj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · calc
      a * (a - b)⁻¹ * (a * (a - b)⁻¹) + -(a * (a - b)⁻¹ * b) * (a - b)⁻¹
        = a * ((a - b)⁻¹ * (a - b)) * (a - b)⁻¹ := by
          simp only [mul_sub, sub_mul, mul_assoc, neg_mul]; abel
      _ = a * (a - b)⁻¹ := by rw [inv_mul_cancel₀ h, mul_one]
  · calc
      a * (a - b)⁻¹ * -(a * (a - b)⁻¹ * b) + -(a * (a - b)⁻¹ * b) * -((a - b)⁻¹ * b)
        = -(a * ((a - b)⁻¹ * (a - b)) * (a - b)⁻¹ * b) := by
          simp only [mul_neg, neg_mul, neg_neg, mul_sub, sub_mul, mul_assoc]; abel
      _ = -(a * (a - b)⁻¹ * b) := by rw [inv_mul_cancel₀ h, mul_one]
  · calc
      (a - b)⁻¹ * (a * (a - b)⁻¹) + -((a - b)⁻¹ * b) * (a - b)⁻¹
        = (a - b)⁻¹ * (a - b) * (a - b)⁻¹ := by
          simp only [mul_sub, sub_mul, mul_assoc, neg_mul]; abel
      _ = (a - b)⁻¹ := by rw [inv_mul_cancel₀ h, one_mul]
  · calc
      (a - b)⁻¹ * -(a * (a - b)⁻¹ * b) + -((a - b)⁻¹ * b) * -((a - b)⁻¹ * b)
        = -((a - b)⁻¹ * (a - b) * (a - b)⁻¹ * b) := by
          simp only [mul_neg, neg_mul, neg_neg, mul_sub, sub_mul, mul_assoc]; abel
      _ = -((a - b)⁻¹ * b) := by rw [inv_mul_cancel₀ h, one_mul]

end ProjectiveLine

/-! ### 4. Discrete flat connections on `ℤ × ℤ` and `ℤ` -/

section DiscreteConnections

/-- A discrete connection assigns a matrix `r_{ji}` to each oriented pair of vertices `(i, j)`. -/
def DiscreteConnection (V : Type*) := V → V → Matrix (Fin 2) (Fin 2) ℍ

/-- Gauge transformation `(G • r)_{ji} = G_j * r_{ji} * G_i⁻¹` on discrete matrix connections. -/
def gaugeAction {V : Type*} (G Ginv : V → Matrix (Fin 2) (Fin 2) ℍ)
    (r : DiscreteConnection V) : DiscreteConnection V :=
  fun j i ↦ G j * r j i * Ginv i

/-- Gauge transformation on projective connections `r^P_{ji} : HP¹ → HP¹`. -/
def gaugeActionHP1 {V : Type*} (G Ginv : V → HP1 → HP1)
    (rP : V → V → HP1 → HP1) : V → V → HP1 → HP1 :=
  fun j i p ↦ G j (rP j i (Ginv i p))

/-- Elementary quadrilateral `(i, j, k, \ell)` around `(m, n) ∈ ℤ × ℤ`:
`i = (m, n)`, `j = (m + 1, n)`, `k = (m + 1, n + 1)`, `\ell = (m, n + 1)`. -/
def quadVerts (m n : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  ((m, n), (m + 1, n), (m + 1, n + 1), (m, n + 1))

/-- Flatness of a matrix connection on the elementary quadrilateral at `(m, n)`:
`r_{k, j} * r_{j, i} = r_{k, \ell} * r_{\ell, i}`. -/
def IsFlatMatrixQuad (r : DiscreteConnection (ℤ × ℤ)) (m n : ℤ) : Prop :=
  let i := (m, n)
  let j := (m + 1, n)
  let k := (m + 1, n + 1)
  let l := (m, n + 1)
  r k j * r j i = r k l * r l i

/-- Flatness of a projective connection `r^P` on the elementary quadrilateral at `(m, n)`:
`r^P_{k,j}(r^P_{j,i}(p)) = r^P_{k,\ell}(r^P_{\ell,i}(p))` for all `p ∈ HP¹`. -/
def IsFlatHP1Quad (rP : (ℤ × ℤ) → (ℤ × ℤ) → HP1 → HP1) (m n : ℤ) : Prop :=
  let i := (m, n)
  let j := (m + 1, n)
  let k := (m + 1, n + 1)
  let l := (m, n + 1)
  ∀ p : HP1, rP k j (rP j i p) = rP k l (rP l i p)

/-- Gauge transformation preserves matrix flatness on elementary quadrilaterals when
`Ginv_v * G_v = 1`. -/
theorem gaugeAction_isFlatMatrixQuad {G Ginv : (ℤ × ℤ) → Matrix (Fin 2) (Fin 2) ℍ}
    (hG : ∀ v, Ginv v * G v = 1) {r : DiscreteConnection (ℤ × ℤ)} {m n : ℤ}
    (hflat : IsFlatMatrixQuad r m n) :
    IsFlatMatrixQuad (gaugeAction G Ginv r) m n := by
  dsimp only [IsFlatMatrixQuad, gaugeAction] at hflat ⊢
  calc
    G (m + 1, n + 1) * r (m + 1, n + 1) (m + 1, n) * Ginv (m + 1, n) *
        (G (m + 1, n) * r (m + 1, n) (m, n) * Ginv (m, n))
      = G (m + 1, n + 1) * (r (m + 1, n + 1) (m + 1, n) *
          (Ginv (m + 1, n) * G (m + 1, n)) * r (m + 1, n) (m, n)) * Ginv (m, n) := by
          simp only [mul_assoc]
    _ = G (m + 1, n + 1) * (r (m + 1, n + 1) (m + 1, n) * r (m + 1, n) (m, n)) * Ginv (m, n) := by
          rw [hG (m + 1, n), mul_one]
    _ = G (m + 1, n + 1) * (r (m + 1, n + 1) (m, n + 1) * r (m, n + 1) (m, n)) * Ginv (m, n) := by
          rw [hflat]
    _ = G (m + 1, n + 1) * (r (m + 1, n + 1) (m, n + 1) *
          (Ginv (m, n + 1) * G (m, n + 1)) * r (m, n + 1) (m, n)) * Ginv (m, n) := by
          rw [hG (m, n + 1), mul_one]
    _ = G (m + 1, n + 1) * r (m + 1, n + 1) (m, n + 1) * Ginv (m, n + 1) *
          (G (m, n + 1) * r (m, n + 1) (m, n) * Ginv (m, n)) := by
          simp only [mul_assoc]

/-- Gauge transformation preserves `HP¹`-flatness on elementary quadrilaterals when
`∀ v p, Ginv v (G v p) = p`. -/
theorem gaugeActionHP1_isFlatHP1Quad {G Ginv : (ℤ × ℤ) → HP1 → HP1}
    (hG : ∀ v p, Ginv v (G v p) = p) {rP : (ℤ × ℤ) → (ℤ × ℤ) → HP1 → HP1} {m n : ℤ}
    (hflat : IsFlatHP1Quad rP m n) :
    IsFlatHP1Quad (gaugeActionHP1 G Ginv rP) m n := by
  intro p
  dsimp only [gaugeActionHP1]
  rw [hG, hG, hflat]

/-- Parallel section of a `HP¹`-connection on `ℤ × ℤ` along horizontal and vertical steps. -/
def IsParallelSurfaceSection (rP : (ℤ × ℤ) → (ℤ × ℤ) → HP1 → HP1) (F : ℤ × ℤ → HP1) : Prop :=
  ∀ m n : ℤ,
    rP (m + 1, n) (m, n) (F (m, n)) = F (m + 1, n) ∧
    rP (m, n + 1) (m, n) (F (m, n)) = F (m, n + 1)

/-- Parallel section of a `HP¹`-connection on `ℤ` along `m ↦ m + 1`. -/
def IsParallelCurveSection (rP : ℤ → ℤ → HP1 → HP1) (F : ℤ → HP1) : Prop :=
  ∀ m : ℤ, rP (m + 1) m (F m) = F (m + 1)

/-- Gauge transformation preserves parallel sections on `ℤ × ℤ`. -/
theorem gaugeActionHP1_isParallelSurfaceSection {G Ginv : (ℤ × ℤ) → HP1 → HP1}
    (hGinv : ∀ v p, Ginv v (G v p) = p)
    {rP : (ℤ × ℤ) → (ℤ × ℤ) → HP1 → HP1} {F : ℤ × ℤ → HP1}
    (hpar : IsParallelSurfaceSection rP F) :
    IsParallelSurfaceSection (gaugeActionHP1 G Ginv rP) (fun v ↦ G v (F v)) := by
  intro m n
  obtain ⟨h1, h2⟩ := hpar m n
  exact ⟨by simp [gaugeActionHP1, hGinv, h1], by simp [gaugeActionHP1, hGinv, h2]⟩

/-- Entry `(0, 0)` of `pairProj a b`. -/
@[simp] theorem pairProj_00 (a b : ℍ) : pairProj a b 0 0 = a * (a - b)⁻¹ := rfl

/-- Entry `(0, 1)` of `pairProj a b`. -/
@[simp] theorem pairProj_01 (a b : ℍ) : pairProj a b 0 1 = -(a * (a - b)⁻¹ * b) := rfl

/-- Entry `(1, 0)` of `pairProj a b`. -/
@[simp] theorem pairProj_10 (a b : ℍ) : pairProj a b 1 0 = (a - b)⁻¹ := rfl

/-- Entry `(1, 1)` of `pairProj a b`. -/
@[simp] theorem pairProj_11 (a b : ℍ) : pairProj a b 1 1 = -((a - b)⁻¹ * b) := rfl

/-- The identity matrix acts trivially on `HP¹`. -/
@[simp]
theorem actHP1_one
    (h1 : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℍ) v ≠ 0)
    (p : HP1) : actHP1 1 h1 p = p := by
  rcases hp1_eq_toHP1_or_infty p with ⟨f, rfl⟩ | rfl
  · rw [actHP1_toHP1]
    simp only [Matrix.one_mulVec]
    rfl
  · rw [actHP1_hp1FromVec]
    simp only [Matrix.one_mulVec]

/-- Unfolding evaluation of `gaugeAction`. -/
@[simp]
theorem gaugeAction_apply {V : Type*} (G Ginv : V → Matrix (Fin 2) (Fin 2) ℍ)
    (r : DiscreteConnection V) (j i : V) :
    gaugeAction G Ginv r j i = G j * r j i * Ginv i := rfl

/-- Unfolding evaluation of `gaugeActionHP1`. -/
@[simp]
theorem gaugeActionHP1_apply {V : Type*} (G Ginv : V → HP1 → HP1)
    (rP : V → V → HP1 → HP1) (j i : V) (p : HP1) :
    gaugeActionHP1 G Ginv rP j i p = G j (rP j i (Ginv i p)) := rfl

/-- Characterization of matrix flatness on an elementary quadrilateral. -/
theorem isFlatMatrixQuad_iff (r : DiscreteConnection (ℤ × ℤ)) (m n : ℤ) :
    IsFlatMatrixQuad r m n ↔
      r (m + 1, n + 1) (m + 1, n) * r (m + 1, n) (m, n) =
        r (m + 1, n + 1) (m, n + 1) * r (m, n + 1) (m, n) := Iff.rfl

/-- Characterization of `HP¹`-flatness on an elementary quadrilateral. -/
theorem isFlatHP1Quad_iff (rP : (ℤ × ℤ) → (ℤ × ℤ) → HP1 → HP1) (m n : ℤ) :
    IsFlatHP1Quad rP m n ↔
      ∀ p : HP1,
        rP (m + 1, n + 1) (m + 1, n) (rP (m + 1, n) (m, n) p) =
          rP (m + 1, n + 1) (m, n + 1) (rP (m, n + 1) (m, n) p) := Iff.rfl

/-- Characterization of parallel sections on `ℤ × ℤ`. -/
theorem isParallelSurfaceSection_iff (rP : (ℤ × ℤ) → (ℤ × ℤ) → HP1 → HP1)
    (F : ℤ × ℤ → HP1) :
    IsParallelSurfaceSection rP F ↔
      ∀ m n : ℤ,
        rP (m + 1, n) (m, n) (F (m, n)) = F (m + 1, n) ∧
        rP (m, n + 1) (m, n) (F (m, n)) = F (m, n + 1) := Iff.rfl

/-- Characterization of parallel sections on `ℤ`. -/
theorem isParallelCurveSection_iff (rP : ℤ → ℤ → HP1 → HP1) (F : ℤ → HP1) :
    IsParallelCurveSection rP F ↔ ∀ m : ℤ, rP (m + 1) m (F m) = F (m + 1) := Iff.rfl

end DiscreteConnections

end Papers.arxiv_2401_06570


