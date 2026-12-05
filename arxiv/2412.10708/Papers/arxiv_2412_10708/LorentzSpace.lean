module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nozomi Nakatsuyama, Masatomo Takahashi,
   "Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space", arXiv:2412.10708,
   https://arxiv.org/abs/2412.10708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParallelFrame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Basic

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 1.1: Lorentz–Minkowski 3-Space, Quadrics, Lorentz Groups, and Interval API

This module formalizes Section 1.1 and foundational interval/non-vanishing predicates for
Nakatsuyama–Takahashi, *Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space*
(`arXiv:2412.10708`):

1. **Lorentz–Minkowski 3-space `ℝ³₁`**: signature `lorentzSign = ![-1, 1, 1]`, pseudo-scalar
   product `minkowskiInner`, causal classification (`IsSpacelikeVec`, `IsLightlikeVec`,
   `IsTimelikeVec`), norm `minkowskiNorm`, cross product `minkowskiCross`, and derivative/smoothness
   calculus.
2. **Quadrics and double Legendrian fibrations**: `H2`, `S2_1`, `LCStar`, `S1Plus`, projective map
   `lightconeProj`, Legendrian spaces `Delta1` and `Delta4`, projections `pi11`, `pi12`, `pi41`,
   `pi42`, contact diffeomorphism `phiEquiv : Delta4 ≃ Delta1`, and contact 1-form pullback laws for
   `thetaForm1` and `thetaForm2`.
3. **Lorentz groups `O(1, 2)` and `SO(1, 2)`**: signature matrix `ZMat`, sets `O12` and `SO12`,
   group closure (`one`, `mul`, `transpose`, `inv_eq : A⁻¹ = ZMat * Aᵀ * ZMat`), and invariance of
   `minkowskiInner` and `minkowskiCross`.
4. **Open intervals and dense non-vanishing**: `IsOpenInterval` (open, preconnected, nonempty) and
   `DenseNonzeroOn` (`I ⊆ closure {t ∈ I | f t ≠ 0}`) with calculus and zero-product lemmas.

## Source correspondence

- Section 1.1: `lorentzSign`, `minkowskiInner`, `IsSpacelikeVec`, `IsLightlikeVec`,
  `IsTimelikeVec`, `minkowskiNorm`, `minkowskiCross`, `H2`, `S2_1`, `LCStar`, `S1Plus`,
  `lightconeProj`, `Delta1`, `Delta4`, `pi11`, `pi12`, `pi41`, `pi42`, `phiEquiv`, `thetaForm1`,
  `thetaForm2`, `ZMat`, `O12`, `SO12`.
- Section 2 (dense non-vanishing convention `λ ≢ 0`): `IsOpenInterval`, `DenseNonzeroOn`.

## Formalization Notes

- In Section 1.1 (`main.tex:155`), the projections `π₄₁` and `π₄₂` are printed with domain `Δ₁`;
  `pi41` and `pi42` use the intended domain `Delta4` (`LC* × LC*` pairs with `⟨v, w⟩ = -2`).
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2412_10708

noncomputable section

/-! ### 1. Lorentz–Minkowski 3-Space `ℝ³₁` -/

section LorentzSpace

/-- Signature vector `![-1, 1, 1]` for 3D Lorentz–Minkowski space `ℝ³₁`. -/
def lorentzSign : Fin 3 → ℝ := PseudoEuclidean.singleTimelikeSign (0 : Fin 3)

theorem lorentzSign_def : lorentzSign = PseudoEuclidean.singleTimelikeSign (0 : Fin 3) := rfl

@[simp, grind =] theorem lorentzSign_zero : lorentzSign 0 = -1 := by
  simp [lorentzSign_def]

@[simp, grind =] theorem lorentzSign_one : lorentzSign 1 = 1 := by
  simp [lorentzSign_def]

@[simp, grind =] theorem lorentzSign_two : lorentzSign 2 = 1 := by
  simp [lorentzSign_def]

theorem isCausalSignVec_lorentzSign : PseudoEuclidean.IsCausalSignVec lorentzSign :=
  PseudoEuclidean.isCausalSignVec_singleTimelikeSign 0

theorem prod_lorentzSign : ∏ i : Fin 3, lorentzSign i = -1 :=
  PseudoEuclidean.prod_singleTimelikeSign 0

/-- Lorentz–Minkowski pseudo-scalar product `⟨x, y⟩ = -x₀y₀ + x₁y₁ + x₂y₂` on `Fin 3 → ℝ`. -/
def minkowskiInner (x y : Fin 3 → ℝ) : ℝ :=
  PseudoEuclidean.signedInner lorentzSign x y

theorem minkowskiInner_def (x y : Fin 3 → ℝ) :
    minkowskiInner x y = PseudoEuclidean.signedInner lorentzSign x y := rfl

theorem minkowskiInner_apply (x y : Fin 3 → ℝ) :
    minkowskiInner x y = -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [minkowskiInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [lorentzSign_zero, lorentzSign_one, lorentzSign_two]
  ring

theorem minkowskiInner_comm (x y : Fin 3 → ℝ) : minkowskiInner x y = minkowskiInner y x :=
  PseudoEuclidean.signedInner_comm lorentzSign x y

@[simp, grind =] theorem minkowskiInner_zero_left (y : Fin 3 → ℝ) : minkowskiInner 0 y = 0 :=
  PseudoEuclidean.signedInner_zero_left lorentzSign y

@[simp, grind =] theorem minkowskiInner_zero_right (x : Fin 3 → ℝ) : minkowskiInner x 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right lorentzSign x

theorem minkowskiInner_add_left (x₁ x₂ y : Fin 3 → ℝ) :
    minkowskiInner (x₁ + x₂) y = minkowskiInner x₁ y + minkowskiInner x₂ y :=
  PseudoEuclidean.signedInner_add_left lorentzSign x₁ x₂ y

theorem minkowskiInner_add_right (x y₁ y₂ : Fin 3 → ℝ) :
    minkowskiInner x (y₁ + y₂) = minkowskiInner x y₁ + minkowskiInner x y₂ :=
  PseudoEuclidean.signedInner_add_right lorentzSign x y₁ y₂

theorem minkowskiInner_sub_left (x₁ x₂ y : Fin 3 → ℝ) :
    minkowskiInner (x₁ - x₂) y = minkowskiInner x₁ y - minkowskiInner x₂ y :=
  PseudoEuclidean.signedInner_sub_left lorentzSign x₁ x₂ y

theorem minkowskiInner_sub_right (x y₁ y₂ : Fin 3 → ℝ) :
    minkowskiInner x (y₁ - y₂) = minkowskiInner x y₁ - minkowskiInner x y₂ :=
  PseudoEuclidean.signedInner_sub_right lorentzSign x y₁ y₂

theorem minkowskiInner_neg_left (x y : Fin 3 → ℝ) :
    minkowskiInner (-x) y = -minkowskiInner x y :=
  PseudoEuclidean.signedInner_neg_left lorentzSign x y

theorem minkowskiInner_neg_right (x y : Fin 3 → ℝ) :
    minkowskiInner x (-y) = -minkowskiInner x y :=
  PseudoEuclidean.signedInner_neg_right lorentzSign x y

theorem minkowskiInner_smul_left (c : ℝ) (x y : Fin 3 → ℝ) :
    minkowskiInner (c • x) y = c * minkowskiInner x y :=
  PseudoEuclidean.signedInner_smul_left lorentzSign c x y

theorem minkowskiInner_smul_right (c : ℝ) (x y : Fin 3 → ℝ) :
    minkowskiInner x (c • y) = c * minkowskiInner x y :=
  PseudoEuclidean.signedInner_smul_right lorentzSign c x y

theorem minkowskiInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) :
    minkowskiInner (∑ i ∈ s, f i) y = ∑ i ∈ s, minkowskiInner (f i) y :=
  PseudoEuclidean.signedInner_sum_left lorentzSign s f y

theorem minkowskiInner_sum_right {ι : Type*} (s : Finset ι) (x : Fin 3 → ℝ)
    (g : ι → Fin 3 → ℝ) :
    minkowskiInner x (∑ i ∈ s, g i) = ∑ i ∈ s, minkowskiInner x (g i) :=
  PseudoEuclidean.signedInner_sum_right lorentzSign x s g

theorem eq_zero_of_forall_minkowskiInner {x : Fin 3 → ℝ}
    (hx : ∀ y : Fin 3 → ℝ, minkowskiInner x y = 0) : x = 0 := by
  apply (PseudoEuclidean.nondegenerate_signedBilinForm isCausalSignVec_lorentzSign).1
  intro y
  exact hx y

theorem eq_of_forall_minkowskiInner {x y : Fin 3 → ℝ}
    (hxy : ∀ w : Fin 3 → ℝ, minkowskiInner x w = minkowskiInner y w) : x = y := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_minkowskiInner
  intro w
  rw [minkowskiInner_sub_left, hxy w, sub_self]

theorem hasDerivAt_minkowskiInner {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ minkowskiInner (u s) (v s))
      (minkowskiInner u' (v t) + minkowskiInner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner lorentzSign hu hv

theorem contDiffOn_minkowskiInner {m : WithTop ℕ∞} {I : Set ℝ} {u v : ℝ → Fin 3 → ℝ}
    (hu : ContDiffOn ℝ m u I) (hv : ContDiffOn ℝ m v I) :
    ContDiffOn ℝ m (fun t ↦ minkowskiInner (u t) (v t)) I := by
  have hfn : (fun t ↦ minkowskiInner (u t) (v t)) =
      fun t ↦ -(u t 0) * v t 0 + u t 1 * v t 1 + u t 2 * v t 2 := by
    ext t; exact minkowskiInner_apply (u t) (v t)
  rw [hfn]
  have hu0 := (contDiffOn_pi.mp hu) 0
  have hu1 := (contDiffOn_pi.mp hu) 1
  have hu2 := (contDiffOn_pi.mp hu) 2
  have hv0 := (contDiffOn_pi.mp hv) 0
  have hv1 := (contDiffOn_pi.mp hv) 1
  have hv2 := (contDiffOn_pi.mp hv) 2
  exact ((hu0.neg.mul hv0).add (hu1.mul hv1)).add (hu2.mul hv2)

/-- A vector `x` in `ℝ³₁` is spacelike if `0 < ⟨x, x⟩`. -/
def IsSpacelikeVec (x : Fin 3 → ℝ) : Prop := 0 < minkowskiInner x x

theorem isSpacelikeVec_def (x : Fin 3 → ℝ) : IsSpacelikeVec x = (0 < minkowskiInner x x) := rfl

@[simp, grind =] theorem isSpacelikeVec_iff {x : Fin 3 → ℝ} :
    IsSpacelikeVec x ↔ 0 < minkowskiInner x x := Iff.rfl

/-- A vector `x` in `ℝ³₁` is lightlike if `x ≠ 0` and `⟨x, x⟩ = 0`. -/
def IsLightlikeVec (x : Fin 3 → ℝ) : Prop := x ≠ 0 ∧ minkowskiInner x x = 0

theorem isLightlikeVec_def (x : Fin 3 → ℝ) :
    IsLightlikeVec x = (x ≠ 0 ∧ minkowskiInner x x = 0) := rfl

@[simp, grind =] theorem isLightlikeVec_iff {x : Fin 3 → ℝ} :
    IsLightlikeVec x ↔ x ≠ 0 ∧ minkowskiInner x x = 0 := Iff.rfl

theorem IsLightlikeVec.fst_ne_zero {x : Fin 3 → ℝ} (hx : IsLightlikeVec x) : x 0 ≠ 0 := by
  intro h0
  have hnorm := hx.2
  rw [minkowskiInner_apply, h0] at hnorm
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  exact hx.1 (funext fun i ↦ by fin_cases i <;> assumption)

/-- A vector `x` in `ℝ³₁` is timelike if `⟨x, x⟩ < 0`. -/
def IsTimelikeVec (x : Fin 3 → ℝ) : Prop := minkowskiInner x x < 0

theorem isTimelikeVec_def (x : Fin 3 → ℝ) : IsTimelikeVec x = (minkowskiInner x x < 0) := rfl

@[simp, grind =] theorem isTimelikeVec_iff {x : Fin 3 → ℝ} :
    IsTimelikeVec x ↔ minkowskiInner x x < 0 := Iff.rfl

/-- Pseudo-Euclidean norm `‖x‖ = √|⟨x, x⟩|` on `ℝ³₁`. -/
noncomputable def minkowskiNorm (x : Fin 3 → ℝ) : ℝ := Real.sqrt |minkowskiInner x x|

theorem minkowskiNorm_def (x : Fin 3 → ℝ) :
    minkowskiNorm x = Real.sqrt |minkowskiInner x x| := rfl

theorem minkowskiNorm_apply (x : Fin 3 → ℝ) :
    minkowskiNorm x = Real.sqrt |-x 0 * x 0 + x 1 * x 1 + x 2 * x 2| := by
  rw [minkowskiNorm_def, minkowskiInner_apply]

theorem minkowskiNorm_nonneg (x : Fin 3 → ℝ) : 0 ≤ minkowskiNorm x := Real.sqrt_nonneg _

theorem sq_minkowskiNorm (x : Fin 3 → ℝ) : minkowskiNorm x ^ 2 = |minkowskiInner x x| :=
  Real.sq_sqrt (abs_nonneg _)

/-- Lorentz–Minkowski vector cross product `x ∧ y` satisfying `⟨w, x ∧ y⟩ = det (w, x, y)`. -/
def minkowskiCross (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -PseudoEuclidean.signedCross3 lorentzSign x y

theorem minkowskiCross_def (x y : Fin 3 → ℝ) :
    minkowskiCross x y = -PseudoEuclidean.signedCross3 lorentzSign x y := rfl

@[simp, grind =] theorem minkowskiCross_apply_zero (x y : Fin 3 → ℝ) :
    minkowskiCross x y 0 = -(x 1 * y 2 - x 2 * y 1) := by
  simp [minkowskiCross_def]

@[simp, grind =] theorem minkowskiCross_apply_one (x y : Fin 3 → ℝ) :
    minkowskiCross x y 1 = -(x 0 * y 2 - x 2 * y 0) := by
  simp [minkowskiCross_def]

@[simp, grind =] theorem minkowskiCross_apply_two (x y : Fin 3 → ℝ) :
    minkowskiCross x y 2 = x 0 * y 1 - x 1 * y 0 := by
  simp [minkowskiCross_def]

theorem minkowskiCross_antisymm (x y : Fin 3 → ℝ) :
    minkowskiCross x y = -minkowskiCross y x := by
  simp only [minkowskiCross_def, PseudoEuclidean.signedCross3_antisymm lorentzSign x y, neg_neg]

@[simp, grind =] theorem minkowskiCross_self (x : Fin 3 → ℝ) : minkowskiCross x x = 0 := by
  simp [minkowskiCross_def]

@[simp, grind =] theorem minkowskiCross_zero_left (y : Fin 3 → ℝ) : minkowskiCross 0 y = 0 := by
  simp [minkowskiCross_def]

@[simp, grind =] theorem minkowskiCross_zero_right (x : Fin 3 → ℝ) : minkowskiCross x 0 = 0 := by
  simp [minkowskiCross_def]

theorem minkowskiCross_add_left (x₁ x₂ y : Fin 3 → ℝ) :
    minkowskiCross (x₁ + x₂) y = minkowskiCross x₁ y + minkowskiCross x₂ y := by
  simp [minkowskiCross_def, PseudoEuclidean.signedCross3_add_left, neg_add_rev, add_comm]

theorem minkowskiCross_add_right (x y₁ y₂ : Fin 3 → ℝ) :
    minkowskiCross x (y₁ + y₂) = minkowskiCross x y₁ + minkowskiCross x y₂ := by
  simp [minkowskiCross_def, PseudoEuclidean.signedCross3_add_right, neg_add_rev, add_comm]

theorem minkowskiCross_smul_left (c : ℝ) (x y : Fin 3 → ℝ) :
    minkowskiCross (c • x) y = c • minkowskiCross x y := by
  simp [minkowskiCross_def, PseudoEuclidean.signedCross3_smul_left]

theorem minkowskiCross_smul_right (c : ℝ) (x y : Fin 3 → ℝ) :
    minkowskiCross x (c • y) = c • minkowskiCross x y := by
  simp [minkowskiCross_def, PseudoEuclidean.signedCross3_smul_right]

theorem minkowskiCross_neg_left (x y : Fin 3 → ℝ) :
    minkowskiCross (-x) y = -minkowskiCross x y := by
  simpa using minkowskiCross_smul_left (-1) x y

theorem minkowskiCross_neg_right (x y : Fin 3 → ℝ) :
    minkowskiCross x (-y) = -minkowskiCross x y := by
  simpa using minkowskiCross_smul_right (-1) x y

theorem minkowskiCross_sub_left (x₁ x₂ y : Fin 3 → ℝ) :
    minkowskiCross (x₁ - x₂) y = minkowskiCross x₁ y - minkowskiCross x₂ y := by
  rw [sub_eq_add_neg, minkowskiCross_add_left, minkowskiCross_neg_left, ← sub_eq_add_neg]

theorem minkowskiCross_sub_right (x y₁ y₂ : Fin 3 → ℝ) :
    minkowskiCross x (y₁ - y₂) = minkowskiCross x y₁ - minkowskiCross x y₂ := by
  rw [sub_eq_add_neg, minkowskiCross_add_right, minkowskiCross_neg_right, ← sub_eq_add_neg]

theorem minkowskiInner_minkowskiCross_eq_det (w x y : Fin 3 → ℝ) :
    minkowskiInner w (minkowskiCross x y) = Matrix.det ![w, x, y] := by
  rw [minkowskiInner_apply, minkowskiCross_apply_zero, minkowskiCross_apply_one,
    minkowskiCross_apply_two, Matrix.det_fin_three (![w, x, y] : Matrix (Fin 3) (Fin 3) ℝ)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem minkowskiInner_minkowskiCross_left (x y : Fin 3 → ℝ) :
    minkowskiInner (minkowskiCross x y) x = 0 := by
  rw [minkowskiCross_def, minkowskiInner_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_left isCausalSignVec_lorentzSign, neg_zero]

theorem minkowskiInner_minkowskiCross_right (x y : Fin 3 → ℝ) :
    minkowskiInner (minkowskiCross x y) y = 0 := by
  rw [minkowskiCross_def, minkowskiInner_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_right isCausalSignVec_lorentzSign, neg_zero]

theorem minkowskiInner_minkowskiCross_self (x y : Fin 3 → ℝ) :
    minkowskiInner (minkowskiCross x y) (minkowskiCross x y) =
      minkowskiInner x y ^ 2 - minkowskiInner x x * minkowskiInner y y := by
  rw [minkowskiCross_def, minkowskiInner_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_neg_right, neg_neg,
    PseudoEuclidean.signedInner_signedCross3_self isCausalSignVec_lorentzSign]
  have hp : lorentzSign 0 * lorentzSign 1 * lorentzSign 2 = -1 := by norm_num
  rw [hp, ← minkowskiInner_def, ← minkowskiInner_def, ← minkowskiInner_def]
  ring

theorem minkowskiCross_minkowskiCross_left (x y z : Fin 3 → ℝ) :
    minkowskiCross (minkowskiCross x y) z =
      minkowskiInner y z • x - minkowskiInner x z • y := by
  rw [minkowskiCross_def, minkowskiCross_def, PseudoEuclidean.signedCross3_neg_left, neg_neg,
    PseudoEuclidean.signedCross3_signedCross3_left isCausalSignVec_lorentzSign]
  have hp : lorentzSign 0 * lorentzSign 1 * lorentzSign 2 = -1 := by norm_num
  rw [hp, neg_one_smul, neg_sub]
  rfl

theorem minkowskiCross_minkowskiCross_right (x y z : Fin 3 → ℝ) :
    minkowskiCross x (minkowskiCross y z) =
      minkowskiInner x y • z - minkowskiInner x z • y := by
  rw [minkowskiCross_antisymm x _, minkowskiCross_minkowskiCross_left, minkowskiInner_comm y x,
    minkowskiInner_comm z x, neg_sub]

theorem minkowskiCross_cyclic_of_unit_timelike_spacelike {x y z : Fin 3 → ℝ}
    (hx : minkowskiInner x x = -1) (hy : minkowskiInner y y = 1) (hxy : minkowskiInner x y = 0)
    (hz : z = minkowskiCross x y) :
    minkowskiCross z x = y ∧ minkowskiCross y z = -x := by
  subst hz
  refine ⟨?_, ?_⟩
  · rw [minkowskiCross_minkowskiCross_left, minkowskiInner_comm y x, hxy, hx, zero_smul,
      neg_one_smul, zero_sub, neg_neg]
  · rw [minkowskiCross_minkowskiCross_right, minkowskiInner_comm y x, hxy, hy, zero_smul,
      one_smul, zero_sub]

theorem hasDerivAt_minkowskiCross {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ minkowskiCross (u s) (v s))
      (minkowskiCross u' (v t) + minkowskiCross (u t) v') t := by
  rw [hasDerivAt_pi]
  intro i
  have hu0 := (hasDerivAt_pi.mp hu) 0
  have hu1 := (hasDerivAt_pi.mp hu) 1
  have hu2 := (hasDerivAt_pi.mp hu) 2
  have hv0 := (hasDerivAt_pi.mp hv) 0
  have hv1 := (hasDerivAt_pi.mp hv) 1
  have hv2 := (hasDerivAt_pi.mp hv) 2
  match i with
  | 0 =>
      simpa only [minkowskiCross_apply_zero, Pi.add_apply] using
        (((hu1.fun_mul hv2).fun_sub (hu2.fun_mul hv1)).fun_neg).congr_deriv
          (show -((u' 1 * v t 2 + u t 1 * v' 2) - (u' 2 * v t 1 + u t 2 * v' 1)) =
            -(u' 1 * v t 2 - u' 2 * v t 1) + -(u t 1 * v' 2 - u t 2 * v' 1) by ring)
  | 1 =>
      simpa only [minkowskiCross_apply_one, Pi.add_apply] using
        (((hu0.fun_mul hv2).fun_sub (hu2.fun_mul hv0)).fun_neg).congr_deriv
          (show -((u' 0 * v t 2 + u t 0 * v' 2) - (u' 2 * v t 0 + u t 2 * v' 0)) =
            -(u' 0 * v t 2 - u' 2 * v t 0) + -(u t 0 * v' 2 - u t 2 * v' 0) by ring)
  | 2 =>
      simpa only [minkowskiCross_apply_two, Pi.add_apply] using
        ((hu0.fun_mul hv1).fun_sub (hu1.fun_mul hv0)).congr_deriv
          (show (u' 0 * v t 1 + u t 0 * v' 1) - (u' 1 * v t 0 + u t 1 * v' 0) =
            (u' 0 * v t 1 - u' 1 * v t 0) + (u t 0 * v' 1 - u t 1 * v' 0) by ring)

theorem contDiffOn_minkowskiCross {m : WithTop ℕ∞} {I : Set ℝ} {u v : ℝ → Fin 3 → ℝ}
    (hu : ContDiffOn ℝ m u I) (hv : ContDiffOn ℝ m v I) :
    ContDiffOn ℝ m (fun t ↦ minkowskiCross (u t) (v t)) I := by
  rw [contDiffOn_pi]
  intro i
  have hu0 := (contDiffOn_pi.mp hu) 0
  have hu1 := (contDiffOn_pi.mp hu) 1
  have hu2 := (contDiffOn_pi.mp hu) 2
  have hv0 := (contDiffOn_pi.mp hv) 0
  have hv1 := (contDiffOn_pi.mp hv) 1
  have hv2 := (contDiffOn_pi.mp hv) 2
  fin_cases i
  · simpa [minkowskiCross_apply_zero] using ((hu1.mul hv2).sub (hu2.mul hv1)).neg
  · simpa [minkowskiCross_apply_one] using ((hu0.mul hv2).sub (hu2.mul hv0)).neg
  · simpa [minkowskiCross_apply_two] using (hu0.mul hv1).sub (hu1.mul hv0)

end LorentzSpace

/-! ### 2. Quadrics, Double Legendrian Fibrations, and Contact Pullback -/

section QuadricsAndFibrations

/-- Hyperbolic 2-space `H²(-1) = {x ∈ ℝ³₁ | ⟨x, x⟩ = -1}`. -/
def H2 : Set (Fin 3 → ℝ) := {x | minkowskiInner x x = -1}

/-- De Sitter 2-space `S²₁ = {x ∈ ℝ³₁ | ⟨x, x⟩ = 1}`. -/
def S2_1 : Set (Fin 3 → ℝ) := {x | minkowskiInner x x = 1}

/-- Punctured lightcone `LC* = {x ∈ ℝ³₁ \ {0} | ⟨x, x⟩ = 0}`. -/
def LCStar : Set (Fin 3 → ℝ) := {x | x ≠ 0 ∧ minkowskiInner x x = 0}

/-- Lightcone circle `S¹_+ = {x ∈ LC* | x₀ = 1}`. -/
def S1Plus : Set (Fin 3 → ℝ) := {x ∈ LCStar | x 0 = 1}

@[simp, grind =] theorem mem_H2_iff {x : Fin 3 → ℝ} : x ∈ H2 ↔ minkowskiInner x x = -1 := Iff.rfl

@[simp, grind =] theorem mem_S2_1_iff {x : Fin 3 → ℝ} : x ∈ S2_1 ↔ minkowskiInner x x = 1 :=
  Iff.rfl

@[simp, grind =] theorem mem_LCStar_iff {x : Fin 3 → ℝ} :
    x ∈ LCStar ↔ x ≠ 0 ∧ minkowskiInner x x = 0 := Iff.rfl

@[simp, grind =] theorem mem_S1Plus_iff {x : Fin 3 → ℝ} :
    x ∈ S1Plus ↔ x ∈ LCStar ∧ x 0 = 1 := Iff.rfl

theorem mem_S1Plus_iff_sq {x : Fin 3 → ℝ} :
    x ∈ S1Plus ↔ x 0 = 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1 := by
  refine ⟨fun ⟨⟨_, h0⟩, hx0⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hsq⟩ ↦ ⟨⟨fun hz ↦ ?_, ?_⟩, hx0⟩⟩
  · rw [minkowskiInner_apply, hx0] at h0; linarith
  · have h := congr_fun hz 0; rw [hx0] at h; norm_num at h
  · rw [minkowskiInner_apply, hx0]; linarith

/-- Projective normalization `x ↦ (1, x₁/x₀, x₂/x₀)` from `LC*` to `S¹_+`. -/
noncomputable def lightconeProj (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1, x 1 / x 0, x 2 / x 0]

theorem lightconeProj_def (x : Fin 3 → ℝ) :
    lightconeProj x = ![1, x 1 / x 0, x 2 / x 0] := rfl

theorem lightconeProj_eq_inv_fst_smul {x : Fin 3 → ℝ} (hx0 : x 0 ≠ 0) :
    lightconeProj x = (x 0)⁻¹ • x := by
  ext i
  fin_cases i <;> simp [lightconeProj_def, div_eq_inv_mul, inv_mul_cancel₀ hx0]

theorem lightconeProj_mem_S1Plus {x : Fin 3 → ℝ} (hx : x ∈ LCStar) :
    lightconeProj x ∈ S1Plus := by
  have hx0 : x 0 ≠ 0 := IsLightlikeVec.fst_ne_zero hx
  rw [mem_S1Plus_iff, mem_LCStar_iff, lightconeProj_eq_inv_fst_smul hx0]
  refine ⟨⟨smul_ne_zero (inv_ne_zero hx0) hx.1, ?_⟩, ?_⟩
  · rw [minkowskiInner_smul_left, minkowskiInner_smul_right, hx.2, mul_zero, mul_zero]
  · simp [inv_mul_cancel₀ hx0]

/-- First Legendrian space `Δ₁ = {(v, w) ∈ H²(-1) × S²₁ | ⟨v, w⟩ = 0}`. -/
def Delta1 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 ∈ H2 ∧ p.2 ∈ S2_1 ∧ minkowskiInner p.1 p.2 = 0}

/-- Second Legendrian space `Δ₄ = {(v, w) ∈ LC* × LC* | ⟨v, w⟩ = -2}`. -/
def Delta4 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 ∈ LCStar ∧ p.2 ∈ LCStar ∧ minkowskiInner p.1 p.2 = -2}

@[simp, grind =] theorem mem_Delta1_iff {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    p ∈ Delta1 ↔ p.1 ∈ H2 ∧ p.2 ∈ S2_1 ∧ minkowskiInner p.1 p.2 = 0 := Iff.rfl

@[simp, grind =] theorem mem_Delta4_iff {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    p ∈ Delta4 ↔ p.1 ∈ LCStar ∧ p.2 ∈ LCStar ∧ minkowskiInner p.1 p.2 = -2 := Iff.rfl

/-- Projection `π₁₁ : Δ₁ → H²(-1)`. -/
def pi11 (p : Delta1) : H2 := ⟨p.1.1, p.2.1⟩

/-- Projection `π₁₂ : Δ₁ → S²₁`. -/
def pi12 (p : Delta1) : S2_1 := ⟨p.1.2, p.2.2.1⟩

/-- Projection `π₄₁ : Δ₄ → LC*`. -/
def pi41 (p : Delta4) : LCStar := ⟨p.1.1, p.2.1⟩

/-- Projection `π₄₂ : Δ₄ → LC*`. -/
def pi42 (p : Delta4) : LCStar := ⟨p.1.2, p.2.2.1⟩

/-- Contact map `Φ(v, w) = ((v + w)/2, (v - w)/2)`. -/
def phiMap (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  ((1 / 2 : ℝ) • (p.1 + p.2), (1 / 2 : ℝ) • (p.1 - p.2))

/-- Inverse contact map `Φ⁻¹(v, w) = (v + w, v - w)`. -/
def phiInvMap (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (q.1 + q.2, q.1 - q.2)

theorem phiMap_phiInvMap (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : phiMap (phiInvMap q) = q := by
  ext i <;> simp [phiMap, phiInvMap] <;> ring

theorem phiInvMap_phiMap (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : phiInvMap (phiMap p) = p := by
  ext i <;> simp [phiMap, phiInvMap] <;> ring

theorem phiMap_mem_Delta1 {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hp : p ∈ Delta4) :
    phiMap p ∈ Delta1 := by
  rcases hp with ⟨hp1, hp2, hp12⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_H2_iff, phiMap, minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_add_left, minkowskiInner_add_right, hp1.2, hp2.2,
      minkowskiInner_comm p.2 p.1, hp12]
    norm_num
  · simp only [mem_S2_1_iff, phiMap, minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_sub_left, minkowskiInner_sub_right, hp1.2, hp2.2,
      minkowskiInner_comm p.2 p.1, hp12]
    norm_num
  · simp only [phiMap, minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_add_left, minkowskiInner_sub_right, hp1.2, hp2.2,
      minkowskiInner_comm p.2 p.1, hp12]
    norm_num

theorem phiInvMap_mem_Delta4 {q : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hq : q ∈ Delta1) :
    phiInvMap q ∈ Delta4 := by
  rcases hq with ⟨hq1, hq2, hq12⟩
  have h1 : minkowskiInner q.1 q.1 = -1 := hq1
  have h2 : minkowskiInner q.2 q.2 = 1 := hq2
  have hn1 : q.1 + q.2 ≠ 0 := fun hz ↦ by
    have := minkowskiInner_add_left q.1 q.2 q.1
    rw [hz, minkowskiInner_zero_left, h1, minkowskiInner_comm, hq12, add_zero] at this
    norm_num at this
  have hn2 : q.1 - q.2 ≠ 0 := fun hz ↦ by
    have := minkowskiInner_sub_left q.1 q.2 q.1
    rw [hz, minkowskiInner_zero_left, h1, minkowskiInner_comm, hq12, sub_zero] at this
    norm_num at this
  refine ⟨⟨hn1, ?_⟩, ⟨hn2, ?_⟩, ?_⟩
  · simp only [phiInvMap, minkowskiInner_add_left, minkowskiInner_add_right, h1, h2,
      minkowskiInner_comm q.2 q.1, hq12]
    norm_num
  · simp only [phiInvMap, minkowskiInner_sub_left, minkowskiInner_sub_right, h1, h2,
      minkowskiInner_comm q.2 q.1, hq12]
    norm_num
  · simp only [phiInvMap, minkowskiInner_add_left, minkowskiInner_sub_right, h1, h2,
      minkowskiInner_comm q.2 q.1, hq12]
    norm_num

theorem phiMap_mem_Delta1_iff {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    phiMap p ∈ Delta1 ↔ p ∈ Delta4 :=
  ⟨fun h ↦ by simpa [phiInvMap_phiMap] using phiInvMap_mem_Delta4 h, phiMap_mem_Delta1⟩

/-- Smooth contact diffeomorphism `Φ : Δ₄ ≃ Δ₁`. -/
def phiEquiv : Delta4 ≃ Delta1 where
  toFun p := ⟨phiMap p.1, phiMap_mem_Delta1 p.2⟩
  invFun q := ⟨phiInvMap q.1, phiInvMap_mem_Delta4 q.2⟩
  left_inv p := Subtype.ext (phiInvMap_phiMap p.1)
  right_inv q := Subtype.ext (phiMap_phiInvMap q.1)

@[simp] theorem phiEquiv_apply (p : Delta4) : (phiEquiv p).1 = phiMap p.1 := rfl

@[simp] theorem phiEquiv_symm_apply (q : Delta1) : (phiEquiv.symm q).1 = phiInvMap q.1 := rfl

theorem contDiff_phiMap {m : WithTop ℕ∞} : ContDiff ℝ m phiMap :=
  ((contDiff_fst.add contDiff_snd).const_smul (1 / 2 : ℝ)).prodMk
    ((contDiff_fst.sub contDiff_snd).const_smul (1 / 2 : ℝ))

theorem contDiff_phiInvMap {m : WithTop ℕ∞} : ContDiff ℝ m phiInvMap :=
  (contDiff_fst.add contDiff_snd).prodMk (contDiff_fst.sub contDiff_snd)

/-- Contact 1-form `θ₁ = ⟨dv, w⟩` evaluated on tangent vector `dp` at `p`. -/
def thetaForm1 (p dp : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := minkowskiInner dp.1 p.2

/-- Contact 1-form `θ₂ = ⟨v, dw⟩` evaluated on tangent vector `dp` at `p`. -/
def thetaForm2 (p dp : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := minkowskiInner p.1 dp.2

@[simp, grind =] theorem thetaForm1_apply (p dp : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    thetaForm1 p dp = minkowskiInner dp.1 p.2 := rfl

@[simp, grind =] theorem thetaForm2_apply (p dp : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    thetaForm2 p dp = minkowskiInner p.1 dp.2 := rfl

theorem thetaForm1_phiMap_pullback {p dp : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h1 : minkowskiInner p.1 dp.1 = 0) (h2 : minkowskiInner p.2 dp.2 = 0)
    (h12 : minkowskiInner dp.1 p.2 + minkowskiInner p.1 dp.2 = 0) :
    thetaForm1 (phiMap p) (phiMap dp) = -(1 / 2 : ℝ) * thetaForm1 p dp := by
  simp only [thetaForm1_apply, phiMap, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_add_left, minkowskiInner_sub_right]
  rw [minkowskiInner_comm dp.1 p.1, h1, minkowskiInner_comm dp.2 p.2, h2,
    minkowskiInner_comm dp.2 p.1]
  linarith

theorem thetaForm2_phiMap_pullback {p dp : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h1 : minkowskiInner p.1 dp.1 = 0) (h2 : minkowskiInner p.2 dp.2 = 0)
    (h12 : minkowskiInner dp.1 p.2 + minkowskiInner p.1 dp.2 = 0) :
    thetaForm2 (phiMap p) (phiMap dp) = -(1 / 2 : ℝ) * thetaForm2 p dp := by
  simp only [thetaForm2_apply, phiMap, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_add_left, minkowskiInner_sub_right]
  rw [h1, h2, minkowskiInner_comm p.2 dp.1]
  linarith

theorem hasDerivAt_thetaForm1_phiMap_pullback
    {c : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {dc : (Fin 3 → ℝ) × (Fin 3 → ℝ)} {t : ℝ}
    (hc : ∀ᶠ s in 𝓝 t, c s ∈ Delta4) (hdc : HasDerivAt c dc t) :
    HasDerivAt (fun s ↦ phiMap (c s)) (phiMap dc) t ∧
      thetaForm1 (phiMap (c t)) (phiMap dc) = -(1 / 2 : ℝ) * thetaForm1 (c t) dc := by
  have hc1 : HasDerivAt (fun s ↦ (c s).1) dc.1 t :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hdc
  have hc2 : HasDerivAt (fun s ↦ (c s).2) dc.2 t :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hdc
  have h01 : HasDerivAt (fun s ↦ minkowskiInner (c s).1 (c s).1) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hc.mono fun s hs ↦ hs.1.2)
  have h1 : minkowskiInner (c t).1 dc.1 = 0 := by
    have hd := (hasDerivAt_minkowskiInner hc1 hc1).unique h01
    rw [minkowskiInner_comm dc.1 (c t).1] at hd
    linarith
  have h02 : HasDerivAt (fun s ↦ minkowskiInner (c s).2 (c s).2) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hc.mono fun s hs ↦ hs.2.1.2)
  have h2 : minkowskiInner (c t).2 dc.2 = 0 := by
    have hd := (hasDerivAt_minkowskiInner hc2 hc2).unique h02
    rw [minkowskiInner_comm dc.2 (c t).2] at hd
    linarith
  have h012 : HasDerivAt (fun s ↦ minkowskiInner (c s).1 (c s).2) 0 t :=
    (hasDerivAt_const t (-2 : ℝ)).congr_of_eventuallyEq (hc.mono fun s hs ↦ hs.2.2)
  have h12 : minkowskiInner dc.1 (c t).2 + minkowskiInner (c t).1 dc.2 = 0 :=
    (hasDerivAt_minkowskiInner hc1 hc2).unique h012
  exact ⟨((hc1.add hc2).const_smul (1 / 2 : ℝ)).prodMk ((hc1.sub hc2).const_smul (1 / 2 : ℝ)),
    thetaForm1_phiMap_pullback h1 h2 h12⟩

theorem hasDerivAt_thetaForm2_phiMap_pullback
    {c : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {dc : (Fin 3 → ℝ) × (Fin 3 → ℝ)} {t : ℝ}
    (hc : ∀ᶠ s in 𝓝 t, c s ∈ Delta4) (hdc : HasDerivAt c dc t) :
    HasDerivAt (fun s ↦ phiMap (c s)) (phiMap dc) t ∧
      thetaForm2 (phiMap (c t)) (phiMap dc) = -(1 / 2 : ℝ) * thetaForm2 (c t) dc := by
  have hc1 : HasDerivAt (fun s ↦ (c s).1) dc.1 t :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hdc
  have hc2 : HasDerivAt (fun s ↦ (c s).2) dc.2 t :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hdc
  have h1 : minkowskiInner (c t).1 dc.1 = 0 := by
    have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hc.mono fun s hs ↦ hs.1.2)
    have hd := (hasDerivAt_minkowskiInner hc1 hc1).unique h0
    rw [minkowskiInner_comm dc.1 (c t).1] at hd; linarith
  have h2 : minkowskiInner (c t).2 dc.2 = 0 := by
    have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hc.mono fun s hs ↦ hs.2.1.2)
    have hd := (hasDerivAt_minkowskiInner hc2 hc2).unique h0
    rw [minkowskiInner_comm dc.2 (c t).2] at hd; linarith
  have h12 : minkowskiInner dc.1 (c t).2 + minkowskiInner (c t).1 dc.2 = 0 :=
    (hasDerivAt_minkowskiInner hc1 hc2).unique
      ((hasDerivAt_const t (-2 : ℝ)).congr_of_eventuallyEq (hc.mono fun s hs ↦ hs.2.2))
  exact ⟨(hasDerivAt_thetaForm1_phiMap_pullback hc hdc).1,
    thetaForm2_phiMap_pullback h1 h2 h12⟩

end QuadricsAndFibrations

/-! ### 3. Lorentz Groups `O(1, 2)` and `SO(1, 2)` -/

section LorentzGroups

/-- Lorentz signature matrix `Z = diag(-1, 1, 1)`. -/
def ZMat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lorentzSign

theorem ZMat_def : ZMat = Matrix.diagonal lorentzSign := rfl

@[simp] theorem ZMat_transpose : ZMatᵀ = ZMat := by
  rw [ZMat_def, Matrix.diagonal_transpose]

@[simp] theorem ZMat_mul_self : ZMat * ZMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ZMat_def, Matrix.mul_apply, Fin.sum_univ_three]

@[simp] theorem det_ZMat : ZMat.det = -1 := by
  rw [ZMat_def, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

theorem ZMat_mulVec (x : Fin 3 → ℝ) : ZMat *ᵥ x = ![-(x 0), x 1, x 2] := by
  ext i; fin_cases i <;> simp [ZMat_def, Matrix.mulVec_diagonal]

theorem minkowskiInner_eq_dotProduct_ZMat (x y : Fin 3 → ℝ) :
    minkowskiInner x y = x ⬝ᵥ (ZMat *ᵥ y) := by
  rw [minkowskiInner_apply, ZMat_mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Pseudo-orthogonal group `O(1, 2) = {A | Aᵀ * Z * A = Z}`. -/
def O12 : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  (Matrix.isometryMatrices ZMat : Set (Matrix (Fin 3) (Fin 3) ℝ))

/-- Proper Lorentz group `SO(1, 2) = {A ∈ O(1, 2) | det A = 1}`. -/
def SO12 : Set (Matrix (Fin 3) (Fin 3) ℝ) := {A | A ∈ O12 ∧ A.det = 1}

namespace O12

@[simp, grind =] theorem mem_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ O12 ↔ Aᵀ * ZMat * A = ZMat := Matrix.mem_isometryMatrices

theorem one_mem : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ O12 :=
  (Matrix.isometryMatrices ZMat).one_mem

theorem mul_mem {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12) (hB : B ∈ O12) :
    A * B ∈ O12 :=
  (Matrix.isometryMatrices ZMat).mul_mem hA hB

theorem left_inv_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12) :
    (ZMat * Aᵀ * ZMat) * A = 1 := by
  calc (ZMat * Aᵀ * ZMat) * A = ZMat * (Aᵀ * ZMat * A) := by simp only [Matrix.mul_assoc]
    _ = ZMat * ZMat := by rw [mem_iff.mp hA]
    _ = 1 := ZMat_mul_self

theorem right_inv_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12) :
    A * (ZMat * Aᵀ * ZMat) = 1 :=
  mul_eq_one_comm.mp (left_inv_eq hA)

theorem inv_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12) :
    A⁻¹ = ZMat * Aᵀ * ZMat :=
  Matrix.inv_eq_left_inv (left_inv_eq hA)

theorem isUnit {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12) : IsUnit A :=
  ⟨⟨A, ZMat * Aᵀ * ZMat, right_inv_eq hA, left_inv_eq hA⟩, rfl⟩

theorem transpose_mem {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12) : Aᵀ ∈ O12 := by
  rw [mem_iff, Matrix.transpose_transpose]
  calc A * ZMat * Aᵀ = (A * ZMat * Aᵀ) * (ZMat * ZMat) := by
          rw [ZMat_mul_self, Matrix.mul_one]
    _ = (A * (ZMat * Aᵀ * ZMat)) * ZMat := by simp only [Matrix.mul_assoc]
    _ = 1 * ZMat := by rw [right_inv_eq hA]
    _ = ZMat := Matrix.one_mul ZMat

theorem inv_mem {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12) : A⁻¹ ∈ O12 :=
  Matrix.nonsing_inv_mem_isometryMatrices hA ((Matrix.isUnit_iff_isUnit_det A).mp (isUnit hA))

theorem det_sq_eq_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12) : A.det ^ 2 = 1 := by
  have hd := congr_arg Matrix.det (mem_iff.mp hA)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_ZMat] at hd
  linarith

theorem minkowskiInner_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ O12)
    (a b : Fin 3 → ℝ) :
    minkowskiInner (A *ᵥ a) (A *ᵥ b) = minkowskiInner a b := by
  simpa only [minkowskiInner_eq_dotProduct_ZMat] using
    Matrix.mulVec_dotProduct_mulVec_mulVec_of_mem_isometryMatrices hA a b

end O12

namespace SO12

@[simp, grind =] theorem mem_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ SO12 ↔ A ∈ O12 ∧ A.det = 1 := Iff.rfl

theorem mem_O12 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) : A ∈ O12 := hA.1

theorem det_eq_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) : A.det = 1 := hA.2

theorem one_mem : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ SO12 :=
  ⟨O12.one_mem, Matrix.det_one⟩

theorem mul_mem {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) (hB : B ∈ SO12) :
    A * B ∈ SO12 :=
  ⟨O12.mul_mem hA.1 hB.1, by rw [Matrix.det_mul, hA.2, hB.2, mul_one]⟩

theorem transpose_mem {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) : Aᵀ ∈ SO12 :=
  ⟨O12.transpose_mem hA.1, by rw [Matrix.det_transpose, hA.2]⟩

theorem inv_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) :
    A⁻¹ = ZMat * Aᵀ * ZMat := O12.inv_eq hA.1

theorem isUnit {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) : IsUnit A :=
  O12.isUnit hA.1

theorem inv_mem {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) : A⁻¹ ∈ SO12 :=
  ⟨O12.inv_mem hA.1, by rw [Matrix.det_nonsing_inv, hA.2, Ring.inverse_one]⟩

theorem minkowskiInner_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12)
    (a b : Fin 3 → ℝ) :
    minkowskiInner (A *ᵥ a) (A *ᵥ b) = minkowskiInner a b :=
  O12.minkowskiInner_mulVec hA.1 a b

theorem minkowskiCross_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12)
    (a b : Fin 3 → ℝ) :
    A *ᵥ minkowskiCross a b = minkowskiCross (A *ᵥ a) (A *ᵥ b) := by
  apply eq_of_forall_minkowskiInner
  intro w
  have hw : A *ᵥ (A⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, inv_eq hA, O12.right_inv_eq hA.1, Matrix.one_mulVec]
  calc minkowskiInner (A *ᵥ minkowskiCross a b) w
      = minkowskiInner (A *ᵥ minkowskiCross a b) (A *ᵥ (A⁻¹ *ᵥ w)) := by rw [hw]
    _ = minkowskiInner (A⁻¹ *ᵥ w) (minkowskiCross a b) := by
          rw [minkowskiInner_mulVec hA, minkowskiInner_comm]
    _ = Matrix.det ![A⁻¹ *ᵥ w, a, b] := minkowskiInner_minkowskiCross_eq_det _ a b
    _ = Matrix.det (Matrix.of ![A⁻¹ *ᵥ w, a, b] * Aᵀ) := by
          rw [Matrix.det_mul, Matrix.det_transpose, hA.2, mul_one]; rfl
    _ = Matrix.det ![w, A *ᵥ a, A *ᵥ b] := by
          congr 1
          ext i j
          fin_cases i
          · have h0 := congr_fun hw j
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h0
          · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
          · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    _ = minkowskiInner w (minkowskiCross (A *ᵥ a) (A *ᵥ b)) :=
          (minkowskiInner_minkowskiCross_eq_det w _ _).symm
    _ = minkowskiInner (minkowskiCross (A *ᵥ a) (A *ᵥ b)) w := minkowskiInner_comm _ _

theorem mulVec_mem_H2 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) {x : Fin 3 → ℝ}
    (hx : x ∈ H2) : A *ᵥ x ∈ H2 := by
  rw [mem_H2_iff, minkowskiInner_mulVec hA]; exact hx

theorem mulVec_mem_S2_1 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) {x : Fin 3 → ℝ}
    (hx : x ∈ S2_1) : A *ᵥ x ∈ S2_1 := by
  rw [mem_S2_1_iff, minkowskiInner_mulVec hA]; exact hx

theorem mulVec_mem_LCStar {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12) {x : Fin 3 → ℝ}
    (hx : x ∈ LCStar) : A *ᵥ x ∈ LCStar := by
  refine ⟨fun hz ↦ hx.1 ?_, ?_⟩
  · have := congr_arg (A⁻¹ *ᵥ ·) hz
    rwa [Matrix.mulVec_mulVec, inv_eq hA, O12.left_inv_eq hA.1, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rw [minkowskiInner_mulVec hA]; exact hx.2

theorem prod_mulVec_mem_Delta4 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO12)
    {x y : Fin 3 → ℝ} (hxy : (x, y) ∈ Delta4) : (A *ᵥ x, A *ᵥ y) ∈ Delta4 :=
  ⟨mulVec_mem_LCStar hA hxy.1, mulVec_mem_LCStar hA hxy.2.1,
    by rw [minkowskiInner_mulVec hA]; exact hxy.2.2⟩

end SO12

end LorentzGroups

/-! ### 4. Open Intervals and Dense Non-Vanishing Predicates -/

section IntervalAndNonzero

/-- An open, preconnected, nonempty subset `I ⊆ ℝ` (nonempty open interval). -/
def IsOpenInterval (I : Set ℝ) : Prop := IsOpen I ∧ IsPreconnected I ∧ I.Nonempty

theorem isOpenInterval_def (I : Set ℝ) :
    IsOpenInterval I = (IsOpen I ∧ IsPreconnected I ∧ I.Nonempty) := rfl

theorem isOpenInterval_iff {I : Set ℝ} :
    IsOpenInterval I ↔ IsOpen I ∧ IsPreconnected I ∧ I.Nonempty := Iff.rfl

namespace IsOpenInterval

theorem isOpen {I : Set ℝ} (hI : IsOpenInterval I) : IsOpen I := hI.1
theorem isPreconnected {I : Set ℝ} (hI : IsOpenInterval I) : IsPreconnected I := hI.2.1
theorem nonempty {I : Set ℝ} (hI : IsOpenInterval I) : I.Nonempty := hI.2.2
theorem ordConnected {I : Set ℝ} (hI : IsOpenInterval I) : I.OrdConnected :=
  hI.isPreconnected.ordConnected
theorem convex {I : Set ℝ} (hI : IsOpenInterval I) : Convex ℝ I :=
  hI.ordConnected.convex
theorem uniqueDiffOn {I : Set ℝ} (hI : IsOpenInterval I) : UniqueDiffOn ℝ I :=
  hI.isOpen.uniqueDiffOn

theorem Icc_subset {I : Set ℝ} (hI : IsOpenInterval I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    Set.Icc a b ⊆ I :=
  hI.ordConnected.out ha hb

theorem uIcc_subset {I : Set ℝ} (hI : IsOpenInterval I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    Set.uIcc a b ⊆ I :=
  hI.ordConnected.uIcc_subset ha hb

theorem eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → E}
    (hf : ∀ t ∈ I, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t := by
  refine hI.convex.is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hf r hr).differentiableAt.differentiableWithinAt) (fun r hr ↦ ?_) hs ht
  rw [fderivWithin_of_isOpen hI.isOpen hr, (hf r hr).hasFDerivAt.fderiv]
  ext; simp

theorem eq_const_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → E}
    (hfd : DifferentiableOn ℝ f I) (hf0 : ∀ t ∈ I, deriv f t = 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  refine hI.eq_const_of_hasDerivAt_zero (fun r hr ↦ ?_) hs ht
  have hd : DifferentiableAt ℝ f r := (hfd r hr).differentiableAt (hI.isOpen.mem_nhds hr)
  simpa only [hf0 r hr] using hd.hasDerivAt

theorem hasDerivAt_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → E}
    (hf : ContinuousOn f I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ ∫ s in t₀..τ, f s) (f t) t := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI.isOpen t ht
  have ht1 : t - r / 2 ∈ I := hr_sub (by simp [abs_of_pos hr_pos]; linarith)
  have ht2 : t + r / 2 ∈ I := hr_sub (by simp [abs_of_pos hr_pos]; linarith)
  set a := min t₀ (t - r / 2)
  set b := max t₀ (t + r / 2)
  have haI : a ∈ I := by
    rcases le_total t₀ (t - r / 2) with h | h <;> simp [a, h, ht₀, ht1]
  have hbI : b ∈ I := by
    rcases le_total t₀ (t + r / 2) with h | h <;> simp [b, h, ht₀, ht2]
  have hab : a ≤ b := (min_le_right _ _).trans (le_trans (by linarith) (le_max_right _ _))
  have hIcc : Set.Icc a b ⊆ I := hI.Icc_subset haI hbI
  let g := TauCeti.extendIcc a b hab f
  have hg_cont : Continuous g := TauCeti.continuous_extendIcc_of_continuousOn hab (hf.mono hIcc)
  have hg_deriv : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, g s) (g t) t :=
    (hg_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have ht_Icc : t ∈ Set.Icc a b := ⟨(min_le_right _ _).trans (by linarith),
    le_trans (by linarith) (le_max_right _ _)⟩
  have hgt : g t = f t := TauCeti.extendIcc_of_mem hab f ht_Icc
  rw [hgt] at hg_deriv
  refine hg_deriv.congr_of_eventuallyEq (Filter.eventually_of_mem
    (Metric.ball_mem_nhds t (half_pos hr_pos)) fun τ hτ ↦ ?_)
  have hτ_dist : |τ - t| < r / 2 := by simpa [Real.dist_eq] using hτ
  have hτ_Icc : τ ∈ Set.Icc a b := by
    rcases abs_lt.mp hτ_dist with ⟨h1, h2⟩
    exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  have ht₀_Icc : t₀ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  exact intervalIntegral.integral_congr fun s hs ↦
    (TauCeti.extendIcc_of_mem hab f (Set.uIcc_subset_Icc ht₀_Icc hτ_Icc hs)).symm

theorem contDiffOn_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpenInterval I) {F f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f I) (hF : ∀ t ∈ I, HasDerivAt F (f t) t) :
    ContDiffOn ℝ ∞ F I := by
  rw [contDiffOn_infty]
  intro m
  induction m with
  | zero =>
      change ContDiffOn ℝ 0 F I
      rw [contDiffOn_zero]
      exact fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt
  | succ m _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI.isOpen]
      refine ⟨fun t ht ↦ (hF t ht).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      have hf_eq : ContDiffOn ℝ m f I := (contDiffOn_infty.mp hf) m
      exact hf_eq.congr fun t ht ↦ (hF t ht).deriv

theorem contDiffOn_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ s in t₀..t, f s) I :=
  hI.contDiffOn_of_hasDerivAt hf fun _ ht ↦
    hI.hasDerivAt_intervalIntegral hf.continuousOn ht₀ ht

end IsOpenInterval

theorem isOpenInterval_univ : IsOpenInterval (Set.univ : Set ℝ) :=
  ⟨isOpen_univ, isPreconnected_univ, Set.univ_nonempty⟩

theorem isOpenInterval_Ioo {a b : ℝ} (hab : a < b) : IsOpenInterval (Set.Ioo a b) :=
  ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨(a + b) / 2, by linarith, by linarith⟩⟩

/-- Dense non-vanishing on `I`: `{t ∈ I | f t ≠ 0}` is dense in `I` (`f ≢ 0`). -/
def DenseNonzeroOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  I ⊆ closure {t ∈ I | f t ≠ 0}

theorem denseNonzeroOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    DenseNonzeroOn I f = (I ⊆ closure {t ∈ I | f t ≠ 0}) := rfl

theorem denseNonzeroOn_iff {I : Set ℝ} {f : ℝ → ℝ} :
    DenseNonzeroOn I f ↔ I ⊆ closure {t ∈ I | f t ≠ 0} := Iff.rfl

namespace DenseNonzeroOn

theorem exists_ne_zero_of_isOpen_nonempty {I : Set ℝ} {f : ℝ → ℝ} (hf : DenseNonzeroOn I f)
    {U : Set ℝ} (hUI : U ⊆ I) (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ t ∈ U, f t ≠ 0 := by
  obtain ⟨t, htU⟩ := hUne
  have hcl : t ∈ closure {s ∈ I | f s ≠ 0} := hf (hUI htU)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo t htU
  obtain ⟨s, hs, hsU⟩ := Metric.mem_closure_iff.mp hcl r hr_pos
  exact ⟨s, hr_sub (by simpa [dist_comm] using hsU), hs.2⟩

theorem not_eqOn_zero {I : Set ℝ} {f : ℝ → ℝ} (hf : DenseNonzeroOn I f)
    {U : Set ℝ} (hUI : U ⊆ I) (hUo : IsOpen U) (hUne : U.Nonempty) :
    ¬ ∀ t ∈ U, f t = 0 := by
  intro hz
  obtain ⟨t, htU, hft⟩ := hf.exists_ne_zero_of_isOpen_nonempty hUI hUo hUne
  exact hft (hz t htU)

theorem eq_const_ne_zero {I : Set ℝ} {f : ℝ → ℝ} (hf : DenseNonzeroOn I f) (hIne : I.Nonempty)
    {c : ℝ} (hfc : ∀ t ∈ I, f t = c) : c ≠ 0 := by
  obtain ⟨t, ht⟩ := hIne
  obtain ⟨s, hs, _⟩ := Metric.mem_closure_iff.mp (hf ht) 1 one_pos
  have := hfc s hs.1
  intro hc0
  rw [hc0] at this
  exact hs.2 this

theorem mul_eq_zero_imp {I : Set ℝ} {f g : ℝ → ℝ} (hf : DenseNonzeroOn I f)
    (hg : ContinuousOn g I) (hfg : ∀ t ∈ I, f t * g t = 0) :
    ∀ t ∈ I, g t = 0 := by
  intro t ht
  have hcl : t ∈ closure {s ∈ I | f s ≠ 0} := hf ht
  have hsub : {s ∈ I | f s ≠ 0} ⊆ I := fun s hs ↦ hs.1
  have hlim : Filter.Tendsto g (𝓝[{s ∈ I | f s ≠ 0}] t) (𝓝 (g t)) :=
    (hg t ht).tendsto.mono_left (nhdsWithin_mono t hsub)
  have hzero : Filter.Tendsto g (𝓝[{s ∈ I | f s ≠ 0}] t) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
      ((mul_eq_zero.mp (hfg s hs.1)).resolve_left hs.2).symm)
  have : Filter.NeBot (𝓝[{s ∈ I | f s ≠ 0}] t) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique hlim hzero

end DenseNonzeroOn

theorem denseNonzeroOn_of_ne_zero {I : Set ℝ} {f : ℝ → ℝ} (hf : ∀ t ∈ I, f t ≠ 0) :
    DenseNonzeroOn I f := by
  intro t ht
  exact subset_closure ⟨ht, hf t ht⟩

theorem denseNonzeroOn_neg {I : Set ℝ} {f : ℝ → ℝ} :
    DenseNonzeroOn I (-f) ↔ DenseNonzeroOn I f := by
  simp [denseNonzeroOn_iff]

theorem denseNonzeroOn_smul {I : Set ℝ} {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} :
    DenseNonzeroOn I (c • f) ↔ DenseNonzeroOn I f := by
  simp [denseNonzeroOn_iff, hc]

end IntervalAndNonzero

end

end Papers.arxiv_2412_10708
