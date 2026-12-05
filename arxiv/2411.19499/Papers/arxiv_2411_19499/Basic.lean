module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Intrinsic Rotational Surfaces in Lorentz–Minkowski 3-Space

Foundational geometry and Section 1 definitions for intrinsic rotational surfaces with twist in
the Lorentz–Minkowski three-space $\mathbb{E}_1^3 = (\mathbb{R}^3, dx_1^2 + dx_2^2 - dx_3^2)$.
See `SurfacesOfRevolution` and `Enneper` for the Section 1 surface-of-revolution and Enneper
examples built on these foundations.

## Main declarations

- **Lorentz–Minkowski `3`-space and cross product**: `minkowski3Sign`, `lorentzInner`,
  `lorentzCross`, `lorentzInner_lorentzCross_eq_det`, `lorentzInner_lorentzCross_self`,
  `lorentzCross_cross_left`, `lorentzCross_cross_right`, `uvVec`, `surfaceFrameNormal`.
- **Rotations, domains, and twist**: `rotMatrix`, `hypRotMatrix`, `rotMatrix_conj_diag`,
  `hypRotMatrix_conj_diag`, `IsOpenInterval`, `rectDomain`, `IsIntrinsicRotationalOn`,
  `HasTwistOn`, automatic regularity `HasTwistOn.contDiffOn_lam1`, `HasTwistOn.contDiffOn_lam2`,
  and curvature formulas `HasTwistOn.meanCurv_eq`, `HasTwistOn.gaussCurv_eq`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 1:
  - Lorentz–Minkowski metric and intrinsic rotational surfaces (`IsIntrinsicRotationalOn`).
  - Definition of twist `α` and curvature/regularity consequences (`HasTwistOn`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2411_19499

/-! ### 1. Lorentz–Minkowski 3-Space `E₁³`, Cross Product, and Coordinate Frame -/

section Minkowski3

/-- Causal sign vector `![1, 1, -1]` of Lorentz–Minkowski `3`-space `E₁³`. -/
def minkowski3Sign : Fin 3 → ℝ := ![1, 1, -1]

/-- Definitional unfolding of `minkowski3Sign`. -/
theorem minkowski3Sign_def : minkowski3Sign = ![1, 1, -1] := rfl

@[simp, grind =] theorem minkowski3Sign_zero : minkowski3Sign 0 = 1 := rfl
@[simp, grind =] theorem minkowski3Sign_one : minkowski3Sign 1 = 1 := rfl
@[simp, grind =] theorem minkowski3Sign_two : minkowski3Sign 2 = -1 := rfl

/-- Identification of `minkowski3Sign` with `PseudoEuclidean.pseudoEuclideanSign 3 1`. -/
theorem minkowski3Sign_eq_pseudoEuclideanSign :
    minkowski3Sign = PseudoEuclidean.pseudoEuclideanSign 3 1 := by
  ext i; fin_cases i <;> norm_num [PseudoEuclidean.pseudoEuclideanSign_apply]

/-- `minkowski3Sign` is a causal sign vector. -/
theorem isCausalSignVec_minkowski3Sign :
    PseudoEuclidean.IsCausalSignVec minkowski3Sign := fun i ↦ by
  fin_cases i <;> norm_num

/-- Product of the coordinates of `minkowski3Sign` equals `-1`. -/
theorem prod_minkowski3Sign : minkowski3Sign 0 * minkowski3Sign 1 * minkowski3Sign 2 = -1 := by
  norm_num

/-- Lorentz–Minkowski inner product `u 0 * v 0 + u 1 * v 1 - u 2 * v 2` on `Fin 3 → ℝ`. -/
def lorentzInner (u v : Fin 3 → ℝ) : ℝ := PseudoEuclidean.signedInner minkowski3Sign u v

/-- Definitional unfolding of `lorentzInner`. -/
theorem lorentzInner_def (u v : Fin 3 → ℝ) :
    lorentzInner u v = PseudoEuclidean.signedInner minkowski3Sign u v := rfl

/-- Explicit coordinate formula for `lorentzInner`. -/
@[simp, grind =] theorem lorentzInner_apply (u v : Fin 3 → ℝ) :
    lorentzInner u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  rw [lorentzInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [minkowski3Sign_zero, minkowski3Sign_one, minkowski3Sign_two]; ring

theorem lorentzInner_comm (u v : Fin 3 → ℝ) : lorentzInner u v = lorentzInner v u :=
  PseudoEuclidean.signedInner_comm minkowski3Sign u v

theorem lorentzInner_zero_left (v : Fin 3 → ℝ) : lorentzInner 0 v = 0 :=
  PseudoEuclidean.signedInner_zero_left minkowski3Sign v

theorem lorentzInner_zero_right (u : Fin 3 → ℝ) : lorentzInner u 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right minkowski3Sign u

theorem lorentzInner_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    lorentzInner (u₁ + u₂) v = lorentzInner u₁ v + lorentzInner u₂ v :=
  PseudoEuclidean.signedInner_add_left minkowski3Sign u₁ u₂ v

theorem lorentzInner_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    lorentzInner u (v₁ + v₂) = lorentzInner u v₁ + lorentzInner u v₂ :=
  PseudoEuclidean.signedInner_add_right minkowski3Sign u v₁ v₂

theorem lorentzInner_sub_left (u₁ u₂ v : Fin 3 → ℝ) :
    lorentzInner (u₁ - u₂) v = lorentzInner u₁ v - lorentzInner u₂ v :=
  PseudoEuclidean.signedInner_sub_left minkowski3Sign u₁ u₂ v

theorem lorentzInner_sub_right (u v₁ v₂ : Fin 3 → ℝ) :
    lorentzInner u (v₁ - v₂) = lorentzInner u v₁ - lorentzInner u v₂ :=
  PseudoEuclidean.signedInner_sub_right minkowski3Sign u v₁ v₂

theorem lorentzInner_neg_left (u v : Fin 3 → ℝ) :
    lorentzInner (-u) v = -lorentzInner u v :=
  PseudoEuclidean.signedInner_neg_left minkowski3Sign u v

theorem lorentzInner_neg_right (u v : Fin 3 → ℝ) :
    lorentzInner u (-v) = -lorentzInner u v :=
  PseudoEuclidean.signedInner_neg_right minkowski3Sign u v

theorem lorentzInner_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner (c • u) v = c * lorentzInner u v :=
  PseudoEuclidean.signedInner_smul_left minkowski3Sign c u v

theorem lorentzInner_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner u (c • v) = c * lorentzInner u v :=
  PseudoEuclidean.signedInner_smul_right minkowski3Sign c u v

/-- Product rule for `lorentzInner` along differentiable curves `ℝ → Fin 3 → ℝ`. -/
theorem hasDerivAt_lorentzInner {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ lorentzInner (u s) (v s))
      (lorentzInner u' (v t) + lorentzInner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner minkowski3Sign hu hv

/-- Lorentz–Minkowski cross product in `E₁³`, characterized by `⟨u × v, w⟩ = det [u, v, w]`. -/
def lorentzCross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -PseudoEuclidean.signedCross3 minkowski3Sign u v

/-- Definitional unfolding of `lorentzCross`. -/
theorem lorentzCross_def (u v : Fin 3 → ℝ) :
    lorentzCross u v = -PseudoEuclidean.signedCross3 minkowski3Sign u v := rfl

@[simp, grind =] theorem lorentzCross_apply_zero (u v : Fin 3 → ℝ) :
    lorentzCross u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [lorentzCross_def]

@[simp, grind =] theorem lorentzCross_apply_one (u v : Fin 3 → ℝ) :
    lorentzCross u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [lorentzCross_def, sub_eq_add_neg]

@[simp, grind =] theorem lorentzCross_apply_two (u v : Fin 3 → ℝ) :
    lorentzCross u v 2 = -(u 0 * v 1 - u 1 * v 0) := by
  simp [lorentzCross_def]

/-- Explicit `![...]` vector representation of `lorentzCross`. -/
theorem lorentzCross_eq_vec (u v : Fin 3 → ℝ) :
    lorentzCross u v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, -(u 0 * v 1 - u 1 * v 0)] := by
  ext i; fin_cases i <;> simp

theorem lorentzCross_antisymm (u v : Fin 3 → ℝ) : lorentzCross u v = -lorentzCross v u := by
  rw [lorentzCross_def, lorentzCross_def, PseudoEuclidean.signedCross3_antisymm]

@[simp, grind =] theorem lorentzCross_self (u : Fin 3 → ℝ) : lorentzCross u u = 0 := by
  simp [lorentzCross_def]

@[simp, grind =] theorem lorentzCross_zero_left (v : Fin 3 → ℝ) : lorentzCross 0 v = 0 := by
  simp [lorentzCross_def]

@[simp, grind =] theorem lorentzCross_zero_right (u : Fin 3 → ℝ) : lorentzCross u 0 = 0 := by
  simp [lorentzCross_def]

theorem lorentzCross_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    lorentzCross (u₁ + u₂) v = lorentzCross u₁ v + lorentzCross u₂ v := by
  simp only [lorentzCross_def, PseudoEuclidean.signedCross3_add_left, neg_add]

theorem lorentzCross_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    lorentzCross u (v₁ + v₂) = lorentzCross u v₁ + lorentzCross u v₂ := by
  simp only [lorentzCross_def, PseudoEuclidean.signedCross3_add_right, neg_add]

theorem lorentzCross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzCross (c • u) v = c • lorentzCross u v := by
  simp only [lorentzCross_def, PseudoEuclidean.signedCross3_smul_left, smul_neg]

theorem lorentzCross_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzCross u (c • v) = c • lorentzCross u v := by
  simp only [lorentzCross_def, PseudoEuclidean.signedCross3_smul_right, smul_neg]

theorem lorentzCross_neg_left (u v : Fin 3 → ℝ) :
    lorentzCross (-u) v = -lorentzCross u v := by
  simp only [lorentzCross_def, PseudoEuclidean.signedCross3_neg_left]

theorem lorentzCross_neg_right (u v : Fin 3 → ℝ) :
    lorentzCross u (-v) = -lorentzCross u v := by
  simp only [lorentzCross_def, PseudoEuclidean.signedCross3_neg_right]

/-- Mixed triple product identity `⟨u × v, w⟩ = det [u, v, w]` in `E₁³`. -/
theorem lorentzInner_lorentzCross_eq_det (u v w : Fin 3 → ℝ) :
    lorentzInner (lorentzCross u v) w = Matrix.det ![u, v, w] := by
  rw [lorentzInner_def, lorentzCross_def, PseudoEuclidean.signedInner_neg_left,
    ← PseudoEuclidean.signedMixed3_def,
    PseudoEuclidean.signedMixed3_eq_neg_det isCausalSignVec_minkowski3Sign, neg_neg]

/-- Left orthogonality `⟨u × v, u⟩ = 0` in `E₁³`. -/
theorem lorentzInner_lorentzCross_left (u v : Fin 3 → ℝ) :
    lorentzInner (lorentzCross u v) u = 0 := by
  rw [lorentzInner_def, lorentzCross_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_left isCausalSignVec_minkowski3Sign, neg_zero]

/-- Right orthogonality `⟨u × v, v⟩ = 0` in `E₁³`. -/
theorem lorentzInner_lorentzCross_right (u v : Fin 3 → ℝ) :
    lorentzInner (lorentzCross u v) v = 0 := by
  rw [lorentzInner_def, lorentzCross_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_right isCausalSignVec_minkowski3Sign, neg_zero]

/-- Polarized Lagrange–Binet–Cauchy identity for `lorentzCross`. -/
theorem lorentzInner_lorentzCross_lorentzCross (u v w z : Fin 3 → ℝ) :
    lorentzInner (lorentzCross u v) (lorentzCross w z) =
      -(lorentzInner u w * lorentzInner v z - lorentzInner u z * lorentzInner v w) := by
  rw [lorentzInner_def, lorentzCross_def, lorentzCross_def,
    PseudoEuclidean.signedInner_neg_left, PseudoEuclidean.signedInner_neg_right, neg_neg,
    PseudoEuclidean.signedInner_signedCross3_signedCross3 isCausalSignVec_minkowski3Sign,
    prod_minkowski3Sign]
  simp only [lorentzInner_def, neg_mul, one_mul]

/-- Lagrange identity `⟨u × v, u × v⟩ = -(⟨u, u⟩⟨v, v⟩ - ⟨u, v⟩²)` in `E₁³`. -/
theorem lorentzInner_lorentzCross_self (u v : Fin 3 → ℝ) :
    lorentzInner (lorentzCross u v) (lorentzCross u v) =
      -(lorentzInner u u * lorentzInner v v - lorentzInner u v ^ 2) := by
  rw [lorentzInner_lorentzCross_lorentzCross, lorentzInner_comm v u, sq]

/-- Left double cross product formula `(u × v) × w = ⟨v, w⟩ u - ⟨u, w⟩ v`. -/
theorem lorentzCross_cross_left (u v w : Fin 3 → ℝ) :
    lorentzCross (lorentzCross u v) w =
      lorentzInner v w • u - lorentzInner u w • v := by
  rw [lorentzCross_def, lorentzCross_def, PseudoEuclidean.signedCross3_neg_left, neg_neg,
    PseudoEuclidean.signedCross3_signedCross3_left isCausalSignVec_minkowski3Sign,
    prod_minkowski3Sign]
  simp only [lorentzInner_def, neg_one_smul, neg_sub]

/-- Right double cross product formula `u × (v × w) = ⟨u, v⟩ w - ⟨u, w⟩ v`. -/
theorem lorentzCross_cross_right (u v w : Fin 3 → ℝ) :
    lorentzCross u (lorentzCross v w) =
      lorentzInner u v • w - lorentzInner u w • v := by
  rw [lorentzCross_def, lorentzCross_def, PseudoEuclidean.signedCross3_neg_right, neg_neg,
    PseudoEuclidean.signedCross3_signedCross3_right isCausalSignVec_minkowski3Sign,
    prod_minkowski3Sign]
  simp only [lorentzInner_def, neg_one_smul, neg_sub]

/-- `ContDiffOn` regularity of `lorentzCross` composed with `C^n` maps. -/
theorem contDiffOn_lorentzCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {s : Set E} {u v : E → Fin 3 → ℝ}
    (hu : ContDiffOn ℝ n u s) (hv : ContDiffOn ℝ n v s) :
    ContDiffOn ℝ n (fun p ↦ lorentzCross (u p) (v p)) s := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have hu0 := (contDiffOn_pi.mp hu) 0; have hu1 := (contDiffOn_pi.mp hu) 1
  have hu2 := (contDiffOn_pi.mp hu) 2; have hv0 := (contDiffOn_pi.mp hv) 0
  have hv1 := (contDiffOn_pi.mp hv) 1; have hv2 := (contDiffOn_pi.mp hv) 2
  fin_cases i
  · simpa [lorentzCross_apply_zero] using (hu1.mul hv2).sub (hu2.mul hv1)
  · simpa [lorentzCross_apply_one] using (hu2.mul hv0).sub (hu0.mul hv2)
  · simpa [lorentzCross_apply_two] using ((hu0.mul hv1).sub (hu1.mul hv0)).neg

end Minkowski3

section SurfaceFrame

/-- Pair `(u, v) : ℝ × ℝ` packaged as a parameter vector `![u, v] : Fin 2 → ℝ`. -/
def uvVec (u v : ℝ) : Fin 2 → ℝ := ![u, v]

/-- Definitional unfolding of `uvVec`. -/
theorem uvVec_def (u v : ℝ) : uvVec u v = ![u, v] := rfl

@[simp, grind =] theorem uvVec_zero (u v : ℝ) : uvVec u v 0 = u := rfl
@[simp, grind =] theorem uvVec_one (u v : ℝ) : uvVec u v 1 = v := rfl

@[simp] theorem uvVec_eq (p : Fin 2 → ℝ) : uvVec (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

@[simp] theorem update_uvVec_zero (u v t : ℝ) :
    Function.update (uvVec u v) 0 t = uvVec t v := by
  ext i; fin_cases i <;> simp [uvVec]

@[simp] theorem update_uvVec_one (u v t : ℝ) :
    Function.update (uvVec u v) 1 t = uvVec u t := by
  ext i; fin_cases i <;> simp [uvVec]

theorem update_zero_eq_uvVec (p : Fin 2 → ℝ) (t : ℝ) :
    Function.update p 0 t = uvVec t (p 1) := by
  simpa using update_uvVec_zero (p 0) (p 1) t

theorem update_one_eq_uvVec (p : Fin 2 → ℝ) (t : ℝ) :
    Function.update p 1 t = uvVec (p 0) t := by
  simpa using update_uvVec_one (p 0) (p 1) t

/-- Smoothness of the coordinate projections `(p : Fin 2 → ℝ) ↦ p i`. -/
theorem contDiff_fin2_proj {n : ℕ∞ω} (i : Fin 2) :
    ContDiff ℝ n (fun p : Fin 2 → ℝ ↦ p i) :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).contDiff

/-- Smoothness of `(u, v) ↦ uvVec u v` on `ℝ × ℝ`. -/
theorem contDiff_uvVec {n : ℕ∞ω} : ContDiff ℝ n (fun q : ℝ × ℝ ↦ uvVec q.1 q.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · simpa [uvVec] using contDiff_fst
  · simpa [uvVec] using contDiff_snd

/-- Smoothness of `t ↦ uvVec t v` for fixed `v`. -/
theorem contDiff_uvVec_left {n : ℕ∞ω} (v : ℝ) : ContDiff ℝ n (fun t ↦ uvVec t v) :=
  contDiff_uvVec.comp (contDiff_id.prodMk contDiff_const)

/-- Smoothness of `t ↦ uvVec u t` for fixed `u`. -/
theorem contDiff_uvVec_right {n : ℕ∞ω} (u : ℝ) : ContDiff ℝ n (fun t ↦ uvVec u t) :=
  contDiff_uvVec.comp (contDiff_const.prodMk contDiff_id)

/-- Evaluating `coordPartial 0` at `uvVec u v` via a slice `HasDerivAt` witness. -/
theorem hasDerivAt_uvVec_zero_coordPartial {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {u v : ℝ}
    {w : Fin 3 → ℝ} (h : HasDerivAt (fun t ↦ X (uvVec t v)) w u) :
    PseudoEuclidean.coordPartial 0 X (uvVec u v) = w := by
  refine HasDerivAt.coordPartial_eq ?_
  simpa [update_uvVec_zero, uvVec_zero] using h

/-- Evaluating `coordPartial 1` at `uvVec u v` via a slice `HasDerivAt` witness. -/
theorem hasDerivAt_uvVec_one_coordPartial {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {u v : ℝ}
    {w : Fin 3 → ℝ} (h : HasDerivAt (fun t ↦ X (uvVec u t)) w v) :
    PseudoEuclidean.coordPartial 1 X (uvVec u v) = w := by
  refine HasDerivAt.coordPartial_eq ?_
  simpa [update_uvVec_one, uvVec_one] using h

/-- Unit normal field `E₁ × E₂` associated with conformal factor `ρ`, where
`E₁ = (1 / ρ(u)) ∂_u X` and `E₂ = (1 / ρ(u)) ∂_v X`. -/
noncomputable def surfaceFrameNormal (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ)
    (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  lorentzCross ((1 / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p)
    ((1 / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p)

/-- Definitional unfolding of `surfaceFrameNormal`. -/
theorem surfaceFrameNormal_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    surfaceFrameNormal X ρ p =
      lorentzCross ((1 / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p)
        ((1 / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p) := rfl

private lemma firstFundForm_diag_entries {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {r δ ε : ℝ}
    {p : Fin 2 → ℝ}
    (hg : PseudoEuclidean.firstFundForm minkowski3Sign X p = r ^ 2 • Matrix.diagonal ![δ, ε]) :
    lorentzInner (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 0 X p) =
        r ^ 2 * δ ∧
      lorentzInner (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) = 0 ∧
      lorentzInner (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.coordPartial 1 X p) =
        r ^ 2 * ε := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hg
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h; simpa using h
  · have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hg
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h; simpa using h
  · have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hg
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h; simpa using h

/-- When `firstFundForm minkowski3Sign X p = (ρ (p 0))² • diag(δ, ε)` with `ρ(p 0) > 0` and
`δ² = ε² = 1`, `surfaceFrameNormal X ρ p` is a unit normal of causal norm `-(δ * ε)`. -/
theorem surfaceFrameNormal_isUnitNormalAt {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {ρ : ℝ → ℝ}
    {δ ε : ℝ} {p : Fin 2 → ℝ} (hρ : 0 < ρ (p 0)) (hδ : δ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hg : PseudoEuclidean.firstFundForm minkowski3Sign X p =
      (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, ε]) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign X (surfaceFrameNormal X ρ) p ∧
      lorentzInner (surfaceFrameNormal X ρ p) (surfaceFrameNormal X ρ p) = -(δ * ε) := by
  have hρne : ρ (p 0) ≠ 0 := hρ.ne'
  set E₁ : Fin 3 → ℝ := (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p
  set E₂ : Fin 3 → ℝ := (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p
  obtain ⟨hg00, hg01, hg11⟩ := firstFundForm_diag_entries hg
  have hE11 : lorentzInner E₁ E₁ = δ := by
    simp only [E₁, lorentzInner_smul_left, lorentzInner_smul_right, hg00]; field_simp [hρne]
  have hE22 : lorentzInner E₂ E₂ = ε := by
    simp only [E₂, lorentzInner_smul_left, lorentzInner_smul_right, hg11]; field_simp [hρne]
  have hE12 : lorentzInner E₁ E₂ = 0 := by
    simp only [E₁, E₂, lorentzInner_smul_left, lorentzInner_smul_right, hg01, mul_zero]
  have hNN : lorentzInner (surfaceFrameNormal X ρ p) (surfaceFrameNormal X ρ p) = -(δ * ε) := by
    rw [surfaceFrameNormal_def]
    change lorentzInner (lorentzCross E₁ E₂) (lorentzCross E₁ E₂) = -(δ * ε)
    rw [lorentzInner_lorentzCross_self, hE11, hE22, hE12]; ring
  refine ⟨⟨?_, fun i ↦ ?_⟩, hNN⟩
  · rw [← lorentzInner_def, hNN, neg_sq, mul_pow, hδ, hε, one_mul]
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have h0 : PseudoEuclidean.coordPartial 0 X p = ρ (p 0) • E₁ := by
        simp [E₁, smul_smul, hρne]
      rw [← lorentzInner_def, h0, lorentzInner_smul_left, lorentzInner_comm,
        surfaceFrameNormal_def]
      change ρ (p 0) * lorentzInner (lorentzCross E₁ E₂) E₁ = 0
      rw [lorentzInner_lorentzCross_left, mul_zero]
    · have h1 : PseudoEuclidean.coordPartial 1 X p = ρ (p 0) • E₂ := by
        simp [E₂, smul_smul, hρne]
      rw [← lorentzInner_def, h1, lorentzInner_smul_left, lorentzInner_comm,
        surfaceFrameNormal_def]
      change ρ (p 0) * lorentzInner (lorentzCross E₁ E₂) E₂ = 0
      rw [lorentzInner_lorentzCross_right, mul_zero]

end SurfaceFrame

/-! ### 2. Rotation Matrices, Domains, Intrinsic Rotational Surfaces, and Twist -/

section RotationsAndDomains

/-- Euclidean `2 × 2` rotation matrix `R_θ` by angle `θ`. -/
noncomputable def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Definitional unfolding of `rotMatrix`. -/
theorem rotMatrix_def (θ : ℝ) :
    rotMatrix θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := rfl

@[simp, grind =] theorem rotMatrix_zero : rotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix_def]

theorem rotMatrix_add (θ₁ θ₂ : ℝ) : rotMatrix (θ₁ + θ₂) = rotMatrix θ₁ * rotMatrix θ₂ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [rotMatrix_def, Real.cos_add, Real.sin_add] <;> ring

theorem rotMatrix_neg (θ : ℝ) : rotMatrix (-θ) = (rotMatrix θ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix_def]

theorem rotMatrix_neg_mul (θ : ℝ) : rotMatrix (-θ) * rotMatrix θ = 1 := by
  rw [← rotMatrix_add, neg_add_cancel, rotMatrix_zero]

theorem rotMatrix_mul_neg (θ : ℝ) : rotMatrix θ * rotMatrix (-θ) = 1 := by
  rw [← rotMatrix_add, add_neg_cancel, rotMatrix_zero]

theorem rotMatrix_det (θ : ℝ) : (rotMatrix θ).det = 1 := by
  rw [rotMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Explicit conjugate `R_{-α} diag(λ₁, λ₂) R_α` of a diagonal `2 × 2` matrix. -/
theorem rotMatrix_conj_diag (α l₁ l₂ : ℝ) :
    rotMatrix (-α) * Matrix.diagonal ![l₁, l₂] * rotMatrix α =
      Matrix.of ![![Real.cos α ^ 2 * l₁ + Real.sin α ^ 2 * l₂,
          Real.sin (2 * α) * (l₂ - l₁) / 2],
        ![Real.sin (2 * α) * (l₂ - l₁) / 2,
          Real.cos α ^ 2 * l₂ + Real.sin α ^ 2 * l₁]] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix_def, Matrix.of_apply,
    Matrix.diagonal_apply, Real.cos_neg, Real.sin_neg, Real.sin_two_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Hyperbolic `2 × 2` rotation matrix `G_θ` by rapidity `θ`. -/
noncomputable def hypRotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cosh θ, Real.sinh θ], ![Real.sinh θ, Real.cosh θ]]

/-- Definitional unfolding of `hypRotMatrix`. -/
theorem hypRotMatrix_def (θ : ℝ) :
    hypRotMatrix θ = Matrix.of ![![Real.cosh θ, Real.sinh θ], ![Real.sinh θ, Real.cosh θ]] := rfl

@[simp, grind =] theorem hypRotMatrix_zero : hypRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hypRotMatrix_def]

theorem hypRotMatrix_add (θ₁ θ₂ : ℝ) :
    hypRotMatrix (θ₁ + θ₂) = hypRotMatrix θ₁ * hypRotMatrix θ₂ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [hypRotMatrix_def, Real.cosh_add, Real.sinh_add] <;> ring

theorem hypRotMatrix_neg (θ : ℝ) :
    hypRotMatrix (-θ) =
      Matrix.of ![![Real.cosh θ, -Real.sinh θ], ![-Real.sinh θ, Real.cosh θ]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hypRotMatrix_def]

theorem hypRotMatrix_neg_mul (θ : ℝ) : hypRotMatrix (-θ) * hypRotMatrix θ = 1 := by
  rw [← hypRotMatrix_add, neg_add_cancel, hypRotMatrix_zero]

theorem hypRotMatrix_mul_neg (θ : ℝ) : hypRotMatrix θ * hypRotMatrix (-θ) = 1 := by
  rw [← hypRotMatrix_add, add_neg_cancel, hypRotMatrix_zero]

theorem hypRotMatrix_det (θ : ℝ) : (hypRotMatrix θ).det = 1 := by
  rw [hypRotMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.cosh_sq_sub_sinh_sq θ

/-- Explicit conjugate `G_{-α} diag(λ₁, λ₂) G_α` of a diagonal `2 × 2` matrix. -/
theorem hypRotMatrix_conj_diag (α l₁ l₂ : ℝ) :
    hypRotMatrix (-α) * Matrix.diagonal ![l₁, l₂] * hypRotMatrix α =
      Matrix.of ![![Real.cosh α ^ 2 * l₁ - Real.sinh α ^ 2 * l₂,
          -Real.sinh (2 * α) * (l₂ - l₁) / 2],
        ![Real.sinh (2 * α) * (l₂ - l₁) / 2,
          Real.cosh α ^ 2 * l₂ - Real.sinh α ^ 2 * l₁]] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hypRotMatrix_def, Matrix.of_apply,
    Matrix.diagonal_apply, Real.cosh_neg, Real.sinh_neg, Real.sinh_two_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Nonempty open connected subset (open interval) of `ℝ`. -/
def IsOpenInterval (I : Set ℝ) : Prop := IsOpen I ∧ I.Nonempty ∧ IsPreconnected I

/-- Definitional unfolding of `IsOpenInterval`. -/
theorem isOpenInterval_def (I : Set ℝ) :
    IsOpenInterval I = (IsOpen I ∧ I.Nonempty ∧ IsPreconnected I) := rfl

@[simp, grind =] theorem isOpenInterval_iff (I : Set ℝ) :
    IsOpenInterval I ↔ IsOpen I ∧ I.Nonempty ∧ IsPreconnected I := Iff.rfl

theorem IsOpenInterval.isOpen {I : Set ℝ} (hI : IsOpenInterval I) : IsOpen I := hI.1
theorem IsOpenInterval.nonempty {I : Set ℝ} (hI : IsOpenInterval I) : I.Nonempty := hI.2.1
theorem IsOpenInterval.isPreconnected {I : Set ℝ} (hI : IsOpenInterval I) : IsPreconnected I :=
  hI.2.2
theorem IsOpenInterval.ordConnected {I : Set ℝ} (hI : IsOpenInterval I) : I.OrdConnected :=
  isPreconnected_iff_ordConnected.mp hI.2.2
theorem IsOpenInterval.convex {I : Set ℝ} (hI : IsOpenInterval I) : Convex ℝ I :=
  hI.ordConnected.convex

theorem isOpenInterval_Ioo {a b : ℝ} (hab : a < b) : IsOpenInterval (Set.Ioo a b) :=
  ⟨isOpen_Ioo, ⟨(a + b) / 2, by constructor <;> linarith⟩, isPreconnected_Ioo⟩

theorem isOpenInterval_Ioi (a : ℝ) : IsOpenInterval (Set.Ioi a) :=
  ⟨isOpen_Ioi, ⟨a + 1, by simp⟩, isPreconnected_Ioi⟩

theorem isOpenInterval_Iio (a : ℝ) : IsOpenInterval (Set.Iio a) :=
  ⟨isOpen_Iio, ⟨a - 1, by simp⟩, isPreconnected_Iio⟩

theorem isOpenInterval_univ : IsOpenInterval Set.univ :=
  ⟨isOpen_univ, ⟨0, Set.mem_univ 0⟩, isPreconnected_univ⟩

/-- Rectangular parameter domain `I × J ⊆ Fin 2 → ℝ`. -/
def rectDomain (I J : Set ℝ) : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ J}

/-- Definitional unfolding of `rectDomain`. -/
theorem rectDomain_def (I J : Set ℝ) :
    rectDomain I J = {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J} := rfl

@[simp, grind =] theorem mem_rectDomain_iff {I J : Set ℝ} {p : Fin 2 → ℝ} :
    p ∈ rectDomain I J ↔ p 0 ∈ I ∧ p 1 ∈ J := Iff.rfl

theorem uvVec_mem_rectDomain_iff {I J : Set ℝ} {u v : ℝ} :
    uvVec u v ∈ rectDomain I J ↔ u ∈ I ∧ v ∈ J := by
  simp [rectDomain_def]

theorem isOpen_rectDomain {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) :
    IsOpen (rectDomain I J) :=
  (hI.preimage (continuous_apply 0)).inter (hJ.preimage (continuous_apply 1))

theorem rectDomain_nonempty {I J : Set ℝ} (hI : I.Nonempty) (hJ : J.Nonempty) :
    (rectDomain I J).Nonempty := by
  obtain ⟨u, hu⟩ := hI; obtain ⟨v, hv⟩ := hJ; exact ⟨uvVec u v, by simp [hu, hv]⟩

theorem convex_rectDomain {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J) :
    Convex ℝ (rectDomain I J) := fun _ hp _ hq _ _ ha hb hab ↦
  ⟨hI hp.1 hq.1 ha hb hab, hJ hp.2 hq.2 ha hb hab⟩

theorem isPreconnected_rectDomain {I J : Set ℝ} (hI : IsOpenInterval I)
    (hJ : IsOpenInterval J) : IsPreconnected (rectDomain I J) :=
  (convex_rectDomain hI.convex hJ.convex).isPreconnected

end RotationsAndDomains

section IntrinsicRotationalAndTwist

/-- A surface parametrization `X` on `I × J` is intrinsic rotational with conformal factor `ρ > 0`
and signs `(δ, ε) ∈ {±1}² \ {(-1, -1)}` when `firstFundForm X(u, v) = ρ(u)² diag(δ, ε)` on
`I × J`, with `X ∈ C³(I × J)` and `ρ ∈ C²(I)`. -/
def IsIntrinsicRotationalOn (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (I J : Set ℝ) (ρ : ℝ → ℝ)
    (δ ε : ℝ) : Prop :=
  IsOpenInterval I ∧ IsOpenInterval J ∧
    ContDiffOn ℝ 3 X (rectDomain I J) ∧ ContDiffOn ℝ 2 ρ I ∧
    (∀ u ∈ I, 0 < ρ u) ∧ δ ^ 2 = 1 ∧ ε ^ 2 = 1 ∧ ¬(δ = -1 ∧ ε = -1) ∧
    ∀ p ∈ rectDomain I J,
      PseudoEuclidean.firstFundForm minkowski3Sign X p = (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, ε]

/-- Definitional unfolding of `IsIntrinsicRotationalOn`. -/
theorem isIntrinsicRotationalOn_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (I J : Set ℝ)
    (ρ : ℝ → ℝ) (δ ε : ℝ) :
    IsIntrinsicRotationalOn X I J ρ δ ε =
      (IsOpenInterval I ∧ IsOpenInterval J ∧
        ContDiffOn ℝ 3 X (rectDomain I J) ∧ ContDiffOn ℝ 2 ρ I ∧
        (∀ u ∈ I, 0 < ρ u) ∧ δ ^ 2 = 1 ∧ ε ^ 2 = 1 ∧ ¬(δ = -1 ∧ ε = -1) ∧
        ∀ p ∈ rectDomain I J,
          PseudoEuclidean.firstFundForm minkowski3Sign X p =
            (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, ε]) := rfl

@[simp, grind =] theorem isIntrinsicRotationalOn_iff {X : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ} :
    IsIntrinsicRotationalOn X I J ρ δ ε ↔
      IsOpenInterval I ∧ IsOpenInterval J ∧
        ContDiffOn ℝ 3 X (rectDomain I J) ∧ ContDiffOn ℝ 2 ρ I ∧
        (∀ u ∈ I, 0 < ρ u) ∧ δ ^ 2 = 1 ∧ ε ^ 2 = 1 ∧ ¬(δ = -1 ∧ ε = -1) ∧
        ∀ p ∈ rectDomain I J,
          PseudoEuclidean.firstFundForm minkowski3Sign X p =
            (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, ε] := Iff.rfl

private lemma coordPartial_contDiffOn_of_contDiffOn {n m : ℕ} {U : Set (Fin 2 → ℝ)}
    (hU : IsOpen U) {f : (Fin 2 → ℝ) → Fin m → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U)
    (i : Fin 2) : ContDiffOn ℝ n (PseudoEuclidean.coordPartial i f) U := by
  have heq : ∀ p ∈ U, PseudoEuclidean.coordPartial i f p =
      fderivWithin ℝ f U p (Pi.single i 1) := fun p hp ↦ by
    have hdiff : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp) hdiff]
    have hslice : HasDerivAt (fun t : ℝ ↦ Function.update p i t) (Pi.single i 1) (p i) := by
      rw [hasDerivAt_pi]; intro j; by_cases hji : j = i
      · subst hji; simpa using hasDerivAt_id' (p j)
      · simpa [hji] using hasDerivAt_const (p i) (p j)
    have hf' : HasFDerivAt f (fderiv ℝ f p) (Function.update p i (p i)) := by
      simpa [Function.update_eq_self] using hdiff.hasFDerivAt
    exact (hf'.comp_hasDerivAt (p i) hslice).coordPartial_eq
  have hfd : ContDiffOn ℝ n (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn (m := n) le_rfl
  exact (hfd.clm_apply contDiffOn_const).congr heq

namespace IsIntrinsicRotationalOn

variable {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ}

theorem isOpenInterval_left (h : IsIntrinsicRotationalOn X I J ρ δ ε) : IsOpenInterval I := h.1
theorem isOpenInterval_right (h : IsIntrinsicRotationalOn X I J ρ δ ε) : IsOpenInterval J := h.2.1
theorem contDiffOn_X (h : IsIntrinsicRotationalOn X I J ρ δ ε) :
    ContDiffOn ℝ 3 X (rectDomain I J) := h.2.2.1
theorem contDiffOn_rho (h : IsIntrinsicRotationalOn X I J ρ δ ε) :
    ContDiffOn ℝ 2 ρ I := h.2.2.2.1
theorem rho_pos (h : IsIntrinsicRotationalOn X I J ρ δ ε) {u : ℝ} (hu : u ∈ I) : 0 < ρ u :=
  h.2.2.2.2.1 u hu
theorem delta_sq_eq_one (h : IsIntrinsicRotationalOn X I J ρ δ ε) : δ ^ 2 = 1 := h.2.2.2.2.2.1
theorem eps_sq_eq_one (h : IsIntrinsicRotationalOn X I J ρ δ ε) : ε ^ 2 = 1 := h.2.2.2.2.2.2.1
theorem not_both_neg_one (h : IsIntrinsicRotationalOn X I J ρ δ ε) : ¬(δ = -1 ∧ ε = -1) :=
  h.2.2.2.2.2.2.2.1
theorem firstFundForm_eq (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.firstFundForm minkowski3Sign X p =
      (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, ε] := h.2.2.2.2.2.2.2.2 p hp

theorem isOpen_rectDomain (h : IsIntrinsicRotationalOn X I J ρ δ ε) : IsOpen (rectDomain I J) :=
  Papers.arxiv_2411_19499.isOpen_rectDomain h.1.isOpen h.2.1.isOpen

theorem sigma_sq_eq_one (h : IsIntrinsicRotationalOn X I J ρ δ ε) : (δ * ε) ^ 2 = 1 := by
  rw [mul_pow, h.delta_sq_eq_one, h.eps_sq_eq_one, one_mul]

theorem sigma_eq_one_or_neg_one (h : IsIntrinsicRotationalOn X I J ρ δ ε) :
    δ * ε = 1 ∨ δ * ε = -1 := sq_eq_one_iff.mp h.sigma_sq_eq_one

theorem delta_eps_cases (h : IsIntrinsicRotationalOn X I J ρ δ ε) :
    (δ = 1 ∧ ε = 1) ∨ (δ = 1 ∧ ε = -1) ∨ (δ = -1 ∧ ε = 1) := by
  rcases sq_eq_one_iff.mp h.delta_sq_eq_one with rfl | rfl <;>
    rcases sq_eq_one_iff.mp h.eps_sq_eq_one with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact absurd ⟨rfl, rfl⟩ h.not_both_neg_one

theorem sigma_eq_one_iff (h : IsIntrinsicRotationalOn X I J ρ δ ε) :
    δ * ε = 1 ↔ δ = 1 ∧ ε = 1 := by
  rcases h.delta_eps_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

theorem firstFundForm_det (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    (PseudoEuclidean.firstFundForm minkowski3Sign X p).det = (ρ (p 0)) ^ 4 * (δ * ε) := by
  rw [h.firstFundForm_eq hp, Matrix.det_smul, Fintype.card_fin, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem isNonDegenerateAt (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.IsNonDegenerateAt minkowski3Sign X p := by
  rw [PseudoEuclidean.isNonDegenerateAt_iff, h.firstFundForm_det hp]
  have hσ0 : δ * ε ≠ 0 := by rcases h.sigma_eq_one_or_neg_one with hs | hs <;> simp [hs]
  exact mul_ne_zero (pow_ne_zero 4 (h.rho_pos hp.1).ne') hσ0

theorem firstFundForm_inv (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    (PseudoEuclidean.firstFundForm minkowski3Sign X p)⁻¹ =
      ((ρ (p 0)) ^ 2)⁻¹ • Matrix.diagonal ![δ, ε] := by
  have hρ2 : (ρ (p 0)) ^ 2 ≠ 0 := pow_ne_zero 2 (h.rho_pos hp.1).ne'
  rw [h.firstFundForm_eq hp]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · suffices ρ (p 0) ^ 2 * δ * ((ρ (p 0) ^ 2)⁻¹ * δ) = 1 by simpa [h01, h10]
      rw [show ρ (p 0) ^ 2 * δ * ((ρ (p 0) ^ 2)⁻¹ * δ) =
        (ρ (p 0) ^ 2 * (ρ (p 0) ^ 2)⁻¹) * δ ^ 2 by ring, mul_inv_cancel₀ hρ2,
        h.delta_sq_eq_one, mul_one]
    · simp [h01]
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp [h10]
    · suffices ρ (p 0) ^ 2 * ε * ((ρ (p 0) ^ 2)⁻¹ * ε) = 1 by simpa [h01, h10]
      rw [show ρ (p 0) ^ 2 * ε * ((ρ (p 0) ^ 2)⁻¹ * ε) =
        (ρ (p 0) ^ 2 * (ρ (p 0) ^ 2)⁻¹) * ε ^ 2 by ring, mul_inv_cancel₀ hρ2,
        h.eps_sq_eq_one, mul_one]

/-- Coordinate partial `coordPartial i X` is `C²` on `rectDomain I J`. -/
theorem coordPartial_contDiffOn (h : IsIntrinsicRotationalOn X I J ρ δ ε) (i : Fin 2) :
    ContDiffOn ℝ 2 (PseudoEuclidean.coordPartial i X) (rectDomain I J) :=
  coordPartial_contDiffOn_of_contDiffOn h.isOpen_rectDomain (n := 2) h.contDiffOn_X i

/-- Second partial `secondPartial i j X` is `C¹` on `rectDomain I J`. -/
theorem secondPartial_contDiffOn (h : IsIntrinsicRotationalOn X I J ρ δ ε) (i j : Fin 2) :
    ContDiffOn ℝ 1 (PseudoEuclidean.secondPartial i j X) (rectDomain I J) :=
  coordPartial_contDiffOn_of_contDiffOn h.isOpen_rectDomain (n := 1)
    (h.coordPartial_contDiffOn j) i

theorem isUnitNormalAt_surfaceFrameNormal (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign X (surfaceFrameNormal X ρ) p :=
  (surfaceFrameNormal_isUnitNormalAt (h.rho_pos hp.1) h.delta_sq_eq_one h.eps_sq_eq_one
    (h.firstFundForm_eq hp)).1

theorem lorentzInner_surfaceFrameNormal_self (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    lorentzInner (surfaceFrameNormal X ρ p) (surfaceFrameNormal X ρ p) = -(δ * ε) :=
  (surfaceFrameNormal_isUnitNormalAt (h.rho_pos hp.1) h.delta_sq_eq_one h.eps_sq_eq_one
    (h.firstFundForm_eq hp)).2

theorem contDiffOn_surfaceFrameNormal (h : IsIntrinsicRotationalOn X I J ρ δ ε) :
    ContDiffOn ℝ 2 (surfaceFrameNormal X ρ) (rectDomain I J) := by
  have hp0 : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ p 0) (rectDomain I J) :=
    (contDiff_fin2_proj 0).contDiffOn
  have hρp : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ ρ (p 0)) (rectDomain I J) :=
    h.contDiffOn_rho.comp hp0 fun p hp ↦ hp.1
  have hinv : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ 1 / ρ (p 0)) (rectDomain I J) :=
    contDiffOn_const.div hρp fun p hp ↦ (h.rho_pos hp.1).ne'
  have hE1 : ContDiffOn ℝ 2
      (fun p ↦ (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p) (rectDomain I J) :=
    hinv.smul (h.coordPartial_contDiffOn 0)
  have hE2 : ContDiffOn ℝ 2
      (fun p ↦ (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p) (rectDomain I J) :=
    hinv.smul (h.coordPartial_contDiffOn 1)
  exact (contDiffOn_lorentzCross hE1 hE2).congr fun p _ ↦ rfl

/-- Any unit normal `N` at `p ∈ rectDomain I J` has causal norm `-(δ * ε)`. -/
theorem isUnitNormalAt_lorentzInner_self (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J)
    (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) :
    lorentzInner (N p) (N p) = -(δ * ε) := by
  have hρne : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  set E₁ : Fin 3 → ℝ := (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p
  set E₂ : Fin 3 → ℝ := (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p
  set N₀ : Fin 3 → ℝ := surfaceFrameNormal X ρ p
  set e : Fin 3 → Fin 3 → ℝ := ![E₁, E₂, N₀]
  set η : Fin 3 → ℝ := ![δ, ε, -(δ * ε)]
  have hη : PseudoEuclidean.IsCausalSignVec η := fun i ↦ by
    fin_cases i
    · exact h.delta_sq_eq_one
    · exact h.eps_sq_eq_one
    · simpa [η, neg_sq] using h.sigma_sq_eq_one
  obtain ⟨hg00, hg01, hg11⟩ := firstFundForm_diag_entries (h.firstFundForm_eq hp)
  have hE11 : lorentzInner E₁ E₁ = δ := by
    simp only [E₁, lorentzInner_smul_left, lorentzInner_smul_right, hg00]; field_simp [hρne]
  have hE22 : lorentzInner E₂ E₂ = ε := by
    simp only [E₂, lorentzInner_smul_left, lorentzInner_smul_right, hg11]; field_simp [hρne]
  have hE12 : lorentzInner E₁ E₂ = 0 := by
    simp only [E₁, E₂, lorentzInner_smul_left, lorentzInner_smul_right, hg01, mul_zero]
  have hN0_unit := h.isUnitNormalAt_surfaceFrameNormal hp
  have hN0_norm := h.lorentzInner_surfaceFrameNormal_self hp
  have hE1N0 : lorentzInner E₁ N₀ = 0 := by
    rw [lorentzInner_smul_left]
    have h0 := hN0_unit.orthogonal 0
    rw [← lorentzInner_def] at h0; rw [h0, mul_zero]
  have hE2N0 : lorentzInner E₂ N₀ = 0 := by
    rw [lorentzInner_smul_left]
    have h1 := hN0_unit.orthogonal 1
    rw [← lorentzInner_def] at h1; rw [h1, mul_zero]
  have he : PseudoEuclidean.IsPseudoOrthonormalFrame minkowski3Sign η e := by
    refine ⟨hη, fun a b ↦ ?_⟩
    rw [← lorentzInner_def]
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      · simpa [e, η] using hE11
      · simpa [e, η] using hE12
      · simpa [e, η] using hE1N0
    · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      · rw [lorentzInner_comm]; simpa [e, η] using hE12
      · simpa [e, η] using hE22
      · simpa [e, η] using hE2N0
    · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      · rw [lorentzInner_comm]; simpa [e, η] using hE1N0
      · rw [lorentzInner_comm]; simpa [e, η] using hE2N0
      · simpa [e, η] using hN0_norm
  have hexp := PseudoEuclidean.eq_sum_dualOneForm_smul isCausalSignVec_minkowski3Sign he (N p)
  rw [Fin.sum_univ_three] at hexp
  have hc0 : PseudoEuclidean.dualOneForm minkowski3Sign η e 0 (N p) = 0 := by
    rw [PseudoEuclidean.dualOneForm_apply]
    change η 0 * PseudoEuclidean.signedInner minkowski3Sign (N p) E₁ = 0
    dsimp [E₁]
    rw [PseudoEuclidean.signedInner_smul_right, PseudoEuclidean.signedInner_comm,
      hN.orthogonal 0]; ring
  have hc1 : PseudoEuclidean.dualOneForm minkowski3Sign η e 1 (N p) = 0 := by
    rw [PseudoEuclidean.dualOneForm_apply]
    change η 1 * PseudoEuclidean.signedInner minkowski3Sign (N p) E₂ = 0
    dsimp [E₂]
    rw [PseudoEuclidean.signedInner_smul_right, PseudoEuclidean.signedInner_comm,
      hN.orthogonal 1]; ring
  set c : ℝ := PseudoEuclidean.dualOneForm minkowski3Sign η e 2 (N p)
  have hNp_eq : N p = c • N₀ := by
    rw [hexp, hc0, hc1, zero_smul, zero_smul, zero_add, zero_add]; rfl
  have hN_sq : lorentzInner (N p) (N p) ^ 2 = 1 := hN.signedInner_sq_eq_one
  have hnorm_c : lorentzInner (N p) (N p) = c ^ 2 * (-(δ * ε)) := by
    rw [hNp_eq, lorentzInner_smul_left, lorentzInner_smul_right, hN0_norm]; ring
  have hc4 : (c ^ 2) ^ 2 = 1 := by
    rw [hnorm_c, mul_pow, neg_sq, mul_pow, h.delta_sq_eq_one, h.eps_sq_eq_one, one_mul,
      mul_one] at hN_sq
    exact hN_sq
  have hc2 : c ^ 2 = 1 := by
    rcases sq_eq_one_iff.mp hc4 with h1 | h1
    · exact h1
    · linarith [sq_nonneg c]
  rw [hnorm_c, hc2, one_mul]

end IsIntrinsicRotationalOn

/-- An intrinsic rotational surface `(X, N)` on `I × J` has twist `α : ℝ → ℝ` with principal
curvatures `lam1, lam2 : ℝ → ℝ` when `N` is a `C²` unit normal field, `α` is smooth, and the
shape operator `A = I⁻¹ II` equals `R_{-α(v)} diag(λ₁(u), λ₂(u)) R_{α(v)}` in the spacelike
case (`δ * ε = 1`) and `G_{-α(v)} diag(λ₁(u), λ₂(u)) G_{α(v)}` in the timelike case. -/
def HasTwistOn (X N : (Fin 2 → ℝ) → Fin 3 → ℝ) (I J : Set ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ)
    (α lam1 lam2 : ℝ → ℝ) : Prop :=
  IsIntrinsicRotationalOn X I J ρ δ ε ∧
    (∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) ∧
    ContDiffOn ℝ 2 N (rectDomain I J) ∧
    ContDiff ℝ ∞ α ∧
    ∀ p ∈ rectDomain I J,
      PseudoEuclidean.shapeOp minkowski3Sign X N p =
        if δ * ε = 1 then
          rotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] * rotMatrix (α (p 1))
        else
          hypRotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
            hypRotMatrix (α (p 1))

/-- Definitional unfolding of `HasTwistOn`. -/
theorem hasTwistOn_def (X N : (Fin 2 → ℝ) → Fin 3 → ℝ) (I J : Set ℝ) (ρ : ℝ → ℝ)
    (δ ε : ℝ) (α lam1 lam2 : ℝ → ℝ) :
    HasTwistOn X N I J ρ δ ε α lam1 lam2 =
      (IsIntrinsicRotationalOn X I J ρ δ ε ∧
        (∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) ∧
        ContDiffOn ℝ 2 N (rectDomain I J) ∧
        ContDiff ℝ ∞ α ∧
        ∀ p ∈ rectDomain I J,
          PseudoEuclidean.shapeOp minkowski3Sign X N p =
            if δ * ε = 1 then
              rotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
                rotMatrix (α (p 1))
            else
              hypRotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
                hypRotMatrix (α (p 1))) := rfl

@[simp, grind =] theorem hasTwistOn_iff {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ : ℝ → ℝ} {δ ε : ℝ} {α lam1 lam2 : ℝ → ℝ} :
    HasTwistOn X N I J ρ δ ε α lam1 lam2 ↔
      IsIntrinsicRotationalOn X I J ρ δ ε ∧
        (∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) ∧
        ContDiffOn ℝ 2 N (rectDomain I J) ∧
        ContDiff ℝ ∞ α ∧
        ∀ p ∈ rectDomain I J,
          PseudoEuclidean.shapeOp minkowski3Sign X N p =
            if δ * ε = 1 then
              rotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
                rotMatrix (α (p 1))
            else
              hypRotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
                hypRotMatrix (α (p 1)) := Iff.rfl

namespace HasTwistOn

variable {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ}
  {α lam1 lam2 : ℝ → ℝ}

theorem isIntrinsicRotational (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) :
    IsIntrinsicRotationalOn X I J ρ δ ε := h.1
theorem isUnitNormalAt (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) : PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p :=
  h.2.1 p hp
theorem contDiffOn_N (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) :
    ContDiffOn ℝ 2 N (rectDomain I J) := h.2.2.1
theorem contDiff_alpha (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) : ContDiff ℝ ∞ α := h.2.2.2.1
theorem shapeOp_eq (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.shapeOp minkowski3Sign X N p =
      if δ * ε = 1 then
        rotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] * rotMatrix (α (p 1))
      else
        hypRotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
          hypRotMatrix (α (p 1)) := h.2.2.2.2 p hp

theorem trace_shapeOp (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    (PseudoEuclidean.shapeOp minkowski3Sign X N p).trace = lam1 (p 0) + lam2 (p 0) := by
  rw [h.shapeOp_eq hp]
  split_ifs with hs
  · rw [rotMatrix_conj_diag, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (lam1 (p 0) + lam2 (p 0)) * Real.cos_sq_add_sin_sq (α (p 1))
  · rw [hypRotMatrix_conj_diag, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (lam1 (p 0) + lam2 (p 0)) * Real.cosh_sq_sub_sinh_sq (α (p 1))

theorem det_shapeOp (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    (PseudoEuclidean.shapeOp minkowski3Sign X N p).det = lam1 (p 0) * lam2 (p 0) := by
  rw [h.shapeOp_eq hp]
  split_ifs with hs
  · rw [Matrix.det_mul, Matrix.det_mul, rotMatrix_det, rotMatrix_det, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · rw [Matrix.det_mul, Matrix.det_mul, hypRotMatrix_det, hypRotMatrix_det, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem meanCurv_eq (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.meanCurv minkowski3Sign X N p =
      -(δ * ε) * (lam1 (p 0) + lam2 (p 0)) / 2 := by
  rw [PseudoEuclidean.meanCurv_def, h.trace_shapeOp hp]
  have hNN := h.isIntrinsicRotational.isUnitNormalAt_lorentzInner_self hp (h.isUnitNormalAt hp)
  rw [← lorentzInner_def, hNN]; norm_num

theorem gaussCurv_eq (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.gaussCurv minkowski3Sign X N p =
      -(δ * ε) * lam1 (p 0) * lam2 (p 0) := by
  rw [PseudoEuclidean.gaussCurv_eq_det_shapeOp (h.isIntrinsicRotational.isNonDegenerateAt hp),
    h.det_shapeOp hp]
  have hNN := h.isIntrinsicRotational.isUnitNormalAt_lorentzInner_self hp (h.isUnitNormalAt hp)
  rw [← lorentzInner_def, hNN]; ring

private lemma det_conj_diag_sub_smul {P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hPQ : P * Q = 1) (hPdet : P.det = 1) (hQdet : Q.det = 1) (l₁ l₂ c : ℝ) :
    (P * Matrix.diagonal ![l₁, l₂] * Q - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (l₁ - c) * (l₂ - c) := by
  have hid : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) = P * (c • 1) * Q := by
    rw [Matrix.mul_smul, smul_mul_assoc, Matrix.mul_one, hPQ]
  rw [hid, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.det_mul, Matrix.det_mul, hPdet, hQdet,
    one_mul, mul_one, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, ↓reduceIte, mul_one, Fin.isValue]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp [h01, h10]

theorem isPrincipalCurvature_iff (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) (c : ℝ) :
    PseudoEuclidean.IsPrincipalCurvature minkowski3Sign X N p c ↔
      c = lam1 (p 0) ∨ c = lam2 (p 0) := by
  rw [PseudoEuclidean.isPrincipalCurvature_iff, h.shapeOp_eq hp]
  split_ifs with hs
  · rw [det_conj_diag_sub_smul (rotMatrix_neg_mul _) (rotMatrix_det _) (rotMatrix_det _),
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact or_congr eq_comm eq_comm
  · rw [det_conj_diag_sub_smul (hypRotMatrix_neg_mul _) (hypRotMatrix_det _) (hypRotMatrix_det _),
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact or_congr eq_comm eq_comm

/-- Each entry of `shapeOp minkowski3Sign X N` is `C¹` on `rectDomain I J`. -/
theorem contDiffOn_shapeOp (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ PseudoEuclidean.shapeOp minkowski3Sign X N p i j)
      (rectDomain I J) := by
  have hN1 : ContDiffOn ℝ 1 N (rectDomain I J) := h.contDiffOn_N.of_le (by decide)
  have h2nd : ∀ a b : Fin 2, ContDiffOn ℝ 1
      (fun p ↦ PseudoEuclidean.secondFundForm minkowski3Sign X N p a b) (rectDomain I J) := by
    intro a b
    have hs := h.isIntrinsicRotational.secondPartial_contDiffOn a b
    have hformula : ∀ p ∈ rectDomain I J,
        PseudoEuclidean.secondFundForm minkowski3Sign X N p a b =
          PseudoEuclidean.secondPartial a b X p 0 * N p 0 +
            PseudoEuclidean.secondPartial a b X p 1 * N p 1 -
            PseudoEuclidean.secondPartial a b X p 2 * N p 2 := fun p _ ↦ by
      rw [PseudoEuclidean.secondFundForm_apply, ← lorentzInner_def, lorentzInner_apply]
    exact (((((contDiffOn_pi.mp hs) 0).mul ((contDiffOn_pi.mp hN1) 0)).add
      (((contDiffOn_pi.mp hs) 1).mul ((contDiffOn_pi.mp hN1) 1))).sub
      (((contDiffOn_pi.mp hs) 2).mul ((contDiffOn_pi.mp hN1) 2))).congr hformula
  have hp0 : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ ↦ p 0) (rectDomain I J) :=
    (contDiff_fin2_proj 0).contDiffOn
  have hρp : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ ↦ ρ (p 0)) (rectDomain I J) :=
    (h.isIntrinsicRotational.contDiffOn_rho.of_le (by decide)).comp hp0 fun p hp ↦ hp.1
  have hinvρ2 : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ ↦ ((ρ (p 0)) ^ 2)⁻¹) (rectDomain I J) :=
    (hρp.pow 2).inv fun p hp ↦ pow_ne_zero 2 (h.isIntrinsicRotational.rho_pos hp.1).ne'
  have hformula : ∀ p ∈ rectDomain I J, PseudoEuclidean.shapeOp minkowski3Sign X N p i j =
      ((ρ (p 0)) ^ 2)⁻¹ * (if i = 0 then δ else ε) *
        PseudoEuclidean.secondFundForm minkowski3Sign X N p i j := fun p hp ↦ by
    rw [PseudoEuclidean.shapeOp_def, h.isIntrinsicRotational.firstFundForm_inv hp,
      Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  exact ((hinvρ2.mul contDiffOn_const).mul (h2nd i j)).congr hformula

private lemma contDiffOn_lam_sum_diff (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) :
    ContDiffOn ℝ 1 (fun u ↦ lam1 u + lam2 u) I ∧
      ContDiffOn ℝ 1 (fun u ↦ lam1 u - lam2 u) I := by
  obtain ⟨v₀, hv₀⟩ := h.isIntrinsicRotational.isOpenInterval_right.nonempty
  have hslice : ContDiffOn ℝ 1 (fun u ↦ uvVec u v₀) I := (contDiff_uvVec_left v₀).contDiffOn
  have hmap : ∀ u ∈ I, uvVec u v₀ ∈ rectDomain I J := fun u hu ↦ by simp [hu, hv₀]
  have hA00 := (h.contDiffOn_shapeOp 0 0).comp hslice hmap
  have hA01 := (h.contDiffOn_shapeOp 0 1).comp hslice hmap
  have hA11 := (h.contDiffOn_shapeOp 1 1).comp hslice hmap
  have hsum : ContDiffOn ℝ 1 (fun u ↦ lam1 u + lam2 u) I := (hA00.add hA11).congr fun u hu ↦ by
    have htr := h.trace_shapeOp (hmap u hu)
    rw [Matrix.trace_fin_two] at htr; simpa [uvVec_zero] using htr.symm
  refine ⟨hsum, ?_⟩
  by_cases hs : δ * ε = 1
  · refine (((contDiffOn_const (c := Real.cos (2 * α v₀))).mul (hA00.sub hA11)).sub
      ((contDiffOn_const (c := 2 * Real.sin (2 * α v₀))).mul hA01)).congr fun u hu ↦ ?_
    have hS := h.shapeOp_eq (hmap u hu)
    simp only [hs, ↓reduceIte, uvVec_zero, uvVec_one, rotMatrix_conj_diag] at hS
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hS
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hS
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hS
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h11
    dsimp only [Function.comp_apply]
    rw [h00, h01, h11, Real.cos_two_mul', Real.sin_two_mul]
    have h1 := Real.cos_sq_add_sin_sq (α v₀)
    linear_combination
      -(lam1 u - lam2 u) * (Real.cos (α v₀) ^ 2 + Real.sin (α v₀) ^ 2 + 1) * h1
  · refine (((contDiffOn_const (c := Real.cosh (2 * α v₀))).mul (hA00.sub hA11)).sub
      ((contDiffOn_const (c := 2 * Real.sinh (2 * α v₀))).mul hA01)).congr fun u hu ↦ ?_
    have hS := h.shapeOp_eq (hmap u hu)
    simp only [hs, ↓reduceIte, uvVec_zero, uvVec_one, hypRotMatrix_conj_diag] at hS
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hS
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hS
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hS
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h11
    dsimp only [Function.comp_apply]
    rw [h00, h01, h11, Real.cosh_two_mul, Real.sinh_two_mul]
    have h1 := Real.cosh_sq_sub_sinh_sq (α v₀)
    linear_combination
      -(lam1 u - lam2 u) * (Real.cosh (α v₀) ^ 2 - Real.sinh (α v₀) ^ 2 + 1) * h1

/-- Automatic `C¹` regularity of the first principal curvature `lam1` on `I`. -/
theorem contDiffOn_lam1 (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) :
    ContDiffOn ℝ 1 lam1 I := by
  obtain ⟨hsum, hdiff⟩ := contDiffOn_lam_sum_diff h
  exact ((hsum.add hdiff).div_const 2).congr fun u _ ↦ by ring

/-- Automatic `C¹` regularity of the second principal curvature `lam2` on `I`. -/
theorem contDiffOn_lam2 (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) :
    ContDiffOn ℝ 1 lam2 I := by
  obtain ⟨hsum, hdiff⟩ := contDiffOn_lam_sum_diff h
  exact ((hsum.sub hdiff).div_const 2).congr fun u _ ↦ by ring

end HasTwistOn

end IntrinsicRotationalAndTwist

end Papers.arxiv_2411_19499
