/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Homology.LinearContraction
public import Papers.arxiv_2406_17922.Square.Forms

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes

/-!
# Whitney Cochains and Special Contraction on the Unit Square

Formalizes the triangulation, Whitney-type cochain basis, projector $P_Z$, auxiliary homotopy
operator $I$, contracting homotopy $h$, and the resulting `TauCeti.LinearSpecialContraction`
for Section 5 ("Square") of Losev, Sheptunov, and Geng (`arXiv:2406.17922`,
`L-infinity_action.tex`, Eqs. (82)–(115)).

## Main declarations

* Chains and Whitney forms (Eqs. (82)–(94)): `Papers.arxiv_2406_17922.Square.squareVertex`,
  `evalAlpha`, `evalBeta`, `evalGamma`, `evalBeta_d0`, `evalGamma_d1`,
  `gammaForm`, `betaForm`, `alphaForm`, `d0_alphaForm`, `d1_betaForm`,
  `evalAlpha_alphaForm`, `evalBeta_betaForm`, `evalGamma_gammaForm`.
* Projector, operator $I$, and special contraction (Eqs. (97)–(111)):
  `Papers.arxiv_2406_17922.Square.SquareCochains`, `squareCochainD`, `projZ`, `inclZ`,
  `homotopyI1`, `homotopyI2`, `homotopyI`, `homotopyI1_d0`, `d1_homotopyI2`,
  `homotopyI2_d1_add_d0_homotopyI1`, `squareHomotopy1`, `squareHomotopy2`, `squareHomotopy`,
  `homotopyI1_homotopyI2`, `squareHomotopy1_squareHomotopy2`, `squareContraction`.

## Source correspondence

* `L-infinity_action.tex`, `\section{Square}`, Eqs. (82)–(115).

## Formalization Notes

None in this module (see `Square.Action` for discrepancies in Eqs. (119)–(121)).
-/

@[expose] public section

noncomputable section

open ContinuousAlternatingMap Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2406_17922.Square

/-! ### 2. Whitney-type square cochains and chains (Eqs. (82)–(94), (112)–(115)) -/

section WhitneyCochains

/-- Vertices of `[0, 1]²` in counterclockwise cyclic order: `(0,0), (1,0), (1,1), (0,1)`. -/
def squareVertex : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

@[simp] theorem squareVertex_zero : squareVertex 0 = (0, 0) := rfl
@[simp] theorem squareVertex_one : squareVertex 1 = (1, 0) := rfl
@[simp] theorem squareVertex_two : squareVertex 2 = (1, 1) := rfl
@[simp] theorem squareVertex_three : squareVertex 3 = (0, 1) := rfl

/-- Evaluation pairing `⟨α^i, g⟩` on `0`-forms at the four vertices of `[0, 1]²`. -/
def evalAlpha (i : Fin 4) : SquareForm0 →ₗ[ℝ] ℝ where
  toFun g := form0Val g (squareVertex i)
  map_add' a b := form0Val_add a b _
  map_smul' _ _ := by simp

@[simp] theorem evalAlpha_apply (i : Fin 4) (g : SquareForm0) :
    evalAlpha i g = form0Val g (squareVertex i) := rfl

/-- Oriented edge integration pairing `⟨β^i, f⟩` along the four edges of `[0, 1]²`. -/
def evalBeta (i : Fin 4) : SquareForm1 →ₗ[ℝ] ℝ where
  toFun f := match i with
    | 0 => ∫ t in (0 : ℝ)..1, form1CoeffX f (t, 0)
    | 1 => ∫ t in (0 : ℝ)..1, form1CoeffY f (1, t)
    | 2 => -∫ t in (0 : ℝ)..1, form1CoeffX f (t, 1)
    | 3 => -∫ t in (0 : ℝ)..1, form1CoeffY f (0, t)
  map_add' a b := by
    have hx (f : SquareForm1) (y : ℝ) :
        IntervalIntegrable (fun t ↦ form1CoeffX f (t, y)) volume 0 1 :=
      ((contDiff_form1CoeffX f).continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hy (f : SquareForm1) (x : ℝ) :
        IntervalIntegrable (fun t ↦ form1CoeffY f (x, t)) volume 0 1 :=
      ((contDiff_form1CoeffY f).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    fin_cases i <;> simp [intervalIntegral.integral_add, hx, hy] <;> ring
  map_smul' c a := by fin_cases i <;> simp [intervalIntegral.integral_const_mul]

theorem evalBeta_zero (f : SquareForm1) :
    evalBeta 0 f = ∫ t in (0 : ℝ)..1, form1CoeffX f (t, 0) := rfl
theorem evalBeta_one (f : SquareForm1) :
    evalBeta 1 f = ∫ t in (0 : ℝ)..1, form1CoeffY f (1, t) := rfl
theorem evalBeta_two (f : SquareForm1) :
    evalBeta 2 f = -∫ t in (0 : ℝ)..1, form1CoeffX f (t, 1) := rfl
theorem evalBeta_three (f : SquareForm1) :
    evalBeta 3 f = -∫ t in (0 : ℝ)..1, form1CoeffY f (0, t) := rfl

/-- Line-integral representation of `evalBeta 2` along `[(1,1), (0,1)]`. -/
theorem evalBeta_two_eq_lineIntegral (f : SquareForm1) :
    evalBeta 2 f = ∫ t in (0 : ℝ)..1, f.1 (1 - t, 1) (fun _ ↦ (-1, 0)) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ form1CoeffX f (t, 1))
    (a := (0 : ℝ)) (b := 1) 1
  norm_num at hsub
  rw [evalBeta_two, ← hsub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact (form1_apply_neg_one_zero f (1 - t, 1)).symm

/-- Line-integral representation of `evalBeta 3` along `[(0,1), (0,0)]`. -/
theorem evalBeta_three_eq_lineIntegral (f : SquareForm1) :
    evalBeta 3 f = ∫ t in (0 : ℝ)..1, f.1 (0, 1 - t) (fun _ ↦ (0, -1)) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ form1CoeffY f (0, t))
    (a := (0 : ℝ)) (b := 1) 1
  norm_num at hsub
  rw [evalBeta_three, ← hsub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact (form1_apply_zero_neg_one f (0, 1 - t)).symm

/-- Fundamental theorem of calculus along the four edges: `⟨β^i, dg⟩ = ⟨α^{i+1}, g⟩ - ⟨α^i, g⟩`. -/
theorem evalBeta_d0 (i : Fin 4) (g : SquareForm0) :
    evalBeta i (d0 g) = evalAlpha (i + 1) g - evalAlpha i g := by
  have hg := contDiff_form0Val g
  fin_cases i
  · change evalBeta 0 (d0 g) = evalAlpha 1 g - evalAlpha 0 g
    rw [evalBeta_zero]; simp [form1CoeffX_d0, integral_fderiv_left hg 0 1 0]
  · change evalBeta 1 (d0 g) = evalAlpha 2 g - evalAlpha 1 g
    rw [evalBeta_one]; simp [form1CoeffY_d0, integral_fderiv_right hg 1 0 1]
  · change evalBeta 2 (d0 g) = evalAlpha 3 g - evalAlpha 2 g
    rw [evalBeta_two]; simp [form1CoeffX_d0, integral_fderiv_left hg 0 1 1]
  · change evalBeta 3 (d0 g) = evalAlpha 0 g - evalAlpha 3 g
    rw [evalBeta_three]; simp [form1CoeffY_d0, integral_fderiv_right hg 0 0 1]

/-- Area pairing `⟨γ^*, e⟩ = ∫_0^1 ∫_0^1 e(x,y) dy dx` over `[0, 1]²`. -/
def evalGamma : SquareForm2 →ₗ[ℝ] ℝ where
  toFun e := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, form2Coeff e (x, y)
  map_add' a b := by
    have hin (f : SquareForm2) (x : ℝ) :
        IntervalIntegrable (fun y ↦ form2Coeff f (x, y)) volume 0 1 :=
      ((contDiff_form2Coeff f).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hout (f : SquareForm2) :
        IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, form2Coeff f (x, y)) volume 0 1 :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y ↦ form2Coeff f (x, y))
        (contDiff_form2Coeff f).continuous 0 1).intervalIntegrable _ _
    have hinner : (fun x ↦ ∫ y in (0 : ℝ)..1, form2Coeff (a + b) (x, y)) =
        fun x ↦ (∫ y in (0 : ℝ)..1, form2Coeff a (x, y)) +
          (∫ y in (0 : ℝ)..1, form2Coeff b (x, y)) :=
      funext fun x ↦ by
        simp only [form2Coeff_add]; exact intervalIntegral.integral_add (hin a x) (hin b x)
    rw [hinner]
    exact intervalIntegral.integral_add (hout a) (hout b)
  map_smul' c a := by
    simp only [form2Coeff_smul, intervalIntegral.integral_const_mul, smul_eq_mul, RingHom.id_apply]

theorem evalGamma_apply (e : SquareForm2) :
    evalGamma e = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, form2Coeff e (x, y) := rfl

/-- Stokes' theorem on `[0, 1]²`: `⟨γ^*, df⟩ = ∑ i, ⟨β^i, f⟩`. -/
theorem evalGamma_d1 (f : SquareForm1) :
    evalGamma (d1 f) = ∑ i : Fin 4, evalBeta i f := by
  have hst := TauCeti.integral2_extDeriv (ω := f.1) (a₁ := 0) (a₂ := 0) (b₁ := 1) (b₂ := 1)
    fun z _ ↦ f.2.of_le (by simp) |>.contDiffAt
  have hlhs : evalGamma (d1 f) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, extDeriv f.1 (s, t) ![(1, 0), (0, 1)] := by
    simp only [evalGamma_apply, form2Coeff_def, d1_val]
  rw [hlhs, hst, Fin.sum_univ_four, evalBeta_zero, evalBeta_one, evalBeta_two, evalBeta_three]
  simp only [form1CoeffX_def, form1CoeffY_def]
  ring

/-- Whitney `2`-form `γ = dx ∧ dy`. -/
def gammaForm : SquareForm2 := dxWedgeDy

@[simp] theorem form2Coeff_gammaForm (p : ℝ × ℝ) : form2Coeff gammaForm p = 1 :=
  form2Coeff_dxWedgeDy p

theorem form2Coeff_lieDeriv2_gammaForm (V : SquareVectorField) (p : ℝ × ℝ) :
    form2Coeff (lieDeriv2 V gammaForm) p = divVec V p :=
  form2Coeff_lieDeriv2_dxWedgeDy V p

/-- Whitney `1`-forms `β₀ = (1-y)dx`, `β₁ = x dy`, `β₂ = -y dx`, `β₃ = -(1-x)dy`
(Eqs. (86)–(89)). -/
def betaForm (j : Fin 4) : SquareForm1 :=
  match j with
  | 0 => mkForm1 (fun p ↦ 1 - p.2) (fun _ ↦ 0) (contDiff_const.sub contDiff_snd) contDiff_const
  | 1 => mkForm1 (fun _ ↦ 0) (fun p ↦ p.1) contDiff_const contDiff_fst
  | 2 => mkForm1 (fun p ↦ -p.2) (fun _ ↦ 0) contDiff_snd.neg contDiff_const
  | 3 => mkForm1 (fun _ ↦ 0) (fun p ↦ -(1 - p.1)) contDiff_const
      (contDiff_const.sub contDiff_fst).neg

@[simp] theorem form1CoeffX_betaForm_zero (p : ℝ × ℝ) : form1CoeffX (betaForm 0) p = 1 - p.2 := by
  simp [betaForm]
@[simp] theorem form1CoeffY_betaForm_zero (p : ℝ × ℝ) : form1CoeffY (betaForm 0) p = 0 := by
  simp [betaForm]
@[simp] theorem form1CoeffX_betaForm_one (p : ℝ × ℝ) : form1CoeffX (betaForm 1) p = 0 := by
  simp [betaForm]
@[simp] theorem form1CoeffY_betaForm_one (p : ℝ × ℝ) : form1CoeffY (betaForm 1) p = p.1 := by
  simp [betaForm]
@[simp] theorem form1CoeffX_betaForm_two (p : ℝ × ℝ) : form1CoeffX (betaForm 2) p = -p.2 := by
  simp [betaForm]
@[simp] theorem form1CoeffY_betaForm_two (p : ℝ × ℝ) : form1CoeffY (betaForm 2) p = 0 := by
  simp [betaForm]
@[simp] theorem form1CoeffX_betaForm_three (p : ℝ × ℝ) : form1CoeffX (betaForm 3) p = 0 := by
  simp [betaForm]
@[simp] theorem form1CoeffY_betaForm_three (p : ℝ × ℝ) :
    form1CoeffY (betaForm 3) p = -(1 - p.1) := by simp [betaForm]

/-- Whitney `0`-forms `α₀ = (1-x)(1-y)`, `α₁ = x(1-y)`, `α₂ = xy`, `α₃ = y(1-x)`
(Eqs. (90)–(93)). -/
def alphaForm (j : Fin 4) : SquareForm0 :=
  match j with
  | 0 => mkForm0 (fun p ↦ (1 - p.1) * (1 - p.2))
      ((contDiff_const.sub contDiff_fst).mul (contDiff_const.sub contDiff_snd))
  | 1 => mkForm0 (fun p ↦ p.1 * (1 - p.2))
      (contDiff_fst.mul (contDiff_const.sub contDiff_snd))
  | 2 => mkForm0 (fun p ↦ p.1 * p.2) (contDiff_fst.mul contDiff_snd)
  | 3 => mkForm0 (fun p ↦ p.2 * (1 - p.1))
      (contDiff_snd.mul (contDiff_const.sub contDiff_fst))

@[simp] theorem form0Val_alphaForm_zero (p : ℝ × ℝ) :
    form0Val (alphaForm 0) p = (1 - p.1) * (1 - p.2) := by simp [alphaForm]
@[simp] theorem form0Val_alphaForm_one (p : ℝ × ℝ) :
    form0Val (alphaForm 1) p = p.1 * (1 - p.2) := by simp [alphaForm]
@[simp] theorem form0Val_alphaForm_two (p : ℝ × ℝ) :
    form0Val (alphaForm 2) p = p.1 * p.2 := by simp [alphaForm]
@[simp] theorem form0Val_alphaForm_three (p : ℝ × ℝ) :
    form0Val (alphaForm 3) p = p.2 * (1 - p.1) := by simp [alphaForm]

private lemma d0_of_affine2 (g : SquareForm0) (f : SquareForm1) (a b c d₀ : ℝ)
    (hg : ∀ q : ℝ × ℝ, form0Val g q = a * q.1 + b * q.2 + c * (q.1 * q.2) + d₀)
    (hx : ∀ q : ℝ × ℝ, form1CoeffX f q = a + c * q.2)
    (hy : ∀ q : ℝ × ℝ, form1CoeffY f q = b + c * q.1) : d0 g = f := by
  have heq : form0Val g = fun q : ℝ × ℝ ↦ a * q.1 + b * q.2 + c * (q.1 * q.2) + d₀ := funext hg
  ext ⟨x, y⟩
  · rw [form1CoeffX_d0, heq, (fderiv_affine2_eval a b c d₀ x y).1, hx]
  · rw [form1CoeffY_d0, heq, (fderiv_affine2_eval a b c d₀ x y).2, hy]

/-- Eq. (112): `d α_j = β_{j - 1} - β_j` for all `j : Fin 4`. -/
theorem d0_alphaForm (j : Fin 4) : d0 (alphaForm j) = betaForm (j - 1) - betaForm j := by
  fin_cases j
  · change d0 (alphaForm 0) = betaForm 3 - betaForm 0
    exact d0_of_affine2 _ _ (-1) (-1) 1 1 (fun q ↦ by simp; ring)
      (fun q ↦ by simp; ring) (fun q ↦ by simp; ring)
  · change d0 (alphaForm 1) = betaForm 0 - betaForm 1
    exact d0_of_affine2 _ _ 1 0 (-1) 0 (fun q ↦ by simp; ring)
      (fun q ↦ by simp; ring) (fun q ↦ by simp)
  · change d0 (alphaForm 2) = betaForm 1 - betaForm 2
    exact d0_of_affine2 _ _ 0 0 1 0 (fun q ↦ by simp)
      (fun q ↦ by simp) (fun q ↦ by simp)
  · change d0 (alphaForm 3) = betaForm 2 - betaForm 3
    exact d0_of_affine2 _ _ 0 1 (-1) 0 (fun q ↦ by simp; ring)
      (fun q ↦ by simp) (fun q ↦ by simp; ring)

private lemma d1_of_affine2 (f : SquareForm1) (ax bx dx ay by_ dy : ℝ)
    (hx : ∀ q : ℝ × ℝ, form1CoeffX f q = ax * q.1 + bx * q.2 + 0 * (q.1 * q.2) + dx)
    (hy : ∀ q : ℝ × ℝ, form1CoeffY f q = ay * q.1 + by_ * q.2 + 0 * (q.1 * q.2) + dy)
    (h1 : ay - bx = 1) : d1 f = gammaForm := by
  have heqx : form1CoeffX f = fun q : ℝ × ℝ ↦ ax * q.1 + bx * q.2 + 0 * (q.1 * q.2) + dx :=
    funext hx
  have heqy : form1CoeffY f = fun q : ℝ × ℝ ↦ ay * q.1 + by_ * q.2 + 0 * (q.1 * q.2) + dy :=
    funext hy
  ext ⟨x, y⟩
  rw [form2Coeff_d1, heqx, heqy, (fderiv_affine2_eval ay by_ 0 dy x y).1,
    (fderiv_affine2_eval ax bx 0 dx x y).2]
  simp
  linarith

/-- Eq. (114): `d β_j = γ` for all `j : Fin 4`. -/
@[simp]
theorem d1_betaForm (j : Fin 4) : d1 (betaForm j) = gammaForm := by
  fin_cases j
  · change d1 (betaForm 0) = gammaForm
    exact d1_of_affine2 _ 0 (-1) 1 0 0 0 (fun q ↦ by simp; ring) (fun q ↦ by simp) (by norm_num)
  · change d1 (betaForm 1) = gammaForm
    exact d1_of_affine2 _ 0 0 0 1 0 0 (fun q ↦ by simp) (fun q ↦ by simp) (by norm_num)
  · change d1 (betaForm 2) = gammaForm
    exact d1_of_affine2 _ 0 (-1) 0 0 0 0 (fun q ↦ by simp) (fun q ↦ by simp) (by norm_num)
  · change d1 (betaForm 3) = gammaForm
    exact d1_of_affine2 _ 0 0 0 1 0 (-1) (fun q ↦ by simp) (fun q ↦ by simp; ring) (by norm_num)

theorem evalAlpha_alphaForm (i j : Fin 4) :
    evalAlpha i (alphaForm j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem evalBeta_betaForm (i j : Fin 4) :
    evalBeta i (betaForm j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [evalBeta]

@[simp]
theorem evalGamma_gammaForm : evalGamma gammaForm = 1 := by simp [evalGamma]

end WhitneyCochains

/-! ### 3. Projector `P_Z`, operator `I`, homotopy `h`, and `LinearSpecialContraction` -/

section Contraction

/-- Cellular cochains on the unit square: `(φ^0..3, ψ^0..3, ω)` dual to `(α_i, β_i, γ)`. -/
abbrev SquareCochains : Type := (Fin 4 → ℝ) × (Fin 4 → ℝ) × ℝ

/-- Cochain coboundary `d_Z (φ, ψ, ω) = (0, i ↦ φ_{i+1} - φ_i, ∑ j, ψ_j)`. -/
def squareCochainD : Module.End ℝ SquareCochains where
  toFun c := (0, fun i ↦ c.1 (i + 1) - c.1 i, ∑ j : Fin 4, c.2.1 j)
  map_add' _ _ := by ext <;> simp [Finset.sum_add_distrib] ; ring
  map_smul' _ _ := by ext <;> simp [Finset.mul_sum] ; ring

@[simp] theorem squareCochainD_apply (c : SquareCochains) :
    squareCochainD c = (0, fun i ↦ c.1 (i + 1) - c.1 i, ∑ j : Fin 4, c.2.1 j) := rfl

@[simp] theorem squareCochainD_comp_squareCochainD : squareCochainD ∘ₗ squareCochainD = 0 := by
  refine LinearMap.ext fun c ↦ Prod.ext (by simp) (Prod.ext (funext fun _ ↦ by simp) ?_)
  simp [Fin.sum_univ_four]
  ring

/-- Projection `P_Z : SquareForms →ₗ[ℝ] SquareCochains` (Eqs. (97)–(99)). -/
def projZ : SquareForms →ₗ[ℝ] SquareCochains where
  toFun η := (fun i ↦ evalAlpha i η.1, fun i ↦ evalBeta i η.2.1, evalGamma η.2.2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp [smul_eq_mul]

/-- Inclusion `i_Z : SquareCochains →ₗ[ℝ] SquareForms` (Eq. (95)). -/
def inclZ : SquareCochains →ₗ[ℝ] SquareForms where
  toFun c :=
    (∑ j : Fin 4, c.1 j • alphaForm j, ∑ j : Fin 4, c.2.1 j • betaForm j, c.2.2 • gammaForm)
  map_add' _ _ := Prod.ext (by simp [Finset.sum_add_distrib, add_smul])
    (Prod.ext (by simp [Finset.sum_add_distrib, add_smul]) (by simp [add_smul]))
  map_smul' _ _ := Prod.ext (by simp [Finset.smul_sum, smul_smul])
    (Prod.ext (by simp [Finset.smul_sum, smul_smul]) (by simp [smul_smul]))

@[simp] theorem projZ_apply (η : SquareForms) :
    projZ η = (fun i ↦ evalAlpha i η.1, fun i ↦ evalBeta i η.2.1, evalGamma η.2.2) := rfl

@[simp] theorem inclZ_apply (c : SquareCochains) :
    inclZ c = (∑ j : Fin 4, c.1 j • alphaForm j, ∑ j : Fin 4, c.2.1 j • betaForm j,
      c.2.2 • gammaForm) := rfl

theorem squareD_comp_inclZ : squareD ∘ₗ inclZ = inclZ ∘ₗ squareCochainD := by
  refine LinearMap.ext fun c ↦ Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp only [LinearMap.comp_apply, squareD_apply, inclZ_apply, squareCochainD_apply,
      _root_.map_sum, map_smul, d0_alphaForm]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceSub, Fin.reduceAdd, smul_sub, sub_smul]
    abel
  · simp [_root_.map_sum, map_smul, Finset.sum_smul]

theorem projZ_comp_squareD : projZ ∘ₗ squareD = squareCochainD ∘ₗ projZ :=
  LinearMap.ext fun ⟨g, f, _⟩ ↦
    Prod.ext rfl (Prod.ext (funext fun i ↦ evalBeta_d0 i g) (evalGamma_d1 f))

theorem projZ_comp_inclZ : projZ ∘ₗ inclZ = LinearMap.id := by
  refine LinearMap.ext fun ⟨φ, ψ, ω⟩ ↦
    Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (by simp))
  · simp only [LinearMap.comp_apply, projZ_apply, inclZ_apply, LinearMap.id_apply, _root_.map_sum,
      map_smul, smul_eq_mul, evalAlpha_alphaForm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · simp only [LinearMap.comp_apply, projZ_apply, inclZ_apply, LinearMap.id_apply, _root_.map_sum,
      map_smul, smul_eq_mul, evalBeta_betaForm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

/-- Degree `1 → 0` auxiliary operator `I` (Eq. (101)). -/
def homotopyI1 : SquareForm1 →ₗ[ℝ] SquareForm0 where
  toFun f := mkForm0 (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) *
    ((∫ t in (0 : ℝ)..p.1, form1CoeffX f (t, 0)) +
     (∫ t in (0 : ℝ)..p.2, form1CoeffY f (p.1, t)) +
     (∫ t in (0 : ℝ)..p.2, form1CoeffY f (0, t)) +
     (∫ t in (0 : ℝ)..p.1, form1CoeffX f (t, p.2)))) (by
    have hx := contDiff_form1CoeffX f
    have hy := contDiff_form1CoeffY f
    have h1 := contDiff_omega_intervalIntegral_left
      (hx.comp (contDiff_fst.prodMk (contDiff_const (c := (0 : ℝ)))))
    have h2 := contDiff_omega_intervalIntegral_right hy
    have h3 := contDiff_omega_intervalIntegral_right
      (hy.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd))
    have h4 := contDiff_omega_intervalIntegral_left hx
    exact contDiff_const.mul (((h1.add h2).add h3).add h4))
  map_add' a b := by
    have ix (f : SquareForm1) (u y : ℝ) :
        IntervalIntegrable (fun t ↦ form1CoeffX f (t, y)) volume 0 u :=
      ((contDiff_form1CoeffX f).continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have iy (f : SquareForm1) (x u : ℝ) :
        IntervalIntegrable (fun t ↦ form1CoeffY f (x, t)) volume 0 u :=
      ((contDiff_form1CoeffY f).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    ext ⟨x, y⟩
    simp only [form0Val_add, form0Val_mkForm0, form1CoeffX_add, form1CoeffY_add,
      intervalIntegral.integral_add (ix a x 0) (ix b x 0),
      intervalIntegral.integral_add (iy a x y) (iy b x y),
      intervalIntegral.integral_add (iy a 0 y) (iy b 0 y),
      intervalIntegral.integral_add (ix a x y) (ix b x y)]
    ring
  map_smul' c a := by
    ext ⟨x, y⟩
    simp only [form0Val_smul, form0Val_mkForm0, form1CoeffX_smul, form1CoeffY_smul,
      intervalIntegral.integral_const_mul, RingHom.id_apply]
    ring

@[simp] theorem form0Val_homotopyI1 (f : SquareForm1) (p : ℝ × ℝ) :
    form0Val (homotopyI1 f) p = (1 / 2 : ℝ) *
      ((∫ t in (0 : ℝ)..p.1, form1CoeffX f (t, 0)) +
       (∫ t in (0 : ℝ)..p.2, form1CoeffY f (p.1, t)) +
       (∫ t in (0 : ℝ)..p.2, form1CoeffY f (0, t)) +
       (∫ t in (0 : ℝ)..p.1, form1CoeffX f (t, p.2))) := by simp [homotopyI1]

private lemma fderiv_homotopyI1_eval (f : SquareForm1) (x y : ℝ) (u : ℝ × ℝ) :
    fderiv ℝ (form0Val (homotopyI1 f)) (x, y) u = (1 / 2 : ℝ) *
      (fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, form1CoeffX f (t, 0)) (x, y) u +
       fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, form1CoeffY f (p.1, t)) (x, y) u +
       fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, form1CoeffY f (0, t)) (x, y) u +
       fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, form1CoeffX f (t, p.2)) (x, y) u) := by
  have hx := contDiff_form1CoeffX f
  have hy := contDiff_form1CoeffY f
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..p.1, form1CoeffX f (t, 0)
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..p.2, form1CoeffY f (p.1, t)
  let g₃ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..p.2, form1CoeffY f (0, t)
  let g₄ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..p.1, form1CoeffX f (t, p.2)
  have h1 : DifferentiableAt ℝ g₁ (x, y) := (contDiff_omega_intervalIntegral_left
    (f := fun q : ℝ × ℝ ↦ form1CoeffX f (q.1, 0))
    (hx.comp (contDiff_fst.prodMk (contDiff_const (c := (0 : ℝ)))))).differentiable
      (by simp) (x, y)
  have h2 : DifferentiableAt ℝ g₂ (x, y) :=
    (contDiff_omega_intervalIntegral_right hy).differentiable (by simp) (x, y)
  have h3 : DifferentiableAt ℝ g₃ (x, y) := (contDiff_omega_intervalIntegral_right
    (f := fun q : ℝ × ℝ ↦ form1CoeffY f (0, q.2))
    (hy.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd))).differentiable
      (by simp) (x, y)
  have h4 : DifferentiableAt ℝ g₄ (x, y) :=
    (contDiff_omega_intervalIntegral_left hx).differentiable (by simp) (x, y)
  have hall := (((h1.hasFDerivAt.add h2.hasFDerivAt).add h3.hasFDerivAt).add
    h4.hasFDerivAt).const_mul (1 / 2 : ℝ)
  change HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (g₁ p + g₂ p + g₃ p + g₄ p)) _ (x, y) at hall
  have heq : form0Val (homotopyI1 f) = fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) *
      (g₁ p + g₂ p + g₃ p + g₄ p) := funext (form0Val_homotopyI1 f)
  rw [heq, hall.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, g₁, g₂, g₃, g₄]

/-- `x`-partial derivative of `homotopyI1 f` (entering Eqs. (109) and (119)). -/
theorem fderiv_homotopyI1_one_zero (f : SquareForm1) (x y : ℝ) :
    fderiv ℝ (form0Val (homotopyI1 f)) (x, y) (1, 0) = (1 / 2 : ℝ) *
      (form1CoeffX f (x, 0) + (∫ t in (0 : ℝ)..y, fderiv ℝ (form1CoeffY f) (x, t) (1, 0)) +
        form1CoeffX f (x, y)) := by
  have hx := contDiff_form1CoeffX f
  have hy := contDiff_form1CoeffY f
  have h1 := fderiv_intervalIntegral_left_one_zero (f := fun q : ℝ × ℝ ↦ form1CoeffX f (q.1, 0))
    (hx.comp (contDiff_fst.prodMk (contDiff_const (c := (0 : ℝ))))) x y
  have h2 := fderiv_intervalIntegral_right_one_zero hy x y
  have h3 := fderiv_intervalIntegral_right_one_zero (f := fun q : ℝ × ℝ ↦ form1CoeffY f (0, q.2))
    (hy.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd)) x y
  have h3z : (∫ t in (0 : ℝ)..y, fderiv ℝ (fun q : ℝ × ℝ ↦ form1CoeffY f (0, q.2)) (x, t) (1, 0)) =
      0 := by
    have hpt (t : ℝ) :
        fderiv ℝ (fun q : ℝ × ℝ ↦ form1CoeffY f (0, q.2)) (x, t) (1, 0) = 0 := by
      have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) :=
        hasFDerivAt_snd
      have hc := ((hy.differentiable (by simp) (0, t)).hasFDerivAt.comp (x, t)
        ((hasFDerivAt_const (0 : ℝ) (x, t)).prodMk hsnd)).fderiv
      change fderiv ℝ (form1CoeffY f ∘ fun q : ℝ × ℝ ↦ ((0 : ℝ), q.2)) (x, t) (1, 0) = 0
      rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.coe_snd', ← Prod.zero_eq_mk, _root_.map_zero]
    simp only [hpt, intervalIntegral.integral_zero]
  have h4 := fderiv_intervalIntegral_left_one_zero hx x y
  rw [fderiv_homotopyI1_eval, h1, h2, h3, h3z, h4]
  dsimp only
  ring

/-- `y`-partial derivative of `homotopyI1 f` (entering Eqs. (110) and (119)). -/
theorem fderiv_homotopyI1_zero_one (f : SquareForm1) (x y : ℝ) :
    fderiv ℝ (form0Val (homotopyI1 f)) (x, y) (0, 1) = (1 / 2 : ℝ) *
      (form1CoeffY f (x, y) + form1CoeffY f (0, y) +
        ∫ t in (0 : ℝ)..x, fderiv ℝ (form1CoeffX f) (t, y) (0, 1)) := by
  have hx := contDiff_form1CoeffX f
  have hy := contDiff_form1CoeffY f
  have h1 := fderiv_intervalIntegral_left_zero_one (f := fun q : ℝ × ℝ ↦ form1CoeffX f (q.1, 0))
    (hx.comp (contDiff_fst.prodMk (contDiff_const (c := (0 : ℝ))))) x y
  have h1z : (∫ t in (0 : ℝ)..x, fderiv ℝ (fun q : ℝ × ℝ ↦ form1CoeffX f (q.1, 0)) (t, y) (0, 1)) =
      0 := by
    have hpt (t : ℝ) :
        fderiv ℝ (fun q : ℝ × ℝ ↦ form1CoeffX f (q.1, 0)) (t, y) (0, 1) = 0 := by
      have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, y) :=
        hasFDerivAt_fst
      have hc := ((hx.differentiable (by simp) (t, 0)).hasFDerivAt.comp (t, y)
        (hfst.prodMk (hasFDerivAt_const (0 : ℝ) (t, y)))).fderiv
      change fderiv ℝ (form1CoeffX f ∘ fun q : ℝ × ℝ ↦ (q.1, (0 : ℝ))) (t, y) (0, 1) = 0
      rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.coe_fst', ← Prod.zero_eq_mk, _root_.map_zero]
    simp only [hpt, intervalIntegral.integral_zero]
  have h2 := fderiv_intervalIntegral_right_zero_one hy x y
  have h3 := fderiv_intervalIntegral_right_zero_one (f := fun q : ℝ × ℝ ↦ form1CoeffY f (0, q.2))
    (hy.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd)) x y
  have h4 := fderiv_intervalIntegral_left_zero_one hx x y
  rw [fderiv_homotopyI1_eval, h1, h1z, h2, h3, h4]
  dsimp only
  ring

/-- Degree `2 → 1` auxiliary operator `I` (Eq. (100)). -/
def homotopyI2 : SquareForm2 →ₗ[ℝ] SquareForm1 where
  toFun e := mkForm1
    (fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..p.2, form2Coeff e (p.1, t))
    (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..p.1, form2Coeff e (t, p.2))
    (contDiff_const.mul (contDiff_omega_intervalIntegral_right (contDiff_form2Coeff e)))
    (contDiff_const.mul (contDiff_omega_intervalIntegral_left (contDiff_form2Coeff e)))
  map_add' a b := by
    have ix (e : SquareForm2) (u y : ℝ) :
        IntervalIntegrable (fun t ↦ form2Coeff e (t, y)) volume 0 u :=
      ((contDiff_form2Coeff e).continuous.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have iy (e : SquareForm2) (x u : ℝ) :
        IntervalIntegrable (fun t ↦ form2Coeff e (x, t)) volume 0 u :=
      ((contDiff_form2Coeff e).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    ext ⟨x, y⟩
    · simp only [form1CoeffX_add, form1CoeffX_mkForm1, form2Coeff_add,
        intervalIntegral.integral_add (iy a x y) (iy b x y)]
      ring
    · simp only [form1CoeffY_add, form1CoeffY_mkForm1, form2Coeff_add,
        intervalIntegral.integral_add (ix a x y) (ix b x y)]
      ring
  map_smul' c a := by
    ext ⟨x, y⟩ <;> simp [intervalIntegral.integral_const_mul] <;> ring

@[simp] theorem form1CoeffX_homotopyI2 (e : SquareForm2) (p : ℝ × ℝ) :
    form1CoeffX (homotopyI2 e) p =
      -(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..p.2, form2Coeff e (p.1, t) := by simp [homotopyI2]

@[simp] theorem form1CoeffY_homotopyI2 (e : SquareForm2) (p : ℝ × ℝ) :
    form1CoeffY (homotopyI2 e) p =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..p.1, form2Coeff e (t, p.2) := by simp [homotopyI2]

/-- Total auxiliary operator `I : SquareForms →ₗ[ℝ] SquareForms` lowering degree by `1`. -/
def homotopyI : Module.End ℝ SquareForms where
  toFun η := (homotopyI1 η.2.1, homotopyI2 η.2.2, 0)
  map_add' _ _ := Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (by simp))
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (by simp))

@[simp] theorem homotopyI_apply (g : SquareForm0) (f : SquareForm1) (e : SquareForm2) :
    homotopyI (g, f, e) = (homotopyI1 f, homotopyI2 e, 0) := rfl

/-- Eq. (104): `I(dg)(p) = g(p) - g(0, 0)`. -/
theorem homotopyI1_d0 (g : SquareForm0) (p : ℝ × ℝ) :
    form0Val (homotopyI1 (d0 g)) p = form0Val g p - form0Val g (0, 0) := by
  have hg := contDiff_form0Val g
  rcases p with ⟨x, y⟩
  simp only [form0Val_homotopyI1, form1CoeffX_d0, form1CoeffY_d0,
    integral_fderiv_left hg 0 x 0, integral_fderiv_right hg x 0 y,
    integral_fderiv_right hg 0 0 y, integral_fderiv_left hg 0 x y]
  ring

/-- `d(I(e)) = e` on `2`-forms (Eq. (105)). -/
theorem d1_homotopyI2 (e : SquareForm2) : d1 (homotopyI2 e) = e := by
  have he := contDiff_form2Coeff e
  ext ⟨x, y⟩
  rw [form2Coeff_d1]
  have hx : form1CoeffX (homotopyI2 e) =
      fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..p.2, form2Coeff e (p.1, t) :=
    funext (form1CoeffX_homotopyI2 e)
  have hy : form1CoeffY (homotopyI2 e) =
      fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..p.1, form2Coeff e (t, p.2) :=
    funext (form1CoeffY_homotopyI2 e)
  have hdx : fderiv ℝ (fun p : ℝ × ℝ ↦
      -(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..p.2, form2Coeff e (p.1, t)) (x, y) (0, 1) =
      -(1 / 2 : ℝ) * form2Coeff e (x, y) := by
    have h := (((contDiff_omega_intervalIntegral_right he).differentiable
      (by simp) (x, y)).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).fderiv
    rw [h]
    simp [fderiv_intervalIntegral_right_zero_one he x y]
  have hdy : fderiv ℝ (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..p.1, form2Coeff e (t, p.2)) (x, y) (1, 0) =
      (1 / 2 : ℝ) * form2Coeff e (x, y) := by
    have h := (((contDiff_omega_intervalIntegral_left he).differentiable
      (by simp) (x, y)).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv
    rw [h]
    simp [fderiv_intervalIntegral_left_one_zero he x y]
  rw [hx, hy, hdx, hdy]
  ring

/-- Eq. (111): `I(df) + d(I(f)) = f` for smooth `1`-forms `f`. -/
theorem homotopyI2_d1_add_d0_homotopyI1 (f : SquareForm1) :
    homotopyI2 (d1 f) + d0 (homotopyI1 f) = f := by
  ext ⟨x, y⟩
  · simp only [form1CoeffX_add, form1CoeffX_homotopyI2, form1CoeffX_d0,
      fderiv_homotopyI1_one_zero, form2Coeff_d1]
    have hsub : (∫ t in (0 : ℝ)..y, fderiv ℝ (form1CoeffY f) (x, t) (1, 0) -
        fderiv ℝ (form1CoeffX f) (x, t) (0, 1)) =
        (∫ t in (0 : ℝ)..y, fderiv ℝ (form1CoeffY f) (x, t) (1, 0)) -
        ∫ t in (0 : ℝ)..y, fderiv ℝ (form1CoeffX f) (x, t) (0, 1) :=
      intervalIntegral.integral_sub
        ((((contDiff_form1CoeffY f).continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id)).clm_apply
          continuous_const |>.intervalIntegrable _ _)
        ((((contDiff_form1CoeffX f).continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id)).clm_apply
          continuous_const |>.intervalIntegrable _ _)
    rw [hsub, integral_fderiv_right (contDiff_form1CoeffX f) x 0 y]
    ring
  · simp only [form1CoeffY_add, form1CoeffY_homotopyI2, form1CoeffY_d0,
      fderiv_homotopyI1_zero_one, form2Coeff_d1]
    have hsub : (∫ t in (0 : ℝ)..x, fderiv ℝ (form1CoeffY f) (t, y) (1, 0) -
        fderiv ℝ (form1CoeffX f) (t, y) (0, 1)) =
        (∫ t in (0 : ℝ)..x, fderiv ℝ (form1CoeffY f) (t, y) (1, 0)) -
        ∫ t in (0 : ℝ)..x, fderiv ℝ (form1CoeffX f) (t, y) (0, 1) :=
      intervalIntegral.integral_sub
        ((((contDiff_form1CoeffY f).continuous_fderiv (by simp)).comp
          (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const |>.intervalIntegrable _ _)
        ((((contDiff_form1CoeffX f).continuous_fderiv (by simp)).comp
          (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const |>.intervalIntegrable _ _)
    rw [hsub, integral_fderiv_left (contDiff_form1CoeffY f) 0 x y]
    ring

/-- Explicit formula `I(γ) = ½ (β₁ + β₂)` (Eq. (108)). -/
theorem homotopyI2_gammaForm : homotopyI2 gammaForm = (1 / 2 : ℝ) • (betaForm 1 + betaForm 2) := by
  ext ⟨x, y⟩ <;> simp

/-- Edge pairings of `I(e)`: `⟨β^0, I(e)⟩ = ⟨β^3, I(e)⟩ = 0` and
`⟨β^1, I(e)⟩ = ⟨β^2, I(e)⟩ = ½ ⟨γ^*, e⟩` (used in Eqs. (105), (108), and `h ∘ h = 0`). -/
theorem evalBeta_homotopyI2 (e : SquareForm2) :
    evalBeta 0 (homotopyI2 e) = 0 ∧
    evalBeta 1 (homotopyI2 e) = (1 / 2 : ℝ) * evalGamma e ∧
    evalBeta 2 (homotopyI2 e) = (1 / 2 : ℝ) * evalGamma e ∧
    evalBeta 3 (homotopyI2 e) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evalBeta_zero]
  · rw [evalBeta_one, evalGamma_apply]
    simp_rw [form1CoeffY_homotopyI2, intervalIntegral.integral_const_mul]
    rw [continuous_intervalIntegral_swap (contDiff_form2Coeff e).continuous 0 1 0 1]
  · rw [evalBeta_two, evalGamma_apply]
    simp_rw [form1CoeffX_homotopyI2, intervalIntegral.integral_const_mul]
    ring
  · simp [evalBeta_three]

/-- Explicit evaluations of `I(β_j)` (`j = 0, 1, 2, 3`). -/
theorem form0Val_homotopyI1_betaForm (j : Fin 4) (x y : ℝ) :
    form0Val (homotopyI1 (betaForm j)) (x, y) = match j with
      | 0 => x - (1 / 2 : ℝ) * (x * y)
      | 1 => (1 / 2 : ℝ) * (x * y)
      | 2 => -(1 / 2 : ℝ) * (x * y)
      | 3 => -y + (1 / 2 : ℝ) * (x * y) := by
  fin_cases j <;> simp <;> ring

theorem homotopyI1_betaForm_1_add_2 : homotopyI1 (betaForm 1 + betaForm 2) = 0 := by
  ext ⟨x, y⟩
  rw [map_add, form0Val_add, form0Val_homotopyI1_betaForm 1, form0Val_homotopyI1_betaForm 2,
    form0Val_zero]
  ring

/-- Degree `2 → 1` contracting homotopy `h(e) = I(e) - ∑_i ⟨β^i, I(e)⟩ β_i` (Eq. (102)). -/
def squareHomotopy2 : SquareForm2 →ₗ[ℝ] SquareForm1 where
  toFun e := homotopyI2 e - ∑ i : Fin 4, evalBeta i (homotopyI2 e) • betaForm i
  map_add' a b := by
    simp only [map_add, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c a := by
    simp only [map_smul, Finset.smul_sum, smul_smul, smul_sub, smul_eq_mul, RingHom.id_apply]

/-- Degree `1 → 0` contracting homotopy `h(f) = I(f - ∑_i ⟨β^i, f⟩ β_i)` (Eq. (103)). -/
def squareHomotopy1 : SquareForm1 →ₗ[ℝ] SquareForm0 where
  toFun f := homotopyI1 (f - ∑ i : Fin 4, evalBeta i f • betaForm i)
  map_add' a b := by
    rw [← map_add]; congr 1
    simp only [map_add, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c a := by
    rw [← map_smul]; congr 1
    simp only [map_smul, Finset.smul_sum, smul_smul, smul_sub, smul_eq_mul, RingHom.id_apply]

/-- Total contracting homotopy `h : Module.End ℝ SquareForms` (Eqs. (102)–(103)). -/
def squareHomotopy : Module.End ℝ SquareForms where
  toFun η := (squareHomotopy1 η.2.1, squareHomotopy2 η.2.2, 0)
  map_add' _ _ := Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (by simp))
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (by simp))

@[simp] theorem squareHomotopy_apply (g : SquareForm0) (f : SquareForm1) (e : SquareForm2) :
    squareHomotopy (g, f, e) = (squareHomotopy1 f, squareHomotopy2 e, 0) := rfl

theorem squareHomotopy1_eq (f : SquareForm1) :
    squareHomotopy1 f = homotopyI1 f - ∑ i : Fin 4, evalBeta i f • homotopyI1 (betaForm i) := by
  change homotopyI1 (f - ∑ i : Fin 4, evalBeta i f • betaForm i) = _
  rw [map_sub, _root_.map_sum]
  simp_rw [map_smul]

theorem squareHomotopy2_eq (e : SquareForm2) :
    squareHomotopy2 e =
      homotopyI2 e - ((1 / 2 : ℝ) * evalGamma e) • (betaForm 1 + betaForm 2) := by
  change homotopyI2 e - ∑ i : Fin 4, evalBeta i (homotopyI2 e) • betaForm i = _
  obtain ⟨h0, h1, h2, h3⟩ := evalBeta_homotopyI2 e
  rw [Fin.sum_univ_four, h0, h1, h2, h3, zero_smul, zero_smul, zero_add, add_zero, smul_add]

/-- Degree-`0` homotopy identity `h(dg) = g - ∑_j ⟨α^j, g⟩ α_j` (Eq. (104)). -/
theorem squareHomotopy1_d0 (g : SquareForm0) :
    squareHomotopy1 (d0 g) = g - ∑ j : Fin 4, evalAlpha j g • alphaForm j := by
  rw [squareHomotopy1_eq]
  simp_rw [evalBeta_d0]
  have hswap : (∑ i : Fin 4, (evalAlpha (i + 1) g - evalAlpha i g) • homotopyI1 (betaForm i)) =
      ∑ j : Fin 4, evalAlpha j g • homotopyI1 (betaForm (j - 1) - betaForm j) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceAdd, Fin.reduceSub, map_sub, sub_smul, smul_sub]
    abel
  rw [hswap]
  have hterm (j : Fin 4) :
      homotopyI1 (betaForm (j - 1) - betaForm j) = homotopyI1 (d0 (alphaForm j)) := by
    rw [d0_alphaForm]
  ext p
  simp_rw [form0Val_sub, form0Val_sum, form0Val_smul, hterm, homotopyI1_d0]
  simp [Fin.sum_univ_four]
  ring

/-- Degree-`1` homotopy identity `d(h f) + h(d f) = f - ∑_j ⟨β^j, f⟩ β_j` (Eq. (111)). -/
theorem d0_squareHomotopy1_add_squareHomotopy2_d1 (f : SquareForm1) :
    d0 (squareHomotopy1 f) + squareHomotopy2 (d1 f) =
      f - ∑ j : Fin 4, evalBeta j f • betaForm j := by
  rw [squareHomotopy1_eq, map_sub, _root_.map_sum, squareHomotopy2_eq]
  have hdb (j : Fin 4) : d0 (homotopyI1 (betaForm j)) = betaForm j - homotopyI2 gammaForm := by
    have h := homotopyI2_d1_add_d0_homotopyI1 (betaForm j)
    rw [d1_betaForm] at h
    exact eq_sub_of_add_eq' h
  simp_rw [map_smul, hdb, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← evalGamma_d1 f,
    homotopyI2_gammaForm, smul_smul]
  have htot := homotopyI2_d1_add_d0_homotopyI1 f
  rw [add_comm] at htot
  rw [show (d0 (homotopyI1 f) - ((∑ j : Fin 4, evalBeta j f • betaForm j) -
      (evalGamma (d1 f) * (1 / 2 : ℝ)) • (betaForm 1 + betaForm 2))) +
      (homotopyI2 (d1 f) - ((1 / 2 : ℝ) * evalGamma (d1 f)) • (betaForm 1 + betaForm 2)) =
      (d0 (homotopyI1 f) + homotopyI2 (d1 f)) - ∑ j : Fin 4, evalBeta j f • betaForm j by
    rw [mul_comm (evalGamma (d1 f)) (1 / 2 : ℝ)]
    abel]
  rw [htot]

/-- Degree-`2` homotopy identity `d(h e) = e - ⟨γ^*, e⟩ γ` (Eq. (105)). -/
theorem d1_squareHomotopy2 (e : SquareForm2) :
    d1 (squareHomotopy2 e) = e - evalGamma e • gammaForm := by
  rw [squareHomotopy2_eq, map_sub, map_smul, map_add, d1_homotopyI2, d1_betaForm, d1_betaForm,
    ← two_smul ℝ gammaForm, smul_smul,
    show (1 / 2 : ℝ) * evalGamma e * 2 = evalGamma e by ring]

/-- Fubini cancellation `I(I(e)) = 0` for smooth `2`-forms `e`. -/
theorem homotopyI1_homotopyI2 (e : SquareForm2) : homotopyI1 (homotopyI2 e) = 0 := by
  ext ⟨x, y⟩
  simp only [form0Val_homotopyI1, form1CoeffX_homotopyI2, form1CoeffY_homotopyI2,
    intervalIntegral.integral_same, mul_zero, intervalIntegral.integral_zero, zero_add, add_zero,
    intervalIntegral.integral_const_mul, form0Val_zero]
  rw [continuous_intervalIntegral_swap (g := fun q : ℝ × ℝ ↦ form2Coeff e (q.2, q.1))
    ((contDiff_form2Coeff e).continuous.comp (continuous_snd.prodMk continuous_fst)) 0 y 0 x]
  ring

/-- Homotopy square-zero condition `h(h(e)) = 0`. -/
theorem squareHomotopy1_squareHomotopy2 (e : SquareForm2) :
    squareHomotopy1 (squareHomotopy2 e) = 0 := by
  rw [squareHomotopy1_eq]
  have hzero : ∑ i : Fin 4, evalBeta i (squareHomotopy2 e) • homotopyI1 (betaForm i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hb : evalBeta i (squareHomotopy2 e) = 0 := by
      rw [squareHomotopy2_eq, map_sub, map_smul, map_add]
      obtain ⟨h0, h1, h2, h3⟩ := evalBeta_homotopyI2 e
      fin_cases i <;> simp [h0, h1, h2, h3]
    rw [hb, zero_smul]
  rw [hzero, sub_zero, squareHomotopy2_eq, map_sub, map_smul, homotopyI1_homotopyI2,
    homotopyI1_betaForm_1_add_2, smul_zero, sub_zero]

/-- Assembled `TauCeti.LinearSpecialContraction` between `(SquareForms, squareD)` and
`(SquareCochains, squareCochainD)`. -/
def squareContraction : TauCeti.LinearSpecialContraction squareD squareCochainD where
  incl := inclZ
  proj := projZ
  homotopy := squareHomotopy
  dM_comp_incl := squareD_comp_inclZ
  proj_comp_dM := projZ_comp_squareD
  proj_comp_incl := projZ_comp_inclZ
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun ⟨g, f, e⟩ ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      squareD_apply, squareHomotopy_apply, inclZ_apply, projZ_apply, Prod.mk_add_mk,
      Prod.mk_sub_mk, add_zero, zero_add, squareHomotopy1_d0,
      d0_squareHomotopy1_add_squareHomotopy2_d1, d1_squareHomotopy2]
  homotopy_comp_incl := LinearMap.ext fun ⟨φ, ψ, ω⟩ ↦ by
    refine Prod.ext ?_ (Prod.ext ?_ (by simp))
    · rw [LinearMap.comp_apply, inclZ_apply, squareHomotopy_apply, LinearMap.zero_apply]
      dsimp only [Prod.fst_zero]
      rw [squareHomotopy1_eq]
      have hs (i : Fin 4) : evalBeta i (∑ j : Fin 4, ψ j • betaForm j) = ψ i := by
        simp only [_root_.map_sum, map_smul, smul_eq_mul, evalBeta_betaForm, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hs]
      rw [← sub_self (homotopyI1 (∑ j : Fin 4, ψ j • betaForm j)), _root_.map_sum]
      simp_rw [map_smul]
    · simp [squareHomotopy2_eq, homotopyI2_gammaForm]
  proj_comp_homotopy := LinearMap.ext fun ⟨g, f, e⟩ ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (by simp))
    · simp only [LinearMap.comp_apply, projZ_apply, squareHomotopy_apply, LinearMap.zero_apply,
        Prod.fst_zero, Pi.zero_apply]
      let f' : SquareForm1 := f - ∑ k : Fin 4, evalBeta k f • betaForm k
      have hf' (k : Fin 4) : evalBeta k f' = 0 := by
        simp only [f', map_sub, _root_.map_sum, map_smul, smul_eq_mul, evalBeta_betaForm, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
      change evalAlpha i (homotopyI1 f') = 0
      fin_cases i
      · change evalAlpha 0 (homotopyI1 f') = 0; simp [evalAlpha_apply]
      · change evalAlpha 1 (homotopyI1 f') = 0
        have h0 := hf' 0; rw [evalBeta_zero] at h0; simp [evalAlpha_apply, h0]
      · change evalAlpha 2 (homotopyI1 f') = 0
        have h0 := hf' 0; have h1 := hf' 1; have h2 := hf' 2; have h3 := hf' 3
        rw [evalBeta_zero] at h0; rw [evalBeta_one] at h1
        rw [evalBeta_two] at h2; rw [evalBeta_three] at h3
        simp only [evalAlpha_apply, squareVertex_two, form0Val_homotopyI1]
        linarith
      · change evalAlpha 3 (homotopyI1 f') = 0
        have h3 := hf' 3; rw [evalBeta_three] at h3
        simp only [evalAlpha_apply, squareVertex_three, form0Val_homotopyI1,
          intervalIntegral.integral_same, zero_add, add_zero]
        linarith
    · simp only [LinearMap.comp_apply, projZ_apply, squareHomotopy_apply, LinearMap.zero_apply,
        Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]
      rw [squareHomotopy2_eq, map_sub, map_smul, map_add]
      obtain ⟨h0, h1, h2, h3⟩ := evalBeta_homotopyI2 e
      fin_cases i <;> simp [h0, h1, h2, h3]
  homotopy_comp_homotopy := LinearMap.ext fun ⟨g, f, e⟩ ↦
    Prod.ext (by simpa using squareHomotopy1_squareHomotopy2 e) (Prod.ext (by simp) (by simp))

end Contraction

end Papers.arxiv_2406_17922.Square

end
