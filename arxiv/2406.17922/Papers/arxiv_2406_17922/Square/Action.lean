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

public import Papers.arxiv_2406_17922.Square.Whitney

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Induced $L_\infty$ Action Components on the Square and Cubic Witness

Formalizes the induced $L_\infty$-module action components for Section 5 ("Square") of
Losev, Sheptunov, and Geng (`arXiv:2406.17922`,
`L-infinity_action.tex`, Eqs. (112)–(122)), including both
polarized bilinear $(V, W)$ formulas (capturing the Grassmann-odd coordinates $c^a \in L[1]$ in
$v_c = \sum_a c^a v_a$) and single-field specializations for
$\langle \alpha^i, \mathcal{L}_V h \mathcal{L}_W \beta_j \rangle$ (Eq. (119)),
$\xi(V, W) := \mathcal{L}_V h \mathcal{L}_W \gamma$ (Eq. (120)), the cubic term (Eq. (121)),
the full induced action (Eq. (122)), and a nonzero cubic witness. The full
`DifferentialGraded.IsLInfinityModule` homotopy-transfer hierarchy and alternating $3$-ary witness
live in `Papers.arxiv_2406_17922.Square.Transfer`.

## Main declarations

* Differential and first-order pairings (Eqs. (113), (115)–(118)):
  `Papers.arxiv_2406_17922.Square.evalBeta_d0_alphaForm`, `evalGamma_d1_betaForm`,
  `evalAlpha_lieDeriv0_alphaForm`, `evalBeta_lieDeriv1_betaForm`, `evalGamma_lieDeriv2_gammaForm`.
* Polarized and diagonal repaired quadratic pairing (Eq. (119)):
  `Papers.arxiv_2406_17922.Square.lieDeriv0_homotopyI1_interior2_gammaForm_two`,
  `lieDeriv0_homotopyI1_interior2_gammaForm_antisymm`,
  `lieDeriv0_homotopyI1_interior2_gammaForm`,
  `evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two`,
  `evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_explicit`.
* Polarized and diagonal repaired $\xi$ formula and cubic pairing (Eqs. (120)–(121)):
  `Papers.arxiv_2406_17922.Square.xiPotentialTwo`, `xiFormTwo`, `xiFormTwo_eq`,
  `xiPotential`, `xiForm`, `xiForm_eq`, `evalAlpha_cubic_gammaForm`.
* Induced BV action and degree truncation (Eq. (122)):
  `Papers.arxiv_2406_17922.Square.pairCochains`, `bvSignedPair`,
  `cubic_and_higher_degree_bound`, `inducedActionMatter`, `inducedActionMatter_eq`.
* Nonzero cubic witness: `Papers.arxiv_2406_17922.Square.cubicWitnessField`,
  `cubicWitness_evalAlpha_one`, `cubicWitness_evalAlpha_two`, `cubicWitness_evalAlpha_three`,
  `cubicWitness_inducedActionMatter`.

## Source correspondence

* `L-infinity_action.tex`, `\section{Square}`, Eqs. (112)–(122).

## Formalization Notes

* **Eq. (119)**: In `L-infinity_action.tex`, evaluating $\mathcal{L}_{v_c} I(\nu_c^x\, dy -
  \nu_c^y\, dx)$ swaps components/signs and limits (and omits the Grassmann-odd diagonal term
  $-(\nu_V^x \nu_W^y - \nu_W^x \nu_V^y)$ upon antisymmetrizing $(V, W) - (W, V)$); the exact
  polarized and single-field identities are proved in
  `lieDeriv0_homotopyI1_interior2_gammaForm_two`,
  `lieDeriv0_homotopyI1_interior2_gammaForm_antisymm`,
  `lieDeriv0_homotopyI1_interior2_gammaForm`,
  `evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two`, and
  `evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_explicit`.
* **Eq. (120)**: In `L-infinity_action.tex`, the middle term $\mathrm{div}(v_c)(\nu_c^x\, dy -
  \nu_c^y\, dx)$ inside $\frac{1}{2}(\cdots)$ omits a factor of $2$; the exact coefficient inside
  $\frac{1}{2}(\cdots)$ is $2$ (overall coefficient $1$), proved in polarized form in
  `xiFormTwo_eq` and specialized in `xiForm_eq`.
* **Eq. (121)**: Reuses the outer free index $i$ as the inner summation index; disambiguated as $k$
  in `evalAlpha_cubic_gammaForm`.
-/

@[expose] public section

noncomputable section

open ContinuousAlternatingMap Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2406_17922.Square

/-! ### 4. Induced action components (Eqs. (112)–(122)) and cubic witness -/

section InducedAction

/-- Eq. (113): `⟨β^i, d α_j⟩ = δ_{j - 1}^i - δ_j^i`. -/
theorem evalBeta_d0_alphaForm (i j : Fin 4) :
    evalBeta i (d0 (alphaForm j)) =
      (if i = j - 1 then (1 : ℝ) else 0) - (if i = j then 1 else 0) := by
  rw [d0_alphaForm, map_sub, evalBeta_betaForm, evalBeta_betaForm]

/-- Eq. (115): `⟨γ^*, d β_j⟩ = 1`. -/
theorem evalGamma_d1_betaForm (j : Fin 4) : evalGamma (d1 (betaForm j)) = 1 := by
  rw [d1_betaForm, evalGamma_gammaForm]

/-- Eq. (116): `⟨α^i, L_V α_j⟩ = ν_x(α^i)(β_{j-1}^x - β_j^x)(α^i) +`
`ν_y(α^i)(β_{j-1}^y - β_j^y)(α^i)`. -/
theorem evalAlpha_lieDeriv0_alphaForm (V : SquareVectorField) (i j : Fin 4) :
    evalAlpha i (lieDeriv0 V (alphaForm j)) =
      vecX V (squareVertex i) * form1CoeffX (betaForm (j - 1) - betaForm j) (squareVertex i) +
        vecY V (squareVertex i) * form1CoeffY (betaForm (j - 1) - betaForm j) (squareVertex i) := by
  rw [evalAlpha_apply, lieDeriv0_eq_interior1_d0, form0Val_interior1, d0_alphaForm]

/-- Eq. (117): `⟨β^i, L_V β_j⟩ = ν_{i+1} β_j^{i+1} - ν_i β_j^i + ∫_{β^i} (ν_x dy - ν_y dx)`. -/
theorem evalBeta_lieDeriv1_betaForm (V : SquareVectorField) (i j : Fin 4) :
    evalBeta i (lieDeriv1 V (betaForm j)) =
      form0Val (interior1 V (betaForm j)) (squareVertex (i + 1)) -
        form0Val (interior1 V (betaForm j)) (squareVertex i) +
        evalBeta i (interior2 V gammaForm) := by
  rw [lieDeriv1_eq_cartan, d1_betaForm, map_add, evalBeta_d0]
  simp only [evalAlpha_apply]
  ring

/-- Eq. (118): `⟨γ^*, L_V γ⟩ = ∫_0^1 ∫_0^1 div(V) dy dx`. -/
theorem evalGamma_lieDeriv2_gammaForm (V : SquareVectorField) :
    evalGamma (lieDeriv2 V gammaForm) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, divVec V (x, y) := by
  rw [evalGamma_apply]
  refine intervalIntegral.integral_congr fun x _ ↦
    intervalIntegral.integral_congr fun y _ ↦ ?_
  exact form2Coeff_lieDeriv2_gammaForm V (x, y)

/-- Polarized bilinear formula for `L_V I(ι_W γ) = L_V I(ν_W^x dy - ν_W^y dx)` on two planar
vector fields `V, W`, retaining the diagonal term `-(ν_V^x ν_W^y - ν_V^y ν_W^x)` that cancels for
a single commuting field `V = W` but survives antisymmetrization for Grassmann-odd `v_c`. -/
theorem lieDeriv0_homotopyI1_interior2_gammaForm_two (V W : SquareVectorField) (x y : ℝ) :
    form0Val (lieDeriv0 V (homotopyI1 (interior2 W gammaForm))) (x, y) =
      (1 / 2 : ℝ) *
        (vecX V (x, y) * (-vecY W (x, 0) - vecY W (x, y) +
            ∫ t in (0 : ℝ)..y, fderiv ℝ (vecX W) (x, t) (1, 0)) +
          vecY V (x, y) * (vecX W (x, y) + vecX W (0, y) -
            ∫ t in (0 : ℝ)..x, fderiv ℝ (vecY W) (t, y) (0, 1))) := by
  rw [form0Val_lieDeriv0, fderiv_homotopyI1_one_zero, fderiv_homotopyI1_zero_one]
  have hx : form1CoeffX (interior2 W gammaForm) = -(vecY W) :=
    funext fun q ↦ by simp
  have hy : form1CoeffY (interior2 W gammaForm) = vecX W :=
    funext fun q ↦ by simp
  rw [hx, hy]
  simp only [Pi.neg_apply]
  have hneg : (∫ t in (0 : ℝ)..x, fderiv ℝ (-vecY W) (t, y) (0, 1)) =
      -∫ t in (0 : ℝ)..x, fderiv ℝ (vecY W) (t, y) (0, 1) := by
    simp_rw [fderiv_neg, _root_.neg_apply, intervalIntegral.integral_neg]
  rw [hneg]
  ring

/-- Antisymmetrized `(V, W) - (W, V)` form of `L_V I(ι_W γ)`, displaying the nonvanishing
Grassmann-odd diagonal contribution `-(ν_V^x(x,y) ν_W^y(x,y) - ν_W^x(x,y) ν_V^y(x,y))`. -/
theorem lieDeriv0_homotopyI1_interior2_gammaForm_antisymm (V W : SquareVectorField) (x y : ℝ) :
    form0Val (lieDeriv0 V (homotopyI1 (interior2 W gammaForm))) (x, y) -
        form0Val (lieDeriv0 W (homotopyI1 (interior2 V gammaForm))) (x, y) =
      -(vecX V (x, y) * vecY W (x, y) - vecX W (x, y) * vecY V (x, y)) +
      (1 / 2 : ℝ) *
        ((vecX V (x, y) * (-vecY W (x, 0) +
              ∫ t in (0 : ℝ)..y, fderiv ℝ (vecX W) (x, t) (1, 0)) +
            vecY V (x, y) * (vecX W (0, y) -
              ∫ t in (0 : ℝ)..x, fderiv ℝ (vecY W) (t, y) (0, 1))) -
          (vecX W (x, y) * (-vecY V (x, 0) +
              ∫ t in (0 : ℝ)..y, fderiv ℝ (vecX V) (x, t) (1, 0)) +
            vecY W (x, y) * (vecX V (0, y) -
              ∫ t in (0 : ℝ)..x, fderiv ℝ (vecY V) (t, y) (0, 1)))) := by
  rw [lieDeriv0_homotopyI1_interior2_gammaForm_two V W x y,
    lieDeriv0_homotopyI1_interior2_gammaForm_two W V x y]
  ring

/-- Repaired Eq. (119) middle identity: exact formula for
`L_V I(ι_V γ) = L_V I(ν_x dy - ν_y dx)`. -/
theorem lieDeriv0_homotopyI1_interior2_gammaForm (V : SquareVectorField) (x y : ℝ) :
    form0Val (lieDeriv0 V (homotopyI1 (interior2 V gammaForm))) (x, y) =
      (1 / 2 : ℝ) *
        (vecX V (x, y) * (-vecY V (x, 0) +
            ∫ t in (0 : ℝ)..y, fderiv ℝ (vecX V) (x, t) (1, 0)) +
          vecY V (x, y) * (vecX V (0, y) -
            ∫ t in (0 : ℝ)..x, fderiv ℝ (vecY V) (t, y) (0, 1))) := by
  rw [lieDeriv0_homotopyI1_interior2_gammaForm_two V V x y]
  ring

/-- Polarized bilinear formula for `⟨α^i, L_V h L_W β_j⟩`, whose antisymmetrization in `(V, W)`
gives the `2`-ary transferred bracket pairing on edge cochains. -/
theorem evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two
    (V W : SquareVectorField) (i j : Fin 4) :
    evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 W (betaForm j)))) =
      evalAlpha i (lieDeriv0 V (interior1 W (betaForm j) -
        ∑ m : Fin 4, evalAlpha m (interior1 W (betaForm j)) • alphaForm m)) +
      (1 / 2 : ℝ) *
        (vecX V (squareVertex i) * (-vecY W ((squareVertex i).1, 0) -
            vecY W (squareVertex i) +
            ∫ t in (0 : ℝ)..(squareVertex i).2,
              fderiv ℝ (vecX W) ((squareVertex i).1, t) (1, 0)) +
          vecY V (squareVertex i) * (vecX W (squareVertex i) +
            vecX W (0, (squareVertex i).2) -
            ∫ t in (0 : ℝ)..(squareVertex i).1,
              fderiv ℝ (vecY W) (t, (squareVertex i).2) (0, 1))) -
      ∑ k : Fin 4, evalBeta k (interior2 W gammaForm) *
        evalAlpha i (lieDeriv0 V (homotopyI1 (betaForm k))) := by
  rw [lieDeriv1_eq_cartan, d1_betaForm, map_add, squareHomotopy1_d0, map_add,
    squareHomotopy1_eq, map_sub, _root_.map_sum, map_add, map_sub, _root_.map_sum]
  simp_rw [map_smul, smul_eq_mul]
  rw [evalAlpha_apply, lieDeriv0_homotopyI1_interior2_gammaForm_two]
  ring

/-- Repaired Eq. (119): exact formula for `⟨α^i, L_V h L_V β_j⟩`. -/
theorem evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_explicit
    (V : SquareVectorField) (i j : Fin 4) :
    evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 V (betaForm j)))) =
      evalAlpha i (lieDeriv0 V (interior1 V (betaForm j) -
        ∑ m : Fin 4, evalAlpha m (interior1 V (betaForm j)) • alphaForm m)) +
      (1 / 2 : ℝ) *
        (vecX V (squareVertex i) * (-vecY V ((squareVertex i).1, 0) +
            ∫ t in (0 : ℝ)..(squareVertex i).2,
              fderiv ℝ (vecX V) ((squareVertex i).1, t) (1, 0)) +
          vecY V (squareVertex i) * (vecX V (0, (squareVertex i).2) -
            ∫ t in (0 : ℝ)..(squareVertex i).1,
              fderiv ℝ (vecY V) (t, (squareVertex i).2) (0, 1))) -
      ∑ k : Fin 4, evalBeta k (interior2 V gammaForm) *
        evalAlpha i (lieDeriv0 V (homotopyI1 (betaForm k))) := by
  rw [evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two V V i j]
  ring

/-- Polarized scalar `0`-form potential entering `L_V h L_W γ` for two planar vector fields
`V, W`. -/
def xiPotentialTwo (V W : SquareVectorField) : SquareForm0 :=
  mkForm0 (fun p : ℝ × ℝ ↦
    vecY V p * (vecX W p - vecX W (0, p.2) +
      ∫ t in (0 : ℝ)..p.1, fderiv ℝ (vecY W) (t, p.2) (0, 1)) -
    vecX V p * (vecY W p - vecY W (p.1, 0) +
      ∫ t in (0 : ℝ)..p.2, fderiv ℝ (vecX W) (p.1, t) (1, 0))) (by
    have hxV := contDiff_vecX V
    have hyV := contDiff_vecY V
    have hxW := contDiff_vecX W
    have hyW := contDiff_vecY W
    have hx0 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ vecX W (0, p.2)) :=
      hxW.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd)
    have hy0 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ vecY W (p.1, 0)) :=
      hyW.comp (contDiff_fst.prodMk (contDiff_const (c := (0 : ℝ))))
    have hix : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        ∫ t in (0 : ℝ)..p.1, fderiv ℝ (vecY W) (t, p.2) (0, 1)) :=
      contDiff_omega_intervalIntegral_left
        ((hyW.fderiv_right (m := ⊤) le_rfl).clm_apply contDiff_const)
    have hiy : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        ∫ t in (0 : ℝ)..p.2, fderiv ℝ (vecX W) (p.1, t) (1, 0)) :=
      contDiff_omega_intervalIntegral_right
        ((hxW.fderiv_right (m := ⊤) le_rfl).clm_apply contDiff_const)
    exact (hyV.mul ((hxW.sub hx0).add hix)).sub (hxV.mul ((hyW.sub hy0).add hiy)))

@[simp] theorem form0Val_xiPotentialTwo (V W : SquareVectorField) (p : ℝ × ℝ) :
    form0Val (xiPotentialTwo V W) p =
      vecY V p * (vecX W p - vecX W (0, p.2) +
        ∫ t in (0 : ℝ)..p.1, fderiv ℝ (vecY W) (t, p.2) (0, 1)) -
      vecX V p * (vecY W p - vecY W (p.1, 0) +
        ∫ t in (0 : ℝ)..p.2, fderiv ℝ (vecX W) (p.1, t) (1, 0)) := by
  simp [xiPotentialTwo]

/-- Scalar `0`-form potential entering Eq. (120) (`ξ := L_V h L_V γ`). -/
def xiPotential (V : SquareVectorField) : SquareForm0 := xiPotentialTwo V V

theorem xiPotential_eq_xiPotentialTwo (V : SquareVectorField) :
    xiPotential V = xiPotentialTwo V V := rfl

@[simp] theorem form0Val_xiPotential (V : SquareVectorField) (p : ℝ × ℝ) :
    form0Val (xiPotential V) p =
      vecY V p * (vecX V p - vecX V (0, p.2) +
        ∫ t in (0 : ℝ)..p.1, fderiv ℝ (vecY V) (t, p.2) (0, 1)) -
      vecX V p * (vecY V p - vecY V (p.1, 0) +
        ∫ t in (0 : ℝ)..p.2, fderiv ℝ (vecX V) (p.1, t) (1, 0)) :=
  form0Val_xiPotentialTwo V V p

/-- Polarized intermediate `1`-form `ξ(V, W) := L_V h L_W γ` on two planar vector fields. -/
def xiFormTwo (V W : SquareVectorField) : SquareForm1 :=
  lieDeriv1 V (squareHomotopy2 (lieDeriv2 W gammaForm))

theorem xiFormTwo_def (V W : SquareVectorField) :
    xiFormTwo V W = lieDeriv1 V (squareHomotopy2 (lieDeriv2 W gammaForm)) := rfl

/-- The intermediate `1`-form `ξ := L_V h L_V γ` of Eq. (120). -/
def xiForm (V : SquareVectorField) : SquareForm1 := xiFormTwo V V

theorem xiForm_eq_xiFormTwo (V : SquareVectorField) : xiForm V = xiFormTwo V V := rfl

theorem xiForm_def (V : SquareVectorField) :
    xiForm V = lieDeriv1 V (squareHomotopy2 (lieDeriv2 V gammaForm)) := rfl

/-- Polarized bilinear formula for `ξ(V, W) := L_V h L_W γ`, retaining the Grassmann-odd
diagonal terms in `xiPotentialTwo V W` and restoring the factor `2` on
`div(W) (ν_V^x dy - ν_V^y dx)` inside `½ (⋯)`. -/
theorem xiFormTwo_eq (V W : SquareVectorField) :
    xiFormTwo V W = (1 / 2 : ℝ) •
      (d0 (xiPotentialTwo V W) +
        (2 : ℝ) • funSmul1 (divVec W) (contDiff_divVec W) (interior2 V gammaForm) -
        evalGamma (lieDeriv2 W gammaForm) •
          (d0 (interior1 V (betaForm 1 + betaForm 2)) + (2 : ℝ) • interior2 V gammaForm)) := by
  have h1 : interior2 V (d1 (homotopyI2 (lieDeriv2 W gammaForm))) =
      funSmul1 (divVec W) (contDiff_divVec W) (interior2 V gammaForm) := by
    rw [d1_homotopyI2]
    ext ⟨x, y⟩ <;> simp [form2Coeff_lieDeriv2_gammaForm] <;> ring
  have h2 : interior1 V (homotopyI2 (lieDeriv2 W gammaForm)) =
      (1 / 2 : ℝ) • xiPotentialTwo V W := by
    ext ⟨x, y⟩
    simp only [form0Val_interior1, form1CoeffX_homotopyI2, form1CoeffY_homotopyI2,
      form2Coeff_lieDeriv2_gammaForm, form0Val_smul, form0Val_xiPotentialTwo]
    have hx_int : (∫ t in (0 : ℝ)..y, divVec W (x, t)) =
        (∫ t in (0 : ℝ)..y, fderiv ℝ (vecX W) (x, t) (1, 0)) + (vecY W (x, y) - vecY W (x, 0)) := by
      simp_rw [divVec_def]
      have hix1 : IntervalIntegrable (fun t ↦ fderiv ℝ (vecX W) (x, t) (1, 0)) volume 0 y :=
        (((contDiff_vecX W).continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id) |>.clm_apply
            continuous_const).intervalIntegrable _ _
      have hix2 : IntervalIntegrable (fun t ↦ fderiv ℝ (vecY W) (x, t) (0, 1)) volume 0 y :=
        (((contDiff_vecY W).continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id) |>.clm_apply
            continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hix1 hix2, integral_fderiv_right (contDiff_vecY W) x 0 y]
    have hy_int : (∫ t in (0 : ℝ)..x, divVec W (t, y)) =
        (vecX W (x, y) - vecX W (0, y)) + ∫ t in (0 : ℝ)..x, fderiv ℝ (vecY W) (t, y) (0, 1) := by
      simp_rw [divVec_def]
      have hiy1 : IntervalIntegrable (fun t ↦ fderiv ℝ (vecX W) (t, y) (1, 0)) volume 0 x :=
        (((contDiff_vecX W).continuous_fderiv (by simp)).comp
          (continuous_id.prodMk continuous_const) |>.clm_apply
            continuous_const).intervalIntegrable _ _
      have hiy2 : IntervalIntegrable (fun t ↦ fderiv ℝ (vecY W) (t, y) (0, 1)) volume 0 x :=
        (((contDiff_vecY W).continuous_fderiv (by simp)).comp
          (continuous_id.prodMk continuous_const) |>.clm_apply
            continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hiy1 hiy2, integral_fderiv_left (contDiff_vecX W) 0 x y]
    rw [hx_int, hy_int]
    ring
  have h3 : lieDeriv1 V (betaForm 1 + betaForm 2) =
      d0 (interior1 V (betaForm 1 + betaForm 2)) + (2 : ℝ) • interior2 V gammaForm := by
    rw [lieDeriv1_eq_cartan, map_add, d1_betaForm, d1_betaForm, ← two_smul ℝ gammaForm, map_smul]
    abel
  rw [xiFormTwo, squareHomotopy2_eq, map_sub, map_smul, lieDeriv1_eq_cartan, h1, h2, map_smul, h3]
  ext ⟨x, y⟩ <;> simp <;> ring

/-- Repaired Eq. (120): exact formula for `ξ := L_V h L_V γ`, restoring the factor `2` on
`div(V) (ν_x dy - ν_y dx)` inside `½ (⋯)`. -/
theorem xiForm_eq (V : SquareVectorField) :
    xiForm V = (1 / 2 : ℝ) •
      (d0 (xiPotential V) +
        (2 : ℝ) • funSmul1 (divVec V) (contDiff_divVec V) (interior2 V gammaForm) -
        evalGamma (lieDeriv2 V gammaForm) •
          (d0 (interior1 V (betaForm 1 + betaForm 2)) + (2 : ℝ) • interior2 V gammaForm)) :=
  xiFormTwo_eq V V

/-- Eq. (121) (with disambiguated inner summation index `k`):
`⟨α^i, L_V h L_V h L_V γ⟩ = ⟨α^i, L_V (I(ξ) - ∑_k ⟨β^k, ξ⟩ I(β_k))⟩`. -/
theorem evalAlpha_cubic_gammaForm (V : SquareVectorField) (i : Fin 4) :
    evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 V
        (squareHomotopy2 (lieDeriv2 V gammaForm))))) =
      evalAlpha i (lieDeriv0 V (homotopyI1 (xiForm V) -
        ∑ k : Fin 4, evalBeta k (xiForm V) • homotopyI1 (betaForm k))) := by
  rw [← xiForm_def, squareHomotopy1_eq]

/-- Standard pairing `⟨c^*, η⟩` between cellular dual cochains and smooth square forms. -/
def pairCochains (c_star : SquareCochains) (η : SquareForms) : ℝ :=
  (∑ i : Fin 4, c_star.1 i * evalAlpha i η.1) +
    (∑ i : Fin 4, c_star.2.1 i * evalBeta i η.2.1) +
    c_star.2.2 * evalGamma η.2.2

/-- BV-parity signed pairing `(-1)^{|φ^*|} ⟨φ^*, ·⟩`: degree-`0` antifields `φ_i^*` and
degree-`2` antifield `ω^*` carry negative sign, degree-`1` antifields `ψ_i^*` positive sign,
as in Eq. (122). -/
def bvSignedPair (c_star : SquareCochains) (η : SquareForms) : ℝ :=
  -(∑ i : Fin 4, c_star.1 i * evalAlpha i η.1) +
    (∑ i : Fin 4, c_star.2.1 i * evalBeta i η.2.1) -
    c_star.2.2 * evalGamma η.2.2

/-- Homotopy-transfer degree bound: every term with three or more `h` factors vanishes identically
on `SquareForms` because `h` lowers form degree by `1`. -/
theorem cubic_and_higher_degree_bound (V : SquareVectorField) :
    squareHomotopy ∘ₗ lieDerivSquare V ∘ₗ squareHomotopy ∘ₗ lieDerivSquare V ∘ₗ squareHomotopy =
      0 :=
  LinearMap.ext fun ⟨_, _, _⟩ ↦ Prod.ext (by simp) (Prod.ext (by simp) (by simp))

/-- Matter part of the induced BV action on the square (Eq. (122)), truncated automatically at
cubic order by `cubic_and_higher_degree_bound`. -/
def inducedActionMatter (V : SquareVectorField) (c_star c : SquareCochains) : ℝ :=
  pairCochains c_star (squareD (inclZ c)) +
    bvSignedPair c_star (lieDerivSquare V (inclZ c)) +
    pairCochains c_star (lieDerivSquare V (squareHomotopy (lieDerivSquare V (inclZ c)))) +
    pairCochains c_star (lieDerivSquare V
      (squareHomotopy (lieDerivSquare V (squareHomotopy (lieDerivSquare V (inclZ c))))))

/-- Explicit expansion of the induced BV action `inducedActionMatter` matching Eq. (122). -/
theorem inducedActionMatter_eq (V : SquareVectorField) (c_star c : SquareCochains) :
    inducedActionMatter V c_star c =
      (∑ i : Fin 4, ∑ j : Fin 4, c_star.2.1 i * evalBeta i (d0 (alphaForm j)) * c.1 j) +
      (∑ j : Fin 4, c_star.2.2 * evalGamma (d1 (betaForm j)) * c.2.1 j) -
      (∑ i : Fin 4, ∑ j : Fin 4, c_star.1 i * evalAlpha i (lieDeriv0 V (alphaForm j)) * c.1 j) +
      (∑ i : Fin 4, ∑ j : Fin 4, c_star.2.1 i * evalBeta i (lieDeriv1 V (betaForm j)) * c.2.1 j) -
      c_star.2.2 * evalGamma (lieDeriv2 V gammaForm) * c.2.2 +
      (∑ i : Fin 4, ∑ j : Fin 4,
        c_star.1 i * evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 V (betaForm j)))) *
          c.2.1 j) +
      (∑ i : Fin 4,
        c_star.2.1 i * evalBeta i (lieDeriv1 V (squareHomotopy2 (lieDeriv2 V gammaForm))) *
          c.2.2) +
      (∑ i : Fin 4,
        c_star.1 i *
          evalAlpha i (lieDeriv0 V (squareHomotopy1
            (lieDeriv1 V (squareHomotopy2 (lieDeriv2 V gammaForm))))) *
          c.2.2) := by
  simp only [inducedActionMatter, pairCochains, bvSignedPair, inclZ_apply, squareD_apply,
    lieDerivSquare_apply, squareHomotopy_apply, _root_.map_sum, _root_.map_zero, map_smul,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, Finset.mul_sum]
  have hr1 : (∑ i : Fin 4, ∑ j : Fin 4, c_star.2.1 i * (c.1 j * evalBeta i (d0 (alphaForm j)))) =
      ∑ i : Fin 4, ∑ j : Fin 4, c_star.2.1 i * evalBeta i (d0 (alphaForm j)) * c.1 j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hr2 : (∑ j : Fin 4, c_star.2.2 * (c.2.1 j * evalGamma (d1 (betaForm j)))) =
      ∑ j : Fin 4, c_star.2.2 * evalGamma (d1 (betaForm j)) * c.2.1 j := by
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hr3 : (∑ i : Fin 4, ∑ j : Fin 4,
        c_star.1 i * (c.1 j * evalAlpha i (lieDeriv0 V (alphaForm j)))) =
      ∑ i : Fin 4, ∑ j : Fin 4, c_star.1 i * evalAlpha i (lieDeriv0 V (alphaForm j)) * c.1 j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hr4 : (∑ i : Fin 4, ∑ j : Fin 4,
        c_star.2.1 i * (c.2.1 j * evalBeta i (lieDeriv1 V (betaForm j)))) =
      ∑ i : Fin 4, ∑ j : Fin 4, c_star.2.1 i * evalBeta i (lieDeriv1 V (betaForm j)) * c.2.1 j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hr6 : (∑ i : Fin 4, ∑ j : Fin 4,
        c_star.1 i * (c.2.1 j *
          evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 V (betaForm j)))))) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        c_star.1 i * evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 V (betaForm j)))) *
          c.2.1 j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hr7 : (∑ i : Fin 4,
        c_star.2.1 i * (c.2.2 *
          evalBeta i (lieDeriv1 V (squareHomotopy2 (lieDeriv2 V gammaForm))))) =
      ∑ i : Fin 4,
        c_star.2.1 i * evalBeta i (lieDeriv1 V (squareHomotopy2 (lieDeriv2 V gammaForm))) *
          c.2.2 := by
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hr8 : (∑ i : Fin 4,
        c_star.1 i * (c.2.2 *
          evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 V (squareHomotopy2
            (lieDeriv2 V gammaForm))))))) =
      ∑ i : Fin 4,
        c_star.1 i * evalAlpha i (lieDeriv0 V (squareHomotopy1 (lieDeriv1 V (squareHomotopy2
          (lieDeriv2 V gammaForm))))) * c.2.2 := by
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hr1, hr2, hr3, hr4, hr6, hr7, hr8]
  ring

/-- Polynomial planar vector field `v_c = (x^2 + y) ∂_x + x ∂_y` witnessing a nonzero cubic
induced action term `⟨α^i, L_V h L_V h L_V γ⟩`. -/
def cubicWitnessField : SquareVectorField :=
  monomialVecX 2 0 + monomialVecX 0 1 + monomialVecY 1 0

private lemma vecX_cubicWitness (p : ℝ × ℝ) :
    vecX cubicWitnessField p = p.1 ^ 2 + p.2 := by
  simp [cubicWitnessField]

private lemma vecY_cubicWitness (p : ℝ × ℝ) :
    vecY cubicWitnessField p = p.1 := by
  simp [cubicWitnessField]

private lemma integral_pow_zero (k : ℕ) (a : ℝ) :
    ∫ t in (0 : ℝ)..a, t ^ k = a ^ (k + 1) / ((k : ℝ) + 1) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ (k + 1) / ((k : ℝ) + 1))
    (fun t _ ↦ ((hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1)).congr_deriv (by
      push_cast; field_simp))
    ((continuous_pow k).intervalIntegrable 0 a)
  simpa using h

private lemma integral_two_mul (a : ℝ) : ∫ t in (0 : ℝ)..a, 2 * t = a ^ 2 := by
  rw [intervalIntegral.integral_const_mul,
    show (∫ x in (0 : ℝ)..a, x) = ∫ x in (0 : ℝ)..a, x ^ 1 from by simp, integral_pow_zero 1]
  simp only [Nat.cast_one]
  ring

private lemma divVec_cubicWitness (p : ℝ × ℝ) : divVec cubicWitnessField p = 2 * p.1 := by
  let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2)
      ((2 * p.1) • fstCLM + sndCLM) p := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2 |>.add hasFDerivAt_snd
    convert h using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [fstCLM, sndCLM]
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fstCLM p := hasFDerivAt_fst
  rw [divVec_def, show vecX cubicWitnessField = fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 from
      funext vecX_cubicWitness,
    show vecY cubicWitnessField = fun q : ℝ × ℝ ↦ q.1 from funext vecY_cubicWitness,
    hx.fderiv, hy.fderiv]
  simp [fstCLM, sndCLM]

private lemma cubicWitness_evalGamma_lieDeriv2 :
    evalGamma (lieDeriv2 cubicWitnessField gammaForm) = 1 := by
  rw [evalGamma_apply]
  simp_rw [form2Coeff_lieDeriv2_gammaForm, divVec_cubicWitness, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, one_mul, integral_two_mul]
  norm_num

private lemma cubicWitness_homotopy2_lieDeriv2_gamma (p : ℝ × ℝ) :
    form1CoeffX (squareHomotopy2 (lieDeriv2 cubicWitnessField gammaForm)) p =
      -(p.1 * p.2) + (1 / 2 : ℝ) * p.2 ∧
    form1CoeffY (squareHomotopy2 (lieDeriv2 cubicWitnessField gammaForm)) p =
      (1 / 2 : ℝ) * p.1 ^ 2 - (1 / 2 : ℝ) * p.1 := by
  rw [squareHomotopy2_eq, cubicWitness_evalGamma_lieDeriv2]
  simp only [form1CoeffX_sub, form1CoeffY_sub, form1CoeffX_smul, form1CoeffY_smul, form1CoeffX_add,
    form1CoeffY_add, form1CoeffX_homotopyI2, form1CoeffY_homotopyI2,
    form2Coeff_lieDeriv2_gammaForm, divVec_cubicWitness, form1CoeffX_betaForm_one,
    form1CoeffY_betaForm_one, form1CoeffX_betaForm_two, form1CoeffY_betaForm_two,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_two_mul]
  constructor <;> ring

private lemma cubicWitness_xiForm (p : ℝ × ℝ) :
    form1CoeffX (xiForm cubicWitnessField) p =
      -(1 / 2 : ℝ) * p.1 ^ 2 - 3 * p.1 ^ 2 * p.2 + p.1 * p.2 - p.2 ^ 2 ∧
    form1CoeffY (xiForm cubicWitnessField) p = p.1 ^ 3 - (1 / 2 : ℝ) * p.1 ^ 2 := by
  let u := squareHomotopy2 (lieDeriv2 cubicWitnessField gammaForm)
  have huX : form1CoeffX u = fun q : ℝ × ℝ ↦ -(q.1 * q.2) + (1 / 2 : ℝ) * q.2 :=
    funext fun q ↦ (cubicWitness_homotopy2_lieDeriv2_gamma q).1
  have huY : form1CoeffY u = fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2 - (1 / 2 : ℝ) * q.1 :=
    funext fun q ↦ (cubicWitness_homotopy2_lieDeriv2_gamma q).2
  let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fstCLM p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) sndCLM p := hasFDerivAt_snd
  have hduX : HasFDerivAt (form1CoeffX u)
      ((-p.2) • fstCLM + (-p.1 + 1 / 2) • sndCLM) p := by
    rw [huX]
    have h := ((hfst.mul hsnd).neg).add (hsnd.const_mul (1 / 2 : ℝ))
    convert h using 1
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [fstCLM, sndCLM]; ring
  have hduY : HasFDerivAt (form1CoeffY u) ((p.1 - 1 / 2) • fstCLM) p := by
    rw [huY]
    have h := ((hfst.pow 2).const_mul (1 / 2 : ℝ)).sub (hfst.const_mul (1 / 2 : ℝ))
    convert h using 1
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [fstCLM]; ring
  have hd1u : form2Coeff (d1 u) p = 2 * p.1 - 1 := by
    rw [form2Coeff_d1, hduY.fderiv, hduX.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', fstCLM, sndCLM, smul_eq_mul]
    ring
  have hint1 : form0Val (interior1 cubicWitnessField u) =
      fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2) * (-(q.1 * q.2) + (1 / 2 : ℝ) * q.2) +
        q.1 * ((1 / 2 : ℝ) * q.1 ^ 2 - (1 / 2 : ℝ) * q.1) := by
    funext q
    rw [form0Val_interior1, vecX_cubicWitness, vecY_cubicWitness,
      (cubicWitness_homotopy2_lieDeriv2_gamma q).1, (cubicWitness_homotopy2_lieDeriv2_gamma q).2]
  have hp_deriv := ((((hfst.pow 2).add hsnd).mul (((hfst.mul hsnd).neg).add
      (hsnd.const_mul (1 / 2 : ℝ)))).add
      (hfst.mul (((hfst.pow 2).const_mul (1 / 2 : ℝ)).sub (hfst.const_mul (1 / 2 : ℝ)))))
  have hp_fderiv : fderiv ℝ (fun q : ℝ × ℝ ↦
      (q.1 ^ 2 + q.2) * (-(q.1 * q.2) + (1 / 2 : ℝ) * q.2) +
        q.1 * ((1 / 2 : ℝ) * q.1 ^ 2 - (1 / 2 : ℝ) * q.1)) p = _ := hp_deriv.fderiv
  have hxi : xiForm cubicWitnessField =
      interior2 cubicWitnessField (d1 u) + d0 (interior1 cubicWitnessField u) := by
    rw [xiForm_def, lieDeriv1_eq_cartan]
  rw [hxi]
  simp only [form1CoeffX_add, form1CoeffY_add, form1CoeffX_interior2, form1CoeffY_interior2,
    form1CoeffX_d0, form1CoeffY_d0, hd1u, vecX_cubicWitness, vecY_cubicWitness, hint1, hp_fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, _root_.sub_apply,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fstCLM, sndCLM, smul_eq_mul]
  constructor <;> ring

private lemma cubicWitness_evalBeta_xi (k : Fin 4) :
    evalBeta k (xiForm cubicWitnessField) = match k with
      | 0 => -(1 / 6 : ℝ)
      | 1 => 1 / 2
      | 2 => 5 / 3
      | 3 => 0 := by
  have hx := fun q ↦ (cubicWitness_xiForm q).1
  have hy := fun q ↦ (cubicWitness_xiForm q).2
  fin_cases k
  · change evalBeta 0 (xiForm cubicWitnessField) = -(1 / 6 : ℝ)
    rw [evalBeta_zero]
    simp_rw [hx]
    have heq : (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2 - 3 * t ^ 2 * 0 + t * 0 - 0 ^ 2) =
        fun t ↦ -(1 / 2 : ℝ) * t ^ 2 := by funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_pow_zero 2]
    norm_num
  · change evalBeta 1 (xiForm cubicWitnessField) = 1 / 2
    rw [evalBeta_one]
    simp_rw [hy]
    norm_num
  · change evalBeta 2 (xiForm cubicWitnessField) = 5 / 3
    rw [evalBeta_two]
    simp_rw [hx]
    have heq : (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2 - 3 * t ^ 2 * 1 + t * 1 - 1 ^ 2) =
        fun t ↦ (-(7 / 2 : ℝ) * t ^ 2 + t) - 1 := by funext t; ring
    have h1a : IntervalIntegrable (fun t : ℝ ↦ -(7 / 2 : ℝ) * t ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
    have h1b : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
    have h1 : IntervalIntegrable (fun t : ℝ ↦ -(7 / 2 : ℝ) * t ^ 2 + t) volume 0 1 :=
      h1a.add h1b
    rw [heq, intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_add h1a h1b, intervalIntegral.integral_const_mul,
      integral_pow_zero 2,
      show ∫ t in (0 : ℝ)..1, t = 1 / 2 by
        rw [show (fun t : ℝ ↦ t) = fun t ↦ t ^ 1 from by simp, integral_pow_zero 1]; norm_num]
    norm_num
  · change evalBeta 3 (xiForm cubicWitnessField) = 0
    rw [evalBeta_three]
    simp_rw [hy]
    norm_num

private lemma cubicWitness_homotopy1_xi (p : ℝ × ℝ) :
    form0Val (squareHomotopy1 (xiForm cubicWitnessField)) p =
      -(1 / 6 : ℝ) * p.1 ^ 3 - (1 / 2 : ℝ) * p.1 * p.2 ^ 2 +
        (1 / 6 : ℝ) * p.1 + (1 / 2 : ℝ) * p.1 * p.2 := by
  rcases p with ⟨x, y⟩
  have hx := fun q ↦ (cubicWitness_xiForm q).1
  have hy := fun q ↦ (cubicWitness_xiForm q).2
  rw [squareHomotopy1_eq, form0Val_sub, form0Val_sum]
  simp_rw [form0Val_smul, Fin.sum_univ_four, cubicWitness_evalBeta_xi,
    form0Val_homotopyI1_betaForm]
  rw [form0Val_homotopyI1]
  simp_rw [hx, hy]
  have hi1 : (∫ t in (0 : ℝ)..x, -(1 / 2 : ℝ) * t ^ 2 - 3 * t ^ 2 * 0 + t * 0 - 0 ^ 2) =
      -(1 / 6 : ℝ) * x ^ 3 := by
    have heq : (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2 - 3 * t ^ 2 * 0 + t * 0 - 0 ^ 2) =
        fun t ↦ -(1 / 2 : ℝ) * t ^ 2 := by funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_pow_zero 2]
    norm_num; ring
  have hi2 : (∫ _ in (0 : ℝ)..y, x ^ 3 - (1 / 2 : ℝ) * x ^ 2) =
      x ^ 3 * y - (1 / 2 : ℝ) * x ^ 2 * y := by
    rw [intervalIntegral.integral_const]; ring
  have hi3 : (∫ _ in (0 : ℝ)..y, (0 : ℝ) ^ 3 - (1 / 2 : ℝ) * 0 ^ 2) = 0 := by norm_num
  have hi4 : (∫ t in (0 : ℝ)..x, -(1 / 2 : ℝ) * t ^ 2 - 3 * t ^ 2 * y + t * y - y ^ 2) =
      -(1 / 6 : ℝ) * x ^ 3 - x ^ 3 * y + (1 / 2 : ℝ) * x ^ 2 * y - x * y ^ 2 := by
    have heq : (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2 - 3 * t ^ 2 * y + t * y - y ^ 2) =
        fun t ↦ ((-(1 / 2 : ℝ) - 3 * y) * t ^ 2 + y * t) - y ^ 2 := by funext t; ring
    have h4a : IntervalIntegrable (fun t : ℝ ↦ (-(1 / 2 : ℝ) - 3 * y) * t ^ 2) volume 0 x :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 x
    have h4b : IntervalIntegrable (fun t : ℝ ↦ y * t) volume 0 x :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 x
    have h4 : IntervalIntegrable (fun t : ℝ ↦ (-(1 / 2 : ℝ) - 3 * y) * t ^ 2 + y * t)
        volume 0 x := h4a.add h4b
    rw [heq, intervalIntegral.integral_sub h4 intervalIntegrable_const,
      intervalIntegral.integral_add h4a h4b, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow_zero 2,
      show ∫ t in (0 : ℝ)..x, t = x ^ 2 / 2 by
        rw [show (fun t : ℝ ↦ t) = fun t ↦ t ^ 1 from by simp, integral_pow_zero 1]; ring,
      intervalIntegral.integral_const]
    norm_num; ring
  rw [hi1, hi2, hi3, hi4]
  ring

private lemma cubicWitness_cubic_eval (i : Fin 4) :
    evalAlpha i (lieDeriv0 cubicWitnessField (squareHomotopy1 (xiForm cubicWitnessField))) =
      match i with
      | 0 => 0
      | 1 => 1 / 6
      | 2 => -(7 / 6 : ℝ)
      | 3 => 1 / 6 := by
  let p := squareVertex i
  let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fstCLM p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) sndCLM p := hasFDerivAt_snd
  have hQ : form0Val (squareHomotopy1 (xiForm cubicWitnessField)) = fun q : ℝ × ℝ ↦
      -(1 / 6 : ℝ) * q.1 ^ 3 - (1 / 2 : ℝ) * q.1 * q.2 ^ 2 +
        (1 / 6 : ℝ) * q.1 + (1 / 2 : ℝ) * q.1 * q.2 :=
    funext cubicWitness_homotopy1_xi
  have hfd_deriv := (((((hfst.pow 3).const_mul (-(1 / 6 : ℝ))).sub
      ((hfst.mul (hsnd.pow 2)).const_mul (1 / 2 : ℝ))).add (hfst.const_mul (1 / 6 : ℝ))).add
      ((hfst.mul hsnd).const_mul (1 / 2 : ℝ)))
  have hfd : fderiv ℝ (fun q : ℝ × ℝ ↦ -(1 / 6 : ℝ) * q.1 ^ 3 - (1 / 2 : ℝ) * (q.1 * q.2 ^ 2) +
        (1 / 6 : ℝ) * q.1 + (1 / 2 : ℝ) * (q.1 * q.2)) p = _ := hfd_deriv.fderiv
  have heq : (fun q : ℝ × ℝ ↦ -(1 / 6 : ℝ) * q.1 ^ 3 - (1 / 2 : ℝ) * q.1 * q.2 ^ 2 +
        (1 / 6 : ℝ) * q.1 + (1 / 2 : ℝ) * q.1 * q.2) =
      fun q : ℝ × ℝ ↦ -(1 / 6 : ℝ) * q.1 ^ 3 - (1 / 2 : ℝ) * (q.1 * q.2 ^ 2) +
        (1 / 6 : ℝ) * q.1 + (1 / 2 : ℝ) * (q.1 * q.2) := by funext q; ring
  rw [evalAlpha_apply, form0Val_lieDeriv0, hQ, heq, hfd, vecX_cubicWitness, vecY_cubicWitness]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', fstCLM, sndCLM, smul_eq_mul]
  fin_cases i <;> simp [p] <;> norm_num

/-- Nonzero cubic induced action witness for `v_c = (x^2 + y) ∂_x + x ∂_y`:
`⟨α^1, L_V h L_V h L_V γ⟩ = 1 / 6 ≠ 0`, `⟨α^2, …⟩ = -7 / 6`, `⟨α^3, …⟩ = 1 / 6`. -/
theorem cubicWitness_evalAlpha_one :
    evalAlpha 1 (lieDeriv0 cubicWitnessField (squareHomotopy1 (xiForm cubicWitnessField))) =
      1 / 6 ∧
    evalAlpha 1 (lieDeriv0 cubicWitnessField (squareHomotopy1 (xiForm cubicWitnessField))) ≠ 0 :=
  ⟨cubicWitness_cubic_eval 1, by rw [cubicWitness_cubic_eval 1]; norm_num⟩

/-- Cubic induced action pairing at vertex `α^2 = (1, 1)` for `cubicWitnessField`. -/
theorem cubicWitness_evalAlpha_two :
    evalAlpha 2 (lieDeriv0 cubicWitnessField (squareHomotopy1 (xiForm cubicWitnessField))) =
      -(7 / 6 : ℝ) :=
  cubicWitness_cubic_eval 2

/-- Cubic induced action pairing at vertex `α^3 = (0, 1)` for `cubicWitnessField`. -/
theorem cubicWitness_evalAlpha_three :
    evalAlpha 3 (lieDeriv0 cubicWitnessField (squareHomotopy1 (xiForm cubicWitnessField))) =
      1 / 6 :=
  cubicWitness_cubic_eval 3

/-- Full BV pairing witness:
`inducedActionMatter cubicWitnessField (δ_1, 0, 0) (0, 0, 1) = 1 / 6 ≠ 0`. -/
theorem cubicWitness_inducedActionMatter :
    inducedActionMatter cubicWitnessField (fun i ↦ if i = 1 then 1 else 0, 0, 0) (0, 0, 1) =
      1 / 6 := by
  rw [inducedActionMatter_eq]
  simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
    mul_one, ← xiForm_def]
  rw [Fin.sum_univ_four]
  simp [cubicWitness_evalAlpha_one.1]

end InducedAction

end Papers.arxiv_2406_17922.Square

end
