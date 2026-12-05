module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05997.GoldenweizerCompatibility
public import Papers.arxiv_2406_05997.SolitonSurfaces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples to Minor Printed Typographical Slips

This module constructs four explicit counterexamples on the smooth non-umbilical curvature-line
torus `torusPatch` at `torusPoint = (0, π / 3)` (where $A_1 = 5/2$, $A_2 = 1$,
$p = -\sqrt{3}/2 \neq 0$, $q = 0$, $H_\circ = 1/2 \neq 0$, $K_\circ = 1 \neq 0$,
$R_1 = 5 \neq 1 = R_2$, $\mathcal{H} = -3/5 \neq 0$, and $\mathcal{K} = 1/5 \neq 0$) refuting the
four literal displayed-formula typographical slips in Yoshiki Jikumaru, *Symmetries in the linear
theory of the deformation of thin shells*, `arXiv:2406.05997v2`, under all standing hypotheses of
the paper, under standard Lean axioms.

## Main declarations

- `erratum_1_remark_4_2_counterexample`: refutes the literal printed twist identity with
  $\psi_\alpha - p \psi$ in place of $\psi_\alpha - p \vartheta$.
- `erratum_2_sec5_layer_shear_counterexample`: refutes the literal printed Kirchhoff–Love layer
  shear strain numerator with $2(1 + z \mathcal{H}) z \tau$ in place of
  $2(1 - z \mathcal{H}) z \tau$.
- `erratum_3_lemma_6_2_entry_counterexample`: refutes the literal printed `(1, 2)` entry $K_\circ$
  of the perturbation matrix $M'$ in place of $K_\circ' = -k_2 A_2$.
- `erratum_4_appendix_novozhilov_counterexample`: refutes the literal printed curvature-radius
  pairing $(-k_1)/R_1 + (-k_2)/R_2$ in Novozhilov's third compatibility equation in place of
  $(-k_1)/R_2 + (-k_2)/R_1$.

## Source correspondence

Each theorem refutes a single literal displayed formula in `arXiv:2406.05997`
`main_2nd.tex` (`arXiv:2406.05997v2`), corresponding to the four repairs logged in
`README.md#formalization-notes`:
1. Remark 4.2 (`\label{eq:compati_R3}`, `main_2nd.tex:285`): `erratum_1_remark_4_2_counterexample`.
2. Section 5 (`\omega^{(z)}`, `main_2nd.tex:341`): `erratum_2_sec5_layer_shear_counterexample`.
3. Section 6, Lemma 6.2 (`M'` entry `(1, 2)`, `main_2nd.tex:429`):
   `erratum_3_lemma_6_2_entry_counterexample`.
4. Appendix, Novozhilov eq. (5.6''') (`main_2nd.tex:744`):
   `erratum_4_appendix_novozhilov_counterexample`.

## Formalization Notes

Documents and formally verifies the four minor typographical errata repaired in
`DeformationStrains.lean` and `GoldenweizerCompatibility.lean`.
-/

public section

open Set WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private smooth coordinate-displacement helpers -/

section PrivateHelpers

private lemma contDiff_coord0_err : ContDiff ℝ ⊤ (fun y : ℝ² ↦ y 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

private lemma contDiff_coord1_err : ContDiff ℝ ⊤ (fun y : ℝ² ↦ y 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma contDiff_twistDisp :
    ContDiff ℝ ⊤ (fun y : ℝ² ↦ y 0 * (y 1 - Real.pi / 3)) :=
  contDiff_coord0_err.mul (contDiff_coord1_err.sub contDiff_const)

private lemma contDiff_bendDisp :
    ContDiff ℝ ⊤ (fun y : ℝ² ↦ (y 1 - Real.pi / 3) ^ 2 / 2) :=
  ((contDiff_coord1_err.sub contDiff_const).pow 2).div_const 2

private lemma partialX_twistDisp (y : ℝ²) :
    MinimalSurface.partialX (fun z : ℝ² ↦ z 0 * (z 1 - Real.pi / 3)) y = y 1 - Real.pi / 3 := by
  have hd : DifferentiableAt ℝ (fun z : ℝ² ↦ z 0 * (z 1 - Real.pi / 3)) y :=
    contDiff_twistDisp.differentiable (by simp) y
  refine MinimalSurface.partialX_eq_of_hasDerivAt hd ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ t * (y 1 - Real.pi / 3)) (y 1 - Real.pi / 3) (y 0) := by
    simpa only [one_mul] using (hasDerivAt_id' (y 0)).mul_const (y 1 - Real.pi / 3)
  exact h1

private lemma partialY_twistDisp (y : ℝ²) :
    MinimalSurface.partialY (fun z : ℝ² ↦ z 0 * (z 1 - Real.pi / 3)) y = y 0 := by
  have hd : DifferentiableAt ℝ (fun z : ℝ² ↦ z 0 * (z 1 - Real.pi / 3)) y :=
    contDiff_twistDisp.differentiable (by simp) y
  refine MinimalSurface.partialY_eq_of_hasDerivAt hd ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ y 0 * (t - Real.pi / 3)) (y 0) (y 1) := by
    simpa only [mul_one] using ((hasDerivAt_id' (y 1)).sub_const (Real.pi / 3)).const_mul (y 0)
  exact h1

private lemma partialX_neg_coord0 (y : ℝ²) :
    MinimalSurface.partialX (fun z : ℝ² ↦ -(z 0)) y = -1 := by
  have hd : DifferentiableAt ℝ (fun z : ℝ² ↦ -(z 0)) y :=
    contDiff_coord0_err.neg.differentiable (by simp) y
  refine MinimalSurface.partialX_eq_of_hasDerivAt hd ?_
  exact (hasDerivAt_id' (y 0)).neg

private lemma partialX_bendDisp (y : ℝ²) :
    MinimalSurface.partialX (fun z : ℝ² ↦ (z 1 - Real.pi / 3) ^ 2 / 2) y = 0 := by
  have hd : DifferentiableAt ℝ (fun z : ℝ² ↦ (z 1 - Real.pi / 3) ^ 2 / 2) y :=
    contDiff_bendDisp.differentiable (by simp) y
  refine MinimalSurface.partialX_eq_of_hasDerivAt hd ?_
  exact hasDerivAt_const (y 0) ((y 1 - Real.pi / 3) ^ 2 / 2)

private lemma partialY_bendDisp (y : ℝ²) :
    MinimalSurface.partialY (fun z : ℝ² ↦ (z 1 - Real.pi / 3) ^ 2 / 2) y = y 1 - Real.pi / 3 := by
  have hd : DifferentiableAt ℝ (fun z : ℝ² ↦ (z 1 - Real.pi / 3) ^ 2 / 2) y :=
    contDiff_bendDisp.differentiable (by simp) y
  refine MinimalSurface.partialY_eq_of_hasDerivAt hd ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - Real.pi / 3) ^ 2 / 2) (y 1 - Real.pi / 3) (y 1) := by
    have hpow := ((hasDerivAt_id' (y 1)).sub_const (Real.pi / 3)).pow 2
    exact (hpow.div_const 2).congr_deriv (by ring)
  exact h1

private lemma partialY_neg_sub_pi_div_three (y : ℝ²) :
    MinimalSurface.partialY (fun z : ℝ² ↦ -(z 1 - Real.pi / 3)) y = -1 := by
  have hd : DifferentiableAt ℝ (fun z : ℝ² ↦ -(z 1 - Real.pi / 3)) y :=
    (contDiff_coord1_err.sub contDiff_const).neg.differentiable (by simp) y
  refine MinimalSurface.partialY_eq_of_hasDerivAt hd ?_
  exact ((hasDerivAt_id' (y 1)).sub_const (Real.pi / 3)).neg

private lemma omega1_zero_zero (r : ℝ² → ℝ³) :
    omega1 r (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext y
  rw [omega1_apply, MinimalSurface.partialX_const]
  ring

private lemma omega2_zero_zero (r : ℝ² → ℝ³) :
    omega2 r (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext y
  rw [omega2_apply, MinimalSurface.partialY_const]
  ring

private lemma shearOmega_zero_zero (r : ℝ² → ℝ³) :
    shearOmega r (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext y
  rw [shearOmega_apply, omega1_zero_zero, omega2_zero_zero, zero_add]

private lemma thetaDefl_torus_bend :
    thetaDefl torusPatch (fun _ ↦ 0) (fun y : ℝ² ↦ (y 1 - Real.pi / 3) ^ 2 / 2) =
      fun _ ↦ 0 := by
  funext y
  rw [thetaDefl_apply, partialX_bendDisp]
  ring

private lemma psiDefl_torus_bend :
    psiDefl torusPatch (fun _ ↦ 0) (fun y : ℝ² ↦ (y 1 - Real.pi / 3) ^ 2 / 2) =
      fun y : ℝ² ↦ -(y 1 - Real.pi / 3) := by
  funext y
  rw [psiDefl_apply, metricA2_torusPatch, partialY_bendDisp]
  ring

private lemma shellK1_torus_bend_torusPoint :
    shellK1 torusPatch (fun _ ↦ 0) (fun _ ↦ 0)
      (fun y : ℝ² ↦ (y 1 - Real.pi / 3) ^ 2 / 2) torusPoint = 0 := by
  rw [shellK1_apply, thetaDefl_torus_bend, psiDefl_torus_bend, MinimalSurface.partialX_const]
  dsimp only
  rw [torusPoint_one]
  ring

private lemma shellK2_torus_bend_torusPoint :
    shellK2 torusPatch (fun _ ↦ 0) (fun _ ↦ 0)
      (fun y : ℝ² ↦ (y 1 - Real.pi / 3) ^ 2 / 2) torusPoint = 1 := by
  rw [shellK2_apply, thetaDefl_torus_bend, psiDefl_torus_bend, partialY_neg_sub_pi_div_three,
    metricA2_torusPatch_torusPoint]
  ring

end PrivateHelpers

/-! ### 1. Counterexample to the literal printed twist identity with `- p ψ` -/

/-- Counterexample refuting the literal displayed twist identity with numerator `ψ_α - p ψ`
instead of `ψ_α - p ϑ`: on the smooth curvature-line torus `torusPatch` at `torusPoint`, the
constant smooth displacement `(u, v, w) = (1, 0, 0)` violates the printed identity because
`p ≠ 0` and `ϑ = 1 / 5 ≠ 0 = ψ`. -/
theorem erratum_1_remark_4_2_counterexample :
    ∃ (r : ℝ² → ℝ³) (U : Set ℝ²) (u v w : ℝ² → ℝ) (x : ℝ²),
      IsCurvatureLineOn r U ∧
      ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ v ∧ ContDiff ℝ ⊤ w ∧ x ∈ U ∧
      (MinimalSurface.partialX (psiDefl r v w) x - coeffP r x * psiDefl r v w x) / metricA1 r x +
          omega2 r u v x / curvRadius1 r x ≠
        (MinimalSurface.partialY (thetaDefl r u w) x - coeffQ r x * psiDefl r v w x) /
            metricA2 r x +
          omega1 r u v x / curvRadius2 r x := by
  refine ⟨torusPatch, Set.univ, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, torusPoint,
    isCurvatureLineOn_torusPatch, contDiff_const, contDiff_const, contDiff_const, mem_univ _, ?_⟩
  have hrep := remark_4_2_twist_identity isCurvatureLineOn_torusPatch
    (u := fun _ ↦ 1) (v := fun _ ↦ 0) (w := fun _ ↦ 0)
    contDiffOn_const contDiffOn_const contDiffOn_const (mem_univ torusPoint)
  have hψ : psiDefl torusPatch (fun _ ↦ 0) (fun _ ↦ 0) torusPoint = 0 := by
    rw [psiDefl_apply, MinimalSurface.partialY_const]; ring
  have hϑ : thetaDefl torusPatch (fun _ ↦ 1) (fun _ ↦ 0) torusPoint = 1 / 5 := by
    rw [thetaDefl_apply, MinimalSurface.partialX_const, metricA1_torusPatch_torusPoint,
      coeffH0_torusPatch_torusPoint]
    norm_num
  intro hlit
  have hdiff : (coeffP torusPatch torusPoint * thetaDefl torusPatch (fun _ ↦ 1) (fun _ ↦ 0)
      torusPoint - coeffP torusPatch torusPoint * psiDefl torusPatch (fun _ ↦ 0) (fun _ ↦ 0)
      torusPoint) / metricA1 torusPatch torusPoint = 0 := by
    linear_combination hlit - hrep
  rw [hϑ, hψ, metricA1_torusPatch_torusPoint] at hdiff
  have hp0 : coeffP torusPatch torusPoint = 0 := by linarith
  exact coeffP_torusPatch_torusPoint_ne_zero hp0

/-! ### 2. Counterexample to the literal printed layer shear strain with `1 + z H` -/

/-- Counterexample refuting the literal displayed Kirchhoff–Love layer shear strain formula with
numerator factor `1 + z H` instead of `1 - z H`: on the smooth curvature-line torus `torusPatch`
at `torusPoint` and layer height `z = 1 / 2` (satisfying `1 + z / R₁ > 0` and `1 + z / R₂ > 0`),
the smooth twisting displacement `w(α, β) = α (β - π / 3)` has `τ = -2 / 5 ≠ 0` and
`H = -3 / 5 ≠ 0`, separating the true layer shear strain from the printed expression. -/
theorem erratum_2_sec5_layer_shear_counterexample :
    ∃ (r : ℝ² → ℝ³) (U : Set ℝ²) (u v w : ℝ² → ℝ) (z : ℝ) (x : ℝ²),
      IsCurvatureLineOn r U ∧
      ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ v ∧ ContDiff ℝ ⊤ w ∧ x ∈ U ∧
      0 < 1 + z / curvRadius1 r x ∧ 0 < 1 + z / curvRadius2 r x ∧
      shearOmega (parallelSurface r z)
          (layerDispU u (thetaDefl r u w) z) (layerDispV v (psiDefl r v w) z) x ≠
        ((1 - z ^ 2 * ParametricSurface.gaussCurvature r x) * shearOmega r u v x +
            2 * (1 + z * ParametricSurface.meanCurvature r x) * z * shellTau1 r u v w x) /
          (1 - 2 * ParametricSurface.meanCurvature r x * z +
            ParametricSurface.gaussCurvature r x * z ^ 2) := by
  let w : ℝ² → ℝ := fun y ↦ y 0 * (y 1 - Real.pi / 3)
  have h1 : 0 < 1 + (1 / 2 : ℝ) / curvRadius1 torusPatch torusPoint := by
    rw [curvRadius1_torusPatch_torusPoint]; norm_num
  have h2 : 0 < 1 + (1 / 2 : ℝ) / curvRadius2 torusPatch torusPoint := by
    rw [curvRadius2_torusPatch_torusPoint]; norm_num
  refine ⟨torusPatch, Set.univ, fun _ ↦ 0, fun _ ↦ 0, w, 1 / 2, torusPoint,
    isCurvatureLineOn_torusPatch, contDiff_const, contDiff_const, contDiff_twistDisp,
    mem_univ _, h1, h2, ?_⟩
  have htrue := shearOmega_parallelSurface_layer isCurvatureLineOn_torusPatch
    (u := fun _ ↦ 0) (v := fun _ ↦ 0) (w := w) contDiffOn_const contDiffOn_const
    (contDiff_twistDisp.of_le le_top).contDiffOn (1 / 2) (mem_univ torusPoint) h1 h2
  have hψ : psiDefl torusPatch (fun _ ↦ 0) w = fun y : ℝ² ↦ -(y 0) := by
    funext y
    rw [psiDefl_apply, metricA2_torusPatch, partialY_twistDisp]
    ring
  have hϑ : thetaDefl torusPatch (fun _ ↦ 0) w torusPoint = 0 := by
    rw [thetaDefl_apply, partialX_twistDisp, torusPoint_one]; ring
  have hτ : shellTau1 torusPatch (fun _ ↦ 0) (fun _ ↦ 0) w torusPoint = -2 / 5 := by
    rw [shellTau1_apply, hψ, partialX_neg_coord0, hϑ, omega2_zero_zero,
      metricA1_torusPatch_torusPoint]
    norm_num
  rw [htrue, shearOmega_zero_zero, hτ, meanCurvature_torusPatch_torusPoint,
    gaussCurvature_torusPatch_torusPoint]
  norm_num

/-! ### 3. Counterexample to the literal printed `(1, 2)` entry `K₀` of `M'` -/

/-- Counterexample refuting the literal displayed `(1, 2)` entry `K₀` of the second linearized
Gauss–Weingarten perturbation matrix `M'` (instead of `K₀' = -k₂ A₂`): on `torusPatch` at
`torusPoint` under the smooth nontrivial bending displacement `w(α, β) = (β - π / 3)² / 2`, the
true `(1, 2)` entry of `M'` equals `K₀' = -1`, whereas `K₀ = 1`. -/
theorem erratum_3_lemma_6_2_entry_counterexample :
    ∃ (r : ℝ² → ℝ³) (U : Set ℝ²) (u v w : ℝ² → ℝ) (x : ℝ²),
      IsCurvatureLineOn r U ∧
      ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ v ∧ ContDiff ℝ ⊤ w ∧ x ∈ U ∧
      linMatM (surfaceM r)
          (fun y ↦ omegaMat (omega1 r u v y) (omega2 r u v y)
            (thetaDefl r u w y) (psiDefl r v w y)) x 1 2 ≠
        coeffK0 r x := by
  let w : ℝ² → ℝ := fun y ↦ (y 1 - Real.pi / 3) ^ 2 / 2
  refine ⟨torusPatch, Set.univ, fun _ ↦ 0, fun _ ↦ 0, w, torusPoint,
    isCurvatureLineOn_torusPatch, contDiff_const, contDiff_const, contDiff_bendDisp,
    mem_univ _, ?_⟩
  have hM' := lem_6_2_surface_linMatM_eq isCurvatureLineOn_torusPatch
    (u := fun _ ↦ 0) (v := fun _ ↦ 0) (w := w) contDiffOn_const contDiffOn_const
    (contDiff_bendDisp.of_le le_top).contDiffOn (mem_univ torusPoint)
  rw [hM', strainMatM'_12, goldenweizerK0'_apply, shellK2_torus_bend_torusPoint,
    metricA2_torusPatch_torusPoint, coeffK0_torusPatch_torusPoint]
  norm_num

/-! ### 4. Counterexample to the literal printed curvature-radius swap in Novozhilov's equation -/

/-- Counterexample refuting the literal displayed third Novozhilov compatibility equation with
swapped curvature-radius terms `(-k₁) / R₁ + (-k₂) / R₂` (instead of `(-k₁) / R₂ + (-k₂) / R₁`):
on the non-umbilical curvature-line torus `torusPatch` at `torusPoint` (`R₁ = 5 ≠ 1 = R₂`), the
smooth bending displacement `w(α, β) = (β - π / 3)² / 2` generates Gol'denweizer-compatible
strains with `k₁ = 0` and `k₂ = 1`, for which the printed left-hand side equals `-4 / 5 ≠ 0`. -/
theorem erratum_4_appendix_novozhilov_counterexample :
    ∃ (r : ℝ² → ℝ³) (U : Set ℝ²) (u v w : ℝ² → ℝ) (x : ℝ²),
      IsCurvatureLineOn r U ∧
      ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ v ∧ ContDiff ℝ ⊤ w ∧ x ∈ U ∧
      IsGoldenweizerStrainsOn (metricA1 r) (metricA2 r) (principalCurv1 r) (principalCurv2 r)
        (eps1 r u v w) (eps2 r u v w) (shearOmega r u v)
        (shellK1 r u v w) (shellK2 r u v w) (shellTau1 r u v w) U ∧
      (-shellK1 r u v w x) / curvRadius1 r x + (-shellK2 r u v w x) / curvRadius2 r x +
        (1 / (metricA1 r x * metricA2 r x)) *
          (MinimalSurface.partialX
              (fun y ↦ strainQ (metricA1 r) (metricA2 r) (eps1 r u v w) (eps2 r u v w)
                  (shearOmega r u v) y +
                (1 / 2) * MinimalSurface.partialY (shearOmega r u v) y) x +
            MinimalSurface.partialY
              (fun y ↦ strainP (metricA1 r) (metricA2 r) (eps1 r u v w) (eps2 r u v w)
                  (shearOmega r u v) y +
                (1 / 2) * MinimalSurface.partialX (shearOmega r u v) y) x) ≠ 0 := by
  let u : ℝ² → ℝ := fun _ ↦ 0
  let v : ℝ² → ℝ := fun _ ↦ 0
  let w : ℝ² → ℝ := fun y ↦ (y 1 - Real.pi / 3) ^ 2 / 2
  have hG : IsGoldenweizerStrainsOn (metricA1 torusPatch) (metricA2 torusPatch)
      (principalCurv1 torusPatch) (principalCurv2 torusPatch)
      (eps1 torusPatch u v w) (eps2 torusPatch u v w) (shearOmega torusPatch u v)
      (shellK1 torusPatch u v w) (shellK2 torusPatch u v w) (shellTau1 torusPatch u v w)
      Set.univ :=
    isGoldenweizerStrainsOn_of_displacements isCurvatureLineOn_torusPatch
      (contDiff_torusPatch.of_le le_top).contDiffOn
      contDiffOn_const contDiffOn_const (contDiff_bendDisp.of_le le_top).contDiffOn
  refine ⟨torusPatch, Set.univ, u, v, w, torusPoint,
    isCurvatureLineOn_torusPatch, contDiff_const, contDiff_const, contDiff_bendDisp,
    mem_univ _, hG, ?_⟩
  have hG1 := ((isGoldenweizerSystemOn_iff ..).mp
    ((isGoldenweizerStrainsOn_iff ..).mp hG)).1 torusPoint (mem_univ _)
  rw [← isCurvatureLineOn_torusPatch.coeffH0_eq_ffH0 (mem_univ _),
    ← isCurvatureLineOn_torusPatch.coeffK0_eq_ffK0 (mem_univ _)] at hG1
  have hP_eq : strainP (metricA1 torusPatch) (metricA2 torusPatch)
      (eps1 torusPatch u v w) (eps2 torusPatch u v w) (shearOmega torusPatch u v) =
      fun y : ℝ² ↦ Real.cos (y 1) * (y 1 - Real.pi / 3) := by
    funext y
    rw [strainP_eq_neg_partialX_omega1_add isCurvatureLineOn_torusPatch
      contDiffOn_const contDiffOn_const (contDiff_bendDisp.of_le le_top).contDiffOn (mem_univ y),
      omega1_zero_zero, MinimalSurface.partialX_const, coeffH0_torusPatch, psiDefl_torus_bend]
    ring
  have hQ_eq : strainQ (metricA1 torusPatch) (metricA2 torusPatch)
      (eps1 torusPatch u v w) (eps2 torusPatch u v w) (shearOmega torusPatch u v) =
      fun _ : ℝ² ↦ 0 := by
    funext y
    rw [strainQ_eq_neg_partialY_omega2_add isCurvatureLineOn_torusPatch
      contDiffOn_const contDiffOn_const (contDiff_bendDisp.of_le le_top).contDiffOn (mem_univ y),
      omega2_zero_zero, MinimalSurface.partialY_const, thetaDefl_torus_bend]
    ring
  have hPd : DifferentiableAt ℝ (strainP (metricA1 torusPatch) (metricA2 torusPatch)
      (eps1 torusPatch u v w) (eps2 torusPatch u v w) (shearOmega torusPatch u v)) torusPoint := by
    rw [hP_eq]
    exact ((Real.contDiff_cos.comp contDiff_coord1_err).mul
      (contDiff_coord1_err.sub contDiff_const)).differentiable (by simp) torusPoint
  have hQd : DifferentiableAt ℝ (strainQ (metricA1 torusPatch) (metricA2 torusPatch)
      (eps1 torusPatch u v w) (eps2 torusPatch u v w) (shearOmega torusPatch u v)) torusPoint := by
    rw [hQ_eq]; exact differentiableAt_const (0 : ℝ)
  have hωc : ContDiffAt ℝ 2 (shearOmega torusPatch u v) torusPoint := by
    rw [shearOmega_zero_zero]; exact contDiffAt_const
  have hrep := (novozhilov_eq_5_6_iii_radius_iff
    (isCurvatureLineOn_torusPatch.metricA1_pos (mem_univ torusPoint)).ne'
    (isCurvatureLineOn_torusPatch.metricA2_pos (mem_univ torusPoint)).ne'
    (isCurvatureLineOn_torusPatch.coeffH0_eq_div_curvRadius1 (mem_univ torusPoint))
    (isCurvatureLineOn_torusPatch.coeffK0_eq_div_curvRadius2 (mem_univ torusPoint))
    hPd hQd hωc).mp hG1
  intro hlit
  have hdiff : (-shellK1 torusPatch u v w torusPoint) / curvRadius1 torusPatch torusPoint +
      (-shellK2 torusPatch u v w torusPoint) / curvRadius2 torusPatch torusPoint -
      ((-shellK1 torusPatch u v w torusPoint) / curvRadius2 torusPatch torusPoint +
      (-shellK2 torusPatch u v w torusPoint) / curvRadius1 torusPatch torusPoint) = 0 := by
    linear_combination hlit - hrep
  rw [shellK1_torus_bend_torusPoint, shellK2_torus_bend_torusPoint,
    curvRadius1_torusPatch_torusPoint, curvRadius2_torusPatch_torusPoint] at hdiff
  norm_num at hdiff

end Papers.arxiv_2406_05997
