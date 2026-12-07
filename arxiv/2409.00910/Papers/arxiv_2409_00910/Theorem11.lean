module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v2), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00910.SU2Berger

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2409_00910.HomothetyTransfer

/-!
# Theorem 1.1 and Section 2.4 Extreme Myers–Perry Relations

This module formalizes:
1. **Berger sphere $\mathrm{SU}(2) \times \mathrm{U}(1)$ isometry group**: construction of the
   commuting faithful action of $\mathrm{SU}(2)$ and $\mathrm{U}(1)$ for every Berger parameter
   choice ($\beta = 1$, $\varepsilon = 1$, or $\varepsilon = \beta$).
2. **Theorem 1.1 (`\label{theorem1.1}`, `\label{eq2.24}`–`\label{eq2.25}`)**: for both the
   normalized metric `su2ParamMetric ε β` (`theorem1_1_normalForm`) and any smooth left-invariant
   Riemannian metric on `TauCeti.SU2` (`theorem1_1`), any solution $(\mathrm{SU}(2), \gamma, X)$
   to `\label{eq1.1}` with $\kappa = 0$ and $m > 0$ has left-invariant Killing $X$, is a Berger
   sphere (`IsBergerSphereMetric`), and admits commuting faithful $\mathrm{SU}(2)$ and
   $\mathrm{U}(1)$ isometries.
3. **Section 2.4 (`\label{eq2.26}`–`\label{eq2.27}`)**: axisymmetric Berger Ricci eigenvalues,
   $\Lambda \le 2$, $k^2 = 8\sqrt{1 - \Lambda/2}(1 + \sqrt{1 - \Lambda/2})$, and the Ricci
   signature trichotomy across $r_+ = 1/\sqrt{2}$.

## Main declarations

* `Papers.arxiv_2409_00910.twistedBergerActionFun`,
  `Papers.arxiv_2409_00910.exists_su2U1Isom_of_isBergerSphereParams`: $\mathrm{SU}(2) \times
  \mathrm{U}(1)$ isometry group for every Berger parameter family.
* `Papers.arxiv_2409_00910.theorem1_1_normalForm`, `Papers.arxiv_2409_00910.theorem1_1`:
  Theorem 1.1 in normal form and for arbitrary left-invariant metrics.
* `Papers.arxiv_2409_00910.bergerSphere_ricci_diag`,
  `Papers.arxiv_2409_00910.myersPerry_extreme_relations`: Section 2.4 formulas
  (`\label{eq2.26}`–`\label{eq2.27}`).

## Source correspondence

In `main.tex` (`arXiv:2409.00910v2`):
* `\label{theorem1.1}` (`\label{eq2.24}`–`\label{eq2.25}`):
  `exists_su2U1Isom_of_isBergerSphereParams`, `theorem1_1_normalForm`, `theorem1_1`.
* Section 2.4 (`\label{eq2.26}`–`\label{eq2.27}`, line 417): `bergerSphere_ricci_diag`,
  `myersPerry_extreme_relations`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Manifold Matrix VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section Theorem11Section

private theorem su2_compactSpace_aux :
    @CompactSpace TauCeti.SU2 inferInstance := inferInstance

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

private theorem su2_compactSpace : CompactSpace TauCeti.SU2 := by
  have heq := Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℂ
  change @CompactSpace TauCeti.SU2
    (@instTopologicalSpaceSubtype (Matrix (Fin 2) (Fin 2) ℂ)
      (· ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℂ))
  rw [heq]
  exact su2_compactSpace_aux

/-- Twisted $\mathrm{SU}(2) \times \mathrm{U}(1)$ action on `TauCeti.SU2` with axis element $w$:
$(g, z) \cdot h = g (h (w\,\mathrm{torusHom}(z)^{-1}\,w^{-1}))$. -/
@[expose]
def twistedBergerActionFun (w : TauCeti.SU2) (p : TauCeti.SU2 × Circle)
    (h : TauCeti.SU2) : TauCeti.SU2 :=
  p.1 * (h * (w * (TauCeti.SU2.torusHom p.2)⁻¹ * w⁻¹))

@[simp]
theorem twistedBergerActionFun_apply (w : TauCeti.SU2) (p : TauCeti.SU2 × Circle)
    (h : TauCeti.SU2) :
    twistedBergerActionFun w p h = p.1 * (h * (w * (TauCeti.SU2.torusHom p.2)⁻¹ * w⁻¹)) :=
  rfl

private theorem su2ParamBilin_pauli_t11 (ε β : ℝ) (x y : Fin 3 → ℝ) :
    su2ParamBilin ε β (su2PauliTangentEquiv x) (su2PauliTangentEquiv y) =
      ε ^ 2 * (x 0 * y 0) + β ^ 2 * (x 1 * y 1) + x 2 * y 2 := by
  rw [su2ParamBilin_apply, su2PauliTangentEquiv.symm_apply_apply x,
    su2PauliTangentEquiv.symm_apply_apply y]

private def rotCycle120 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

private theorem rotCycle120_mem_so3 :
    rotCycle120 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotCycle120, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [rotCycle120, Matrix.det_fin_three]

private def rotCycle201 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

private theorem rotCycle201_mem_so3 :
    rotCycle201 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotCycle201, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [rotCycle201, Matrix.det_fin_three]

private theorem rotCycle120_bilin_invar (ε : ℝ) (z : Circle) (x y : Fin 3 → ℝ) :
    let Q := rotCycle120 * (TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z) :
        Matrix (Fin 3) (Fin 3) ℝ) * rotCycle120ᵀ
    ε ^ 2 * ((Q *ᵥ x) 0 * (Q *ᵥ y) 0) + 1 ^ 2 * ((Q *ᵥ x) 1 * (Q *ᵥ y) 1) +
        (Q *ᵥ x) 2 * (Q *ᵥ y) 2 =
      ε ^ 2 * (x 0 * y 0) + 1 ^ 2 * (x 1 * y 1) + x 2 * y 2 := by
  intro Q
  let c : ℝ := ((z : ℂ) ^ 2).re
  let s : ℝ := ((z : ℂ) ^ 2).im
  have hM : Q = !![1, 0, 0; 0, c, s; 0, -s, c] := by
    dsimp only [Q]
    rw [TauCeti.SU2.coe_toSO3_torusHom]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotCycle120, Matrix.mul_apply, Fin.sum_univ_three, c, s]
  have hmv (v : Fin 3 → ℝ) :
      (Q *ᵥ v) 0 = v 0 ∧
        (Q *ᵥ v) 1 = c * v 1 + s * v 2 ∧
        (Q *ᵥ v) 2 = -s * v 1 + c * v 2 := by
    rw [hM]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    have h := Circle.normSq_coe (z ^ 2)
    simp only [Complex.normSq_apply, ← sq] at h
    exact h
  rw [(hmv x).1, (hmv x).2.1, (hmv x).2.2, (hmv y).1, (hmv y).2.1, (hmv y).2.2]
  linear_combination (x 1 * y 1 + x 2 * y 2) * hunit

private theorem rotCycle201_bilin_invar (β : ℝ) (z : Circle) (x y : Fin 3 → ℝ) :
    let Q := rotCycle201 * (TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z) :
        Matrix (Fin 3) (Fin 3) ℝ) * rotCycle201ᵀ
    1 ^ 2 * ((Q *ᵥ x) 0 * (Q *ᵥ y) 0) + β ^ 2 * ((Q *ᵥ x) 1 * (Q *ᵥ y) 1) +
        (Q *ᵥ x) 2 * (Q *ᵥ y) 2 =
      1 ^ 2 * (x 0 * y 0) + β ^ 2 * (x 1 * y 1) + x 2 * y 2 := by
  intro Q
  let c : ℝ := ((z : ℂ) ^ 2).re
  let s : ℝ := ((z : ℂ) ^ 2).im
  have hM : Q = !![c, 0, -s; 0, 1, 0; s, 0, c] := by
    dsimp only [Q]
    rw [TauCeti.SU2.coe_toSO3_torusHom]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotCycle201, Matrix.mul_apply, Fin.sum_univ_three, c, s]
  have hmv (v : Fin 3 → ℝ) :
      (Q *ᵥ v) 0 = c * v 0 - s * v 2 ∧
        (Q *ᵥ v) 1 = v 1 ∧
        (Q *ᵥ v) 2 = s * v 0 + c * v 2 := by
    rw [hM]
    refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring,
      by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three],
      by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    have h := Circle.normSq_coe (z ^ 2)
    simp only [Complex.normSq_apply, ← sq] at h
    exact h
  rw [(hmv x).1, (hmv x).2.1, (hmv x).2.2, (hmv y).1, (hmv y).2.1, (hmv y).2.2]
  linear_combination (x 0 * y 0 + x 2 * y 2) * hunit

private theorem twistedBerger_inner_mfderiv {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (w : TauCeti.SU2)
    (hw_ad : ∀ (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      su2ParamBilin ε β
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) a)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) c) =
        su2ParamBilin ε β a c)
    (p : TauCeti.SU2 × Circle) (x : TauCeti.SU2) (v w' : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    (su2ParamMetric hε.ne' hβ.ne').inner (twistedBergerActionFun w p x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (twistedBergerActionFun w p) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (twistedBergerActionFun w p) x w') =
      (su2ParamMetric hε.ne' hβ.ne').inner x v w' := by
  let u := w * (TauCeti.SU2.torusHom p.2)⁻¹ * w⁻¹
  let f₁ : TauCeti.SU2 → TauCeti.SU2 := fun y ↦ p.1 * y
  let f₂ : TauCeti.SU2 → TauCeti.SU2 := fun y ↦ y * u
  have hmd1 : MDifferentiableAt 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * u) :=
    (contMDiffAt_mul_left (n := (∞ : ℕ∞ω))).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x :=
    (contMDiffAt_mul_right (n := (∞ : ℕ∞ω))).mdifferentiableAt (by simp)
  have hmf : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x =
      (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * u)).comp
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x) :=
    mfderiv_comp x hmd1 hmd2
  have hTv : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x v =
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * u)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x v) :=
    (DFunLike.congr_fun hmf v).trans
      (ContinuousLinearMap.comp_apply
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * u))
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x) v)
  have hTw : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x w' =
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * u)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x w') :=
    (DFunLike.congr_fun hmf w').trans
      (ContinuousLinearMap.comp_apply
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * u))
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x) w')
  have hcongr :
      (su2ParamMetric hε.ne' hβ.ne').inner (f₁ (f₂ x))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x v)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (f₁ ∘ f₂) x w') =
        (su2ParamMetric hε.ne' hβ.ne').inner (p.1 * (x * u))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * u)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x v))
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₁ (x * u)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x w')) :=
    congrArg₂ (fun y z ↦ (su2ParamMetric hε.ne' hβ.ne').inner (p.1 * (x * u)) y z) hTv hTw
  have hl := su2ParamMetric_inner_mfderiv_mul_left hε.ne' hβ.ne'
    p.1 (x * u)
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x v)
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) f₂ x w')
  have hr := su2ParamMetric_inner_mfderiv_mul_right_of_ad_inv hε.ne' hβ.ne' u
    (fun a c ↦ by
      have hu_inv : u⁻¹ = w * TauCeti.SU2.torusHom p.2 * w⁻¹ := by
        simp [u, mul_assoc]
      rw [hu_inv]
      exact hw_ad p.2 a c)
    x v w'
  exact hcongr.trans (hl.trans hr)

private def twistedBergerIsomElem {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (w : TauCeti.SU2)
    (hw_ad : ∀ (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      su2ParamBilin ε β
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) a)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) c) =
        su2ParamBilin ε β a c)
    (p : TauCeti.SU2 × Circle) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 :=
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  have hi (z : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) z) :
      inner ℝ a b = (su2ParamMetric hε.ne' hβ.ne').inner z a b :=
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle (su2ParamMetric hε.ne' hβ.ne') z a b
  { toFun := twistedBergerActionFun w p
    invFun := twistedBergerActionFun w p⁻¹
    left_inv := fun h ↦ by
      simp only [twistedBergerActionFun_apply, Prod.fst_inv, Prod.snd_inv, map_inv, inv_inv]
      group
    right_inv := fun h ↦ by
      simp only [twistedBergerActionFun_apply, Prod.fst_inv, Prod.snd_inv, map_inv, inv_inv]
      group
    contMDiff_toFun := contMDiff_const.mul (contMDiff_id.mul contMDiff_const)
    contMDiff_invFun := contMDiff_const.mul (contMDiff_id.mul contMDiff_const)
    inner_mfderiv' := fun x v w' ↦
      (hi _ _ _).trans ((twistedBerger_inner_mfderiv hε hβ w hw_ad p x v w').trans
        (hi x v w').symm) }

private theorem twistedBergerIsomElem_apply {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (w : TauCeti.SU2)
    (hw_ad : ∀ (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      su2ParamBilin ε β
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) a)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) c) =
        su2ParamBilin ε β a c)
    (p : TauCeti.SU2 × Circle) (h : TauCeti.SU2) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    twistedBergerIsomElem hε hβ w hw_ad p h = twistedBergerActionFun w p h := by
  intro _
  rfl

private def conjTorusIsomHom {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (w : TauCeti.SU2)
    (hw_ad : ∀ (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      su2ParamBilin ε β
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) a)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) c) =
        su2ParamBilin ε β a c) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 :=
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  { toFun := twistedBergerIsomElem hε hβ w hw_ad
    map_one' := TauCeti.RiemannianIsometry.ext fun h ↦
      (twistedBergerIsomElem_apply hε hβ w hw_ad 1 h).trans
        ((by simp [twistedBergerActionFun_apply] :
            twistedBergerActionFun w (1 : TauCeti.SU2 × Circle) h = h).trans
          (TauCeti.RiemannianIsometry.one_apply (I := 𝓘(ℝ, su2ModelSpace)) h).symm)
    map_mul' := fun p₁ p₂ ↦ TauCeti.RiemannianIsometry.ext fun h ↦
      have h1 := twistedBergerIsomElem_apply hε hβ w hw_ad (p₁ * p₂) h
      have h2 : twistedBergerActionFun w (p₁ * p₂) h =
          twistedBergerActionFun w p₁ (twistedBergerActionFun w p₂ h) := by
        simp only [twistedBergerActionFun_apply, Prod.fst_mul, Prod.snd_mul, map_mul,
          _root_.mul_inv_rev]
        group
      have h3 : twistedBergerActionFun w p₁ (twistedBergerActionFun w p₂ h) =
          twistedBergerIsomElem hε hβ w hw_ad p₁ (twistedBergerIsomElem hε hβ w hw_ad p₂ h) :=
        (congrArg (fun x ↦ twistedBergerActionFun w p₁ x)
          (twistedBergerIsomElem_apply hε hβ w hw_ad p₂ h).symm).trans
          (twistedBergerIsomElem_apply hε hβ w hw_ad p₁ _).symm
      have h4 : twistedBergerIsomElem hε hβ w hw_ad p₁ (twistedBergerIsomElem hε hβ w hw_ad p₂ h) =
          (twistedBergerIsomElem hε hβ w hw_ad p₁ *
            twistedBergerIsomElem hε hβ w hw_ad p₂) h :=
        (TauCeti.RiemannianIsometry.mul_apply (I := 𝓘(ℝ, su2ModelSpace))
          (twistedBergerIsomElem hε hβ w hw_ad p₁)
          (twistedBergerIsomElem hε hβ w hw_ad p₂) h).symm
      h1.trans (h2.trans (h3.trans h4)) }

private theorem conjTorusIsomHom_faithful {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (w : TauCeti.SU2)
    (hw_ad : ∀ (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      su2ParamBilin ε β
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) a)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
            (w * TauCeti.SU2.torusHom z * w⁻¹) c) =
        su2ParamBilin ε β a c) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    Function.Injective (fun g : TauCeti.SU2 ↦ conjTorusIsomHom hε hβ w hw_ad (g, 1)) ∧
      Function.Injective (fun z : Circle ↦ conjTorusIsomHom hε hβ w hw_ad (1, z)) ∧
      ∀ (g : TauCeti.SU2) (z : Circle),
        Commute (conjTorusIsomHom hε hβ w hw_ad (g, 1))
          (conjTorusIsomHom hε hβ w hw_ad (1, z)) := by
  dsimp only
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ g₂ h
    have h1 : (conjTorusIsomHom hε hβ w hw_ad (g₁, 1)) (1 : TauCeti.SU2) =
        (conjTorusIsomHom hε hβ w hw_ad (g₂, 1)) (1 : TauCeti.SU2) :=
      DFunLike.congr_fun h (1 : TauCeti.SU2)
    change twistedBergerIsomElem hε hβ w hw_ad (g₁, 1) 1 =
      twistedBergerIsomElem hε hβ w hw_ad (g₂, 1) 1 at h1
    rw [twistedBergerIsomElem_apply, twistedBergerIsomElem_apply] at h1
    simpa [twistedBergerActionFun_apply] using h1
  · intro z₁ z₂ h
    have h1 : (conjTorusIsomHom hε hβ w hw_ad (1, z₁)) (1 : TauCeti.SU2) =
        (conjTorusIsomHom hε hβ w hw_ad (1, z₂)) (1 : TauCeti.SU2) :=
      DFunLike.congr_fun h (1 : TauCeti.SU2)
    change twistedBergerIsomElem hε hβ w hw_ad (1, z₁) 1 =
      twistedBergerIsomElem hε hβ w hw_ad (1, z₂) 1 at h1
    rw [twistedBergerIsomElem_apply, twistedBergerIsomElem_apply] at h1
    simp only [twistedBergerActionFun_apply, one_mul] at h1
    have h2 : (TauCeti.SU2.torusHom z₁)⁻¹ = (TauCeti.SU2.torusHom z₂)⁻¹ :=
      mul_left_cancel (mul_right_cancel h1)
    exact TauCeti.SU2.torusHom_injective (inv_injective h2)
  · intro g z
    exact ((map_mul (conjTorusIsomHom hε hβ w hw_ad) (g, 1) (1, z)).symm.trans
      (congrArg (conjTorusIsomHom hε hβ w hw_ad)
        (Prod.ext ((mul_one g).trans (one_mul g).symm)
          ((one_mul z).trans (mul_one z).symm)))).trans
      (map_mul (conjTorusIsomHom hε hβ w hw_ad) (1, z) (g, 1))

private theorem su2ParamBilin_conj_torus_of_so3 {ε β : ℝ}
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (w : TauCeti.SU2)
    (hw : (TauCeti.SU2.toSO3 w : Matrix (Fin 3) (Fin 3) ℝ) = Q)
    (hinv : ∀ (z : Circle) (x y : Fin 3 → ℝ),
      let M := Q * (TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z) : Matrix (Fin 3) (Fin 3) ℝ) * Qᵀ
      ε ^ 2 * ((M *ᵥ x) 0 * (M *ᵥ y) 0) + β ^ 2 * ((M *ᵥ x) 1 * (M *ᵥ y) 1) +
          (M *ᵥ x) 2 * (M *ᵥ y) 2 =
        ε ^ 2 * (x 0 * y 0) + β ^ 2 * (x 1 * y 1) + x 2 * y 2)
    (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    su2ParamBilin ε β
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
          (w * TauCeti.SU2.torusHom z * w⁻¹) a)
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
          (w * TauCeti.SU2.torusHom z * w⁻¹) c) =
      su2ParamBilin ε β a c := by
  let x := su2PauliTangentEquiv.symm a
  let y := su2PauliTangentEquiv.symm c
  have ha_eq : a = su2PauliTangentEquiv x := (su2PauliTangentEquiv.apply_symm_apply a).symm
  have hc_eq : c = su2PauliTangentEquiv y := (su2PauliTangentEquiv.apply_symm_apply c).symm
  have had1 :
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
          (w * TauCeti.SU2.torusHom z * w⁻¹) a =
        su2PauliTangentEquiv
          ((TauCeti.SU2.toSO3 (w * TauCeti.SU2.torusHom z * w⁻¹) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) :=
    (congrArg (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
      (w * TauCeti.SU2.torusHom z * w⁻¹)) ha_eq).trans
      (su2PauliTangentEquiv_adjoint (w * TauCeti.SU2.torusHom z * w⁻¹) x)
  have had2 :
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
          (w * TauCeti.SU2.torusHom z * w⁻¹) c =
        su2PauliTangentEquiv
          ((TauCeti.SU2.toSO3 (w * TauCeti.SU2.torusHom z * w⁻¹) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) :=
    (congrArg (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
      (w * TauCeti.SU2.torusHom z * w⁻¹)) hc_eq).trans
      (su2PauliTangentEquiv_adjoint (w * TauCeti.SU2.torusHom z * w⁻¹) y)
  have hw_inv : (↑((TauCeti.SU2.toSO3 w)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) = Qᵀ :=
    congrArg (·ᵀ) hw
  have hM :
      (TauCeti.SU2.toSO3 (w * TauCeti.SU2.torusHom z * w⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) =
        Q * (TauCeti.SU2.toSO3 (TauCeti.SU2.torusHom z) : Matrix (Fin 3) (Fin 3) ℝ) * Qᵀ := by
    rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, hw, hw_inv]
  rw [had1, had2, hM, su2ParamBilin_pauli_t11, su2ParamBilin_apply]
  exact hinv z x y

/-- Every Berger sphere parameter pair ($\beta = 1$, $\varepsilon = 1$, or $\varepsilon = \beta$)
admits an explicit group homomorphism $\mathrm{SU}(2) \times \mathrm{U}(1) \to^* \mathrm{Isom}$
whose $\mathrm{SU}(2)$ and $\mathrm{U}(1)$ factors embed faithfully and commute. -/
theorem exists_su2U1Isom_of_isBergerSphereParams {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hberger : IsBergerSphereParams ε β) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
      Function.Injective (fun g : TauCeti.SU2 ↦ Φ (g, 1)) ∧
        Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
        ∀ (g : TauCeti.SU2) (z : Circle), Commute (Φ (g, 1)) (Φ (1, z)) := by
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  rw [isBergerSphereParams_iff] at hberger
  rcases hberger with hβ1 | hε1 | hεβ
  · refine Exists.elim (TauCeti.SU2.toSO3_surjective ⟨rotCycle120, rotCycle120_mem_so3⟩)
        fun w hw ↦ ?_
    have hw_coe : (TauCeti.SU2.toSO3 w : Matrix (Fin 3) (Fin 3) ℝ) = rotCycle120 :=
      congrArg Subtype.val hw
    have hwa : ∀ (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
        su2ParamBilin ε β
            (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
              (w * TauCeti.SU2.torusHom z * w⁻¹) a)
            (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
              (w * TauCeti.SU2.torusHom z * w⁻¹) c) =
          su2ParamBilin ε β a c :=
      su2ParamBilin_conj_torus_of_so3 rotCycle120 w hw_coe fun z x y ↦ by
        simpa only [hβ1] using rotCycle120_bilin_invar ε z x y
    exact ⟨conjTorusIsomHom hε hβ w hwa, conjTorusIsomHom_faithful hε hβ w hwa⟩
  · refine Exists.elim (TauCeti.SU2.toSO3_surjective ⟨rotCycle201, rotCycle201_mem_so3⟩)
        fun w hw ↦ ?_
    have hw_coe : (TauCeti.SU2.toSO3 w : Matrix (Fin 3) (Fin 3) ℝ) = rotCycle201 :=
      congrArg Subtype.val hw
    have hwa : ∀ (z : Circle) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
        su2ParamBilin ε β
            (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
              (w * TauCeti.SU2.torusHom z * w⁻¹) a)
            (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace))
              (w * TauCeti.SU2.torusHom z * w⁻¹) c) =
          su2ParamBilin ε β a c :=
      su2ParamBilin_conj_torus_of_so3 rotCycle201 w hw_coe fun z x y ↦ by
        simpa only [hε1] using rotCycle201_bilin_invar β z x y
    exact ⟨conjTorusIsomHom hε hβ w hwa, conjTorusIsomHom_faithful hε hβ w hwa⟩
  · subst hεβ
    exact ⟨bergerSU2U1Isom hε, bergerSU2U1Isom_faithful_factors hε⟩

private theorem theorem1_1_alg
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L)
    {c₁ c₂ c₃ : ℝ} (hm_mil : LieAlgebra.IsMilnorBasis E c₁ c₂ c₃)
    {ε β m Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hm : 0 < m)
    (ξ : L) (halg : IsAlgebraicNearHorizon ξ m Λ 0 0)
    (hlie0 : ∀ u v : L, algLieDerivMetric ξ u v = 0)
    (hric_vals : LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ ε β ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ ε β ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ ε β) :
    (∀ i j : Fin 3, i ≠ j → ⟪ξ, E i⟫ * ⟪ξ, E j⟫ = 0) ∧
      (IsBergerSphereParams ε β ∨
        (β ^ 2 = 1 - ε ^ 2 ∧ ∀ a c : L, algLieDerivMetric (E 2) a c = 0)) := by
  have heq224 (u v : L) :
      LieAlgebra.metricRicci u v = Λ * ⟪u, v⟫ + (1 / m : ℝ) * (⟪ξ, u⟫ * ⟪ξ, v⟫) := by
    have he := halg.2.2 u v
    rw [← algLieDerivMetric_def, hlie0 u v] at he
    simp only [mul_zero, add_zero] at he
    linarith
  have heq225 (i j : Fin 3) (hij : i ≠ j) : ⟪ξ, E i⟫ * ⟪ξ, E j⟫ = 0 := by
    have he := heq224 (E i) (E j)
    rw [hm_mil.metricRicci_eq_zero_of_ne hij, E.inner_eq_zero hij] at he
    have hmul : (1 / m : ℝ) * (⟪ξ, E i⟫ * ⟪ξ, E j⟫) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero hm.ne')
  have hdiag_eq (i : Fin 3) :
      LieAlgebra.metricRicci (E i) (E i) = Λ + (1 / m : ℝ) * (⟪ξ, E i⟫ ^ 2) := by
    have he := heq224 (E i) (E i)
    rw [E.inner_eq_one i] at he
    linarith [sq (⟪ξ, E i⟫)]
  refine ⟨heq225, ?_⟩
  by_cases hx0 : ⟪ξ, E 0⟫ = 0
  · by_cases hx1 : ⟪ξ, E 1⟫ = 0
    · have hr12 : ricciEigenvalue₁ ε β = ricciEigenvalue₂ ε β := by
        rw [← hric_vals.1, ← hric_vals.2.1, hdiag_eq 0, hdiag_eq 1, hx0, hx1]
      rcases lemma2_2 hε0 hε1 hβ0 hβ1 (Or.inr (Or.inr hr12)) with hb | ⟨hsum, hr0, _, hr8⟩
      · exact Or.inl hb
      · by_cases hx2 : ⟪ξ, E 2⟫ = 0
        · exfalso
          have hΛ0 : Λ = 0 := by
            have h0 := hdiag_eq 0
            rw [hric_vals.1, hr0, hx0] at h0
            linarith
          have h8 := hdiag_eq 2
          rw [hric_vals.2.2, hr8, hΛ0, hx2] at h8
          norm_num at h8
        · right
          have hrepr : ξ = ⟪ξ, E 2⟫ • E 2 := by
            have hr := (E.sum_repr' ξ).symm
            rw [Fin.sum_univ_three, real_inner_comm ξ (E 0), hx0,
              real_inner_comm ξ (E 1), hx1, real_inner_comm ξ (E 2)] at hr
            simpa only [zero_smul, zero_add] using hr
          refine ⟨hsum, fun a c ↦ ?_⟩
          have h0 := hlie0 a c
          have hsc : algLieDerivMetric ξ a c = ⟪ξ, E 2⟫ * algLieDerivMetric (E 2) a c := by
            conv_lhs => rw [hrepr]
            rw [algLieDerivMetric_def, algLieDerivMetric_def,
              LieAlgebra.metricLeviCivita_smul_right, LieAlgebra.metricLeviCivita_smul_right,
              real_inner_smul_left, real_inner_smul_right]
            ring
          rw [hsc] at h0
          exact (mul_eq_zero.mp h0).resolve_left hx2
    · have hx2 : ⟪ξ, E 2⟫ = 0 :=
        (mul_eq_zero.mp (heq225 1 2 (by decide))).resolve_left hx1
      have hr13 : ricciEigenvalue₁ ε β = ricciEigenvalue₃ ε β := by
        rw [← hric_vals.1, ← hric_vals.2.2, hdiag_eq 0, hdiag_eq 2, hx0, hx2]
      rcases lemma2_2 hε0 hε1 hβ0 hβ1 (Or.inr (Or.inl hr13)) with hb | ⟨_, _, _, hr8⟩
      · exact Or.inl hb
      · exfalso
        have h0 := hdiag_eq 0
        rw [hric_vals.1, hx0] at h0
        have h8 := hdiag_eq 2
        rw [hric_vals.2.2, hr8, hx2] at h8
        linarith
  · have hx1 : ⟪ξ, E 1⟫ = 0 :=
      (mul_eq_zero.mp (heq225 0 1 (by decide))).resolve_left hx0
    have hx2 : ⟪ξ, E 2⟫ = 0 :=
      (mul_eq_zero.mp (heq225 0 2 (by decide))).resolve_left hx0
    have hr23 : ricciEigenvalue₂ ε β = ricciEigenvalue₃ ε β := by
      rw [← hric_vals.2.1, ← hric_vals.2.2, hdiag_eq 1, hdiag_eq 2, hx1, hx2]
    rcases lemma2_2 hε0 hε1 hβ0 hβ1 (Or.inl hr23) with hb | ⟨_, _, _, hr8⟩
    · exact Or.inl hb
    · exfalso
      have h1 := hdiag_eq 1
      rw [hric_vals.2.1, hx1] at h1
      have h8 := hdiag_eq 2
      rw [hric_vals.2.2, hr8, hx2] at h8
      linarith

private theorem lieGroup_ricciTensor_mulInvariant_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun z : G ↦ TangentSpace I z)]
    [IsContMDiffRiemannianBundle I ∞ E (fun z : G ↦ TangentSpace I z)]
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    (g : G) (a c : TangentSpace I (1 : G)) :
    (CovariantDerivative.leviCivitaConnection I G).ricciTensor g
        (mulInvariantVectorField a g) (mulInvariantVectorField c g) =
      (CovariantDerivative.leviCivitaConnection I G).ricciTensor 1 a c := by
  let Φ : Diffeomorph I I G G ∞ :=
    { toFun := (g * ·)
      invFun := (g⁻¹ * ·)
      left_inv := fun x ↦ inv_mul_cancel_left g x
      right_inv := fun x ↦ mul_inv_cancel_left g x
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  have hiso : TauCeti.IsLocalRiemannianIsometry I I (fun y : G ↦ g * y) :=
    ⟨contMDiff_const.mul contMDiff_id, fun x ↦ Φ.isInvertible_mfderiv (by simp),
      fun x u v ↦ TauCeti.inner_mfderiv_mul_left_of_inner_mulInvariantVectorField hL g x u v⟩
  have h1 := hiso.ricciTensor_mfderiv 1 a c
  have hbin : ∀ {x₁ x₂ : G} (hx : x₁ = x₂)
      {u₁ : TangentSpace I x₁} {u₂ : TangentSpace I x₂} (hu : HEq u₁ u₂)
      {v₁ : TangentSpace I x₁} {v₂ : TangentSpace I x₂} (hv : HEq v₁ v₂),
      (CovariantDerivative.leviCivitaConnection I G).ricciTensor x₁ u₁ v₁ =
        (CovariantDerivative.leviCivitaConnection I G).ricciTensor x₂ u₂ v₂ := by
    intro x₁ x₂ hx u₁ u₂ hu v₁ v₂ hv
    subst hx
    rw [eq_of_heq hu, eq_of_heq hv]
  exact (h1.symm.trans (hbin (mul_one g)
    (heq_of_eq (GroupLieAlgebra.mulInvariantVectorField_apply a g).symm)
    (heq_of_eq (GroupLieAlgebra.mulInvariantVectorField_apply c g).symm))).symm

private theorem theorem1_1_normalForm_split {ε β m Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hm : 0 < m)
    (ξ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2))
    (hL :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      ∀ (g : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
        ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫)
    (hnh' :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField ξ) m Λ 0 (fun _ ↦ 0))
    (hkill_linv :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField ξ)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
    (∀ i j : Fin 3, i ≠ j →
      ⟪ξ, su2ParamMilnorBasis hε0 hβ0 i⟫ * ⟪ξ, su2ParamMilnorBasis hε0 hβ0 j⟫ = 0) ∧
    (IsBergerSphereParams ε β ∨
      (β ^ 2 = 1 - ε ^ 2 ∧
        ∀ g : TauCeti.SU2, ∀ a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
          TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace)
            (mulInvariantVectorField (su2PauliBasis 2)) g
            (mulInvariantVectorField a g) (mulInvariantVectorField c g) = 0)) := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
  dsimp only at hL hnh' hkill_linv
  let _ := LieAlgebra.normedLieRingTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ := LieAlgebra.finiteDimensionalTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have halg : IsAlgebraicNearHorizon ξ m Λ 0 0 :=
    (isNearHorizonGeometry_mulInvariant_iff hL ξ m Λ 0 (fun _ ↦ 0) (fun _ _ _ ↦ rfl)).mp hnh'
  have hlie0 : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      algLieDerivMetric ξ u v = 0 := fun u v ↦ by
    have hld := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL ξ u v 1
    dsimp only at hld
    rw [← hld]
    have h0 := (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hkill_linv).2 1
    rw [h0]; rfl
  have hmilnor := su2ParamMilnorBasis_isMilnor hε0 hβ0
  have hric_vals := su2ParamMilnorBasis_metricRicci hε0 hβ0
  dsimp only at hmilnor hric_vals
  obtain ⟨heq225, hcase⟩ := theorem1_1_alg (su2ParamMilnorBasis hε0 hβ0) hmilnor
    hε0 hε1 hβ0 hβ1 hm ξ halg hlie0 hric_vals
  refine ⟨heq225, ?_⟩
  rcases hcase with hb | ⟨hsum, halg_e2⟩
  · exact Or.inl hb
  · refine Or.inr ⟨hsum, fun g a c ↦ ?_⟩
    have hE2 := (su2ParamMilnorBasis_apply hε0 hβ0).2.2
    dsimp only at hE2
    have hld := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric
      hL (su2PauliBasis 2) a c g
    dsimp only at hld
    exact hld.trans ((congrArg (fun z ↦ algLieDerivMetric z a c) hE2).symm.trans (halg_e2 a c))

private theorem theorem1_1_normalForm_alg {ε β m Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hm : 0 < m)
    (ξ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2))
    (hL :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      ∀ (g : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
        ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫)
    (hnh' :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField ξ) m Λ 0 (fun _ ↦ 0))
    (hkill_linv :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField ξ)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
    (∀ i j : Fin 3, i ≠ j →
      ⟪ξ, su2ParamMilnorBasis hε0 hβ0 i⟫ * ⟪ξ, su2ParamMilnorBasis hε0 hβ0 j⟫ = 0) ∧
    IsBergerSphereParams ε β := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
  dsimp only at hL hnh' hkill_linv
  have halg_split := theorem1_1_normalForm_split hε0 hε1 hβ0 hβ1 hm ξ hL hnh' hkill_linv
  dsimp only at halg_split
  refine ⟨halg_split.1, ?_⟩
  rcases halg_split.2 with hb | ⟨hsum, hlie_e3⟩
  · exact hb
  · have hE3_kill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField (su2PauliBasis 2)) := by
      rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero]
      refine ⟨contMDiff_mulInvariantVectorField_infty _, fun g ↦ ?_⟩
      ext u v
      obtain ⟨a, ha⟩ := TauCeti.exists_mulInvariantVectorField_eq u
      obtain ⟨c, hc⟩ := TauCeti.exists_mulInvariantVectorField_eq v
      rw [← ha, ← hc]
      exact hlie_e3 g a c
    exact (lemma2_3 hε0 hβ0 hsum hE3_kill).2.2

/-- **Theorem 1.1 (`\label{theorem1.1}`, `\label{eq2.24}`–`\label{eq2.25}`)**: normal-form case:
let $(\mathrm{SU}(2), \gamma, X)$ solve the extreme ($\kappa = 0$) near-horizon geometry equation
`\label{eq1.1}` with $m > 0$ and $\gamma = \mathrm{su2ParamMetric}\,\varepsilon\,\beta$
($\varepsilon, \beta \in (0, 1]$). Then $X$ is left-invariant and Killing, has at most one nonzero
Milnor-frame component, $\gamma$ is a Berger sphere metric, and $\mathrm{Isom}(\mathrm{SU}(2),
\gamma)$ contains commuting faithful $\mathrm{SU}(2)$ and $\mathrm{U}(1)$ subgroups. -/
theorem theorem1_1_normalForm {ε β m Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hm : 0 < m)
    (X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g)
    (hnh :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ 0 (fun _ ↦ 0)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε0.ne' hβ0.ne').toRiemannianMetric⟩
    (∀ g : TauCeti.SU2, X g = mulInvariantVectorField (X 1) g) ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      (∀ i j : Fin 3, i ≠ j →
        ⟪X 1, su2ParamMilnorBasis hε0 hβ0 i⟫ * ⟪X 1, su2ParamMilnorBasis hε0 hβ0 j⟫ = 0) ∧
      IsBergerSphereParams ε β ∧
      IsBergerSphereMetric (su2ParamMetric hε0.ne' hβ0.ne') ∧
      ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
        Function.Injective (fun g : TauCeti.SU2 ↦ Φ (g, 1)) ∧
          Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
          ∀ (g : TauCeti.SU2) (z : Circle), Commute (Φ (g, 1)) (Φ (1, z)) := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε0.ne' hβ0.ne')
  dsimp only at hnh
  have _ : CompactSpace TauCeti.SU2 := su2_compactSpace
  have _ : ConnectedSpace TauCeti.SU2 := su2_connectedSpace
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε0.ne' hβ0.ne'
  have hnh_body : IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ 0 (fun _ ↦ 0) := hnh
  have hq : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X g
          (mulInvariantVectorField a g) (mulInvariantVectorField c g) -
        (1 / m : ℝ) * (⟪X g, mulInvariantVectorField a g⟫ * ⟪X g, mulInvariantVectorField c g⟫) =
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) X 1 a c -
        (1 / m : ℝ) * (⟪X 1, a⟫ * ⟪X 1, c⟫) := by
    intro g a c
    have heqg := hnh_body.equation g (mulInvariantVectorField a g) (mulInvariantVectorField c g)
    have heq1 := hnh_body.equation 1 a c
    have hric_eq := lieGroup_ricciTensor_mulInvariant_eq_one hL g a c
    have hL_eq := hL g a c
    have hrhs : Λ * ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ +
        0 * (0 : ℝ) = Λ * ⟪a, c⟫ := by
      rw [hL_eq, mul_zero, add_zero]
    rw [hric_eq] at heqg
    linarith [heqg.trans hrhs, heq1]
  have hX_linv : ∀ g : TauCeti.SU2, X g = mulInvariantVectorField (X 1) g :=
    lemma2_8 hL su2_finrank hm.ne' X hnh.contMDiff_field hq
  have hX_fun : X = mulInvariantVectorField (X 1) := funext hX_linv
  have hnh' : IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (X 1)) m Λ 0 (fun _ ↦ 0) :=
    hX_fun ▸ hnh
  have hkill_linv : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (X 1)) :=
    proposition2_7_manifold hL
      (let _ := LieAlgebra.normedLieRingTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace)
      (X 1) m Λ 0 (fun _ ↦ 0) (fun _ _ _ ↦ rfl) hnh' (by simp)
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X :=
    hX_fun ▸ hkill_linv
  have hres := theorem1_1_normalForm_alg hε0 hε1 hβ0 hβ1 hm (X 1) hL hnh' hkill_linv
  dsimp only at hres
  obtain ⟨hcomp, hberger⟩ := hres
  exact ⟨hX_linv, hkill, hcomp, hberger,
    IsBergerSphereMetric.of_params hε0 hε1 hβ0 hβ1 hberger,
    exists_su2U1Isom_of_isBergerSphereParams hε0 hβ0 hberger⟩

private theorem su2_tangent_vec_eq_of_eq
    (V : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    {x y : TauCeti.SU2} (h : x = y) :
    HEq (V x) (V y) := by
  subst h; rfl

private theorem su2_leftInvariant_bundle
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (x : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫ := by
  intro _ x a b
  rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g,
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g]
  exact su2_leftInvariant_inner_mulInvariant_of_mul_left g hleft x a b

private theorem nh_homothety_pullback_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c m Λ : ℝ} (hc : 0 < c) (Φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hg : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * g₀.inner (Φ x) (mfderiv I I Φ x u) (mfderiv I I Φ x v))
    (X : Π x : M, TangentSpace I x)
    (hnh :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g₁
      IsNearHorizonGeometry I X m Λ 0 (fun _ ↦ 0)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g₀
    IsNearHorizonGeometry I
      (VectorField.mpullback I I Φ.symm (c • X)) m (c * Λ) 0 (fun _ ↦ 0) := by
  have hinj : ∀ x : M, Function.Injective (mfderiv I I Φ x) :=
    fun x ↦ (mfderiv_diffeomorph_bijective Φ x).1
  let gpull := g₀.pullback Φ (Φ.contMDiff.of_le (by simp)) hinj
  have hgp_eq : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * gpull.inner x u v := fun x u v ↦ by
    rw [hg x u v, g₀.pullback_inner Φ (Φ.contMDiff.of_le (by simp)) hinj x u v]
  have hnh_pull :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gpull.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle gpull
      IsNearHorizonGeometry I (c • X) m (c * Λ) 0 (fun _ ↦ 0) :=
    (isNearHorizonGeometry_iff_of_inner_eq_const_mul gpull g₁ hc hgp_eq X m Λ 0
      (fun _ ↦ 0)).mp hnh
  have hnh_Y_raw := (isNearHorizonGeometry_pullback_iff g₀ Φ (c • X) m (c * Λ) 0
    (fun _ ↦ 0)).mp hnh_pull
  have hBzero : pushforwardBilin Φ (fun (_ : M) ↦
      (0 : TangentSpace I _ →ₗ[ℝ] TangentSpace I _ →ₗ[ℝ] ℝ)) = fun _ ↦ 0 := by
    ext x u v; simp
  exact hBzero ▸ hnh_Y_raw

private theorem conj_isom_factor_inj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {K P : Type*} [Group P] (ι : K → P)
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Φ : Diffeomorph I I M M ∞)
    (Ψ₀ :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
      P →* TauCeti.Isom I M)
    (Ψ :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
      P →* TauCeti.Isom I M)
    (hΨ_apply : ∀ (p : P) (x : M),
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
       Ψ p x) =
      Φ.symm
        ((let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
          Ψ₀ p (Φ x))))
    (hinj :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
      Function.Injective (fun k ↦ Ψ₀ (ι k))) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    Function.Injective (fun k ↦ Ψ (ι k)) := by
  intro _ k₁ k₂ hk
  apply hinj
  let instRB0 : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
  let _ := instRB0
  refine TauCeti.RiemannianIsometry.ext fun y ↦ Φ.symm.injective ?_
  have h1 :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
       Ψ (ι k₁) (Φ.symm y)) =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
       Ψ (ι k₂) (Φ.symm y)) :=
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    DFunLike.congr_fun hk (Φ.symm y)
  have ha1 := hΨ_apply (ι k₁) (Φ.symm y)
  have ha2 := hΨ_apply (ι k₂) (Φ.symm y)
  have hc1 : Φ.symm (Ψ₀ (ι k₁) (Φ (Φ.symm y))) = Φ.symm (Ψ₀ (ι k₁) y) :=
    congrArg (fun z ↦ Φ.symm (Ψ₀ (ι k₁) z)) (Φ.apply_symm_apply y)
  have hc2 : Φ.symm (Ψ₀ (ι k₂) (Φ (Φ.symm y))) = Φ.symm (Ψ₀ (ι k₂) y) :=
    congrArg (fun z ↦ Φ.symm (Ψ₀ (ι k₂) z)) (Φ.apply_symm_apply y)
  exact hc1.symm.trans (ha1.symm.trans (h1.trans (ha2.trans hc2)))

/-- **Theorem 1.1, general left-invariant metric**: let
$(\mathrm{SU}(2), \gamma, X)$ be a solution of `\label{eq1.1}` with $\kappa = 0$ and $m > 0$,
where $\gamma$ is any smooth left-invariant Riemannian metric on `TauCeti.SU2`. Then $X$ is
left-invariant and a Killing vector field, $\gamma$ is a Berger sphere metric
(`IsBergerSphereMetric`), and the isometry group of $(\mathrm{SU}(2), \gamma)$ contains commuting
faithful $\mathrm{SU}(2)$ and $\mathrm{U}(1)$ subgroups. -/
theorem theorem1_1
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w)
    {m Λ : ℝ} (hm : 0 < m)
    (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hnh :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X m Λ 0 (fun _ ↦ 0)) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g.toRiemannianMetric⟩
    (∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      IsBergerSphereMetric g ∧
      ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
        Function.Injective (fun s : TauCeti.SU2 ↦ Φ (s, 1)) ∧
          Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
          ∀ (s : TauCeti.SU2) (z : Circle), Commute (Φ (s, 1)) (Φ (1, z)) := by
  refine Exists.elim (exists_normalForm_metric_su2 g hleft) fun ε h1 ↦
    Exists.elim h1 fun β h2 ↦ Exists.elim h2 fun c h3 ↦ Exists.elim h3 fun g₀ h4 ↦
    Exists.elim h4 fun hε0 h5 ↦ Exists.elim h5 fun hβ0 h6 ↦ ?_
  have hεβ : ε ≤ β := h6.1
  have hβ1 : β ≤ 1 := h6.2.1
  have hc0 : 0 < c := h6.2.2.1
  have hg := h6.2.2.2
  have hε1 : ε ≤ 1 := le_trans hεβ hβ1
  let Φ := TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, su2ModelSpace)) (n := ∞) g₀⁻¹
  let g₀M := su2ParamMetric hε0.ne' hβ0.ne'
  let Y := VectorField.mpullback 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm (c • X)
  have hnh_Y :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g₀M.toRiemannianMetric⟩
      have _ := Bundle.instIsContMDiffRiemannianBundle g₀M
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) Y m (c * Λ) 0 (fun _ ↦ 0) :=
    nh_homothety_pullback_zero g₀M g hc0 Φ hg X hnh
  have hnf := theorem1_1_normalForm hε0 hε1 hβ0 hβ1 hm Y hnh_Y
  have hY_linv := hnf.1
  have hberger : IsBergerSphereParams ε β := hnf.2.2.2.1
  refine Exists.elim hnf.2.2.2.2.2 fun Ψ₀ hΨ₀ ↦ ?_
  have hΨ_su2 := hΨ₀.1
  have hΨ_u1 := hΨ₀.2.1
  let z₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀ (Y 1)
  have hX_linv_c (x : TauCeti.SU2) :
      (c • X) x = mulInvariantVectorField z₀ x := by
    have hinv : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm (Φ x) (Y (Φ x)) =
        (c • X) x :=
      (Diffeomorph.mfderiv_apply_mpullback Φ.symm (by simp) (c • X) (Φ x)).trans
        (eq_of_heq (su2_tangent_vec_eq_of_eq (c • X) (Φ.symm_apply_apply x)))
    have hΦ_cX : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x ((c • X) x) = Y (Φ x) :=
      (mfderiv_diffeomorph_bijective Φ.symm (Φ x)).1
        ((Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x ((c • X) x)).trans hinv.symm)
    have hAd_inv : TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀⁻¹ z₀ =
        Y 1 := by
      dsimp only [z₀]
      rw [← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul,
        inv_mul_cancel, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
    have hΦ_mul : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x
        (mulInvariantVectorField z₀ x) = Y (Φ x) := by
      rw [su2_mfderiv_conjDiffeomorph_mulInvariant g₀⁻¹ x z₀, hAd_inv, hY_linv (Φ x)]
    exact ((mfderiv_diffeomorph_bijective Φ x).1 (hΦ_cX.trans hΦ_mul.symm))
  have hX_linv : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x := by
    have hc_mul (x : TauCeti.SU2) : X x = mulInvariantVectorField (c⁻¹ • z₀) x := by
      have h1 := congrArg (c⁻¹ • ·) (hX_linv_c x)
      simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul] at h1
      rw [h1, mulInvariantVectorField_smul]
      rfl
    have hX1 : X 1 = c⁻¹ • z₀ := by
      simpa only [mulInvariantVectorField_one] using hc_mul 1
    intro x
    rw [hc_mul x, hX1]
  have hkill :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X := by
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g
    have _ : CompactSpace TauCeti.SU2 := su2_compactSpace
    have hX_fun : X = mulInvariantVectorField (X 1) := funext hX_linv
    have hnh' : IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField (X 1)) m Λ 0 (fun _ ↦ 0) := hX_fun ▸ hnh
    exact hX_fun ▸ proposition2_7_manifold (su2_leftInvariant_bundle g hleft)
      (let _ := LieAlgebra.normedLieRingTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
         (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
       TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace)
      (X 1) m Λ 0 (fun _ ↦ 0) (fun _ _ _ ↦ rfl) hnh' (zero_mul _)
  have hberger_g : IsBergerSphereMetric g :=
    IsBergerSphereMetric.of_inner_eq_const_mul_pullback hc0 Φ hg
      (IsBergerSphereMetric.of_params hε0 hε1 hβ0 hβ1 hberger)
  refine Exists.elim
      (let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
         ⟨g₀M.toRiemannianMetric⟩
       exists_isomGroup_conj_of_homothety_pullback g₀M g Φ hg Ψ₀)
      fun Ψ hΨ ↦ ?_
  have hΨ_apply := hΨ.1
  let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
    ⟨g.toRiemannianMetric⟩
  refine ⟨hX_linv, hkill, hberger_g, Ψ,
    conj_isom_factor_inj (fun s : TauCeti.SU2 ↦ (s, 1)) g₀M g Φ Ψ₀ Ψ hΨ_apply hΨ_su2,
    conj_isom_factor_inj (fun z : Circle ↦ (1, z)) g₀M g Φ Ψ₀ Ψ hΨ_apply hΨ_u1,
    fun s z ↦ (by simp [Commute, SemiconjBy] : Commute (s, (1 : Circle)) (1, z)).map Ψ⟩

end Theorem11Section

section Section24MyersPerry

/-- Section 2.4: for an axisymmetric Berger sphere ($\beta = \varepsilon \ne 0$),
the Ricci eigenvalues are $\rho_1 = \rho_2 = \frac{2(2\varepsilon^2 - 1)}{\varepsilon^4}$ and
$\rho_3 = \frac{2}{\varepsilon^4}$. -/
theorem bergerSphere_ricci_diag {ε : ℝ} (hε : ε ≠ 0) :
    ricciEigenvalue₁ ε ε = 2 * (2 * ε ^ 2 - 1) / ε ^ 4 ∧
      ricciEigenvalue₂ ε ε = 2 * (2 * ε ^ 2 - 1) / ε ^ 4 ∧
      ricciEigenvalue₃ ε ε = 2 / ε ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ricciEigenvalue₁_def]; field_simp [hε]; ring
  · rw [ricciEigenvalue₂_def]; field_simp [hε]; ring
  · rw [ricciEigenvalue₃_def]; field_simp [hε]; ring

/-- Section 2.4 (`\label{eq2.26}`–`\label{eq2.27}`, line 417): extreme 5D Myers–Perry–(A)dS
relations ($m = 2$, $\varepsilon = r_+ \in (0, 1]$, $\Lambda = \frac{4}{r_+^2} - \frac{2}{r_+^4}$,
$k^2 = \frac{8}{r_+^4}(1 - r_+^2)$), including $\Lambda \le 2$,
$k^2 = 8\sqrt{1 - \Lambda/2}(1 + \sqrt{1 - \Lambda/2})$, and the Ricci signature trichotomy
across $r_+ = 1/\sqrt{2}$. -/
theorem myersPerry_extreme_relations {r_plus : ℝ} (hr0 : 0 < r_plus) (hr1 : r_plus ≤ 1) :
    let Λ := 4 / r_plus ^ 2 - 2 / r_plus ^ 4
    let k_sq := 8 / r_plus ^ 4 * (1 - r_plus ^ 2)
    ricciEigenvalue₁ r_plus r_plus = Λ ∧
      ricciEigenvalue₂ r_plus r_plus = Λ ∧
      ricciEigenvalue₃ r_plus r_plus = Λ + k_sq / 2 ∧
      ricciEigenvalue₃ r_plus r_plus = 2 / r_plus ^ 4 ∧
      Λ ≤ 2 ∧
      k_sq = 8 * Real.sqrt (1 - Λ / 2) * (1 + Real.sqrt (1 - Λ / 2)) ∧
      (r_plus = 1 / Real.sqrt 2 →
        ricciEigenvalue₁ r_plus r_plus = 0 ∧ 0 < ricciEigenvalue₃ r_plus r_plus) ∧
      (r_plus < 1 / Real.sqrt 2 →
        ricciEigenvalue₁ r_plus r_plus < 0 ∧ 0 < ricciEigenvalue₃ r_plus r_plus) ∧
      (1 / Real.sqrt 2 < r_plus →
        0 < ricciEigenvalue₁ r_plus r_plus ∧ 0 < ricciEigenvalue₃ r_plus r_plus) := by
  intro Λ k_sq
  have hr_ne : r_plus ≠ 0 := hr0.ne'
  obtain ⟨h1, h2, h3⟩ := bergerSphere_ricci_diag hr_ne
  have h1_eq : ricciEigenvalue₁ r_plus r_plus = Λ := by
    rw [h1]; dsimp only [Λ]; field_simp [hr_ne]; ring
  have h2_eq : ricciEigenvalue₂ r_plus r_plus = Λ := by
    rw [h2]; dsimp only [Λ]; field_simp [hr_ne]; ring
  have h3_eq : ricciEigenvalue₃ r_plus r_plus = Λ + k_sq / 2 := by
    rw [h3]; dsimp only [Λ, k_sq]; field_simp [hr_ne]; ring
  have hΛ2 : Λ ≤ 2 := by
    have hsub : 2 - Λ = 2 * (r_plus ^ 2 - 1) ^ 2 / r_plus ^ 4 := by
      dsimp only [Λ]; field_simp [hr_ne]; ring
    have hnonneg : 0 ≤ 2 - Λ := by rw [hsub]; positivity
    linarith
  have hsqrt : Real.sqrt (1 - Λ / 2) = (1 - r_plus ^ 2) / r_plus ^ 2 := by
    have hinside : 1 - Λ / 2 = ((1 - r_plus ^ 2) / r_plus ^ 2) ^ 2 := by
      dsimp only [Λ]; field_simp [hr_ne]; ring
    have hnonneg : 0 ≤ (1 - r_plus ^ 2) / r_plus ^ 2 :=
      div_nonneg (by nlinarith) (sq_nonneg r_plus)
    rw [hinside, Real.sqrt_sq hnonneg]
  have hk_eq : k_sq = 8 * Real.sqrt (1 - Λ / 2) * (1 + Real.sqrt (1 - Λ / 2)) := by
    rw [hsqrt]; dsimp only [k_sq]; field_simp [hr_ne]; ring
  have hr3_pos : 0 < ricciEigenvalue₃ r_plus r_plus := by
    rw [h3]; exact div_pos (by norm_num) (pow_pos hr0 4)
  refine ⟨h1_eq, h2_eq, h3_eq, h3, hΛ2, hk_eq, ?_, ?_, ?_⟩
  · intro heq
    refine ⟨?_, hr3_pos⟩
    rw [h1]
    have hsq : r_plus ^ 2 = 1 / 2 := by
      rw [heq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]; norm_num
  · intro hlt
    refine ⟨?_, hr3_pos⟩
    rw [h1]
    apply div_neg_of_neg_of_pos _ (pow_pos hr0 4)
    have hsq : r_plus ^ 2 < 1 / 2 := by
      have h1' : r_plus ^ 2 < (1 / Real.sqrt 2) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr0, abs_of_pos (by positivity)]; exact hlt)
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1'
    linarith
  · intro hgt
    refine ⟨?_, hr3_pos⟩
    rw [h1]
    apply div_pos _ (pow_pos hr0 4)
    have hsq : 1 / 2 < r_plus ^ 2 := by
      have h1' : (1 / Real.sqrt 2) ^ 2 < r_plus ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr0, abs_of_pos (by positivity)]; exact hgt)
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1'
    linarith

end Section24MyersPerry

end Papers.arxiv_2409_00910
