module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09941.CharacteristicFlows

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rotating-Frame Split Subflows and Strang Residual Decomposition (`arXiv:2406.09941`)

Formalizes the exact non-autonomous spatial and velocity split subflows (`rotPosSubflow`,
`rotVelSubflow`) in the rotating velocity frame, proves velocity-integral density and quasineutral
field invariance, disproves the uninverted `D_ω(s)` display typo on line 744, and establishes the
exact rotating-frame Strang decomposition `rotVlasovFlow = rotStrangFlow + R₁ + R₂ + R₃`.

## Main declarations

- `rotPosSubflow`, `rotVelSubflow`, `particleDensity_rotVelSubflow_pullback`,
  `quasiNeutral_particleDensity_rotVelSubflow_pullback`.
- `paperLine744PosMap`, `erratum_line744_missing_inv_disproof`.
- `rotStrangMidVel`, `rotStrangMidPos`, `rotStrangFlow`, `rotResidualR1`, `rotResidualR2`,
  `rotResidualR3`, `rotResidual`, `rotVlasovFlow_eq_rotStrangFlow_add_rotResidual`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 3.3
  (`\label{subsec:IntegratorsForTheVlasovEquationRotatingFrame}`,
  `\label{num:equ:VlasovEquationCharacteristicsRotatingFrameSplitted}`,
  `\label{num:equ:RotatingGridFlowMapsSplittings}`, `\label{num:equ:ResiduumV1Step}`,
  `\label{num:equ:ResiduumXStep}`, `\label{num:equ:ResiduumV2Step}`, lines 690–862).

## Formalization notes

- Section 3.3, line 744 omits the inverse exponent `${}^{-1}$` on $\mathbf{D}_{\omega_c}(s)$ in the
  spatial split flow display (`erratum_line744_missing_inv_disproof`); formalized with
  `D_ω(s)⁻¹` in `rotPosSubflow`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

/-- Continuity of `s ↦ cyclotronRotEquiv ω s v` for fixed `v`. -/
theorem continuous_rot_apply (ω : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun s : ℝ ↦ cyclotronRotEquiv ω s v) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_cyclotronRotEquiv ω s v).continuousAt

/-- Continuity of `s ↦ (cyclotronRotEquiv ω s).symm v` for fixed `v`. -/
theorem continuous_rot_symm_apply (ω : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun s : ℝ ↦ (cyclotronRotEquiv ω s).symm v) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_cyclotronRotEquiv_symm ω s v).continuousAt

/-- Continuity of `s ↦ cyclotronRotEquiv ω s (V s)` along a continuous curve `V`. -/
theorem continuous_rot_curve (ω : ℝ) {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hV : Continuous V) : Continuous (fun s : ℝ ↦ cyclotronRotEquiv ω s (V s)) := by
  have heq : (fun s : ℝ ↦ cyclotronRotEquiv ω s (V s)) = fun s : ℝ ↦
      (Real.cos (ω * s) * V s 0 - Real.sin (ω * s) * V s 1) • PiLp.single 2 (0 : Fin 3) 1 +
      (Real.sin (ω * s) * V s 0 + Real.cos (ω * s) * V s 1) • PiLp.single 2 (1 : Fin 3) 1 +
      (V s 2) • PiLp.single 2 (2 : Fin 3) 1 := by
    funext s; ext i; fin_cases i <;> simp
  rw [heq]
  have hc (i : Fin 3) : Continuous fun s : ℝ ↦ V s i :=
    (EuclideanSpace.proj i).continuous.comp hV
  have hcos : Continuous fun s : ℝ ↦ Real.cos (ω * s) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin : Continuous fun s : ℝ ↦ Real.sin (ω * s) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact (((((hcos.mul (hc 0)).sub (hsin.mul (hc 1))).smul continuous_const).add
    (((hsin.mul (hc 0)).add (hcos.mul (hc 1))).smul continuous_const)).add
    ((hc 2).smul continuous_const))

/-- Continuity of `s ↦ (cyclotronRotEquiv ω s).symm (V s)` along a continuous curve `V`. -/
theorem continuous_rot_symm_curve (ω : ℝ) {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hV : Continuous V) : Continuous (fun s : ℝ ↦ (cyclotronRotEquiv ω s).symm (V s)) := by
  have heq : (fun s : ℝ ↦ (cyclotronRotEquiv ω s).symm (V s)) =
      fun s : ℝ ↦ cyclotronRotEquiv (-ω) s (V s) := by
    funext s; rw [cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq]
  rw [heq]; exact continuous_rot_curve (-ω) hV

/-- Continuity of the spatial component `s ↦ (rotVlasovFlow qm ω E hE s t₀ z).1`. -/
theorem continuous_rotVlasovFlow_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun s : ℝ ↦ (rotVlasovFlow qm ω E hE s t₀ z).1) :=
  continuous_iff_continuousAt.mpr fun s ↦
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_rotVlasovFlow qm ω E hE s t₀ z)).continuousAt

/-- Continuity of the velocity component `s ↦ (rotVlasovFlow qm ω E hE s t₀ z).2`. -/
theorem continuous_rotVlasovFlow_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun s : ℝ ↦ (rotVlasovFlow qm ω E hE s t₀ z).2) :=
  continuous_iff_continuousAt.mpr fun s ↦
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_rotVlasovFlow qm ω E hE s t₀ z)).continuousAt

/-! ### 1. Rotating-frame split subflows and the line-744 erratum -/

/-- Exact two-time spatial advection subflow `φ_{t₁, t₀}^{[x]}` in the rotating velocity frame,
solving `X'(t) = D_ω(t)⁻¹ V(t)` and `V'(t) = 0`. -/
noncomputable def rotPosSubflow (ω t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1 + ∫ s in t₀..t₁, (cyclotronRotEquiv ω s).symm z.2, z.2)

theorem rotPosSubflow_def (ω t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotPosSubflow ω t₁ t₀ z = (z.1 + ∫ s in t₀..t₁, (cyclotronRotEquiv ω s).symm z.2, z.2) := rfl

@[simp, grind =] theorem rotPosSubflow_fst (ω t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotPosSubflow ω t₁ t₀ z).1 = z.1 + ∫ s in t₀..t₁, (cyclotronRotEquiv ω s).symm z.2 := rfl

@[simp, grind =] theorem rotPosSubflow_snd (ω t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotPosSubflow ω t₁ t₀ z).2 = z.2 := rfl

@[simp, grind =] theorem rotPosSubflow_self (ω t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotPosSubflow ω t₀ t₀ z = z := by
  ext <;> simp [rotPosSubflow_def]

/-- Two-time cocycle law `φ_{t₂, t₁}^{[x]} ∘ φ_{t₁, t₀}^{[x]} = φ_{t₂, t₀}^{[x]}` for
`rotPosSubflow`. -/
theorem rotPosSubflow_comp (ω t₂ t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotPosSubflow ω t₂ t₁ (rotPosSubflow ω t₁ t₀ z) = rotPosSubflow ω t₂ t₀ z := by
  have hc := continuous_rot_symm_apply ω z.2
  refine Prod.ext ?_ rfl
  simp only [rotPosSubflow_fst, rotPosSubflow_snd, add_assoc]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable t₀ t₁) (hc.intervalIntegrable t₁ t₂)]

/-- Every trajectory `t ↦ rotPosSubflow ω t t₀ z` solves the rotating-frame spatial split ODE
`X'(t) = D_ω(t)⁻¹ V(t)`, `V'(t) = 0`. -/
theorem hasDerivAt_rotPosSubflow (ω t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ rotPosSubflow ω t t₀ z)
      ((cyclotronRotEquiv ω t₁).symm (rotPosSubflow ω t₁ t₀ z).2, 0) t₁ := by
  have hint := ((continuous_rot_symm_apply ω z.2).integral_hasStrictDerivAt t₀ t₁).hasDerivAt
  simpa only [rotPosSubflow_def, rotPosSubflow_snd, zero_add] using
    (hint.const_add z.1).prodMk (hasDerivAt_const t₁ z.2)

/-- At vanishing electric field `E = 0`, the exact rotating-frame Vlasov flow `rotVlasovFlow`
coincides identically with `rotPosSubflow`. -/
theorem rotVlasovFlow_zero_field_eq_rotPosSubflow (qm ω : ℝ) {KE : ℝ≥0}
    (hE : LipschitzWith KE (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (t₁ t₀ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVlasovFlow qm ω 0 hE t₁ t₀ z = rotPosSubflow ω t₁ t₀ z := by
  have hsnd : ∀ s, (rotVlasovFlow qm ω 0 hE s t₀ z).2 = z.2 := fun s ↦ by
    rw [rotVlasovFlow_snd_eq_add_integral]; simp
  refine Prod.ext ?_ (hsnd t₁)
  rw [rotVlasovFlow_fst_eq_add_integral, rotPosSubflow_fst]
  simp_rw [hsnd]

/-- Exact two-time velocity advection subflow `φ_{t₁, t₀}^{[v]}` in the rotating velocity frame,
solving `X'(t) = 0` and `V'(t) = D_ω(t) (qm • E(X(t)))`. -/
noncomputable def rotVelSubflow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, z.2 + ∫ s in t₀..t₁, cyclotronRotEquiv ω s (qm • E z.1))

theorem rotVelSubflow_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVelSubflow qm ω E t₁ t₀ z =
      (z.1, z.2 + ∫ s in t₀..t₁, cyclotronRotEquiv ω s (qm • E z.1)) := rfl

@[simp, grind =] theorem rotVelSubflow_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotVelSubflow qm ω E t₁ t₀ z).1 = z.1 := rfl

@[simp, grind =] theorem rotVelSubflow_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotVelSubflow qm ω E t₁ t₀ z).2 =
      z.2 + ∫ s in t₀..t₁, cyclotronRotEquiv ω s (qm • E z.1) := rfl

@[simp, grind =] theorem rotVelSubflow_self (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVelSubflow qm ω E t₀ t₀ z = z := by
  ext <;> simp [rotVelSubflow_def]

/-- Two-time cocycle law `φ_{t₂, t₁}^{[v]} ∘ φ_{t₁, t₀}^{[v]} = φ_{t₂, t₀}^{[v]}` for
`rotVelSubflow`. -/
theorem rotVelSubflow_comp (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₂ t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVelSubflow qm ω E t₂ t₁ (rotVelSubflow qm ω E t₁ t₀ z) = rotVelSubflow qm ω E t₂ t₀ z := by
  have hc := continuous_rot_apply ω (qm • E z.1)
  refine Prod.ext rfl ?_
  simp only [rotVelSubflow_fst, rotVelSubflow_snd, add_assoc]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable t₀ t₁) (hc.intervalIntegrable t₁ t₂)]

/-- Every trajectory `t ↦ rotVelSubflow qm ω E t t₀ z` solves the rotating-frame velocity split ODE
`X'(t) = 0`, `V'(t) = D_ω(t) (qm • E(X(t)))`. -/
theorem hasDerivAt_rotVelSubflow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ rotVelSubflow qm ω E t t₀ z)
      (0, cyclotronRotEquiv ω t₁ (qm • E (rotVelSubflow qm ω E t₁ t₀ z).1)) t₁ := by
  have hint := ((continuous_rot_apply ω (qm • E z.1)).integral_hasStrictDerivAt t₀ t₁).hasDerivAt
  simpa only [rotVelSubflow_def, rotVelSubflow_fst, zero_add] using
    (hasDerivAt_const t₁ z.1).prodMk (hint.const_add z.2)

/-- Velocity integrability of a phase-space distribution is preserved under pullback along
`rotVelSubflow`. -/
theorem integrable_rotVelSubflow_pullback_iff (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Integrable (fun v ↦ f (rotVelSubflow qm ω E t₁ t₀ (x, v)).1
        (rotVelSubflow qm ω E t₁ t₀ (x, v)).2 t) ↔
      Integrable (fun v ↦ f x v t) := by
  let c := ∫ s in t₀..t₁, cyclotronRotEquiv ω s (qm • E x)
  simp only [rotVelSubflow_fst, rotVelSubflow_snd]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_right c⟩
  simpa [c, sub_add_cancel] using h.comp_add_right (-c)

/-- Velocity-space `particleDensity` is identically invariant under phase-space pullback along
`rotVelSubflow`, justifying freezing the self-consistent electric field during velocity substeps. -/
theorem particleDensity_rotVelSubflow_pullback (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    particleDensity (fun x' v' t' ↦ f (rotVelSubflow qm ω E t₁ t₀ (x', v')).1
        (rotVelSubflow qm ω E t₁ t₀ (x', v')).2 t') x t =
      particleDensity f x t := by
  simp only [particleDensity_def, rotVelSubflow_fst, rotVelSubflow_snd]
  exact integral_add_right_eq_self (fun v ↦ f x v t)
    (∫ s in t₀..t₁, cyclotronRotEquiv ω s (qm • E x))

/-- The quasineutral electric field `-∇_x n` induced by `particleDensity` is invariant under
phase-space pullback along `rotVelSubflow`. -/
theorem quasiNeutral_particleDensity_rotVelSubflow_pullback (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    quasiNeutralElectricField (particleDensity fun x' v' t' ↦
        f (rotVelSubflow qm ω E t₁ t₀ (x', v')).1
          (rotVelSubflow qm ω E t₁ t₀ (x', v')).2 t') x t =
      quasiNeutralElectricField (particleDensity f) x t := by
  have hdens : (particleDensity fun x' v' t' ↦
      f (rotVelSubflow qm ω E t₁ t₀ (x', v')).1
        (rotVelSubflow qm ω E t₁ t₀ (x', v')).2 t') = particleDensity f := by
    ext y s; exact particleDensity_rotVelSubflow_pullback qm ω E t₁ t₀ f y s
  rw [hdens]

/-- Uninverted rotation spatial map `(x, v) ↦ (x + ∫_{t₀}^{t₁} D_ω(s) v ds, v)` using
`D_ω(s)` in place of `D_ω(s)⁻¹`. -/
noncomputable def paperLine744PosMap (ω t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1 + ∫ s in t₀..t₁, cyclotronRotEquiv ω s z.2, z.2)

theorem paperLine744PosMap_def (ω t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    paperLine744PosMap ω t₁ t₀ z = (z.1 + ∫ s in t₀..t₁, cyclotronRotEquiv ω s z.2, z.2) := rfl

/-- At `E = 0`, `qm = 1`, `ω = 1`, `t₀ = π / 2`, and `z = (0, (1, 0, 0))`, the uninverted map
`paperLine744PosMap` differs from `rotVlasovFlow` by norm `2 * |sin h|` (equal to `2` at
`h = π / 2`) and admits no `O(h^3)` bound on `Ioo 0 1`. -/
theorem erratum_line744_missing_inv_disproof :
    let hE0 : LipschitzWith 0 (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
      LipschitzWith.const 0
    let z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (0, euclidVec3 1 0 0)
    ‖rotVlasovFlow 1 1 0 hE0 (Real.pi / 2 + Real.pi / 2) (Real.pi / 2) z -
        paperLine744PosMap 1 (Real.pi / 2 + Real.pi / 2) (Real.pi / 2) z‖ = 2 ∧
      ¬ ∃ C : ℝ, ∀ h ∈ Ioo (0 : ℝ) 1,
        ‖rotVlasovFlow 1 1 0 hE0 (Real.pi / 2 + h) (Real.pi / 2) z -
            paperLine744PosMap 1 (Real.pi / 2 + h) (Real.pi / 2) z‖ ≤ C * h ^ 3 := by
  intro hE0 z
  have hdiff_coord : ∀ h : ℝ,
      ((rotVlasovFlow 1 1 0 hE0 (Real.pi / 2 + h) (Real.pi / 2) z).1 -
        (paperLine744PosMap 1 (Real.pi / 2 + h) (Real.pi / 2) z).1) =
        euclidVec3 0 (-2 * Real.sin h) 0 := fun h ↦ by
    rw [rotVlasovFlow_zero_field_eq_rotPosSubflow 1 1 hE0, rotPosSubflow_fst,
      paperLine744PosMap_def]
    simp only [z, zero_add]
    have hsub : (∫ s in (Real.pi / 2)..(Real.pi / 2 + h),
          (cyclotronRotEquiv 1 s).symm (euclidVec3 1 0 0)) -
        (∫ s in (Real.pi / 2)..(Real.pi / 2 + h), cyclotronRotEquiv 1 s (euclidVec3 1 0 0)) =
        ∫ s in (Real.pi / 2)..(Real.pi / 2 + h),
          ((cyclotronRotEquiv 1 s).symm (euclidVec3 1 0 0) -
            cyclotronRotEquiv 1 s (euclidVec3 1 0 0)) :=
      (intervalIntegral.integral_sub
        ((continuous_rot_symm_apply 1 (euclidVec3 1 0 0)).intervalIntegrable _ _)
        ((continuous_rot_apply 1 (euclidVec3 1 0 0)).intervalIntegrable _ _)).symm
    rw [hsub]
    have hint_eq : (fun s : ℝ ↦ (cyclotronRotEquiv 1 s).symm (euclidVec3 1 0 0) -
          cyclotronRotEquiv 1 s (euclidVec3 1 0 0)) =
        fun s : ℝ ↦ (-2 * Real.sin s) • euclidVec3 0 1 0 := by
      funext s; ext i; fin_cases i <;>
        simp [cyclotronRotEquiv_symm, Real.cos_neg, Real.sin_neg]
      ring
    have hprim : ∀ s ∈ uIcc (Real.pi / 2) (Real.pi / 2 + h),
        HasDerivAt (fun r : ℝ ↦ 2 * Real.cos r) (-2 * Real.sin s) s := fun s _ ↦ by
      simpa [mul_neg] using (Real.hasDerivAt_cos s).const_mul 2
    have hsc : ∫ s in (Real.pi / 2)..(Real.pi / 2 + h), (-2 * Real.sin s) = -2 * Real.sin h := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _),
        Real.cos_pi_div_two, mul_zero, sub_zero, Real.cos_add, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      ring
    rw [hint_eq, intervalIntegral.integral_smul_const, hsc, ← euclidVec3_smul]; simp
  have hnorm : ∀ h : ℝ,
      ‖rotVlasovFlow 1 1 0 hE0 (Real.pi / 2 + h) (Real.pi / 2) z -
        paperLine744PosMap 1 (Real.pi / 2 + h) (Real.pi / 2) z‖ = 2 * |Real.sin h| := fun h ↦ by
    have hsnd : (rotVlasovFlow 1 1 0 hE0 (Real.pi / 2 + h) (Real.pi / 2) z -
        paperLine744PosMap 1 (Real.pi / 2 + h) (Real.pi / 2) z).2 = 0 := by
      rw [Prod.snd_sub, rotVlasovFlow_zero_field_eq_rotPosSubflow 1 1 hE0, rotPosSubflow_snd,
        paperLine744PosMap_def, sub_self]
    rw [Prod.norm_def, Prod.fst_sub, hdiff_coord h, hsnd, norm_zero,
      max_eq_left (norm_nonneg _)]
    have hsq : ‖euclidVec3 0 (-2 * Real.sin h) 0‖ ^ 2 = (2 * |Real.sin h|) ^ 2 := by
      rw [norm_sq_euclidVec3]; rw [mul_pow, ← sq_abs (Real.sin h)]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine ⟨?_, ?_⟩
  · rw [hnorm (Real.pi / 2), Real.sin_pi_div_two, abs_one, mul_one]
  · rintro ⟨C, hC⟩
    let h : ℝ := min (1 / 2) (1 / (|C| + 2))
    have hh_pos : 0 < h := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
    have hh_lt1 : h < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hsin : (5 / 6 : ℝ) * h < Real.sin h := by
      have hcube : h ^ 3 ≤ h := by
        have hh_le1 : h ≤ 1 := hh_lt1.le
        nlinarith [sq_nonneg h]
      linarith [Real.sin_gt_sub_cube hh_pos]
    have hsin_pos : 0 < Real.sin h := lt_trans (by positivity) hsin
    have hbd := hC h ⟨hh_pos, hh_lt1⟩
    rw [hnorm h, abs_of_pos hsin_pos] at hbd
    have hle : (5 / 3 : ℝ) * h < max C 1 * h ^ 3 := by
      calc (5 / 3 : ℝ) * h < 2 * Real.sin h := by linarith
        _ ≤ C * h ^ 3 := hbd
        _ ≤ max C 1 * h ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hh_pos.le 3)
    have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hh_small : h ≤ 1 / (max C 1 + 1) := by
      refine (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) ?_)
      have h1 : max C 1 ≤ |C| + 1 :=
        max_le (by linarith [le_abs_self C]) (by linarith [abs_nonneg C])
      linarith [abs_nonneg C]
    have hprod : max C 1 * h ≤ 1 := by
      have hden : 0 < max C 1 + 1 := by positivity
      have := (le_div_iff₀ hden).mp hh_small
      linarith
    have hsq_le : max C 1 * h ^ 2 ≤ 1 := by
      calc max C 1 * h ^ 2 = (max C 1 * h) * h := by ring
        _ ≤ 1 * 1 := mul_le_mul hprod hh_lt1.le hh_pos.le zero_le_one
        _ = 1 := one_mul 1
    have hcontra : (5 / 3 : ℝ) * h ≤ 1 * h := by
      have := mul_le_mul_of_nonneg_right hsq_le hh_pos.le
      linarith
    linarith

/-! ### 2. Rotating-frame Strang flow and exact residual decomposition -/

/-- Midpoint velocity `v̄ = v + ∫_{t₀}^{t₀+h/2} D_ω(s) (qm • E(x)) ds` after the first velocity
half-step of the rotating-frame Strang propagator. -/
noncomputable def rotStrangMidVel (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  z.2 + ∫ s in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s (qm • E z.1)

theorem rotStrangMidVel_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangMidVel qm ω E t₀ h z =
      z.2 + ∫ s in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s (qm • E z.1) := rfl

@[simp, grind =] theorem rotStrangMidVel_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangMidVel qm ω E t₀ 0 z = z.2 := by
  simp [rotStrangMidVel_def]

/-- `rotStrangMidVel` is the velocity component of `rotVelSubflow` over `[t₀, t₀ + h / 2]`. -/
theorem rotStrangMidVel_eq_rotVelSubflow_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangMidVel qm ω E t₀ h z = (rotVelSubflow qm ω E (t₀ + h / 2) t₀ z).2 := rfl

/-- Updated spatial position `x̄ = x + ∫_{t₀}^{t₀+h} D_ω(s)⁻¹ v̄ ds` produced by the full spatial
step of the rotating-frame Strang propagator. -/
noncomputable def rotStrangMidPos (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  z.1 + ∫ s in t₀..(t₀ + h), (cyclotronRotEquiv ω s).symm (rotStrangMidVel qm ω E t₀ h z)

theorem rotStrangMidPos_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangMidPos qm ω E t₀ h z =
      z.1 + ∫ s in t₀..(t₀ + h),
        (cyclotronRotEquiv ω s).symm (rotStrangMidVel qm ω E t₀ h z) := rfl

@[simp, grind =] theorem rotStrangMidPos_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangMidPos qm ω E t₀ 0 z = z.1 := by
  simp [rotStrangMidPos_def]

/-- `rotStrangMidPos` is the spatial component of
`(φ_{t₀+h, t₀}^{[x]} ∘ φ_{t₀+h/2, t₀}^{[v]}) z`. -/
theorem rotStrangMidPos_eq_rotPosSubflow_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangMidPos qm ω E t₀ h z =
      (rotPosSubflow ω (t₀ + h) t₀ (rotVelSubflow qm ω E (t₀ + h / 2) t₀ z)).1 := rfl

/-- Rotating-frame Strang splitting propagator
`φ_{t₀+h, t₀+h/2}^{[v]} ∘ φ_{t₀+h, t₀}^{[x]} ∘ φ_{t₀+h/2, t₀}^{[v]}`. -/
noncomputable def rotStrangFlow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  rotVelSubflow qm ω E (t₀ + h) (t₀ + h / 2)
    (rotPosSubflow ω (t₀ + h) t₀ (rotVelSubflow qm ω E (t₀ + h / 2) t₀ z))

theorem rotStrangFlow_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangFlow qm ω E t₀ h z =
      rotVelSubflow qm ω E (t₀ + h) (t₀ + h / 2)
        (rotPosSubflow ω (t₀ + h) t₀ (rotVelSubflow qm ω E (t₀ + h / 2) t₀ z)) := rfl

@[simp, grind =] theorem rotStrangFlow_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotStrangFlow qm ω E t₀ h z).1 = rotStrangMidPos qm ω E t₀ h z := rfl

/-- Explicit integral formula for the velocity component of `rotStrangFlow`. -/
theorem rotStrangFlow_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotStrangFlow qm ω E t₀ h z).2 =
      rotStrangMidVel qm ω E t₀ h z +
        ∫ s in (t₀ + h / 2)..(t₀ + h),
          cyclotronRotEquiv ω s (qm • E (rotStrangMidPos qm ω E t₀ h z)) := rfl

@[simp, grind =] theorem rotStrangFlow_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrangFlow qm ω E t₀ 0 z = z := by
  ext <;> simp [rotStrangFlow_def]

/-- First velocity-half-step local Strang residual `R₁(h)` on `[t₀, t₀ + h / 2]`. -/
noncomputable def rotResidualR1 (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (0, ∫ s in t₀..(t₀ + h / 2),
    cyclotronRotEquiv ω s (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E z.1)))

theorem rotResidualR1_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotResidualR1 qm ω E hE t₀ h z =
      (0, ∫ s in t₀..(t₀ + h / 2),
        cyclotronRotEquiv ω s (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E z.1))) := rfl

@[simp, grind =] theorem rotResidualR1_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotResidualR1 qm ω E hE t₀ h z).1 = 0 := rfl

@[simp, grind =] theorem rotResidualR1_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotResidualR1 qm ω E hE t₀ h z).2 =
      ∫ s in t₀..(t₀ + h / 2),
        cyclotronRotEquiv ω s (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E z.1)) := rfl

@[simp, grind =] theorem rotResidualR1_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotResidualR1 qm ω E hE t₀ 0 z = 0 := by
  ext <;> simp [rotResidualR1_def]

/-- Spatial-step local Strang residual `R₂(h)` on `[t₀, t₀ + h]`. -/
noncomputable def rotResidualR2 (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (∫ s in t₀..(t₀ + h),
    (cyclotronRotEquiv ω s).symm
      ((rotVlasovFlow qm ω E hE s t₀ z).2 - rotStrangMidVel qm ω E t₀ h z), 0)

theorem rotResidualR2_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotResidualR2 qm ω E hE t₀ h z =
      (∫ s in t₀..(t₀ + h),
        (cyclotronRotEquiv ω s).symm
          ((rotVlasovFlow qm ω E hE s t₀ z).2 - rotStrangMidVel qm ω E t₀ h z), 0) := rfl

@[simp, grind =] theorem rotResidualR2_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotResidualR2 qm ω E hE t₀ h z).1 =
      ∫ s in t₀..(t₀ + h),
        (cyclotronRotEquiv ω s).symm
          ((rotVlasovFlow qm ω E hE s t₀ z).2 - rotStrangMidVel qm ω E t₀ h z) := rfl

@[simp, grind =] theorem rotResidualR2_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotResidualR2 qm ω E hE t₀ h z).2 = 0 := rfl

@[simp, grind =] theorem rotResidualR2_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotResidualR2 qm ω E hE t₀ 0 z = 0 := by
  ext <;> simp [rotResidualR2_def]

/-- Second velocity-half-step local Strang residual `R₃(h)` on `[t₀ + h / 2, t₀ + h]`. -/
noncomputable def rotResidualR3 (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (0, ∫ s in (t₀ + h / 2)..(t₀ + h),
    cyclotronRotEquiv ω s
      (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E (rotStrangMidPos qm ω E t₀ h z))))

theorem rotResidualR3_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotResidualR3 qm ω E hE t₀ h z =
      (0, ∫ s in (t₀ + h / 2)..(t₀ + h),
        cyclotronRotEquiv ω s
          (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 -
            E (rotStrangMidPos qm ω E t₀ h z)))) := rfl

@[simp, grind =] theorem rotResidualR3_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotResidualR3 qm ω E hE t₀ h z).1 = 0 := rfl

@[simp, grind =] theorem rotResidualR3_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotResidualR3 qm ω E hE t₀ h z).2 =
      ∫ s in (t₀ + h / 2)..(t₀ + h),
        cyclotronRotEquiv ω s
          (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 -
            E (rotStrangMidPos qm ω E t₀ h z))) := rfl

@[simp, grind =] theorem rotResidualR3_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotResidualR3 qm ω E hE t₀ 0 z = 0 := by
  ext <;> simp [rotResidualR3_def]

/-- Total single-step Strang splitting residual `R(h) = R₁(h) + R₂(h) + R₃(h)`. -/
noncomputable def rotResidual (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  rotResidualR1 qm ω E hE t₀ h z + rotResidualR2 qm ω E hE t₀ h z +
    rotResidualR3 qm ω E hE t₀ h z

theorem rotResidual_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotResidual qm ω E hE t₀ h z =
      rotResidualR1 qm ω E hE t₀ h z + rotResidualR2 qm ω E hE t₀ h z +
        rotResidualR3 qm ω E hE t₀ h z := rfl

@[simp, grind =] theorem rotResidual_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotResidual qm ω E hE t₀ h z).1 = (rotResidualR2 qm ω E hE t₀ h z).1 := by
  simp [rotResidual_def]

@[simp, grind =] theorem rotResidual_snd (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotResidual qm ω E hE t₀ h z).2 =
      (rotResidualR1 qm ω E hE t₀ h z).2 + (rotResidualR3 qm ω E hE t₀ h z).2 := by
  simp [rotResidual_def]

@[simp, grind =] theorem rotResidual_zero (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotResidual qm ω E hE t₀ 0 z = 0 := by
  simp [rotResidual_def]

/-- Exact rotating-frame Strang decomposition: for every step `h`, `rotVlasovFlow` equals
`rotStrangFlow` plus `rotResidual = R₁(h) + R₂(h) + R₃(h)`. -/
theorem rotVlasovFlow_eq_rotStrangFlow_add_rotResidual (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVlasovFlow qm ω E hE (t₀ + h) t₀ z =
      rotStrangFlow qm ω E t₀ h z + rotResidual qm ω E hE t₀ h z := by
  have hX_cont := continuous_rotVlasovFlow_fst qm ω E hE t₀ z
  have hV_cont := continuous_rotVlasovFlow_snd qm ω E hE t₀ z
  refine Prod.ext ?_ ?_
  · rw [rotVlasovFlow_fst_eq_add_integral, Prod.fst_add, rotStrangFlow_fst, rotResidual_fst,
      rotStrangMidPos_def, rotResidualR2_fst, add_assoc]
    have hi1 : IntervalIntegrable
        (fun s ↦ (cyclotronRotEquiv ω s).symm (rotStrangMidVel qm ω E t₀ h z))
        volume t₀ (t₀ + h) :=
      (continuous_rot_symm_apply ω (rotStrangMidVel qm ω E t₀ h z)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun s ↦ (cyclotronRotEquiv ω s).symm
          ((rotVlasovFlow qm ω E hE s t₀ z).2 - rotStrangMidVel qm ω E t₀ h z))
        volume t₀ (t₀ + h) :=
      (continuous_rot_symm_curve ω (hV_cont.sub continuous_const)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hi1 hi2]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← map_add, add_sub_cancel]
  · rw [rotVlasovFlow_snd_eq_add_integral, Prod.snd_add, rotStrangFlow_snd, rotResidual_snd,
      rotStrangMidVel_def, rotResidualR1_snd, rotResidualR3_snd]
    have hEX_cont := continuous_rot_curve ω ((hE.continuous.comp hX_cont).const_smul qm)
    have hc1 := continuous_rot_apply ω (qm • E z.1)
    have hc2 := continuous_rot_apply ω (qm • E (rotStrangMidPos qm ω E t₀ h z))
    have hr1 : Continuous fun s : ℝ ↦
        cyclotronRotEquiv ω s (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E z.1)) := by
      have heq : (fun s : ℝ ↦
          cyclotronRotEquiv ω s (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E z.1))) =
          fun s ↦ cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1) -
            cyclotronRotEquiv ω s (qm • E z.1) := by
        funext s; rw [smul_sub, map_sub]
      rw [heq]; exact hEX_cont.sub hc1
    have hr3 : Continuous fun s : ℝ ↦ cyclotronRotEquiv ω s
        (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E (rotStrangMidPos qm ω E t₀ h z))) := by
      have heq : (fun s : ℝ ↦ cyclotronRotEquiv ω s
          (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E (rotStrangMidPos qm ω E t₀ h z)))) =
          fun s ↦ cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1) -
            cyclotronRotEquiv ω s (qm • E (rotStrangMidPos qm ω E t₀ h z)) := by
        funext s; rw [smul_sub, map_sub]
      rw [heq]; exact hEX_cont.sub hc2
    have hEX1 : IntervalIntegrable
        (fun s ↦ cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1))
        volume t₀ (t₀ + h / 2) := hEX_cont.intervalIntegrable _ _
    have hEX2 : IntervalIntegrable
        (fun s ↦ cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1))
        volume (t₀ + h / 2) (t₀ + h) := hEX_cont.intervalIntegrable _ _
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hEX1 hEX2).symm
    have hsum1 : (∫ s in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s (qm • E z.1)) +
        (∫ s in t₀..(t₀ + h / 2),
          cyclotronRotEquiv ω s (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E z.1))) =
        ∫ s in t₀..(t₀ + h / 2),
          cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1) := by
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hr1.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_add, ← smul_add, add_sub_cancel]
    have hsum2 : (∫ s in (t₀ + h / 2)..(t₀ + h),
          cyclotronRotEquiv ω s (qm • E (rotStrangMidPos qm ω E t₀ h z))) +
        (∫ s in (t₀ + h / 2)..(t₀ + h), cyclotronRotEquiv ω s
          (qm • (E (rotVlasovFlow qm ω E hE s t₀ z).1 - E (rotStrangMidPos qm ω E t₀ h z)))) =
        ∫ s in (t₀ + h / 2)..(t₀ + h),
          cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1) := by
      rw [← intervalIntegral.integral_add (hc2.intervalIntegrable _ _)
        (hr3.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_add, ← smul_add, add_sub_cancel]
    rw [hsplit, ← hsum1, ← hsum2]; abel

end Papers.arxiv_2406_09941
