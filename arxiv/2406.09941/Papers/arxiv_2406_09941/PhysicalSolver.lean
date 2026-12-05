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

public import Papers.arxiv_2406_09941.DirectionalSplitting
public import Papers.arxiv_2406_09941.YoshidaInterpolation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Physical-Frame Semi-Lagrangian Solver (Algorithm 1) (`arXiv:2406.09941`)

Formalizes Algorithm 1 (`\label{num:alg:SemiLagrangianPhysicalDomain}`), proving exact equivalence
with `physDirectionalStrang9` under exact interpolation and frozen fields, self-consistent density
and adiabatic-electron quasineutral electric-field invariance across the closing velocity
half-steps, constant preservation under uniform-grid stencil Lagrange interpolation, and concrete
time-symmetry and local fifth-order $O(\lvert \omega h \rvert^5)$ gyro-shear accuracy of the
Yoshida $S_4$ triple-jump composition against `cyclotronRotEquiv`.

## Main declarations

- `alg1ReplaceCoord`, `alg1InterpPosStep`, `alg1InterpVelStep`, `alg1PhysicalSLStep`,
  `alg1PhysicalSLRun`.
- `alg1PhysicalSLStep_exact_frozen`, `alg1PhysicalSLStep_exact_selfConsistent`,
  `alg1PhysicalSLStep_exact_quasiNeutral`, `alg1PhysicalSLStep_const`, `alg1PhysicalSLRun_const`,
  `alg1PhysicalSLRun_stencilLagrange_const`.
- `physGyroShearLin_time_symmetric`, `yoshidaS4Auto_physGyroShearLin_time_symmetric`,
  `yoshidaGamma_quad_eq_one_div_six`,
  `norm_yoshidaS4Auto_physGyroShearLin_sub_cyclotronRotEquiv_le`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 3.2, Algorithm 1
  (`\label{num:alg:SemiLagrangianPhysicalDomain}`, lines 665–688) and Section 4.2 (lines 1134–1149).

-/

@[expose] public section

open MeasureTheory NumericalAnalysis Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

/-! ### 4. Algorithm 1: Physical-Frame Semi-Lagrangian Solver (`SemiLagrangianPhysicalDomain`) -/
/-- Replace the `i`-th Cartesian coordinate of `u : EuclideanSpace ℝ (Fin 3)` by `s : ℝ`. -/
noncomputable def alg1ReplaceCoord (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  u + (s - u i) • PiLp.single 2 i (1 : ℝ)
theorem alg1ReplaceCoord_def (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (s : ℝ) :
    alg1ReplaceCoord u i s = u + (s - u i) • PiLp.single 2 i (1 : ℝ) := rfl
@[simp] theorem alg1ReplaceCoord_sub_eq (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (τ c : ℝ) :
    alg1ReplaceCoord u i (u i - τ * c) = u - τ • PiLp.single 2 i c := by
  ext k; by_cases hk : k = i <;> simp [alg1ReplaceCoord_def, hk, sub_eq_add_neg]
/-- 1-D interpolated directional spatial advection step along coordinate `i`. -/
noncomputable def alg1InterpPosStep (I : (ℝ → ℝ) → ℝ → ℝ) (i : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  I (fun s ↦ f (alg1ReplaceCoord x i s) v) (x i - τ * physPosShiftCoeff v i)
theorem alg1InterpPosStep_def (I : (ℝ → ℝ) → ℝ → ℝ) (i : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    alg1InterpPosStep I i τ f x v =
      I (fun s ↦ f (alg1ReplaceCoord x i s) v) (x i - τ * physPosShiftCoeff v i) := rfl
/-- 1-D interpolated directional velocity advection step along coordinate `j`. -/
noncomputable def alg1InterpVelStep (I : (ℝ → ℝ) → ℝ → ℝ) (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  I (fun s ↦ f x (alg1ReplaceCoord v j s)) (v j - τ * physVelShiftCoeff qm B₀ E x v j)
theorem alg1InterpVelStep_def (I : (ℝ → ℝ) → ℝ → ℝ) (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    alg1InterpVelStep I qm B₀ E j τ f x v =
      I (fun s ↦ f x (alg1ReplaceCoord v j s)) (v j - τ * physVelShiftCoeff qm B₀ E x v j) := rfl
@[simp] theorem alg1InterpPosStep_exact (i : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    alg1InterpPosStep (fun g pt ↦ g pt) i τ f = physPosShiftStep i τ f := by
  ext x v; simp [alg1InterpPosStep_def]
@[simp] theorem alg1InterpVelStep_exact (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    alg1InterpVelStep (fun g pt ↦ g pt) qm B₀ E j τ f = physVelShearStep qm B₀ E j τ f := by
  ext x v; simp [alg1InterpVelStep_def]
/-- Single time step of the physical-frame directional semi-Lagrangian solver: three half-step
velocity interpolations `(v_x, v_y, v_z)` under `E₀`, three full-step spatial interpolations
`(x, y, z)`, electric-field update `E₁ := solveE f6`, and three closing half-step velocity
interpolations `(v_z, v_y, v_x)` under `E₁`. -/
noncomputable def alg1PhysicalSLStep (qm B₀ : ℝ) (Ix Iy Iz Ivx Ivy Ivz : (ℝ → ℝ) → ℝ → ℝ)
    (solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) ×
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
  let f1 := alg1InterpVelStep Ivx qm B₀ E₀ 0 (h / 2) f₀
  let f2 := alg1InterpVelStep Ivy qm B₀ E₀ 1 (h / 2) f1
  let f3 := alg1InterpVelStep Ivz qm B₀ E₀ 2 (h / 2) f2
  let f4 := alg1InterpPosStep Ix 0 h f3
  let f5 := alg1InterpPosStep Iy 1 h f4
  let f6 := alg1InterpPosStep Iz 2 h f5
  let E₁ := solveE f6
  let f7 := alg1InterpVelStep Ivz qm B₀ E₁ 2 (h / 2) f6
  let f8 := alg1InterpVelStep Ivy qm B₀ E₁ 1 (h / 2) f7
  (alg1InterpVelStep Ivx qm B₀ E₁ 0 (h / 2) f8, E₁)
theorem alg1PhysicalSLStep_def (qm B₀ : ℝ) (Ix Iy Iz Ivx Ivy Ivz : (ℝ → ℝ) → ℝ → ℝ)
    (solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    alg1PhysicalSLStep qm B₀ Ix Iy Iz Ivx Ivy Ivz solveE h E₀ f₀ =
      let f1 := alg1InterpVelStep Ivx qm B₀ E₀ 0 (h / 2) f₀
      let f2 := alg1InterpVelStep Ivy qm B₀ E₀ 1 (h / 2) f1
      let f3 := alg1InterpVelStep Ivz qm B₀ E₀ 2 (h / 2) f2
      let f4 := alg1InterpPosStep Ix 0 h f3
      let f5 := alg1InterpPosStep Iy 1 h f4
      let f6 := alg1InterpPosStep Iz 2 h f5
      let E₁ := solveE f6
      let f7 := alg1InterpVelStep Ivz qm B₀ E₁ 2 (h / 2) f6
      let f8 := alg1InterpVelStep Ivy qm B₀ E₁ 1 (h / 2) f7
      (alg1InterpVelStep Ivx qm B₀ E₁ 0 (h / 2) f8, E₁) := rfl
/-- Iterated `n`-step rollout of the physical-frame semi-Lagrangian solver `alg1PhysicalSLStep`. -/
noncomputable def alg1PhysicalSLRun (qm B₀ : ℝ) (Ix Iy Iz Ivx Ivy Ivz : (ℝ → ℝ) → ℝ → ℝ)
    (solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (n : ℕ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) ×
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
  (fun st : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) ×
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ↦
    alg1PhysicalSLStep qm B₀ Ix Iy Iz Ivx Ivy Ivz solveE h st.2 st.1)^[n] (f₀, E₀)
@[simp, grind =] theorem alg1PhysicalSLRun_zero (qm B₀ : ℝ)
    (Ix Iy Iz Ivx Ivy Ivz : (ℝ → ℝ) → ℝ → ℝ)
    (solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    alg1PhysicalSLRun qm B₀ Ix Iy Iz Ivx Ivy Ivz solveE h 0 E₀ f₀ = (f₀, E₀) := rfl
@[simp, grind =] theorem alg1PhysicalSLRun_succ (qm B₀ : ℝ)
    (Ix Iy Iz Ivx Ivy Ivz : (ℝ → ℝ) → ℝ → ℝ)
    (solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (n : ℕ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    alg1PhysicalSLRun qm B₀ Ix Iy Iz Ivx Ivy Ivz solveE h (n + 1) E₀ f₀ =
      let st := alg1PhysicalSLRun qm B₀ Ix Iy Iz Ivx Ivy Ivz solveE h n E₀ f₀
      alg1PhysicalSLStep qm B₀ Ix Iy Iz Ivx Ivy Ivz solveE h st.2 st.1 :=
  Function.iterate_succ_apply' _ n (f₀, E₀)
/-- With exact evaluation interpolators and a frozen field `E`, `alg1PhysicalSLStep` reproduces
`physDirectionalStrang9` identically. -/
theorem alg1PhysicalSLStep_exact_frozen (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (h : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    alg1PhysicalSLStep qm B₀
      (fun g pt ↦ g pt) (fun g pt ↦ g pt) (fun g pt ↦ g pt)
      (fun g pt ↦ g pt) (fun g pt ↦ g pt) (fun g pt ↦ g pt)
      (fun _ ↦ E) h E f₀ = (physDirectionalStrang9 qm B₀ E h f₀, E) := by
  simp [alg1PhysicalSLStep_def, physDirectionalStrang9_def]
/-- Self-consistent density invariance of `alg1PhysicalSLStep`: when `solveE` depends only on
`∫ v, f x v` and interpolators are exact, `solveE out.1 = out.2` (and if `out.2 = E₀`, `out.1`
equals `physDirectionalStrang9 qm B₀ E₀ h f₀`). -/
theorem alg1PhysicalSLStep_exact_selfConsistent (qm B₀ : ℝ)
    {solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hsolve : ∀ g₁ g₂, (∀ x, (∫ v, g₁ x v) = ∫ v, g₂ x v) → solveE g₁ = solveE g₂)
    (h : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    let out := alg1PhysicalSLStep qm B₀
      (fun g pt ↦ g pt) (fun g pt ↦ g pt) (fun g pt ↦ g pt)
      (fun g pt ↦ g pt) (fun g pt ↦ g pt) (fun g pt ↦ g pt)
      solveE h E₀ f₀
    solveE out.1 = out.2 ∧ (out.2 = E₀ → out.1 = physDirectionalStrang9 qm B₀ E₀ h f₀) := by
  dsimp only; simp only [alg1PhysicalSLStep_def, alg1InterpVelStep_exact, alg1InterpPosStep_exact]
  let f6 := physPosShiftStep 2 h (physPosShiftStep 1 h (physPosShiftStep 0 h
    (physVelShearStep qm B₀ E₀ 2 (h / 2)
      (physVelShearStep qm B₀ E₀ 1 (h / 2) (physVelShearStep qm B₀ E₀ 0 (h / 2) f₀)))))
  let E₁ := solveE f6
  refine ⟨hsolve _ f6 fun x ↦ ?_, fun hE ↦ ?_⟩
  · calc (∫ v, physVelShearStep qm B₀ E₁ 0 (h / 2)
            (physVelShearStep qm B₀ E₁ 1 (h / 2)
              (physVelShearStep qm B₀ E₁ 2 (h / 2) f6)) x v)
        = ∫ v, physVelShearStep qm B₀ E₁ 1 (h / 2)
            (physVelShearStep qm B₀ E₁ 2 (h / 2) f6) x v :=
          physVelShearStep_integral_eq qm B₀ E₁ 0 (h / 2) _ x
      _ = ∫ v, physVelShearStep qm B₀ E₁ 2 (h / 2) f6 x v :=
          physVelShearStep_integral_eq qm B₀ E₁ 1 (h / 2) _ x
      _ = ∫ v, f6 x v := physVelShearStep_integral_eq qm B₀ E₁ 2 (h / 2) f6 x
  · change physVelShearStep qm B₀ E₁ 0 (h / 2)
      (physVelShearStep qm B₀ E₁ 1 (h / 2)
        (physVelShearStep qm B₀ E₁ 2 (h / 2) f6)) = physDirectionalStrang9 qm B₀ E₀ h f₀
    rw [show E₁ = E₀ from hE, physDirectionalStrang9_def]
/-- Constant-distribution preservation for `alg1PhysicalSLStep` when all 6 interpolators preserve
constants. -/
theorem alg1PhysicalSLStep_const (qm B₀ : ℝ) {Ix Iy Iz Ivx Ivy Ivz : (ℝ → ℝ) → ℝ → ℝ} {c : ℝ}
    (hIx : ∀ pt, Ix (fun _ ↦ c) pt = c) (hIy : ∀ pt, Iy (fun _ ↦ c) pt = c)
    (hIz : ∀ pt, Iz (fun _ ↦ c) pt = c) (hIvx : ∀ pt, Ivx (fun _ ↦ c) pt = c)
    (hIvy : ∀ pt, Ivy (fun _ ↦ c) pt = c) (hIvz : ∀ pt, Ivz (fun _ ↦ c) pt = c)
    (solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    alg1PhysicalSLStep qm B₀ Ix Iy Iz Ivx Ivy Ivz solveE h E₀ (fun _ _ ↦ c) =
      (fun _ _ ↦ c, solveE (fun _ _ ↦ c)) := by
  have hpx : alg1InterpPosStep Ix 0 h (fun _ _ ↦ c) = fun _ _ ↦ c := by ext x v; exact hIx _
  have hpy : alg1InterpPosStep Iy 1 h (fun _ _ ↦ c) = fun _ _ ↦ c := by ext x v; exact hIy _
  have hpz : alg1InterpPosStep Iz 2 h (fun _ _ ↦ c) = fun _ _ ↦ c := by ext x v; exact hIz _
  have hvx (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
      alg1InterpVelStep Ivx qm B₀ E 0 (h / 2) (fun _ _ ↦ c) = fun _ _ ↦ c := by
    ext x v; exact hIvx _
  have hvy (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
      alg1InterpVelStep Ivy qm B₀ E 1 (h / 2) (fun _ _ ↦ c) = fun _ _ ↦ c := by
    ext x v; exact hIvy _
  have hvz (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
      alg1InterpVelStep Ivz qm B₀ E 2 (h / 2) (fun _ _ ↦ c) = fun _ _ ↦ c := by
    ext x v; exact hIvz _
  simp only [alg1PhysicalSLStep_def, hvx, hvy, hvz, hpx, hpy, hpz]
/-- Multi-step constant-distribution preservation for `alg1PhysicalSLRun`. -/
theorem alg1PhysicalSLRun_const (qm B₀ : ℝ) {Ix Iy Iz Ivx Ivy Ivz : (ℝ → ℝ) → ℝ → ℝ} {c : ℝ}
    (hIx : ∀ pt, Ix (fun _ ↦ c) pt = c) (hIy : ∀ pt, Iy (fun _ ↦ c) pt = c)
    (hIz : ∀ pt, Iz (fun _ ↦ c) pt = c) (hIvx : ∀ pt, Ivx (fun _ ↦ c) pt = c)
    (hIvy : ∀ pt, Ivy (fun _ ↦ c) pt = c) (hIvz : ∀ pt, Ivz (fun _ ↦ c) pt = c)
    (solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (n : ℕ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (alg1PhysicalSLRun qm B₀ Ix Iy Iz Ivx Ivy Ivz solveE h n E₀ (fun _ _ ↦ c)).1 =
      fun _ _ ↦ c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [alg1PhysicalSLRun_succ]; dsimp only
    rw [ih, alg1PhysicalSLStep_const qm B₀ hIx hIy hIz hIvx hIvy hIvz solveE h]
/-- Uniform-grid stencil Lagrange interpolators preserve every constant distribution across all
`n` steps of `alg1PhysicalSLRun`. -/
theorem alg1PhysicalSLRun_stencilLagrange_const (qm B₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    {q : ℕ} (hq : 1 ≤ q) (c : ℝ)
    (solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (n : ℕ) (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    let interp : (ℝ → ℝ) → ℝ → ℝ :=
      fun u pt ↦ stencilLagrangeInterp dx q (sampleUniformGrid dx u) 0 pt
    (alg1PhysicalSLRun qm B₀ interp interp interp interp interp interp solveE h n E₀
      (fun _ _ ↦ c)).1 = fun _ _ ↦ c := by
  intro interp
  have hconst : ∀ pt, interp (fun _ ↦ c) pt = c := fun pt ↦ by
    have hdeg : (Polynomial.C c).degree ≤ ((q - 1 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_le.trans (WithBot.coe_nonneg.mpr (Nat.zero_le _))
    simpa [interp] using stencilLagrangeInterp_poly_exact hdx hq hdeg 0 pt
  exact alg1PhysicalSLRun_const qm B₀ hconst hconst hconst hconst hconst hconst solveE h n E₀
/-- Concrete instantiation of `alg1PhysicalSLStep_exact_selfConsistent` on the adiabatic-electron
quasineutral field solver `g ↦ (x ↦ -∇_x (∫ v, g x v))` (`quasiNeutralElectricField` composed with
`particleDensity`), eliminating the abstract `hsolve` callback. -/
theorem alg1PhysicalSLStep_exact_quasiNeutral (qm B₀ h : ℝ)
    (E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    let solveE : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun g x ↦ quasiNeutralElectricField (particleDensity (fun y v _ ↦ g y v)) x 0
    let out := alg1PhysicalSLStep qm B₀
      (fun g pt ↦ g pt) (fun g pt ↦ g pt) (fun g pt ↦ g pt)
      (fun g pt ↦ g pt) (fun g pt ↦ g pt) (fun g pt ↦ g pt)
      solveE h E₀ f₀
    solveE out.1 = out.2 ∧ (out.2 = E₀ → out.1 = physDirectionalStrang9 qm B₀ E₀ h f₀) := by
  intro solveE
  refine alg1PhysicalSLStep_exact_selfConsistent qm B₀ (fun g₁ g₂ hEq ↦ funext fun x ↦ ?_) h E₀ f₀
  have hfn : (fun y ↦ ∫ v, g₁ y v) = fun y ↦ ∫ v, g₂ y v := funext hEq
  simp only [solveE, quasiNeutralElectricField_def, particleDensity_def, hfn]

/-! ### 5. Concrete Yoshida $S_4$ Gyro-Shear Symmetry and Fifth-Order Local Accuracy -/

/-- Exact time-reversibility of the symmetric directional gyro-shear operator `physGyroShearLin`. -/
@[simp] theorem physGyroShearLin_time_symmetric (ω h : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    physGyroShearLin ω (-h) (physGyroShearLin ω h v) = v := by
  ext i; fin_cases i <;> simp [physGyroShearLin_apply] <;> ring

/-- Exact time-reversibility of the Yoshida $S_4$ triple-jump composition on `physGyroShearLin`. -/
theorem yoshidaS4Auto_physGyroShearLin_time_symmetric (ω h : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    yoshidaS4Auto (fun τ u ↦ physGyroShearLin ω τ u) (-h)
      (yoshidaS4Auto (fun τ u ↦ physGyroShearLin ω τ u) h v) = v :=
  yoshidaS4Auto_time_symmetric (physGyroShearLin_time_symmetric ω) h v

private lemma yoshidaGamma1_cubic_rel :
    6 * yoshidaGamma1 ^ 3 - 12 * yoshidaGamma1 ^ 2 + 6 * yoshidaGamma1 - 1 = 0 := by
  have h2 : yoshidaGamma2 = 1 - 2 * yoshidaGamma1 := by linear_combination yoshidaGamma_sum_eq_one
  have hc := yoshidaGamma_cube_sum_eq_zero
  rw [h2] at hc; linear_combination -hc

/-- Algebraic identity `γ₁ (γ₁ + γ₂)² = 1 / 6` for the Yoshida triple-jump weights, matching the
third-order Taylor coefficient `-1 / 6` of `sin(ω h)` in the composed gyro-shear propagator. -/
theorem yoshidaGamma_quad_eq_one_div_six :
    yoshidaGamma1 * (yoshidaGamma1 + yoshidaGamma2) ^ 2 = 1 / 6 := by
  have h2 : yoshidaGamma2 = 1 - 2 * yoshidaGamma1 := by linear_combination yoshidaGamma_sum_eq_one
  rw [h2]; linear_combination (1 / 6) * yoshidaGamma1_cubic_rel

private lemma yoshidaGamma1_lt_three_halves : yoshidaGamma1 < 3 / 2 := by
  have hpos : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) (1 / 3 : ℝ)
  have hcube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    have h := Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (n := 3) (by norm_num) (by decide)
    norm_num at h; exact h
  have hlt : (2 : ℝ) ^ (1 / 3 : ℝ) < 4 / 3 := by
    nlinarith [sq_nonneg ((2 : ℝ) ^ (1 / 3 : ℝ))]
  rw [yoshidaGamma1_def, div_lt_iff₀ yoshidaDenom_pos, yoshidaDenom_def]; linarith

private lemma abs_pow_four (θ : ℝ) : |θ| ^ 4 = θ ^ 4 := by
  calc |θ| ^ 4 = (|θ| ^ 2) ^ 2 := by ring
    _ = (θ ^ 2) ^ 2 := by rw [sq_abs]
    _ = θ ^ 4 := by ring

private lemma sin_ge_sub_cube_div_six {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let f : ℝ → ℝ := fun x ↦ Real.sin x - (x - x ^ 3 / 6)
  have hdf : ∀ x, HasDerivAt f (Real.cos x - (1 - x ^ 2 / 2)) x := fun x ↦ by
    refine (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ?_)
    simpa [show (3 * x ^ (3 - 1)) / 6 = x ^ 2 / 2 by ring] using (hasDerivAt_pow 3 x).div_const 6
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun x ↦ (hdf x).differentiableAt)
    (fun x ↦ by rw [(hdf x).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := x)])
  have h0 : f 0 ≤ f t := hmono ht
  change Real.sin 0 - (0 - 0 ^ 3 / 6) ≤ Real.sin t - (t - t ^ 3 / 6) at h0
  rw [Real.sin_zero] at h0; linarith

private lemma cos_le_taylor4_all (θ : ℝ) : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
  suffices hpos : ∀ t ≥ 0, Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    have h := hpos |θ| (abs_nonneg θ)
    rwa [Real.cos_abs, sq_abs, abs_pow_four] at h
  intro t ht
  let g : ℝ → ℝ := fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
  have hdg : ∀ x, HasDerivAt g (Real.sin x - (x - x ^ 3 / 6)) x := fun x ↦ by
    have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      simpa [show (2 * x ^ (2 - 1)) / 2 = x by ring] using (hasDerivAt_pow 2 x).div_const 2
    have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (x ^ 3 / 6) x := by
      simpa [show (4 * x ^ (4 - 1)) / 24 = x ^ 3 / 6 by ring] using
        (hasDerivAt_pow 4 x).div_const 24
    refine (((hasDerivAt_const x (1 : ℝ)).sub hp2).add hp4).sub (Real.hasDerivAt_cos x)
      |>.congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x _ ↦ (hdg x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdg x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hdg x).deriv]
        exact sub_nonneg.mpr (sin_ge_sub_cube_div_six (interior_subset hx)))
  have h0 : g 0 ≤ g t := hmono (le_refl (0 : ℝ)) ht ht
  change (1 - 0 ^ 2 / 2 + 0 ^ 4 / 24) - Real.cos 0 ≤
    (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t at h0
  rw [Real.cos_zero] at h0; linarith

private lemma abs_sin_sub_taylor3_le (θ : ℝ) : |Real.sin θ - (θ - θ ^ 3 / 6)| ≤ |θ| ^ 5 / 120 := by
  have hpos : ∀ t ≥ 0, |Real.sin t - (t - t ^ 3 / 6)| ≤ t ^ 5 / 120 := fun t ht ↦ by
    let k : ℝ → ℝ := fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
    have hdk : ∀ x, HasDerivAt k ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := fun x ↦ by
      have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
        simpa [show (3 * x ^ (3 - 1)) / 6 = x ^ 2 / 2 by ring] using
          (hasDerivAt_pow 3 x).div_const 6
      have hp5 : HasDerivAt (fun y : ℝ ↦ y ^ 5 / 120) (x ^ 4 / 24) x := by
        simpa [show (5 * x ^ (5 - 1)) / 120 = x ^ 4 / 24 by ring] using
          (hasDerivAt_pow 5 x).div_const 120
      exact (((hasDerivAt_id x).sub hp3).add hp5).sub (Real.hasDerivAt_sin x)
    have hmono : Monotone k := monotone_of_deriv_nonneg
      (fun x ↦ (hdk x).differentiableAt)
      (fun x ↦ by rw [(hdk x).deriv]; linarith [cos_le_taylor4_all x])
    have hk0 : k 0 ≤ k t := hmono ht
    change (0 - 0 ^ 3 / 6 + 0 ^ 5 / 120) - Real.sin 0 ≤
      (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t at hk0
    rw [Real.sin_zero] at hk0
    have hge := sin_ge_sub_cube_div_six ht
    have ht5 : 0 ≤ t ^ 5 := pow_nonneg ht 5
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total 0 θ with hθ | hθ
  · simpa [abs_of_nonneg hθ] using hpos θ hθ
  · have h1 := hpos (-θ) (neg_nonneg.mpr hθ)
    have heq : |Real.sin (-θ) - (-θ - (-θ) ^ 3 / 6)| = |Real.sin θ - (θ - θ ^ 3 / 6)| := by
      rw [Real.sin_neg, ← abs_neg]; congr 1; ring
    rwa [heq, ← abs_of_nonpos hθ] at h1

private lemma abs_cos_sub_taylor4_le (θ : ℝ) :
    |Real.cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24)| ≤ |θ| ^ 5 / 120 := by
  have hpos : ∀ t ≥ 0, (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t ≤ t ^ 6 / 720 := fun t ht ↦ by
    let m : ℝ → ℝ := fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
    have hdm : ∀ x, HasDerivAt m ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) x := fun x ↦ by
      have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa [show (2 * x ^ (2 - 1)) / 2 = x by ring] using (hasDerivAt_pow 2 x).div_const 2
      have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (x ^ 3 / 6) x := by
        simpa [show (4 * x ^ (4 - 1)) / 24 = x ^ 3 / 6 by ring] using
          (hasDerivAt_pow 4 x).div_const 24
      have hp6 : HasDerivAt (fun y : ℝ ↦ y ^ 6 / 720) (x ^ 5 / 120) x := by
        simpa [show (6 * x ^ (6 - 1)) / 720 = x ^ 5 / 120 by ring] using
          (hasDerivAt_pow 6 x).div_const 720
      refine (Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub hp2).add hp4).sub hp6) |>.congr_deriv ?_
      ring
    have hmono : MonotoneOn m (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (fun x _ ↦ (hdm x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hdm x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hdm x).deriv]
          have h5 := (abs_le.mp (abs_sin_sub_taylor3_le x)).2
          rw [abs_of_nonneg (interior_subset hx)] at h5; linarith)
    have hm0 : m 0 ≤ m t := hmono (le_refl (0 : ℝ)) ht ht
    change Real.cos 0 - (1 - 0 ^ 2 / 2 + 0 ^ 4 / 24 - 0 ^ 6 / 720) ≤
      Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) at hm0
    rw [Real.cos_zero] at hm0; linarith
  let a := (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - Real.cos θ
  have ha0 : 0 ≤ a := sub_nonneg.mpr (cos_le_taylor4_all θ)
  have ha4 : a ≤ |θ| ^ 4 / 24 := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
    have hp := abs_pow_four θ
    change (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - Real.cos θ ≤ |θ| ^ 4 / 24
    linarith
  have ha6 : a ≤ |θ| ^ 6 / 720 := by
    have h6 := hpos |θ| (abs_nonneg θ)
    rw [Real.cos_abs, sq_abs, abs_pow_four] at h6
    exact h6
  have hsq : a ^ 2 ≤ (|θ| ^ 5 / 120) ^ 2 := by
    have hm := mul_le_mul ha4 ha6 ha0 (by positivity)
    calc a ^ 2 = a * a := sq a
      _ ≤ (|θ| ^ 4 / 24) * (|θ| ^ 6 / 720) := hm
      _ ≤ (|θ| ^ 5 / 120) ^ 2 := by nlinarith [pow_nonneg (abs_nonneg θ) 10]
  have habs : |Real.cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24)| = a := by
    rw [← abs_neg, show -(Real.cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24)) = a by dsimp [a]; ring,
      abs_of_nonneg ha0]
  rw [habs]
  exact (sq_le_sq₀ ha0 (by positivity)).mp hsq

private lemma yoshidaS4Auto_physGyroShearLin_coord0 (ω h : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    yoshidaS4Auto (fun τ u ↦ physGyroShearLin ω τ u) h v 0 -
        ((1 - (ω * h) ^ 2 / 2 + (ω * h) ^ 4 / 24) * v 0 + (-(ω * h) + (ω * h) ^ 3 / 6) * v 1) =
      ((yoshidaGamma1 ^ 2 / 16 - yoshidaGamma1 / 24 + 1 / 144) * (ω * h) ^ 6) * v 0 +
        ((yoshidaGamma1 ^ 2 / 24 - yoshidaGamma1 / 24) * (ω * h) ^ 5 +
          (-yoshidaGamma1 ^ 2 / 24 + yoshidaGamma1 / 36 - 1 / 192) * (ω * h) ^ 7) * v 1 := by
  have h2 : yoshidaGamma2 = 1 - 2 * yoshidaGamma1 := by linear_combination yoshidaGamma_sum_eq_one
  have hc := yoshidaGamma1_cubic_rel
  simp only [yoshidaS4Auto_apply, physGyroShearLin_apply, euclidVec3_apply_zero,
    euclidVec3_apply_one, h2]
  linear_combination
    ((ω * h) ^ 4 * (1 / 24) + (ω * h) ^ 6 * (yoshidaGamma1 ^ 3 / 24 -
        yoshidaGamma1 ^ 2 / 48 + 1 / 144)) * v 0 * hc +
    ((ω * h) ^ 3 * (-1 / 12) + (ω * h) ^ 5 * (yoshidaGamma1 ^ 2 / 24 - yoshidaGamma1 / 24) +
      (ω * h) ^ 7 * (-yoshidaGamma1 ^ 4 / 48 + yoshidaGamma1 ^ 3 / 96 -
        yoshidaGamma1 / 288 - 1 / 192)) * v 1 * hc

private lemma yoshidaS4Auto_physGyroShearLin_coord1 (ω h : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    yoshidaS4Auto (fun τ u ↦ physGyroShearLin ω τ u) h v 1 -
        (((ω * h) - (ω * h) ^ 3 / 6) * v 0 + (1 - (ω * h) ^ 2 / 2 + (ω * h) ^ 4 / 24) * v 1) =
      ((-yoshidaGamma1 ^ 2 / 12 + yoshidaGamma1 / 24) * (ω * h) ^ 5) * v 0 +
        ((yoshidaGamma1 ^ 2 / 16 - yoshidaGamma1 / 24 + 1 / 144) * (ω * h) ^ 6) * v 1 := by
  have h2 : yoshidaGamma2 = 1 - 2 * yoshidaGamma1 := by linear_combination yoshidaGamma_sum_eq_one
  have hc := yoshidaGamma1_cubic_rel
  simp only [yoshidaS4Auto_apply, physGyroShearLin_apply, euclidVec3_apply_zero,
    euclidVec3_apply_one, h2]
  linear_combination
    ((ω * h) ^ 3 * (-1 / 6) + (ω * h) ^ 5 * (-yoshidaGamma1 ^ 2 / 12 +
        yoshidaGamma1 / 24)) * v 0 * hc +
    ((ω * h) ^ 4 * (1 / 24) + (ω * h) ^ 6 * (yoshidaGamma1 ^ 3 / 24 -
        yoshidaGamma1 ^ 2 / 48 + 1 / 144)) * v 1 * hc

private lemma yoshidaGamma1_coeff_bounds :
    |yoshidaGamma1 ^ 2 / 16 - yoshidaGamma1 / 24 + 1 / 144| ≤ 1 / 4 ∧
      |yoshidaGamma1 ^ 2 / 24 - yoshidaGamma1 / 24| ≤ 1 / 4 ∧
      |-yoshidaGamma1 ^ 2 / 24 + yoshidaGamma1 / 36 - 1 / 192| ≤ 1 / 4 ∧
      |-yoshidaGamma1 ^ 2 / 12 + yoshidaGamma1 / 24| ≤ 1 / 4 := by
  let g₁ := yoshidaGamma1
  have hg₁_gt : 1 < g₁ := one_lt_yoshidaGamma1
  have hg₁_lt : g₁ < 3 / 2 := yoshidaGamma1_lt_three_halves
  have hsq_lo : 2 * g₁ - 1 ≤ g₁ ^ 2 := by
    have h0 : 0 ≤ (g₁ - 1) ^ 2 := sq_nonneg (g₁ - 1)
    linarith [show (g₁ - 1) ^ 2 = g₁ ^ 2 - 2 * g₁ + 1 by ring]
  have hsq_hi : g₁ ^ 2 ≤ (5 / 2) * g₁ - 3 / 2 := by
    have h0 : 0 ≤ (g₁ - 1) * (3 / 2 - g₁) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (g₁ - 1) * (3 / 2 - g₁) = -g₁ ^ 2 + (5 / 2) * g₁ - 3 / 2 by ring]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Local fifth-order accuracy of the Yoshida $S_4$ triple-jump composition applied to the
physical directional gyro-shear operator `physGyroShearLin ω`: for every cyclotron frequency `ω`,
time step `h`, and velocity `v : EuclideanSpace ℝ (Fin 3)`, the Euclidean error against
`cyclotronRotEquiv ω h v` is bounded by
`(1 + |ω * h| + |ω * h| ^ 2) * |ω * h| ^ 5 * ‖v‖`. -/
theorem norm_yoshidaS4Auto_physGyroShearLin_sub_cyclotronRotEquiv_le (ω h : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖yoshidaS4Auto (fun τ u ↦ physGyroShearLin ω τ u) h v - cyclotronRotEquiv ω h v‖ ≤
      (1 + |ω * h| + |ω * h| ^ 2) * |ω * h| ^ 5 * ‖v‖ := by
  let θ := ω * h
  let g₁ := yoshidaGamma1
  obtain ⟨hc1, hc2, hc3, hc4⟩ := yoshidaGamma1_coeff_bounds
  let w := yoshidaS4Auto (fun τ u ↦ physGyroShearLin ω τ u) h v
  let r := cyclotronRotEquiv ω h v
  change ‖w - r‖ ≤ (1 + |θ| + |θ| ^ 2) * |θ| ^ 5 * ‖v‖
  have hw0 : w 0 - ((1 - θ ^ 2 / 2 + θ ^ 4 / 24) * v 0 + (-θ + θ ^ 3 / 6) * v 1) =
      ((g₁ ^ 2 / 16 - g₁ / 24 + 1 / 144) * θ ^ 6) * v 0 +
        ((g₁ ^ 2 / 24 - g₁ / 24) * θ ^ 5 + (-g₁ ^ 2 / 24 + g₁ / 36 - 1 / 192) * θ ^ 7) * v 1 :=
    yoshidaS4Auto_physGyroShearLin_coord0 ω h v
  have hw1 : w 1 - ((θ - θ ^ 3 / 6) * v 0 + (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * v 1) =
      ((-g₁ ^ 2 / 12 + g₁ / 24) * θ ^ 5) * v 0 +
        ((g₁ ^ 2 / 16 - g₁ / 24 + 1 / 144) * θ ^ 6) * v 1 :=
    yoshidaS4Auto_physGyroShearLin_coord1 ω h v
  have hw2 : (w - r) 2 = 0 := by
    simp [w, r, yoshidaS4Auto_apply, physGyroShearLin_apply, cyclotronRotEquiv_apply]
  have hr0 : r 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := by
    simp [r, θ, cyclotronRotEquiv_apply]
  have hr1 : r 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := by
    simp [r, θ, cyclotronRotEquiv_apply]
  let K := (1 / 2 + (1 / 2) * |θ| + (1 / 2) * |θ| ^ 2) * |θ| ^ 5
  have hK : 0 ≤ K := by positivity
  have habs4 : ∀ a₁ a₂ a₃ a₄ : ℝ, |(a₁ + a₂) + (a₃ + a₄)| ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
    fun a₁ a₂ a₃ a₄ ↦ by
      linarith [abs_add_le a₁ a₂, abs_add_le a₃ a₄, abs_add_le (a₁ + a₂) (a₃ + a₄)]
  have hp5v0 : 0 ≤ |θ| ^ 5 * |v 0| := by positivity
  have hp6v0 : 0 ≤ |θ| ^ 6 * |v 0| := by positivity
  have hp7v0 : 0 ≤ |θ| ^ 7 * |v 0| := by positivity
  have hp5v1 : 0 ≤ |θ| ^ 5 * |v 1| := by positivity
  have hp6v1 : 0 ≤ |θ| ^ 6 * |v 1| := by positivity
  have hp7v1 : 0 ≤ |θ| ^ 7 * |v 1| := by positivity
  have hKv_eq : K * (|v 0| + |v 1|) =
      (1 / 2) * (|θ| ^ 5 * |v 0|) + (1 / 2) * (|θ| ^ 6 * |v 0|) +
        (1 / 2) * (|θ| ^ 7 * |v 0|) + (1 / 2) * (|θ| ^ 5 * |v 1|) +
        (1 / 2) * (|θ| ^ 6 * |v 1|) + (1 / 2) * (|θ| ^ 7 * |v 1|) := by
    dsimp [K]; ring
  have hd0 : |(w - r) 0| ≤ K * (|v 0| + |v 1|) := by
    have hsplit : (w - r) 0 =
        (w 0 - ((1 - θ ^ 2 / 2 + θ ^ 4 / 24) * v 0 + (-θ + θ ^ 3 / 6) * v 1)) +
          ((1 - θ ^ 2 / 2 + θ ^ 4 / 24 - Real.cos θ) * v 0 +
            (Real.sin θ - (θ - θ ^ 3 / 6)) * v 1) := by
      rw [PiLp.sub_apply, hr0]; ring
    rw [hsplit, hw0]
    have ht1 : |((g₁ ^ 2 / 16 - g₁ / 24 + 1 / 144) * θ ^ 6) * v 0| ≤
        (1 / 4) * (|θ| ^ 6 * |v 0|) := by
      rw [abs_mul, abs_mul, abs_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right hc1 hp6v0
    have ht2 : |((g₁ ^ 2 / 24 - g₁ / 24) * θ ^ 5 +
          (-g₁ ^ 2 / 24 + g₁ / 36 - 1 / 192) * θ ^ 7) * v 1| ≤
        (1 / 4) * (|θ| ^ 5 * |v 1|) + (1 / 4) * (|θ| ^ 7 * |v 1|) := by
      calc |((g₁ ^ 2 / 24 - g₁ / 24) * θ ^ 5 +
              (-g₁ ^ 2 / 24 + g₁ / 36 - 1 / 192) * θ ^ 7) * v 1|
          = |(g₁ ^ 2 / 24 - g₁ / 24) * θ ^ 5 * v 1 +
              (-g₁ ^ 2 / 24 + g₁ / 36 - 1 / 192) * θ ^ 7 * v 1| := by rw [add_mul]
        _ ≤ |(g₁ ^ 2 / 24 - g₁ / 24) * θ ^ 5 * v 1| +
              |(-g₁ ^ 2 / 24 + g₁ / 36 - 1 / 192) * θ ^ 7 * v 1| := abs_add_le _ _
        _ ≤ (1 / 4) * (|θ| ^ 5 * |v 1|) + (1 / 4) * (|θ| ^ 7 * |v 1|) := by
            refine add_le_add ?_ ?_
            · rw [abs_mul, abs_mul, abs_pow, mul_assoc]
              exact mul_le_mul_of_nonneg_right hc2 hp5v1
            · rw [abs_mul, abs_mul, abs_pow, mul_assoc]
              exact mul_le_mul_of_nonneg_right hc3 hp7v1
    have ht3 : |(1 - θ ^ 2 / 2 + θ ^ 4 / 24 - Real.cos θ) * v 0| ≤
        (1 / 120) * (|θ| ^ 5 * |v 0|) := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right (abs_cos_sub_taylor4_le θ) (abs_nonneg _)).trans_eq
        (by ring)
    have ht4 : |(Real.sin θ - (θ - θ ^ 3 / 6)) * v 1| ≤ (1 / 120) * (|θ| ^ 5 * |v 1|) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_sin_sub_taylor3_le θ) (abs_nonneg _)).trans_eq
        (by ring)
    refine (habs4 _ _ _ _).trans ?_
    rw [hKv_eq]
    linarith
  have hd1 : |(w - r) 1| ≤ K * (|v 0| + |v 1|) := by
    have hsplit : (w - r) 1 =
        (w 1 - ((θ - θ ^ 3 / 6) * v 0 + (1 - θ ^ 2 / 2 + θ ^ 4 / 24) * v 1)) +
          (((θ - θ ^ 3 / 6) - Real.sin θ) * v 0 +
            (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - Real.cos θ) * v 1) := by
      rw [PiLp.sub_apply, hr1]; ring
    rw [hsplit, hw1]
    have ht1 : |((-g₁ ^ 2 / 12 + g₁ / 24) * θ ^ 5) * v 0| ≤ (1 / 4) * (|θ| ^ 5 * |v 0|) := by
      rw [abs_mul, abs_mul, abs_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right hc4 hp5v0
    have ht2 : |((g₁ ^ 2 / 16 - g₁ / 24 + 1 / 144) * θ ^ 6) * v 1| ≤
        (1 / 4) * (|θ| ^ 6 * |v 1|) := by
      rw [abs_mul, abs_mul, abs_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right hc1 hp6v1
    have ht3 : |((θ - θ ^ 3 / 6) - Real.sin θ) * v 0| ≤ (1 / 120) * (|θ| ^ 5 * |v 0|) := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right (abs_sin_sub_taylor3_le θ) (abs_nonneg _)).trans_eq
        (by ring)
    have ht4 : |(1 - θ ^ 2 / 2 + θ ^ 4 / 24 - Real.cos θ) * v 1| ≤
        (1 / 120) * (|θ| ^ 5 * |v 1|) := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right (abs_cos_sub_taylor4_le θ) (abs_nonneg _)).trans_eq
        (by ring)
    refine (habs4 _ _ _ _).trans ?_
    rw [hKv_eq]
    linarith
  have hsq : ‖w - r‖ ^ 2 ≤ ((1 + |θ| + |θ| ^ 2) * |θ| ^ 5 * ‖v‖) ^ 2 := by
    have hw_norm : ‖w - r‖ ^ 2 = |(w - r) 0| ^ 2 + |(w - r) 1| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, hw2]
    have hv_norm : (|v 0| + |v 1|) ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      have hdiff : 0 ≤ (|v 0| - |v 1|) ^ 2 := sq_nonneg _
      have hv2 : 0 ≤ |v 2| ^ 2 := sq_nonneg _
      linarith [show (|v 0| + |v 1|) ^ 2 + (|v 0| - |v 1|) ^ 2 + 2 * |v 2| ^ 2 =
        2 * (|v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2) by ring]
    have h0_sq : |(w - r) 0| ^ 2 ≤ K ^ 2 * (|v 0| + |v 1|) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hd0 2).trans_eq (mul_pow _ _ 2)
    have h1_sq : |(w - r) 1| ^ 2 ≤ K ^ 2 * (|v 0| + |v 1|) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hd1 2).trans_eq (mul_pow _ _ 2)
    rw [hw_norm]
    calc |(w - r) 0| ^ 2 + |(w - r) 1| ^ 2
        ≤ 2 * K ^ 2 * (|v 0| + |v 1|) ^ 2 := by linarith
      _ ≤ 2 * K ^ 2 * (2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hv_norm (by positivity)
      _ = ((1 + |θ| + |θ| ^ 2) * |θ| ^ 5 * ‖v‖) ^ 2 := by dsimp [K]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end Papers.arxiv_2406_09941
