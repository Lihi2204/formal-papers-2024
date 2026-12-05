module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16291.RectFractional

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-Frequency Semi-Discrete Variational Reduction

Formalizes the Section 4.1 high-frequency semi-discrete dynamical system
`\eqref{eq:linear-sys-hf}` and its variational derivation from `\eqref{eq:vform-2d}` and
`\eqref{eq:2D-SE-HF}` for Samardhi Yadav and Vishal Vaibhav, *"Transparent boundary condition and
its high frequency approximation for the Schrödinger equation on a rectangular computational
domain"* (`arXiv:2405.16291v1`), under standard Lean axioms.

## Main declarations

* `hfSemiDiscreteFPlus`, `hfSemiDiscreteFMinus`, `hfSemiDiscreteLocalRHS`,
  `SatisfiesHFSemiDiscrete`: semi-discrete HF operators and ODE condition
  `\eqref{eq:linear-sys-hf}`, with non-vacuity witness `satisfiesHFSemiDiscrete_zero`.
* `hfSubstitutedBoundary1`, `hfSubstitutedBoundary2`, `SatisfiesHFWeakForm`,
  `hf_variational_to_semiDiscrete`, `hf_variational_to_semiDiscrete_nonvacuous`:
  boundary-substituted 2D Lobatto-Galerkin weak form `\eqref{eq:vform-2d}` +
  `\eqref{eq:hf-i-one}`–`\eqref{eq:hf-i-two}` proved equivalent (`↔`) to `SatisfiesHFSemiDiscrete`
  for all $C^1([0, \infty))$ trajectories, together with a nonzero interior-mode witness.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 4.1 (lines 973–1109).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Interval Matrix.Norms.Elementwise Nat Topology

namespace Papers.arxiv_2405_16291

/-! ### Section 4.1: High-Frequency Semi-Discrete System -/

/-- Nonlocal $+1/2$ term $\hat{F}_+(U) = e^{-i\pi/4}(\sqrt{\beta_1}\Lambda_1 U M_2 +
\sqrt{\beta_2} M_1 U \Lambda_2)$ from `\eqref{eq:linear-sys-hf-split}`. -/
noncomputable def hfSemiDiscreteFPlus {N1 N2 : ℕ} (d : RectDomain)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  phaseNegPiFour •
    (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) • (L1 * U * M2) +
      ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) • (M1 * U * L2))

theorem hfSemiDiscreteFPlus_def {N1 N2 : ℕ} (d : RectDomain)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteFPlus d U =
      phaseNegPiFour •
        (((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) •
            (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2) +
          ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
            (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)) := rfl

@[simp]
theorem hfSemiDiscreteFPlus_zero {N1 N2 : ℕ} (d : RectDomain) :
    hfSemiDiscreteFPlus (N1 := N1) (N2 := N2) d 0 = 0 := by
  simp [hfSemiDiscreteFPlus_def]

theorem hfSemiDiscreteFPlus_add {N1 N2 : ℕ} (d : RectDomain)
    (U V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteFPlus d (U + V) = hfSemiDiscreteFPlus d U + hfSemiDiscreteFPlus d V := by
  simp only [hfSemiDiscreteFPlus_def, Matrix.add_mul, Matrix.mul_add, smul_add]
  abel

theorem hfSemiDiscreteFPlus_smul {N1 N2 : ℕ} (d : RectDomain) (c : ℂ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteFPlus d (c • U) = c • hfSemiDiscreteFPlus d U := by
  simp only [hfSemiDiscreteFPlus_def, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_comm c]

/-- Nonlocal $-1/2$ term $\hat{F}_-(U) = \frac{1}{2} e^{i\pi/4}(\sqrt{\beta_1}\beta_2
\Lambda_1 U S_2 + \beta_1\sqrt{\beta_2} S_1 U \Lambda_2)$ from `\eqref{eq:linear-sys-hf-split}`. -/
noncomputable def hfSemiDiscreteFMinus {N1 N2 : ℕ} (d : RectDomain)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  ((1 / 2 : ℂ) * phasePosPiFour) •
    (((Real.sqrt (rectBeta1 d) * rectBeta2 d : ℝ) : ℂ) • (L1 * U * S2) +
      ((rectBeta1 d * Real.sqrt (rectBeta2 d) : ℝ) : ℂ) • (S1 * U * L2))

theorem hfSemiDiscreteFMinus_def {N1 N2 : ℕ} (d : RectDomain)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteFMinus d U =
      ((1 / 2 : ℂ) * phasePosPiFour) •
        (((Real.sqrt (rectBeta1 d) * rectBeta2 d : ℝ) : ℂ) •
            (lobattoBoundaryProjC N1 * U * lobattoStiffnessMatrixC N2) +
          ((rectBeta1 d * Real.sqrt (rectBeta2 d) : ℝ) : ℂ) •
            (lobattoStiffnessMatrixC N1 * U * lobattoBoundaryProjC N2)) := rfl

@[simp]
theorem hfSemiDiscreteFMinus_zero {N1 N2 : ℕ} (d : RectDomain) :
    hfSemiDiscreteFMinus (N1 := N1) (N2 := N2) d 0 = 0 := by
  simp [hfSemiDiscreteFMinus_def]

theorem hfSemiDiscreteFMinus_add {N1 N2 : ℕ} (d : RectDomain)
    (U V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteFMinus d (U + V) = hfSemiDiscreteFMinus d U + hfSemiDiscreteFMinus d V := by
  simp only [hfSemiDiscreteFMinus_def, Matrix.add_mul, Matrix.mul_add, smul_add]
  abel

theorem hfSemiDiscreteFMinus_smul {N1 N2 : ℕ} (d : RectDomain) (c : ℂ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteFMinus d (c • U) = c • hfSemiDiscreteFMinus d U := by
  simp only [hfSemiDiscreteFMinus_def, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_comm c]

/-- Local RHS of `\eqref{eq:linear-sys-hf-split}`: $\beta_1 S_1 U M_2 + \beta_2 M_1 U S_2 +
\frac{3}{4}\sqrt{\beta_1\beta_2} \Lambda_1 U \Lambda_2$. -/
noncomputable def hfSemiDiscreteLocalRHS {N1 N2 : ℕ} (d : RectDomain)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  let S1 := lobattoStiffnessMatrixC N1
  let S2 := lobattoStiffnessMatrixC N2
  let L1 := lobattoBoundaryProjC N1
  let L2 := lobattoBoundaryProjC N2
  ((rectBeta1 d : ℝ) : ℂ) • (S1 * U * M2) +
    ((rectBeta2 d : ℝ) : ℂ) • (M1 * U * S2) +
    (((3 / 4 : ℝ) * Real.sqrt (rectBeta1 d * rectBeta2 d) : ℝ) : ℂ) • (L1 * U * L2)

theorem hfSemiDiscreteLocalRHS_def {N1 N2 : ℕ} (d : RectDomain)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteLocalRHS d U =
      ((rectBeta1 d : ℝ) : ℂ) • (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2) +
        ((rectBeta2 d : ℝ) : ℂ) • (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2) +
        (((3 / 4 : ℝ) * Real.sqrt (rectBeta1 d * rectBeta2 d) : ℝ) : ℂ) •
          (lobattoBoundaryProjC N1 * U * lobattoBoundaryProjC N2) := rfl

@[simp]
theorem hfSemiDiscreteLocalRHS_zero {N1 N2 : ℕ} (d : RectDomain) :
    hfSemiDiscreteLocalRHS (N1 := N1) (N2 := N2) d 0 = 0 := by
  simp [hfSemiDiscreteLocalRHS_def]

theorem hfSemiDiscreteLocalRHS_add {N1 N2 : ℕ} (d : RectDomain)
    (U V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteLocalRHS d (U + V) =
      hfSemiDiscreteLocalRHS d U + hfSemiDiscreteLocalRHS d V := by
  simp only [hfSemiDiscreteLocalRHS_def, Matrix.add_mul, Matrix.mul_add, smul_add]
  abel

theorem hfSemiDiscreteLocalRHS_smul {N1 N2 : ℕ} (d : RectDomain) (c : ℂ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    hfSemiDiscreteLocalRHS d (c • U) = c • hfSemiDiscreteLocalRHS d U := by
  simp only [hfSemiDiscreteLocalRHS_def, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_comm c]

/-- Semi-discrete HF dynamical equation `\eqref{eq:linear-sys-hf}` for $t \mapsto \hat{U}(t)$. -/
def SatisfiesHFSemiDiscrete {N1 N2 : ℕ} (d : RectDomain)
    (U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Prop :=
  let M1 := lobattoMassMatrixC N1
  let M2 := lobattoMassMatrixC N2
  ∀ t > 0,
    Complex.I • (M1 * deriv U t * M2) =
      hfSemiDiscreteLocalRHS d (U t) +
        halfTimeDeriv (fun s ↦ hfSemiDiscreteFPlus d (U s)) t +
        halfTimeIntegral (fun s ↦ hfSemiDiscreteFMinus d (U s)) t

private lemma deriv_phys_expansion_fst {N1 N2 : ℕ} (d : RectDomain) (_hd : d.IsNonDegenerate)
    (V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (x1 x2 : ℝ) :
    deriv (fun s ↦ lobattoExpansion2D V (rectPhysToRefX1 d s) (rectPhysToRefX2 d x2)) x1 =
      ((rectJac1 d)⁻¹ : ℂ) *
        deriv (fun y1 ↦ lobattoExpansion2D V y1 (rectPhysToRefX2 d x2)) (rectPhysToRefX1 d x1) := by
  have hd_ref := hasDerivAt_lobattoExpansion2D_fst V (rectPhysToRefX1 d x1)
    (rectPhysToRefX2 d x2)
  have hd_comp := hd_ref.scomp x1 (hasDerivAt_rectPhysToRefX1 d x1)
  simpa [Function.comp_def, hd_ref.deriv, smul_eq_mul, mul_comm, Complex.real_smul] using
    hd_comp.deriv

private lemma deriv2_phys_expansion_fst {N1 N2 : ℕ} (d : RectDomain) (hd : d.IsNonDegenerate)
    (V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (x1 x2 : ℝ) :
    deriv (fun y1 ↦ deriv (fun z1 ↦
        lobattoExpansion2D V (rectPhysToRefX1 d z1) (rectPhysToRefX2 d x2)) y1) x1 =
      (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        deriv (fun r ↦ deriv (fun s ↦
          lobattoExpansion2D V s (rectPhysToRefX2 d x2)) r) (rectPhysToRefX1 d x1) := by
  have hfun : (fun y1 ↦ deriv (fun z1 ↦
        lobattoExpansion2D V (rectPhysToRefX1 d z1) (rectPhysToRefX2 d x2)) y1) =
      fun y1 ↦ ((rectJac1 d)⁻¹ : ℂ) *
        deriv (fun s ↦ lobattoExpansion2D V s (rectPhysToRefX2 d x2)) (rectPhysToRefX1 d y1) :=
    funext fun y1 ↦ deriv_phys_expansion_fst d hd V y1 x2
  rw [hfun]
  have hd_ref := hasDerivAt_deriv_lobattoExpansion2D_fst V (rectPhysToRefX1 d x1)
    (rectPhysToRefX2 d x2)
  have hd_comp := (hd_ref.scomp x1 (hasDerivAt_rectPhysToRefX1 d x1)).const_mul
    ((rectJac1 d)⁻¹ : ℂ)
  have hd_eq : deriv (fun y1 ↦ ((rectJac1 d)⁻¹ : ℂ) *
        deriv (fun s ↦ lobattoExpansion2D V s (rectPhysToRefX2 d x2)) (rectPhysToRefX1 d y1)) x1 =
      ((rectJac1 d)⁻¹ : ℂ) *
        ((rectJac1 d)⁻¹ • deriv (fun r ↦ deriv (fun s ↦
          lobattoExpansion2D V s (rectPhysToRefX2 d x2)) r) (rectPhysToRefX1 d x1)) := by
    simpa [Function.comp_def, hd_ref.deriv] using hd_comp.deriv
  rw [hd_eq]
  simp only [Complex.real_smul, zpow_neg, zpow_two]
  push_cast
  ring

private lemma deriv_phys_expansion_snd {N1 N2 : ℕ} (d : RectDomain) (_hd : d.IsNonDegenerate)
    (V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (x1 x2 : ℝ) :
    deriv (fun s ↦ lobattoExpansion2D V (rectPhysToRefX1 d x1) (rectPhysToRefX2 d s)) x2 =
      ((rectJac2 d)⁻¹ : ℂ) *
        deriv (fun y2 ↦ lobattoExpansion2D V (rectPhysToRefX1 d x1) y2) (rectPhysToRefX2 d x2) := by
  have hd_ref := hasDerivAt_lobattoExpansion2D_snd V (rectPhysToRefX1 d x1)
    (rectPhysToRefX2 d x2)
  have hd_comp := hd_ref.scomp x2 (hasDerivAt_rectPhysToRefX2 d x2)
  simpa [Function.comp_def, hd_ref.deriv, smul_eq_mul, mul_comm, Complex.real_smul] using
    hd_comp.deriv

private lemma deriv2_phys_expansion_snd {N1 N2 : ℕ} (d : RectDomain) (hd : d.IsNonDegenerate)
    (V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (x1 x2 : ℝ) :
    deriv (fun y2 ↦ deriv (fun z2 ↦
        lobattoExpansion2D V (rectPhysToRefX1 d x1) (rectPhysToRefX2 d z2)) y2) x2 =
      (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        deriv (fun r ↦ deriv (fun s ↦
          lobattoExpansion2D V (rectPhysToRefX1 d x1) s) r) (rectPhysToRefX2 d x2) := by
  have hfun : (fun y2 ↦ deriv (fun z2 ↦
        lobattoExpansion2D V (rectPhysToRefX1 d x1) (rectPhysToRefX2 d z2)) y2) =
      fun y2 ↦ ((rectJac2 d)⁻¹ : ℂ) *
        deriv (fun s ↦ lobattoExpansion2D V (rectPhysToRefX1 d x1) s) (rectPhysToRefX2 d y2) :=
    funext fun y2 ↦ deriv_phys_expansion_snd d hd V x1 y2
  rw [hfun]
  have hd_ref := hasDerivAt_deriv_lobattoExpansion2D_snd V (rectPhysToRefX1 d x1)
    (rectPhysToRefX2 d x2)
  have hd_comp := (hd_ref.scomp x2 (hasDerivAt_rectPhysToRefX2 d x2)).const_mul
    ((rectJac2 d)⁻¹ : ℂ)
  have hd_eq : deriv (fun y2 ↦ ((rectJac2 d)⁻¹ : ℂ) *
        deriv (fun s ↦ lobattoExpansion2D V (rectPhysToRefX1 d x1) s) (rectPhysToRefX2 d y2)) x2 =
      ((rectJac2 d)⁻¹ : ℂ) *
        ((rectJac2 d)⁻¹ • deriv (fun r ↦ deriv (fun s ↦
          lobattoExpansion2D V (rectPhysToRefX1 d x1) s) r) (rectPhysToRefX2 d x2)) := by
    simpa [Function.comp_def, hd_ref.deriv] using hd_comp.deriv
  rw [hd_eq]
  simp only [Complex.real_smul, zpow_neg, zpow_two]
  push_cast
  ring

private lemma lobattoBoundary_ibp_fst {N1 N2 : ℕ} (W : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p2 : Fin (N2 + 1)) (σ1 : ℝ) :
    (∫ y2 in (-1 : ℝ)..1,
        (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) *
          deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W σ1 s) r) y2) =
      (((lobattoPoly p2.val).eval 1 : ℝ) : ℂ) *
          deriv (fun s ↦ lobattoExpansion2D W σ1 s) 1 -
        (((lobattoPoly p2.val).eval (-1) : ℝ) : ℂ) *
          deriv (fun s ↦ lobattoExpansion2D W σ1 s) (-1) -
        ∫ y2 in (-1 : ℝ)..1,
          (((lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D W σ1 s) y2 := by
  have hu : ∀ y ∈ [[-1, (1 : ℝ)]],
      HasDerivAt (fun y2 ↦ (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ))
        (((lobattoPoly p2.val).derivative.eval y : ℝ) : ℂ) y := fun y _ ↦
    ((lobattoPoly p2.val).hasDerivAt y).ofReal_comp
  have hv : ∀ y ∈ [[-1, (1 : ℝ)]],
      HasDerivAt (fun s ↦ deriv (fun z ↦ lobattoExpansion2D W σ1 z) s)
        (deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W σ1 s) r) y) y := fun y _ ↦ by
    have hd := hasDerivAt_deriv_lobattoExpansion2D_snd W σ1 y
    rwa [hd.deriv]
  have hu_int : IntervalIntegrable (fun y ↦ (((lobattoPoly p2.val).derivative.eval y : ℝ) : ℂ))
      volume (-1) 1 :=
    (Complex.continuous_ofReal.comp
      (lobattoPoly p2.val).derivative.continuous).intervalIntegrable (-1) 1
  have hv_int : IntervalIntegrable
      (fun y ↦ deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W σ1 s) r) y)
      volume (-1) 1 := by
    have heq : (fun y ↦ deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W σ1 s) r) y) =
        fun y ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          W q1 q2 * (((lobattoPoly q1.val).eval σ1 *
            (lobattoPoly q2.val).derivative.derivative.eval y : ℝ) : ℂ) :=
      funext fun y ↦ (hasDerivAt_deriv_lobattoExpansion2D_snd W σ1 y).deriv
    rw [heq]
    exact (continuous_finsetSum _ fun q1 _ ↦ continuous_finsetSum _ fun q2 _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).intervalIntegrable
        (-1) 1
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int

private lemma lobattoBoundary_ibp_snd {N1 N2 : ℕ} (W : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (σ2 : ℝ) :
    (∫ y1 in (-1 : ℝ)..1,
        (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
          deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W s σ2) r) y1) =
      (((lobattoPoly p1.val).eval 1 : ℝ) : ℂ) *
          deriv (fun s ↦ lobattoExpansion2D W s σ2) 1 -
        (((lobattoPoly p1.val).eval (-1) : ℝ) : ℂ) *
          deriv (fun s ↦ lobattoExpansion2D W s σ2) (-1) -
        ∫ y1 in (-1 : ℝ)..1,
          (((lobattoPoly p1.val).derivative.eval y1 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D W s σ2) y1 := by
  have hu : ∀ y ∈ [[-1, (1 : ℝ)]],
      HasDerivAt (fun y1 ↦ (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ))
        (((lobattoPoly p1.val).derivative.eval y : ℝ) : ℂ) y := fun y _ ↦
    ((lobattoPoly p1.val).hasDerivAt y).ofReal_comp
  have hv : ∀ y ∈ [[-1, (1 : ℝ)]],
      HasDerivAt (fun s ↦ deriv (fun z ↦ lobattoExpansion2D W z σ2) s)
        (deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W s σ2) r) y) y := fun y _ ↦ by
    have hd := hasDerivAt_deriv_lobattoExpansion2D_fst W y σ2
    rwa [hd.deriv]
  have hu_int : IntervalIntegrable (fun y ↦ (((lobattoPoly p1.val).derivative.eval y : ℝ) : ℂ))
      volume (-1) 1 :=
    (Complex.continuous_ofReal.comp
      (lobattoPoly p1.val).derivative.continuous).intervalIntegrable (-1) 1
  have hv_int : IntervalIntegrable
      (fun y ↦ deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W s σ2) r) y)
      volume (-1) 1 := by
    have heq : (fun y ↦ deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W s σ2) r) y) =
        fun y ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          W q1 q2 * (((lobattoPoly q1.val).derivative.derivative.eval y *
            (lobattoPoly q2.val).eval σ2 : ℝ) : ℂ) :=
      funext fun y ↦ (hasDerivAt_deriv_lobattoExpansion2D_fst W y σ2).deriv
    rw [heq]
    exact (continuous_finsetSum _ fun q1 _ ↦ continuous_finsetSum _ fun q2 _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).intervalIntegrable
        (-1) 1
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int

/-- Non-vacuity witness: the identically zero trajectory satisfies `SatisfiesHFSemiDiscrete`. -/
theorem satisfiesHFSemiDiscrete_zero {N1 N2 : ℕ} (d : RectDomain) :
    SatisfiesHFSemiDiscrete (N1 := N1) (N2 := N2) d 0 := by
  intro t _
  have hderiv : deriv (0 : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) t = 0 := deriv_const t 0
  have hfp : (fun s : ℝ ↦ hfSemiDiscreteFPlus (N1 := N1) (N2 := N2) d
      ((0 : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) s)) = 0 := by
    ext s; simp
  have hfm : (fun s : ℝ ↦ hfSemiDiscreteFMinus (N1 := N1) (N2 := N2) d
      ((0 : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) s)) = 0 := by
    ext s; simp
  have hht : halfTimeDeriv (0 : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) t = 0 := by
    rw [halfTimeDeriv_eq_deriv_halfTimeIntegral,
      show halfTimeIntegral (0 : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) = 0 from
        funext halfTimeIntegral_zero]
    simp
  rw [hderiv, hfp, hfm, hht, halfTimeIntegral_zero]
  simp

/-- Boundary-substituted left/right Galerkin functional $\mathcal{I}_1^{\mathrm{HF}}$ from
`\eqref{eq:hf-i-one}` (Section 4.1, lines 982–999), obtained by substituting the segment HF
boundary operators `\eqref{eq:2D-SE-HF}` on $y_1 = \pm 1$ into $\mathcal{I}_1$. -/
noncomputable def hfSubstitutedBoundary1 {N1 N2 : ℕ} (d : RectDomain)
    (U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) (t : ℝ) : ℂ :=
  ((rectJac1 d)⁻¹ : ℂ) *
    ((∫ y2 in (-1 : ℝ)..1,
        ((lobattoBasis2D p1.val p2.val 1 y2 : ℝ) : ℂ) *
          (-phaseNegPiFour *
              halfTimeDeriv (fun s ↦ lobattoExpansion2D (U s) 1 y2) t +
            (1 / 2 : ℂ) * phasePosPiFour * (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
              deriv (fun r ↦ deriv (fun z ↦
                halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) 1 z) t) r) y2)) +
      (∫ y2 in (-1 : ℝ)..1,
        ((lobattoBasis2D p1.val p2.val (-1) y2 : ℝ) : ℂ) *
          (-phaseNegPiFour *
              halfTimeDeriv (fun s ↦ lobattoExpansion2D (U s) (-1) y2) t +
            (1 / 2 : ℂ) * phasePosPiFour * (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
              deriv (fun r ↦ deriv (fun z ↦
                halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) (-1) z) t) r) y2)))

/-- Boundary-substituted bottom/top Galerkin functional $\mathcal{I}_2^{\mathrm{HF}}$ from
`\eqref{eq:hf-i-two}` (Section 4.1, lines 1001–1018), obtained by substituting the segment HF
boundary operators `\eqref{eq:2D-SE-HF}` on $y_2 = \pm 1$ into $\mathcal{I}_2$. -/
noncomputable def hfSubstitutedBoundary2 {N1 N2 : ℕ} (d : RectDomain)
    (U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) (t : ℝ) : ℂ :=
  ((rectJac2 d)⁻¹ : ℂ) *
    ((∫ y1 in (-1 : ℝ)..1,
        ((lobattoBasis2D p1.val p2.val y1 1 : ℝ) : ℂ) *
          (-phaseNegPiFour *
              halfTimeDeriv (fun s ↦ lobattoExpansion2D (U s) y1 1) t +
            (1 / 2 : ℂ) * phasePosPiFour * (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
              deriv (fun r ↦ deriv (fun z ↦
                halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) z 1) t) r) y1)) +
      (∫ y1 in (-1 : ℝ)..1,
        ((lobattoBasis2D p1.val p2.val y1 (-1) : ℝ) : ℂ) *
          (-phaseNegPiFour *
              halfTimeDeriv (fun s ↦ lobattoExpansion2D (U s) y1 (-1)) t +
            (1 / 2 : ℂ) * phasePosPiFour * (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
              deriv (fun r ↦ deriv (fun z ↦
                halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) z (-1)) t) r) y1)))

/-- Section 4.1 boundary- and corner-substituted Lobatto-Galerkin weak form
(`\eqref{eq:vform-2d}` together with `\eqref{eq:hf-i-one}`, `\eqref{eq:hf-i-two}`, and the corner
elimination display on lines 1045–1064): for every $t > 0$ and test index $(p_1, p_2)$,
$i\partial_t (u_N, \theta_{p_1,p_2}) - J_1^{-2}(\partial_{y_1} u_N, \phi'_{p_1}\phi_{p_2}) -
J_2^{-2}(\partial_{y_2} u_N, \phi_{p_1}\phi'_{p_2}) + \mathcal{I}_1^{\mathrm{HF}} +
\mathcal{I}_2^{\mathrm{HF}}$, with the four tangential-IBP corner boundary terms replaced via
`\eqref{eq:2D-SE-HF}` by $-\frac{3}{4}(J_1 J_2)^{-1}\sum_{\sigma_1,\sigma_2\in\{\pm 1\}}
\theta_{p_1,p_2}(\sigma_1,\sigma_2) u_N(\sigma_1,\sigma_2,t)$, vanishes. -/
def SatisfiesHFWeakForm {N1 N2 : ℕ} (d : RectDomain)
    (U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) : Prop :=
  ∀ t > 0, ∀ (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)),
    let W := fun y1 y2 ↦ halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) y1 y2) t
    let cornerIBP1 :=
      (1 / 2 : ℂ) * phasePosPiFour * ((rectJac1 d)⁻¹ : ℂ) * (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        ((((lobattoBasis2D p1.val p2.val 1 1 : ℝ) : ℂ) * deriv (fun s ↦ W 1 s) 1 -
            ((lobattoBasis2D p1.val p2.val 1 (-1) : ℝ) : ℂ) * deriv (fun s ↦ W 1 s) (-1)) +
          (((lobattoBasis2D p1.val p2.val (-1) 1 : ℝ) : ℂ) * deriv (fun s ↦ W (-1) s) 1 -
            ((lobattoBasis2D p1.val p2.val (-1) (-1) : ℝ) : ℂ) * deriv (fun s ↦ W (-1) s) (-1)))
    let cornerIBP2 :=
      (1 / 2 : ℂ) * phasePosPiFour * (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) * ((rectJac2 d)⁻¹ : ℂ) *
        ((((lobattoBasis2D p1.val p2.val 1 1 : ℝ) : ℂ) * deriv (fun s ↦ W s 1) 1 -
            ((lobattoBasis2D p1.val p2.val (-1) 1 : ℝ) : ℂ) * deriv (fun s ↦ W s 1) (-1)) +
          (((lobattoBasis2D p1.val p2.val 1 (-1) : ℝ) : ℂ) * deriv (fun s ↦ W s (-1)) 1 -
            ((lobattoBasis2D p1.val p2.val (-1) (-1) : ℝ) : ℂ) * deriv (fun s ↦ W s (-1)) (-1)))
    let cornerSubst :=
      -((3 / 4 : ℂ) * ((rectJac1 d)⁻¹ : ℂ) * ((rectJac2 d)⁻¹ : ℂ)) *
        (((lobattoBasis2D p1.val p2.val 1 1 : ℝ) : ℂ) * lobattoExpansion2D (U t) 1 1 +
          ((lobattoBasis2D p1.val p2.val (-1) 1 : ℝ) : ℂ) * lobattoExpansion2D (U t) (-1) 1 +
          ((lobattoBasis2D p1.val p2.val 1 (-1) : ℝ) : ℂ) * lobattoExpansion2D (U t) 1 (-1) +
          ((lobattoBasis2D p1.val p2.val (-1) (-1) : ℝ) : ℂ) * lobattoExpansion2D (U t) (-1) (-1))
    Complex.I *
        deriv (fun τ ↦ ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          lobattoExpansion2D (U τ) y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) t -
      (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          deriv (fun s ↦ lobattoExpansion2D (U t) s y2) y1 *
            (((lobattoPoly p1.val).derivative.eval y1 *
              (lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) -
      (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          deriv (fun s ↦ lobattoExpansion2D (U t) y1 s) y2 *
            (((lobattoPoly p1.val).eval y1 *
              (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) +
      (hfSubstitutedBoundary1 d U p1 p2 t + hfSubstitutedBoundary2 d U p1 p2 t -
        (cornerIBP1 + cornerIBP2) + cornerSubst) = 0

/-- Exact variational equivalence of Section 4.1 (`\eqref{eq:vform-2d}`, `\eqref{eq:hf-i-one}`,
`\eqref{eq:hf-i-two}`, lines 973–1079): for any $C^1([0, \infty))$ Lobatto coefficient trajectory
$\hat{U}(t)$, the boundary- and corner-substituted 2D Lobatto-Galerkin weak form
`SatisfiesHFWeakForm d U` holds if and only if $\hat{U}$ satisfies the matrix dynamical system
`SatisfiesHFSemiDiscrete d U` (`\eqref{eq:linear-sys-hf}`). -/
theorem hf_variational_to_semiDiscrete {N1 N2 : ℕ} (d : RectDomain) (hd : d.IsNonDegenerate)
    (U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (hU_diff : ∀ q1 q2, ContDiffOn ℝ 1 (fun τ ↦ U τ q1 q2) (Ici 0)) :
    SatisfiesHFWeakForm d U ↔ SatisfiesHFSemiDiscrete d U := by
  have hpoint : ∀ t > 0, ∀ (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)),
      let W0 := fun y1 y2 ↦ halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) y1 y2) t
      let cornerIBP1 :=
        (1 / 2 : ℂ) * phasePosPiFour * ((rectJac1 d)⁻¹ : ℂ) *
            (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
          ((((lobattoBasis2D p1.val p2.val 1 1 : ℝ) : ℂ) * deriv (fun s ↦ W0 1 s) 1 -
              ((lobattoBasis2D p1.val p2.val 1 (-1) : ℝ) : ℂ) * deriv (fun s ↦ W0 1 s) (-1)) +
            (((lobattoBasis2D p1.val p2.val (-1) 1 : ℝ) : ℂ) * deriv (fun s ↦ W0 (-1) s) 1 -
              ((lobattoBasis2D p1.val p2.val (-1) (-1) : ℝ) : ℂ) * deriv (fun s ↦ W0 (-1) s) (-1)))
      let cornerIBP2 :=
        (1 / 2 : ℂ) * phasePosPiFour * (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
            ((rectJac2 d)⁻¹ : ℂ) *
          ((((lobattoBasis2D p1.val p2.val 1 1 : ℝ) : ℂ) * deriv (fun s ↦ W0 s 1) 1 -
              ((lobattoBasis2D p1.val p2.val (-1) 1 : ℝ) : ℂ) * deriv (fun s ↦ W0 s 1) (-1)) +
            (((lobattoBasis2D p1.val p2.val 1 (-1) : ℝ) : ℂ) * deriv (fun s ↦ W0 s (-1)) 1 -
              ((lobattoBasis2D p1.val p2.val (-1) (-1) : ℝ) : ℂ) * deriv (fun s ↦ W0 s (-1)) (-1)))
      let cornerSubst :=
        -((3 / 4 : ℂ) * ((rectJac1 d)⁻¹ : ℂ) * ((rectJac2 d)⁻¹ : ℂ)) *
          (((lobattoBasis2D p1.val p2.val 1 1 : ℝ) : ℂ) * lobattoExpansion2D (U t) 1 1 +
            ((lobattoBasis2D p1.val p2.val (-1) 1 : ℝ) : ℂ) * lobattoExpansion2D (U t) (-1) 1 +
            ((lobattoBasis2D p1.val p2.val 1 (-1) : ℝ) : ℂ) * lobattoExpansion2D (U t) 1 (-1) +
            ((lobattoBasis2D p1.val p2.val (-1) (-1) : ℝ) : ℂ) * lobattoExpansion2D (U t) (-1) (-1))
      Complex.I *
          deriv (fun τ ↦ ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion2D (U τ) y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) t -
        (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
          (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            deriv (fun s ↦ lobattoExpansion2D (U t) s y2) y1 *
              (((lobattoPoly p1.val).derivative.eval y1 *
                (lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) -
        (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
          (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            deriv (fun s ↦ lobattoExpansion2D (U t) y1 s) y2 *
              (((lobattoPoly p1.val).eval y1 *
                (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) +
        (hfSubstitutedBoundary1 d U p1 p2 t + hfSubstitutedBoundary2 d U p1 p2 t -
          (cornerIBP1 + cornerIBP2) + cornerSubst) =
        (Complex.I • (lobattoMassMatrixC N1 * deriv U t * lobattoMassMatrixC N2) -
          (hfSemiDiscreteLocalRHS d (U t) +
            halfTimeDeriv (fun s ↦ hfSemiDiscreteFPlus d (U s)) t +
            halfTimeIntegral (fun s ↦ hfSemiDiscreteFMinus d (U s)) t)) p1 p2 := by
    intro t ht_pos p1 p2 W0 cornerIBP1 cornerIBP2 cornerSubst
    let b : ℝ := t + 1
    have ht_Ioo : t ∈ Ioo 0 b := ⟨ht_pos, by linarith⟩
    have hU_c1 : ∀ q1 q2, ContDiffOn ℝ 1 (fun τ ↦ U τ q1 q2) (Icc 0 b) :=
      fun q1 q2 ↦ (hU_diff q1 q2).mono Icc_subset_Ici_self
    have hU_cont : ContinuousOn U (Icc 0 b) :=
      continuousOn_pi.mpr fun q1 ↦ continuousOn_pi.mpr fun q2 ↦ (hU_c1 q1 q2).continuousOn
    have hU_deriv : ∀ q1 q2,
        HasDerivAt (fun τ ↦ U τ q1 q2) (deriv (fun τ ↦ U τ q1 q2) t) t := by
      intro q1 q2
      exact ((hU_diff q1 q2).differentiableOn one_ne_zero).differentiableAt
        (Ici_mem_nhds ht_pos) |>.hasDerivAt
    let U' : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
      Matrix.of fun q1 q2 ↦ deriv (fun τ ↦ U τ q1 q2) t
    have hU'_eq : deriv U t = U' :=
      (hasDerivAt_pi.mpr fun q1 ↦ hasDerivAt_pi.mpr fun q2 ↦ hU_deriv q1 q2).deriv
    let V : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ := halfTimeDeriv U t
    let W : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ := halfTimeIntegral U t
    let LFPlus : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ →ₗ[ℝ]
        Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
      { toFun := hfSemiDiscreteFPlus d
        map_add' := hfSemiDiscreteFPlus_add d
        map_smul' := fun r X ↦ by
          simpa [Complex.real_smul] using hfSemiDiscreteFPlus_smul d (r : ℂ) X }
    let LFMinus : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ →ₗ[ℝ]
        Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
      { toFun := hfSemiDiscreteFMinus d
        map_add' := hfSemiDiscreteFMinus_add d
        map_smul' := fun r X ↦ by
          simpa [Complex.real_smul] using hfSemiDiscreteFMinus_smul d (r : ℂ) X }
    have hFPlus_comm : halfTimeDeriv (fun s ↦ hfSemiDiscreteFPlus d (U s)) t =
        hfSemiDiscreteFPlus d V :=
      halfTimeDeriv_linearMap_matrix LFPlus hU_c1 ht_Ioo
    have hFMinus_comm : halfTimeIntegral (fun s ↦ hfSemiDiscreteFMinus d (U s)) t =
        hfSemiDiscreteFMinus d W :=
      halfTimeIntegral_linearMap LFMinus hU_cont (Ioo_subset_Icc_self ht_Ioo)
    let evLin (y1 y2 : ℝ) : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun X ↦ lobattoExpansion2D X y1 y2
        map_add' := fun X Y ↦ by
          simp only [lobattoExpansion2D_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r X ↦ by
          simp only [lobattoExpansion2D_def, Matrix.smul_apply, Complex.real_smul,
            Finset.mul_sum, mul_assoc]
          rfl }
    have hW0_eq : W0 = lobattoExpansion2D W := by
      ext y1 y2
      exact halfTimeIntegral_linearMap (evLin y1 y2) hU_cont (Ioo_subset_Icc_self ht_Ioo)
    have hV_eq (y1 y2 : ℝ) :
        halfTimeDeriv (fun s ↦ lobattoExpansion2D (U s) y1 y2) t = lobattoExpansion2D V y1 y2 :=
      halfTimeDeriv_linearMap_matrix (evLin y1 y2) hU_c1 ht_Ioo
    have htime :
        deriv (fun τ ↦ ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion2D (U τ) y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) t =
          (lobattoMassMatrixC N1 * U' * lobattoMassMatrixC N2) p1 p2 := by
      have hfun : (fun τ ↦ ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion2D (U τ) y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
          fun τ ↦ (lobattoMassMatrixC N1 * U τ * lobattoMassMatrixC N2) p1 p2 :=
        funext fun τ ↦ integral_lobattoExpansion2D_mul_basis (U τ) p1 p2
      rw [hfun]
      have hd_entry : HasDerivAt
          (fun τ ↦ (lobattoMassMatrixC N1 * U τ * lobattoMassMatrixC N2) p1 p2)
          ((lobattoMassMatrixC N1 * U' * lobattoMassMatrixC N2) p1 p2) t := by
        simp only [Matrix.mul_apply, Finset.sum_mul, U', Matrix.of_apply]
        refine HasDerivAt.fun_sum fun q2 _ ↦ HasDerivAt.fun_sum fun q1 _ ↦ ?_
        have hd1 := (hU_deriv q1 q2).smul_const
          (lobattoMassMatrixC N1 p1 q1 * lobattoMassMatrixC N2 q2 p2)
        simpa only [smul_eq_mul, mul_left_comm, mul_assoc] using hd1
      exact hd_entry.deriv
    have hI1 : hfSubstitutedBoundary1 d U p1 p2 t =
        -phaseNegPiFour * ((rectJac1 d)⁻¹ : ℂ) *
            (lobattoBoundaryProjC N1 * V * lobattoMassMatrixC N2) p1 p2 -
        (1 / 2 : ℂ) * phasePosPiFour * ((rectJac1 d)⁻¹ : ℂ) * (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
            (lobattoBoundaryProjC N1 * W * lobattoStiffnessMatrixC N2) p1 p2 +
        cornerIBP1 := by
      rw [hfSubstitutedBoundary1]
      have hcongr (σ : ℝ) :
          (fun y2 : ℝ ↦ ((lobattoBasis2D p1.val p2.val σ y2 : ℝ) : ℂ) *
              (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion2D (U s) σ y2) t +
                (1 / 2 : ℂ) * phasePosPiFour * (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
                  deriv (fun r ↦ deriv (fun z ↦
                    halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) σ z) t) r) y2)) =
            fun y2 ↦
              (-phaseNegPiFour * (((lobattoPoly p1.val).eval σ : ℝ) : ℂ)) *
                ((((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D V σ y2) +
              ((1 / 2 : ℂ) * phasePosPiFour * (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
                (((lobattoPoly p1.val).eval σ : ℝ) : ℂ)) *
                ((((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) *
                  deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W σ s) r) y2) := by
        ext y2
        have hw : (fun z ↦ halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) σ z) t) =
            fun z ↦ lobattoExpansion2D W σ z := funext fun z ↦ congrFun (congrFun hW0_eq σ) z
        rw [hV_eq σ y2, hw]
        simp only [lobattoBasis2D_apply, Complex.ofReal_mul]
        ring
      have hcontV (σ : ℝ) : IntervalIntegrable (fun y2 ↦
          (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D V σ y2) volume (-1) 1 := by
        simp_rw [lobattoExpansion2D_def, lobattoBasis2D_apply]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
      have hcontW (σ : ℝ) : IntervalIntegrable (fun y2 ↦
          (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) *
            deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W σ s) r) y2) volume (-1) 1 := by
        have heq : (fun y2 ↦ (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) *
              deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W σ s) r) y2) =
            fun y2 ↦ (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) *
              ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
                W q1 q2 * (((lobattoPoly q1.val).eval σ *
                  (lobattoPoly q2.val).derivative.derivative.eval y2 : ℝ) : ℂ) :=
          funext fun y2 ↦ by rw [(hasDerivAt_deriv_lobattoExpansion2D_snd W σ y2).deriv]
        rw [heq]; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [hcongr 1, hcongr (-1),
        intervalIntegral.integral_add ((hcontV 1).const_mul _) ((hcontW 1).const_mul _),
        intervalIntegral.integral_add ((hcontV (-1)).const_mul _) ((hcontW (-1)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        lobattoBoundary_ibp_fst W p2 1, lobattoBoundary_ibp_fst W p2 (-1)]
      have hm := boundary_mass_fst_lobattoExpansion2D V p1 p2
      have hs := boundary_stiffness_fst_lobattoExpansion2D W p1 p2
      dsimp only [cornerIBP1]
      simp_rw [hW0_eq]
      simp only [lobattoBasis2D_apply, Complex.ofReal_mul]
      linear_combination
        -((rectJac1 d)⁻¹ : ℂ) * phaseNegPiFour * hm -
        (1 / 2 : ℂ) * phasePosPiFour * ((rectJac1 d)⁻¹ : ℂ) *
          (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) * hs
    have hI2 : hfSubstitutedBoundary2 d U p1 p2 t =
        -phaseNegPiFour * ((rectJac2 d)⁻¹ : ℂ) *
            (lobattoMassMatrixC N1 * V * lobattoBoundaryProjC N2) p1 p2 -
        (1 / 2 : ℂ) * phasePosPiFour * (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) * ((rectJac2 d)⁻¹ : ℂ) *
            (lobattoStiffnessMatrixC N1 * W * lobattoBoundaryProjC N2) p1 p2 +
        cornerIBP2 := by
      rw [hfSubstitutedBoundary2]
      have hcongr (σ : ℝ) :
          (fun y1 : ℝ ↦ ((lobattoBasis2D p1.val p2.val y1 σ : ℝ) : ℂ) *
              (-phaseNegPiFour * halfTimeDeriv (fun s ↦ lobattoExpansion2D (U s) y1 σ) t +
                (1 / 2 : ℂ) * phasePosPiFour * (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
                  deriv (fun r ↦ deriv (fun z ↦
                    halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) z σ) t) r) y1)) =
            fun y1 ↦
              (-phaseNegPiFour * (((lobattoPoly p2.val).eval σ : ℝ) : ℂ)) *
                ((((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D V y1 σ) +
              ((1 / 2 : ℂ) * phasePosPiFour * (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
                (((lobattoPoly p2.val).eval σ : ℝ) : ℂ)) *
                ((((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
                  deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W s σ) r) y1) := by
        ext y1
        have hw : (fun z ↦ halfTimeIntegral (fun s ↦ lobattoExpansion2D (U s) z σ) t) =
            fun z ↦ lobattoExpansion2D W z σ := funext fun z ↦ congrFun (congrFun hW0_eq z) σ
        rw [hV_eq y1 σ, hw]
        simp only [lobattoBasis2D_apply, Complex.ofReal_mul]
        ring
      have hcontV (σ : ℝ) : IntervalIntegrable (fun y1 ↦
          (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D V y1 σ) volume (-1) 1 := by
        simp_rw [lobattoExpansion2D_def, lobattoBasis2D_apply]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
      have hcontW (σ : ℝ) : IntervalIntegrable (fun y1 ↦
          (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
            deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W s σ) r) y1) volume (-1) 1 := by
        have heq : (fun y1 ↦ (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
              deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D W s σ) r) y1) =
            fun y1 ↦ (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
              ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
                W q1 q2 * (((lobattoPoly q1.val).derivative.derivative.eval y1 *
                  (lobattoPoly q2.val).eval σ : ℝ) : ℂ) :=
          funext fun y1 ↦ by rw [(hasDerivAt_deriv_lobattoExpansion2D_fst W y1 σ).deriv]
        rw [heq]; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [hcongr 1, hcongr (-1),
        intervalIntegral.integral_add ((hcontV 1).const_mul _) ((hcontW 1).const_mul _),
        intervalIntegral.integral_add ((hcontV (-1)).const_mul _) ((hcontW (-1)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        lobattoBoundary_ibp_snd W p1 1, lobattoBoundary_ibp_snd W p1 (-1)]
      have hm := boundary_mass_snd_lobattoExpansion2D V p1 p2
      have hs := boundary_stiffness_snd_lobattoExpansion2D W p1 p2
      dsimp only [cornerIBP2]
      simp_rw [hW0_eq]
      simp only [lobattoBasis2D_apply, Complex.ofReal_mul]
      linear_combination
        -((rectJac2 d)⁻¹ : ℂ) * phaseNegPiFour * hm -
        (1 / 2 : ℂ) * phasePosPiFour * (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) *
          ((rectJac2 d)⁻¹ : ℂ) * hs
    have hcorner_eq : cornerSubst =
        -((3 / 4 : ℂ) * ((rectJac1 d)⁻¹ : ℂ) * ((rectJac2 d)⁻¹ : ℂ)) *
          (lobattoBoundaryProjC N1 * U t * lobattoBoundaryProjC N2) p1 p2 := by
      dsimp only [cornerSubst]
      rw [corner_sum_lobattoExpansion2D (U t) p1 p2]
    rw [htime, integral_deriv_fst_lobattoExpansion2D_mul,
      integral_deriv_snd_lobattoExpansion2D_mul, hI1, hI2, hcorner_eq,
      hU'_eq, hFPlus_comm, hFMinus_comm]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hfSemiDiscreteLocalRHS_def, hfSemiDiscreteFPlus_def, hfSemiDiscreteFMinus_def]
    have hb1 : (rectBeta1 d : ℂ) = (((rectJac1 d) ^ (-2 : ℤ) : ℝ) : ℂ) := by
      rw [rectBeta1_eq_zpow]
    have hb2 : (rectBeta2 d : ℂ) = (((rectJac2 d) ^ (-2 : ℤ) : ℝ) : ℂ) := by
      rw [rectBeta2_eq_zpow]
    have hsb1 : ((Real.sqrt (rectBeta1 d) : ℝ) : ℂ) = ((rectJac1 d)⁻¹ : ℂ) := by
      rw [sqrt_rectBeta1 hd]; push_cast; rfl
    have hsb2 : ((Real.sqrt (rectBeta2 d) : ℝ) : ℂ) = ((rectJac2 d)⁻¹ : ℂ) := by
      rw [sqrt_rectBeta2 hd]; push_cast; rfl
    have hsb12 : ((Real.sqrt (rectBeta1 d * rectBeta2 d) : ℝ) : ℂ) =
        ((rectJac1 d)⁻¹ : ℂ) * ((rectJac2 d)⁻¹ : ℂ) := by
      rw [Real.sqrt_mul (rectBeta1_pos hd).le, sqrt_rectBeta1 hd, sqrt_rectBeta2 hd]
      push_cast; rfl
    push_cast
    rw [hb1, hb2, hsb1, hsb2, hsb12]
    push_cast
    ring
  constructor
  · intro hwf t ht
    ext p1 p2
    have hp := hpoint t ht p1 p2
    have hw := hwf t ht p1 p2
    dsimp only at hp hw
    rw [hw] at hp
    exact sub_eq_zero.mp hp.symm
  · intro hsd t ht p1 p2
    have hp := hpoint t ht p1 p2
    have hs := congrArg (fun M ↦ M p1 p2) (hsd t ht)
    dsimp only at hp ⊢
    rw [hp, Matrix.sub_apply, hs, sub_self]

/-- Non-vacuity witness for `hf_variational_to_semiDiscrete`: a concrete nonzero interior mode
$U(t) \not\equiv 0$ at $N_1 = N_2 = 2$ is $C^1$ on $[0, \infty)$, vanishes at all four corners,
and instantiates the equivalence `SatisfiesHFWeakForm d U ↔ SatisfiesHFSemiDiscrete d U` without
collapsing to $U \equiv 0$. -/
theorem hf_variational_to_semiDiscrete_nonvacuous {d : RectDomain} (hd : d.IsNonDegenerate) :
    ∃ U : ℝ → Matrix (Fin 3) (Fin 3) ℂ,
      U 0 ≠ 0 ∧
      (∀ q1 q2, ContDiffOn ℝ 1 (fun τ ↦ U τ q1 q2) (Ici 0)) ∧
      (∀ t, lobattoBoundaryProjC 2 * U t = 0 ∧ U t * lobattoBoundaryProjC 2 = 0) ∧
      (SatisfiesHFWeakForm d U ↔ SatisfiesHFSemiDiscrete d U) := by
  let U0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then 1 else 0
  refine ⟨fun _ ↦ U0, ?_, fun _ _ ↦ contDiffOn_const, fun _ ↦ ⟨?_, ?_⟩,
    hf_variational_to_semiDiscrete d hd (fun _ ↦ U0) (fun _ _ ↦ contDiffOn_const)⟩
  · intro h0
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) h0
    simp [U0] at h22
  · ext i j
    rw [lobattoBoundaryProjC_mul_apply]
    by_cases hi : i.val < 2
    · have hi2 : i ≠ 2 := fun h ↦ by subst h; norm_num at hi
      simp [hi, U0, hi2]
    · simp [hi]
  · ext i j
    rw [mul_lobattoBoundaryProjC_apply]
    by_cases hj : j.val < 2
    · have hj2 : j ≠ 2 := fun h ↦ by subst h; norm_num at hj
      simp [hj, U0, hj2]
    · simp [hj]

end Papers.arxiv_2405_16291
