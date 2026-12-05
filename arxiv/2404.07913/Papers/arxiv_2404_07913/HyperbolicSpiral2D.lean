module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2404_07913.HyperbolicNormalForms2D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third Two-Dimensional Hyperbolic Case (Logarithmic Spiral)

Formalization of the third two-dimensional hyperbolic case
($A = \begin{pmatrix} \alpha & \beta \\ -\beta & \alpha \end{pmatrix}$, $B = (0, 1)^{\mathsf{T}}$,
$\alpha > 0$, $\beta \ne 0$) from Section 4.2 (`\subsection{Hyperbolic systems}`, lines 871–926)
of Andrei Agrachev and Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm
Cost*, `arXiv:2404.07913`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07913».isControllable_spiralMat2_iff`,
  `Papers.«arxiv-2404.07913».spiralReduceMat`,
  `Papers.«arxiv-2404.07913».attainableSetInf_optCostInf_spiral_reduce`:
  Kalman controllability ($\beta \ne 0$, $b_1^2 + b_2^2 \ne 0$) and commuting rotation-scaling
  reduction (`L1.tex:876–879`).
- `Papers.«arxiv-2404.07913».toComplex2`, `Papers.«arxiv-2404.07913».ofComplex2`,
  `Papers.«arxiv-2404.07913».exp_smul_spiralMat2`,
  `Papers.«arxiv-2404.07913».toComplex2_stateTrajectory_spiral_zero`,
  `Papers.«arxiv-2404.07913».toComplex2_stateTrajectory_spiral_const_pm`,
  `Papers.«arxiv-2404.07913».exists_spiralTrajectory_paper_ne_true`:
  complex logarithmic spiral trajectories (`L1.tex:895`).
- `Papers.«arxiv-2404.07913».spiralSupport`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_spiral_iff`,
  `Papers.«arxiv-2404.07913».isOpen_attainableSetInf_spiral`,
  `Papers.«arxiv-2404.07913».spiralZBar`, `Papers.«arxiv-2404.07913».spiralZLim`,
  `Papers.«arxiv-2404.07913».spiralBoundaryPlus`, `Papers.«arxiv-2404.07913».spiralBoundaryMinus`,
  `Papers.«arxiv-2404.07913».mem_frontier_attainableSetInf_spiral`,
  `Papers.«arxiv-2404.07913».exists_spiralBoundary_paper_ne_true`:
  open global attainable region and parameterized boundary spirals (`L1.tex:896`).
- `Papers.«arxiv-2404.07913».switchingFun_spiralMat2`,
  `Papers.«arxiv-2404.07913».exists_lastCrossing_spiralSwitching`,
  `Papers.«arxiv-2404.07913».exists_two_crossing_spiralSwitching`,
  `Papers.«arxiv-2404.07913».ae_eq_of_isOptimalFinite_spiral`,
  `Papers.«arxiv-2404.07913».spiralSwitching_control_finiteOptimal`:
  Proposition 9 (`L1.tex:898–913`), damped sinusoidal switching function, last crossing time, and
  finite-horizon optimal control uniqueness and structure.

## Source correspondence

Formalizes Section 4.2.3 (`L1.tex:871–926`) of `L1.tex`.

## Formalization notes

Records and witnesses the typographical errors in `L1.tex:895–896` (signs of $\bar{z}$ in
spiral trajectories and boundary curves) and `L1.tex:904` (non-uniqueness of $s_f$ at tangent
crossings).
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_07913

/-! ### Third Hyperbolic Case: Complex Conjugate Eigenvalues (`L1.tex:871–926`) -/

section ThirdHyperbolicCase

/-- Kalman controllability for `spiralMat2 α β` with `colVec2 b₁ b₂`: holds iff `β ≠ 0` and
`b₁ ^ 2 + b₂ ^ 2 ≠ 0` (`L1.tex:876`). -/
theorem isControllable_spiralMat2_iff (α β b₁ b₂ : ℝ) :
    Matrix.IsControllable (spiralMat2 α β) (colVec2 b₁ b₂) ↔ β ≠ 0 ∧ b₁ ^ 2 + b₂ ^ 2 ≠ 0 := by
  rw [isControllable_fin_two_col_iff]
  have hdet : colVec2 b₁ b₂ 0 0 * (spiralMat2 α β *ᵥ fun i ↦ colVec2 b₁ b₂ i 0) 1 -
      colVec2 b₁ b₂ 1 0 * (spiralMat2 α β *ᵥ fun i ↦ colVec2 b₁ b₂ i 0) 0 =
      -β * (b₁ ^ 2 + b₂ ^ 2) := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hdet, mul_ne_zero_iff, neg_ne_zero]

/-- Commuting rotation-scaling change-of-basis matrix `P = (b₁² + b₂²)⁻¹ [[b₂, -b₁], [b₁, b₂]]`
(`L1.tex:876–879`). -/
@[expose] noncomputable def spiralReduceMat (b₁ b₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (b₁ ^ 2 + b₂ ^ 2)⁻¹ •
    Matrix.of fun i j ↦ if i = j then b₂ else if i = 0 ∧ j = 1 then -b₁ else b₁

/-- Definitional unfolding of `spiralReduceMat`. -/
theorem spiralReduceMat_def (b₁ b₂ : ℝ) :
    spiralReduceMat b₁ b₂ = (b₁ ^ 2 + b₂ ^ 2)⁻¹ •
      Matrix.of fun i j ↦ if i = j then b₂ else if i = 0 ∧ j = 1 then -b₁ else b₁ := rfl

/-- Invertibility of `spiralReduceMat b₁ b₂` when `b₁ ^ 2 + b₂ ^ 2 ≠ 0`. -/
theorem spiralReduceMat_det_ne_zero {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 ≠ 0) :
    (spiralReduceMat b₁ b₂).det ≠ 0 := by
  rw [spiralReduceMat_def, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Matrix.of_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
    one_ne_zero, and_self, smul_eq_mul]
  have hdet : ((b₁ ^ 2 + b₂ ^ 2)⁻¹ * b₂) * ((b₁ ^ 2 + b₂ ^ 2)⁻¹ * b₂) -
      ((b₁ ^ 2 + b₂ ^ 2)⁻¹ * -b₁) * ((b₁ ^ 2 + b₂ ^ 2)⁻¹ * b₁) = (b₁ ^ 2 + b₂ ^ 2)⁻¹ := by
    field_simp [hb]; ring
  rw [hdet]; exact inv_ne_zero hb

/-- `spiralReduceMat b₁ b₂` commutes with `spiralMat2 α β` and maps `colVec2 b₁ b₂` to
`colVec2 0 1` (`L1.tex:876–879`). -/
theorem spiralReduceMat_conj_eq (α β : ℝ) {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 ≠ 0) :
    spiralReduceMat b₁ b₂ * spiralMat2 α β * (spiralReduceMat b₁ b₂)⁻¹ = spiralMat2 α β ∧
      spiralReduceMat b₁ b₂ * colVec2 b₁ b₂ = colVec2 0 1 := by
  refine ⟨mul_inv_eq_of_commute (spiralReduceMat_det_ne_zero hb) ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp [spiralReduceMat_def, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · ext i j; fin_cases i <;> fin_cases j
    · simp [spiralReduceMat_def, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [spiralReduceMat_def, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hb]

/-- Transport of `attainableSetInf` and `optCostInf` under `spiralReduceMat b₁ b₂`. -/
theorem attainableSetInf_optCostInf_spiral_reduce (α β : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ^ 2 + b₂ ^ 2 ≠ 0) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (matCLM (spiralReduceMat b₁ b₂) x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1) ↔
      x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 b₁ b₂)) ∧
    optCostInf (spiralMat2 α β) (colVec2 0 1) (matCLM (spiralReduceMat b₁ b₂) x₀) =
      optCostInf (spiralMat2 α β) (colVec2 b₁ b₂) x₀ := by
  obtain ⟨hA, hB⟩ := spiralReduceMat_conj_eq α β hb
  have hdet := spiralReduceMat_det_ne_zero hb
  constructor
  · simpa only [hA, hB] using mem_attainableSetInf_conj_iff
      (A := spiralMat2 α β) (B := colVec2 b₁ b₂) hdet x₀
  · simpa only [hA, hB] using optCostInf_conj
      (A := spiralMat2 α β) (B := colVec2 b₁ b₂) hdet x₀

/-- Identification of `EuclideanSpace ℝ (Fin 2)` with `ℂ` via `z = x¹ + i x²` (`L1.tex:895`). -/
@[expose] def toComplex2 (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x.ofLp 0, x.ofLp 1⟩

/-- Inverse identification `ℂ → EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def ofComplex2 (z : ℂ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z.re, z.im]

/-- Round-trip `toComplex2 (ofComplex2 z) = z`. -/
@[simp] theorem toComplex2_ofComplex2 (z : ℂ) : toComplex2 (ofComplex2 z) = z := by
  apply Complex.ext <;> simp [toComplex2, ofComplex2]
/-- Round-trip `ofComplex2 (toComplex2 x) = x`. -/
@[simp] theorem ofComplex2_toComplex2 (x : EuclideanSpace ℝ (Fin 2)) :
    ofComplex2 (toComplex2 x) = x := by ext i; fin_cases i <;> simp [toComplex2, ofComplex2]
/-- `toComplex2` sends `0` to `0`. -/
@[simp] theorem toComplex2_zero : toComplex2 0 = 0 := by apply Complex.ext <;> simp [toComplex2]
/-- `toComplex2` preserves vector addition. -/
@[simp] theorem toComplex2_add (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 (x + y) = toComplex2 x + toComplex2 y := by
  apply Complex.ext <;> simp [toComplex2]
/-- `toComplex2` preserves vector subtraction. -/
@[simp] theorem toComplex2_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 (x - y) = toComplex2 x - toComplex2 y := by
  apply Complex.ext <;> simp [toComplex2]
/-- `toComplex2` preserves negation. -/
@[simp] theorem toComplex2_neg (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 (-x) = -toComplex2 x := by apply Complex.ext <;> simp [toComplex2]
/-- `toComplex2` preserves real scalar multiplication. -/
@[simp] theorem toComplex2_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 (c • x) = (c : ℂ) * toComplex2 x := by
  apply Complex.ext <;> simp [toComplex2]

private theorem continuous_toComplex2 : Continuous toComplex2 := by
  have h : toComplex2 = fun x ↦ (x.ofLp 0 : ℂ) + (x.ofLp 1 : ℂ) * Complex.I := by
    ext x : 1; apply Complex.ext <;> simp [toComplex2]
  rw [h]; fun_prop

private noncomputable def toComplex2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ where
  toFun := toComplex2
  map_add' := toComplex2_add
  map_smul' c x := by simp [toComplex2_smul]
  cont := continuous_toComplex2

private theorem continuous_ofComplex2 : Continuous ofComplex2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact Complex.continuous_re;
      exact Complex.continuous_im])

private theorem norm_toComplex2_le (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplex2 x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [toComplex2, sq]

/-- Matrix exponential of `t • spiralMat2 α β`. -/
theorem exp_smul_spiralMat2 (α β t : ℝ) :
    NormedSpace.exp (t • spiralMat2 α β) =
      Matrix.of fun i j ↦
        if i = j then Real.exp (t * α) * Real.cos (t * β)
        else if i = 0 ∧ j = 1 then Real.exp (t * α) * Real.sin (t * β)
        else -(Real.exp (t * α) * Real.sin (t * β)) := by
  refine exp_smul_eq_of_hasDerivAt
    (M := fun s ↦ Matrix.of fun i j ↦
      if i = j then Real.exp (s * α) * Real.cos (s * β)
      else if i = 0 ∧ j = 1 then Real.exp (s * α) * Real.sin (s * β)
      else -(Real.exp (s * α) * Real.sin (s * β)))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) ?_ t
  intro s
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (r * α)) (α * Real.exp (s * α)) s := by
    convert (Real.hasDerivAt_exp (s * α)).comp s ((hasDerivAt_id s).mul_const α) using 1
    · ext r; simp
    · ring
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (r * β)) (-Real.sin (s * β) * β) s := by
    convert (Real.hasDerivAt_cos (s * β)).comp s ((hasDerivAt_id s).mul_const β) using 1
    · ext r; simp
    · ring
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (r * β)) (Real.cos (s * β) * β) s := by
    convert (Real.hasDerivAt_sin (s * β)).comp s ((hasDerivAt_id s).mul_const β) using 1
    · ext r; simp
    · ring
  have hM_eq : (fun s ↦ Matrix.of fun i j : Fin 2 ↦
      if i = j then Real.exp (s * α) * Real.cos (s * β)
      else if i = 0 ∧ j = 1 then Real.exp (s * α) * Real.sin (s * β)
      else -(Real.exp (s * α) * Real.sin (s * β))) =
      fun s ↦ (Real.exp (s * α) * Real.cos (s * β)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.exp (s * α) * Real.sin (s * β)) • spiralMat2 0 1 := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp
  rw [hM_eq]
  refine (((hexp.mul hcos).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
    ((hexp.mul hsin).smul_const (spiralMat2 0 1))).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem complex_exp_mul_sub (t α β : ℝ) :
    Complex.exp ((t : ℂ) * (⟨α, -β⟩ : ℂ)) =
      ⟨Real.exp (t * α) * Real.cos (t * β), -(Real.exp (t * α) * Real.sin (t * β))⟩ := by
  have harg : (t : ℂ) * (⟨α, -β⟩ : ℂ) = ↑(t * α) + ↑(-(t * β)) * Complex.I := by
    apply Complex.ext <;> simp [mul_comm]
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Real.cos_neg, Real.sin_neg] <;> ring

private theorem toComplex2_matCLM_exp_spiral (α β t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 (matCLM (NormedSpace.exp (t • spiralMat2 α β)) x) =
      Complex.exp ((t : ℂ) * (⟨α, -β⟩ : ℂ)) * toComplex2 x := by
  rw [exp_smul_spiralMat2, complex_exp_mul_sub]
  apply Complex.ext <;>
    simp [toComplex2, matCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem toComplex2_matCLM_exp_colVec (α β τ : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    toComplex2 (matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) v) =
      Complex.I * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩) * (v.ofLp 0 : ℂ) := by
  rw [matCLM_mul, toComplex2_matCLM_exp_spiral]
  have hB : toComplex2 (matCLM (colVec2 0 1) v) = Complex.I * (v.ofLp 0 : ℂ) := by
    apply Complex.ext <;> simp [toComplex2, matCLM_apply, Matrix.mulVec, dotProduct]
  rw [hB, Complex.ofReal_neg, neg_mul]; ring

private theorem intervalIntegrable_complex_spiral {α β a b : ℝ} (hab : a ≤ b)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hbdd : ∀ τ ∈ Icc a b, ‖u τ‖ ≤ 1) :
    IntervalIntegrable
      (fun τ ↦ Complex.I * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩) * ((u τ).ofLp 0 : ℂ)) volume a b := by
  have h1 : IntervalIntegrable
      (fun τ ↦ matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) (u τ))
      volume a b := by
    have hcont : Continuous
        (fun τ : ℝ ↦ matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1)) := by
      have hexp_cont : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • spiralMat2 α β)) := by
        simp_rw [exp_smul_spiralMat2]
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [Matrix.of_apply]; split_ifs <;> fun_prop
      let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
        { toFun := fun M ↦ matCLM (M * colVec2 0 1)
          map_add' := fun A B ↦ by
            ext x i; simp [matCLM_apply, Matrix.add_mul, Matrix.add_mulVec]
          map_smul' := fun c A ↦ by
            ext x i; simp [matCLM_apply, Matrix.smul_mul, Matrix.smul_mulVec] }
      exact L.continuous_of_finiteDimensional.comp hexp_cont
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hdom : IntegrableOn
        (fun τ : ℝ ↦ ‖matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1)‖)
        (Ioc a b) := hcont.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact hdom.mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self).prodMk
          (hu.mono_set Ioc_subset_Icc_self)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (hbdd τ (Ioc_subset_Icc_self hτ))))
  have h2 : IntervalIntegrable
      (fun τ ↦ toComplex2CLM
        (matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) (u τ))) volume a b :=
    ⟨toComplex2CLM.integrable_comp h1.1, toComplex2CLM.integrable_comp h1.2⟩
  exact h2.congr fun τ _ ↦ toComplex2_matCLM_exp_colVec α β τ (u τ)

private theorem toComplex2_integral_spiral {α β T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsAdmissibleControl T u) :
    toComplex2 (∫ τ in (0 : ℝ)..T,
      matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) (u τ)) =
      ∫ τ in (0 : ℝ)..T,
        Complex.I * Complex.exp (-(τ : ℂ) * (⟨α, -β⟩ : ℂ)) * ((u τ).ofLp 0 : ℂ) := by
  have hint := intervalIntegrable_exp_mul_control
    (A := spiralMat2 α β) (B := colVec2 0 1) hT hu
  change toComplex2CLM (∫ τ in (0 : ℝ)..T,
    matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) (u τ)) = _
  rw [← toComplex2CLM.intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_congr fun τ _ ↦ toComplex2_matCLM_exp_colVec α β τ (u τ)

/-- Complex equilibrium offset `z̄ = (β - i α) / (α² + β²)` (`L1.tex:895`). -/
@[expose] noncomputable def spiralZBar (α β : ℝ) : ℂ := ⟨β, -α⟩ / ((α ^ 2 + β ^ 2 : ℝ) : ℂ)

private theorem complex_I_div_omega_eq_zbar {α β : ℝ} (hsum : α ^ 2 + β ^ 2 ≠ 0) :
    Complex.I / (⟨α, -β⟩ : ℂ) = -spiralZBar α β := by
  let ω : ℂ := ⟨α, -β⟩
  have hω : ω ≠ 0 := fun h0 ↦ hsum (by
    have h1 := congrArg Complex.re h0; have h2 := congrArg Complex.im h0
    simp [ω] at h1 h2; simp [h1, h2])
  have hmul : ω * ⟨-β, α⟩ = Complex.I * ((α ^ 2 + β ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [ω, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hden : ((α ^ 2 + β ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum
  have hneg_zbar : -spiralZBar α β = ⟨-β, α⟩ / ((α ^ 2 + β ^ 2 : ℝ) : ℂ) := by
    dsimp only [spiralZBar]; rw [← neg_div]; congr 1; apply Complex.ext <;> simp
  rw [hneg_zbar]; change Complex.I / ω = ⟨-β, α⟩ / ((α ^ 2 + β ^ 2 : ℝ) : ℂ)
  rw [div_eq_div_iff hω hden, ← hmul, mul_comm ω]

private theorem integral_complex_spiral_const {α β a b : ℝ} (hsum : α ^ 2 + β ^ 2 ≠ 0) :
    (∫ τ in a..b, Complex.I * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩)) =
      -spiralZBar α β *
        (Complex.exp (-(a : ℂ) * ⟨α, -β⟩) - Complex.exp (-(b : ℂ) * ⟨α, -β⟩)) := by
  let ω : ℂ := ⟨α, -β⟩
  have hω : ω ≠ 0 := fun h0 ↦ hsum (by
    have h1 := congrArg Complex.re h0; have h2 := congrArg Complex.im h0
    simp [ω] at h1 h2; simp [h1, h2])
  have hd : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -(Complex.I / ω) * Complex.exp (-(s : ℂ) * ω))
        (Complex.I * Complex.exp (-(τ : ℂ) * ω)) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * ω) (-ω) τ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).neg).mul_const ω
    exact (h1.cexp.const_mul (-(Complex.I / ω))).congr_deriv (by field_simp [hω])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b), complex_I_div_omega_eq_zbar hsum]; ring

/-- Zero-control logarithmic spiral `z(t) = z(0) e^{(α - iβ) t}` (`L1.tex:895`). -/
theorem toComplex2_stateTrajectory_spiral_zero (α β t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 (stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀ 0 t) =
      toComplex2 x₀ * Complex.exp ((t : ℂ) * (⟨α, -β⟩ : ℂ)) := by
  rw [stateTrajectory_def]
  simp only [Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero]
  rw [toComplex2_matCLM_exp_spiral, mul_comm]

/-- Constant-control logarithmic spiral `z(t) = (z(0) - ε z̄) e^{(α - iβ) t} + ε z̄` for
`u ≡ ε ∈ [-1, 1]` (correcting the sign of `z̄` in `L1.tex:895`). -/
theorem toComplex2_stateTrajectory_spiral_const_pm {α β ε : ℝ} (hsum : α ^ 2 + β ^ 2 ≠ 0)
    (hε : |ε| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 (stateTrajectory (spiralMat2 α β) (colVec2 0 1) x₀
        (fun _ ↦ EuclideanSpace.single 0 ε) t) =
      (toComplex2 x₀ - (ε : ℂ) * spiralZBar α β) * Complex.exp ((t : ℂ) * (⟨α, -β⟩ : ℂ)) +
        (ε : ℂ) * spiralZBar α β := by
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 ε
  have hu : IsAdmissibleControl t u := ⟨aestronglyMeasurable_const, fun _ _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs]; simpa [u] using hε⟩
  let ω : ℂ := ⟨α, -β⟩
  have hexp_mul : Complex.exp ((t : ℂ) * ω) * Complex.exp (-(t : ℂ) * ω) = 1 := by
    rw [← Complex.exp_add, show (t : ℂ) * ω + -(t : ℂ) * ω = 0 by ring, Complex.exp_zero]
  rw [stateTrajectory_def, toComplex2_matCLM_exp_spiral, toComplex2_add,
    toComplex2_integral_spiral ht hu]
  have hu_of (τ : ℝ) : ((u τ).ofLp 0 : ℂ) = (ε : ℂ) := by simp [u]
  simp_rw [hu_of]
  change Complex.exp ((t : ℂ) * ω) * (toComplex2 x₀ +
    ∫ τ in (0 : ℝ)..t, Complex.I * Complex.exp (-(τ : ℂ) * ω) * (ε : ℂ)) = _
  rw [intervalIntegral.integral_mul_const, integral_complex_spiral_const hsum]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  calc Complex.exp ((t : ℂ) * ω) *
          (toComplex2 x₀ + (-spiralZBar α β * (1 - Complex.exp (-(t : ℂ) * ω))) * (ε : ℂ))
      = (toComplex2 x₀ - (ε : ℂ) * spiralZBar α β) * Complex.exp ((t : ℂ) * ω) +
          (ε : ℂ) * spiralZBar α β *
            (Complex.exp ((t : ℂ) * ω) * Complex.exp (-(t : ℂ) * ω)) := by ring
    _ = (toComplex2 x₀ - (ε : ℂ) * spiralZBar α β) * Complex.exp ((t : ℂ) * ω) +
          (ε : ℂ) * spiralZBar α β := by linear_combination (ε : ℂ) * spiralZBar α β * hexp_mul

/-- Erratum witness for `L1.tex:895`: for `α = 1, β = 1, x₀ = 0, u ≡ +1, t = π`, the true
trajectory satisfies `z(π) = (-z̄) e^{(1 - i)π} + z̄ = (e^π + 1) z̄` (`z̄ = (1 - i)/2`), whereas
`L1.tex:895`'s formula `(z(0) + z̄) e^{(α - iβ) t} - z̄` gives `-(e^π + 1) z̄`. -/
theorem exists_spiralTrajectory_paper_ne_true :
    toComplex2 (stateTrajectory (spiralMat2 1 1) (colVec2 0 1) 0
        (fun _ ↦ EuclideanSpace.single 0 1) Real.pi) ≠
      (toComplex2 0 + spiralZBar 1 1) * Complex.exp ((Real.pi : ℂ) * ⟨1, -1⟩) -
        spiralZBar 1 1 := by
  have htrue := toComplex2_stateTrajectory_spiral_const_pm (α := 1) (β := 1) (ε := 1)
    (by norm_num) (by norm_num) Real.pi_pos.le 0
  rw [htrue]; intro heq; have him := congrArg Complex.im heq
  have hexp : Complex.exp ((Real.pi : ℂ) * ⟨1, -1⟩) = -(Real.exp Real.pi : ℂ) := by
    rw [complex_exp_mul_sub, mul_one, Real.cos_pi, Real.sin_pi]
    apply Complex.ext <;> simp [-Complex.ofReal_exp]
  rw [hexp] at him
  simp only [toComplex2_zero, Complex.ofReal_one, one_mul, zero_sub, zero_add, neg_mul,
    Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_im,
    Complex.neg_re, Complex.ofReal_re] at him
  have hzb : (spiralZBar 1 1).im = -((1 : ℝ) / 2) := by simp [spiralZBar]; norm_num
  rw [hzb] at him; linarith [Real.exp_pos Real.pi]

/-- Directional support integral `h(θ) = ∫_0^∞ e^{-α t} |sin(β t - θ)| dt` of the global
attainable set `attainableSetInf (spiralMat2 α β) (colVec2 0 1)` (`L1.tex:896`). -/
@[expose] noncomputable def spiralSupport (α β θ : ℝ) : ℝ :=
  ∫ t in Ici (0 : ℝ), Real.exp (-α * t) * |Real.sin (β * t - θ)|

private theorem integrableOn_spiral_kernel {α : ℝ} (hα : 0 < α) (β θ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * |Real.sin (β * t - θ)|) (Ici 0) := by
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Ici 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  refine hint_exp.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ici fun t _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)

private theorem re_exp_neg_mul_I_mul_spiral (α β θ τ : ℝ) (u : ℝ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) *
        (Complex.I * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩) * (u : ℂ))).re =
      Real.exp (-α * τ) * (-Real.sin (β * τ - θ)) * u := by
  have h1 : Complex.exp (-(θ : ℂ) * Complex.I) *
      (Complex.I * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩)) =
      (Real.exp (-α * τ) : ℂ) *
        (Complex.I * Complex.exp (((β * τ - θ : ℝ) : ℂ) * Complex.I)) := by
    have ha : -(θ : ℂ) * Complex.I + -(τ : ℂ) * ⟨α, -β⟩ =
        ((-α * τ : ℝ) : ℂ) + ((β * τ - θ : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ofReal_mul]
      apply Complex.ext <;> simp <;> ring_nf
    calc Complex.exp (-(θ : ℂ) * Complex.I) * (Complex.I * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩))
        = Complex.I * (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩)) := by
          ring
      _ = Complex.I * Complex.exp (-(θ : ℂ) * Complex.I + -(τ : ℂ) * ⟨α, -β⟩) := by
          rw [← Complex.exp_add]
      _ = Complex.I * Complex.exp (((-α * τ : ℝ) : ℂ) + ((β * τ - θ : ℝ) : ℂ) * Complex.I) := by
          rw [ha]
      _ = (Real.exp (-α * τ) : ℂ) *
            (Complex.I * Complex.exp (((β * τ - θ : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.exp_add, Complex.ofReal_exp]; ring
  rw [← mul_assoc, h1, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im]
  ring

/-- **Theorem (`L1.tex:896`, support characterization of the global attainable set)**: for `0 < α`
and `β ≠ 0`, `x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1)` iff
`Re(e^{-iθ} z₀) < spiralSupport α β θ` for all `θ ∈ [0, 2π]`. -/
theorem mem_attainableSetInf_spiral_iff {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    x₀ ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1) ↔
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 x₀).re < spiralSupport α β θ := by
  let projDir (θ : ℝ) : ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (-(θ : ℂ) * Complex.I)))
  constructor
  · intro hx₀ θ _
    obtain ⟨T, hT, hxT⟩ := mem_attainableSetInf_iff.mp hx₀
    obtain ⟨u, hu, rfl⟩ := mem_attainableSet_iff_integral.mp hxT
    have hint_c := intervalIntegrable_complex_spiral (α := α) (β := β) hT.le hu.1 hu.2
    rw [toComplex2_integral_spiral hT.le hu]
    change projDir θ (∫ τ in (0 : ℝ)..T, _) < _
    rw [← (projDir θ).intervalIntegral_comp_comm hint_c]
    simp_rw [show ∀ τ : ℝ, projDir θ
        (Complex.I * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩) * ((u τ).ofLp 0 : ℂ)) =
        Real.exp (-α * τ) * (-Real.sin (β * τ - θ)) * (u τ).ofLp 0 from
      fun τ ↦ re_exp_neg_mul_I_mul_spiral α β θ τ _]
    have hw_bdd : ∀ τ ∈ Icc 0 T, |(u τ).ofLp 0| ≤ 1 := fun τ hτ ↦ by
      have := hu.2 τ hτ
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs] at this
    have hle_T :
        (∫ τ in (0 : ℝ)..T, Real.exp (-α * τ) * (-Real.sin (β * τ - θ)) * (u τ).ofLp 0) ≤
        ∫ τ in (0 : ℝ)..T, Real.exp (-α * τ) * |Real.sin (β * τ - θ)| := by
      have hproj : IntervalIntegrable (fun τ ↦ projDir θ (Complex.I *
          Complex.exp (-(τ : ℂ) * ⟨α, -β⟩) * ((u τ).ofLp 0 : ℂ))) volume 0 T :=
        ⟨(projDir θ).integrable_comp hint_c.1, (projDir θ).integrable_comp hint_c.2⟩
      have hint_lhs : IntervalIntegrable
          (fun τ ↦ Real.exp (-α * τ) * (-Real.sin (β * τ - θ)) * (u τ).ofLp 0) volume 0 T :=
        hproj.congr fun τ _ ↦ re_exp_neg_mul_I_mul_spiral α β θ τ _
      refine intervalIntegral.integral_mono_on hT.le hint_lhs
        (Continuous.intervalIntegrable (by fun_prop) 0 T) fun τ hτ ↦ ?_
      calc Real.exp (-α * τ) * (-Real.sin (β * τ - θ)) * (u τ).ofLp 0
          ≤ |Real.exp (-α * τ) * (-Real.sin (β * τ - θ)) * (u τ).ofLp 0| := le_abs_self _
        _ = Real.exp (-α * τ) * |Real.sin (β * τ - θ)| * |(u τ).ofLp 0| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
        _ ≤ Real.exp (-α * τ) * |Real.sin (β * τ - θ)| * 1 :=
            mul_le_mul_of_nonneg_left (hw_bdd τ hτ)
              (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
        _ = Real.exp (-α * τ) * |Real.sin (β * τ - θ)| := mul_one _
    let g : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ) * |Real.sin (β * τ - θ)|
    have hg_int := integrableOn_spiral_kernel hα β θ
    have hsplit : spiralSupport α β θ = (∫ τ in Ioc 0 T, g τ) + ∫ τ in Ioi T, g τ := by
      dsimp only [spiralSupport]
      rw [← setIntegral_congr_set Ioi_ae_eq_Ici, ← Ioc_union_Ioi_eq_Ioi hT.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hg_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self)))
          (hg_int.mono_set (Ioi_subset_Ici hT.le))]
    have htail_pos : 0 < ∫ τ in Ioi T, g τ := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦
          mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
        (hg_int.mono_set (Ioi_subset_Ici hT.le))]
      have hopen : IsOpen (Ioi T ∩ {τ : ℝ | Real.sin (β * τ - θ) ≠ 0}) :=
        isOpen_Ioi.inter (isOpen_ne.preimage (by fun_prop))
      have hne : (Ioi T ∩ {τ : ℝ | Real.sin (β * τ - θ) ≠ 0}).Nonempty := by
        by_cases hsin : Real.sin (β * (T + 1) - θ) = 0
        · refine ⟨T + 1 + Real.pi / (2 * |β|), ?_, ?_⟩
          · have : 0 < Real.pi / (2 * |β|) := div_pos Real.pi_pos (by positivity)
            simp; linarith
          · have harg : β * (T + 1 + Real.pi / (2 * |β|)) - θ =
                (β * (T + 1) - θ) + β * Real.pi / (2 * |β|) := by ring
            simp only [Set.mem_ofPred_eq]
            rw [harg, Real.sin_add, hsin, zero_mul, zero_add]
            have hcos_ne : Real.cos (β * (T + 1) - θ) ≠ 0 := fun hc ↦ by
              have h1 := Real.sin_sq_add_cos_sq (β * (T + 1) - θ)
              rw [hsin, hc] at h1; norm_num at h1
            rcases lt_or_gt_of_ne hβ with hbn | hbp
            · rw [abs_of_neg hbn]
              have hval : β * Real.pi / (2 * -β) = -(Real.pi / 2) := by field_simp [hβ]
              rw [hval, Real.sin_neg, Real.sin_pi_div_two]; simp [hcos_ne]
            · rw [abs_of_pos hbp]
              have hval : β * Real.pi / (2 * β) = Real.pi / 2 := by field_simp [hβ]
              rw [hval, Real.sin_pi_div_two]; simp [hcos_ne]
        · exact ⟨T + 1, by simp, hsin⟩
      have hsub : Ioi T ∩ {τ : ℝ | Real.sin (β * τ - θ) ≠ 0} ⊆ Function.support g ∩ Ioi T :=
        fun τ ⟨hτT, hτs⟩ ↦ ⟨Function.mem_support.mpr
          (mul_ne_zero (Real.exp_ne_zero _) (abs_ne_zero.mpr hτs)), hτT⟩
      rw [Measure.restrict_apply' measurableSet_Ioi]
      exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)
    simp_rw [intervalIntegral.integral_of_le hT.le] at hle_T ⊢
    dsimp only [g] at hsplit htail_pos; linarith
  · intro hlt
    by_contra hx₀
    have hnot_n (n : ℕ) : x₀ ∉ attainableSet (spiralMat2 α β) (colVec2 0 1) ((n : ℝ) + 1) :=
      fun hn ↦ hx₀ (mem_attainableSetInf_iff.mpr ⟨(n : ℝ) + 1, by positivity, hn⟩)
    have hsep_n (n : ℕ) : ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ∀ y ∈ attainableSet (spiralMat2 α β) (colVec2 0 1) ((n : ℝ) + 1),
          (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 y).re ≤
            (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 x₀).re := by
      have hcomp := isCompact_attainableSet
        (spiralMat2 α β) (colVec2 0 1) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      have hconv := convex_attainableSet
        (spiralMat2 α β) (colVec2 0 1) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      obtain ⟨f, u_val, hf_sep, hfx⟩ :=
        geometric_hahn_banach_closed_point hconv hcomp.isClosed (hnot_n n)
      let η : EuclideanSpace ℝ (Fin 2) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
      have hf_eq (z : EuclideanSpace ℝ (Fin 2)) : f z = inner ℝ η z := by simp [η]
      have hη_ne : η ≠ 0 := fun h0 ↦ by
        have := hf_sep 0 (zero_mem_attainableSet _ _ _)
        rw [hf_eq, h0, inner_zero_left] at this hfx; linarith
      let w : ℂ := ⟨η.ofLp 0, η.ofLp 1⟩
      have hw_ne : w ≠ 0 := fun hw0 ↦ hη_ne (by
        ext i; fin_cases i
        · simpa [w] using congrArg Complex.re hw0
        · simpa [w] using congrArg Complex.im hw0)
      let θ : ℝ := if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi
      have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        dsimp only [θ]; split_ifs with harg
        · exact ⟨harg, (Complex.arg_le_pi w).trans (by linarith [Real.pi_pos])⟩
        · push Not at harg; exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩
      have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = w / ‖w‖ := by
        have harg_eq : Complex.exp ((θ : ℂ) * Complex.I) =
            Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
          dsimp only [θ]; split_ifs
          · rfl
          · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [harg_eq]
        have hnorm_ne : ((‖w‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
        exact (eq_div_iff hnorm_ne).mpr (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I w)
      refine ⟨θ, hθ_mem, fun y hy ↦ ?_⟩
      have hinner_eq (z : EuclideanSpace ℝ (Fin 2)) :
          inner ℝ η z = ‖w‖ * (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 z).re := by
        have hneg_exp : Complex.exp (-(θ : ℂ) * Complex.I) =
            star (Complex.exp ((θ : ℂ) * Complex.I)) := by
          simp only [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
        rw [hneg_exp, hexp_θ, star_div₀, Complex.star_def, Complex.conj_ofReal,
          show ((starRingEnd ℂ) w / (‖w‖ : ℂ)) * toComplex2 z =
            ((‖w‖⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) w * toComplex2 z) by
            rw [Complex.ofReal_inv]; ring,
          Complex.re_ofReal_mul, ← mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_mul,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
        simp [w, toComplex2, Complex.mul_re]; ring
      have hfy := hf_sep y hy
      rw [hf_eq, hinner_eq] at hfy hfx
      have hle_mul : ‖w‖ * (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 y).re ≤
          ‖w‖ * (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 x₀).re := by linarith
      exact le_of_mul_le_mul_left hle_mul (norm_pos_iff.mpr hw_ne)
    choose θ hθ_mem hθ_le using hsep_n
    obtain ⟨θ_lim, hθ_lim_mem, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_Icc.tendsto_subseq hθ_mem
    have hbound (k : ℕ) :
        (∫ τ in Ioc (0 : ℝ) ((φ k : ℝ) + 1),
          Real.exp (-α * τ) * |Real.sin (β * τ - θ (φ k))|) ≤
          (Complex.exp (-(θ (φ k) : ℂ) * Complex.I) * toComplex2 x₀).re := by
      let T : ℝ := (φ k : ℝ) + 1
      have hT : 0 ≤ T := by positivity
      let u_k : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦
        if Real.sin (β * τ - θ (φ k)) ≤ 0 then EuclideanSpace.single 0 1
        else EuclideanSpace.single 0 (-1)
      have hu_k_meas : AEStronglyMeasurable u_k volume := by
        have heq : u_k = fun τ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
            (fun _ : Fin 1 ↦
              if Real.sin (β * τ - θ (φ k)) ≤ 0 then (1 : ℝ) else (-1 : ℝ)) := by
          ext τ i; fin_cases i; dsimp only [u_k]; split_ifs <;> simp
        rw [heq]
        exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_aestronglyMeasurable
          (measurable_pi_iff.mpr fun _ ↦
            Measurable.ite ((measurableSet_Iic (a := (0 : ℝ))).preimage
              (by fun_prop : Measurable fun τ : ℝ ↦ Real.sin (β * τ - θ (φ k))))
              measurable_const measurable_const).aestronglyMeasurable
      have hu_k_bdd (τ : ℝ) : ‖u_k τ‖ ≤ 1 := by dsimp only [u_k]; split_ifs <;> simp
      have hu_k_adm : IsAdmissibleControl T u_k := ⟨hu_k_meas.restrict, fun τ _ ↦ hu_k_bdd τ⟩
      let y_k : EuclideanSpace ℝ (Fin 2) :=
        ∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) (u_k τ)
      have hy_k_mem : y_k ∈ attainableSet (spiralMat2 α β) (colVec2 0 1) T :=
        mem_attainableSet_iff_integral.mpr ⟨u_k, hu_k_adm, rfl⟩
      have h1 := hθ_le (φ k) y_k hy_k_mem
      have hint_c := intervalIntegrable_complex_spiral (α := α) (β := β) hT
        hu_k_meas.restrict fun τ _ ↦ hu_k_bdd τ
      have hre_yk : (Complex.exp (-(θ (φ k) : ℂ) * Complex.I) * toComplex2 y_k).re =
          ∫ τ in Ioc (0 : ℝ) T, Real.exp (-α * τ) * |Real.sin (β * τ - θ (φ k))| := by
        dsimp only [y_k]
        rw [toComplex2_integral_spiral hT hu_k_adm]
        change projDir (θ (φ k)) (∫ τ in (0 : ℝ)..T, _) = _
        rw [← (projDir (θ (φ k))).intervalIntegral_comp_comm hint_c,
          intervalIntegral.integral_of_le hT]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
        change (Complex.exp (-(θ (φ k) : ℂ) * Complex.I) *
          (Complex.I * Complex.exp (-(τ : ℂ) * ⟨α, -β⟩) * ((u_k τ).ofLp 0 : ℂ))).re = _
        rw [re_exp_neg_mul_I_mul_spiral]
        dsimp only [u_k]; split_ifs with hs
        · simp [abs_of_nonpos hs]
        · push Not at hs; simp [abs_of_pos hs]
      rwa [hre_yk] at h1
    let F : ℕ → ℝ → ℝ := fun k τ ↦
      (Ioc (0 : ℝ) ((φ k : ℝ) + 1)).indicator
        (fun τ ↦ Real.exp (-α * τ) * |Real.sin (β * τ - θ (φ k))|) τ
    have hsupp_eq : spiralSupport α β θ_lim =
        ∫ τ in Ioi (0 : ℝ), Real.exp (-α * τ) * |Real.sin (β * τ - θ_lim)| :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    have hF_int_eq (k : ℕ) : (∫ τ in Ioi (0 : ℝ), F k τ) =
        ∫ τ in Ioc (0 : ℝ) ((φ k : ℝ) + 1),
          Real.exp (-α * τ) * |Real.sin (β * τ - θ (φ k))| := by
      have hinter : Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) ((φ k : ℝ) + 1) = Ioc (0 : ℝ) ((φ k : ℝ) + 1) := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto
      dsimp only [F]; rw [setIntegral_indicator measurableSet_Ioc, hinter]
    have hexp_int_ici : IntegrableOn (fun τ : ℝ ↦ Real.exp (-α * τ)) (Ici 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_set_ae Ioi_ae_eq_Ici.symm
    have hF_lim : Tendsto (fun k ↦ ∫ τ in Ioi (0 : ℝ), F k τ) atTop
        (𝓝 (spiralSupport α β θ_lim)) := by
      rw [hsupp_eq]
      refine tendsto_integral_of_dominated_convergence (fun τ ↦ Real.exp (-α * τ))
        (fun k ↦ (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc)
        (hexp_int_ici.congr_set_ae (Ioi_ae_eq_Ici (a := (0 : ℝ)) (μ := volume)))
        (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
      · dsimp only [F]; rw [norm_indicator_eq_indicator_norm]
        refine (Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) τ).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
      · have hφ_top : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
          Filter.tendsto_atTop_add_const_right atTop 1
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        have hτ_ev : ∀ᶠ k in atTop, τ ∈ Ioc (0 : ℝ) ((φ k : ℝ) + 1) := by
          filter_upwards [tendsto_atTop.mp hφ_top τ] with k hk; exact ⟨mem_Ioi.mp hτ, hk⟩
        refine ((by fun_prop : Continuous fun ϑ : ℝ ↦
          Real.exp (-α * τ) * |Real.sin (β * τ - ϑ)|).tendsto θ_lim |>.comp hφ_lim).congr' ?_
        filter_upwards [hτ_ev] with k hk; simp [F, hk]
    have hrhs_lim : Tendsto
        (fun k ↦ (Complex.exp (-(θ (φ k) : ℂ) * Complex.I) * toComplex2 x₀).re)
        atTop (𝓝 ((Complex.exp (-(θ_lim : ℂ) * Complex.I) * toComplex2 x₀).re)) :=
      ((by fun_prop : Continuous fun ϑ : ℝ ↦
        (Complex.exp (-(ϑ : ℂ) * Complex.I) * toComplex2 x₀).re).tendsto θ_lim).comp hφ_lim
    have hlim_le : spiralSupport α β θ_lim ≤
        (Complex.exp (-(θ_lim : ℂ) * Complex.I) * toComplex2 x₀).re :=
      le_of_tendsto_of_tendsto' hF_lim hrhs_lim fun k ↦ by rw [hF_int_eq]; exact hbound k
    linarith [hlt θ_lim hθ_lim_mem]

private theorem continuous_spiralSupport {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Continuous (spiralSupport α β) := by
  let C : ℝ := ∫ t in Ici (0 : ℝ), Real.exp (-α * t)
  have hC_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Ici 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hC_nonneg : 0 ≤ C := setIntegral_nonneg measurableSet_Ici fun t _ ↦ (Real.exp_pos _).le
  have hlip (θ₁ θ₂ : ℝ) : |spiralSupport α β θ₁ - spiralSupport α β θ₂| ≤ C * |θ₁ - θ₂| := by
    dsimp only [spiralSupport]
    rw [← integral_sub (integrableOn_spiral_kernel hα β θ₁) (integrableOn_spiral_kernel hα β θ₂),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hrhs : C * |θ₁ - θ₂| = ∫ t in Ici (0 : ℝ), Real.exp (-α * t) * |θ₁ - θ₂| := by
      rw [integral_mul_const]
    rw [hrhs]
    refine setIntegral_mono_on
      ((integrableOn_spiral_kernel hα β θ₁).sub (integrableOn_spiral_kernel hα β θ₂)).norm
      (hC_int.mul_const _) measurableSet_Ici fun t _ ↦ ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc |(|Real.sin (β * t - θ₁)| - |Real.sin (β * t - θ₂)|)|
        ≤ |Real.sin (β * t - θ₁) - Real.sin (β * t - θ₂)| := abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ |(β * t - θ₁) - (β * t - θ₂)| := Real.abs_sin_sub_sin_le _ _
      _ = |θ₁ - θ₂| := by
          rw [show (β * t - θ₁) - (β * t - θ₂) = -(θ₁ - θ₂) by ring, abs_neg]
  refine Metric.continuous_iff.mpr fun θ₀ ε hε ↦ ?_
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun {θ} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist; rw [Real.dist_eq]
  calc |spiralSupport α β θ - spiralSupport α β θ₀|
      ≤ C * |θ - θ₀| := hlip θ θ₀
    _ ≤ (C + 1) * |θ - θ₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Theorem (`L1.tex:896`)**: `attainableSetInf (spiralMat2 α β) (colVec2 0 1)` is open in
`ℝ²`. -/
theorem isOpen_attainableSetInf_spiral {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    IsOpen (attainableSetInf (spiralMat2 α β) (colVec2 0 1)) := by
  refine Metric.isOpen_iff.mpr fun x₀ hx₀ ↦ ?_
  let g : ℝ → ℝ := fun θ ↦
    spiralSupport α β θ - (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 x₀).re
  have hg_cont : Continuous g :=
    (continuous_spiralSupport hα β).sub (by fun_prop)
  obtain ⟨θ₀, hθ₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
    ⟨(0 : ℝ), le_rfl, by positivity⟩ hg_cont.continuousOn
  have hm_pos : 0 < g θ₀ :=
    sub_pos.mpr ((mem_attainableSetInf_spiral_iff hα hβ x₀).mp hx₀ θ₀ hθ₀)
  refine ⟨g θ₀ / 2, half_pos hm_pos, fun x hx ↦ ?_⟩
  refine (mem_attainableSetInf_spiral_iff hα hβ x).mpr fun θ hθ ↦ ?_
  have hdiff : ‖toComplex2 (x - x₀)‖ < g θ₀ / 2 :=
    (norm_toComplex2_le (x - x₀)).trans_lt (by simpa [dist_eq_norm] using hx)
  have hre_diff :
      (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 (x - x₀)).re ≤ ‖toComplex2 (x - x₀)‖ := by
    calc (Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 (x - x₀)).re
        ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * toComplex2 (x - x₀)‖ := Complex.re_le_norm _
      _ = ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ * ‖toComplex2 (x - x₀)‖ := norm_mul _ _
      _ = ‖toComplex2 (x - x₀)‖ := by
          have hexp1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
            simpa using Complex.norm_exp_ofReal_mul_I (-θ)
          rw [hexp1, one_mul]
  have hgx : toComplex2 x = toComplex2 x₀ + toComplex2 (x - x₀) := by
    rw [← toComplex2_add, add_sub_cancel]
  have hm_le : g θ₀ ≤ g θ := hmin hθ
  dsimp only [g] at hm_le
  rw [hgx, mul_add, Complex.add_re]
  linarith

/-- Limit point `z_lim = z̄ (1 + e^{-α π / |β|}) / (1 - e^{-α π / |β|})` reached from `0` in
backward time by alternating `u = ±1` every `π / |β|` (`L1.tex:896`). -/
@[expose] noncomputable def spiralZLim (α β : ℝ) : ℂ :=
  spiralZBar α β *
    (((1 + Real.exp (-α * (Real.pi / |β|))) /
      (1 - Real.exp (-α * (Real.pi / |β|))) : ℝ) : ℂ)

/-- Upper/positive boundary spiral curve `(z_lim + z̄) e^{-t (α - iβ)} - z̄` for
`t ∈ [0, π / |β|]` (`L1.tex:896`). -/
@[expose] noncomputable def spiralBoundaryPlus (α β t : ℝ) : ℂ :=
  (spiralZLim α β + spiralZBar α β) * Complex.exp (-(t : ℂ) * ⟨α, -β⟩) - spiralZBar α β

/-- Lower/negative boundary spiral curve `-(z_lim + z̄) e^{-t (α - iβ)} + z̄` for
`t ∈ [0, π / |β|]` (`L1.tex:896`). -/
@[expose] noncomputable def spiralBoundaryMinus (α β t : ℝ) : ℂ :=
  -(spiralZLim α β + spiralZBar α β) * Complex.exp (-(t : ℂ) * ⟨α, -β⟩) + spiralZBar α β

private theorem complex_exp_neg_period_eq {α β : ℝ} (hβ : β ≠ 0) :
    Complex.exp (-((Real.pi / |β| : ℝ) : ℂ) * ⟨α, -β⟩) =
      -((Real.exp (-α * (Real.pi / |β|)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_neg, complex_exp_mul_sub]
  rcases lt_or_gt_of_ne hβ with hbn | hbp
  · rw [abs_of_neg hbn]
    have harg : -(Real.pi / -β) * β = Real.pi := by field_simp [hβ]
    rw [harg, Real.cos_pi, Real.sin_pi]
    apply Complex.ext <;> simp [-Complex.ofReal_exp, mul_comm]
  · rw [abs_of_pos hbp]
    have harg : -(Real.pi / β) * β = -Real.pi := by field_simp [hβ]
    rw [harg, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
    apply Complex.ext <;> simp [-Complex.ofReal_exp, mul_comm]

private theorem complex_exp_neg_nat_period_eq {α β : ℝ} (hβ : β ≠ 0) (k : ℕ) :
    Complex.exp (-(((k : ℝ) * (Real.pi / |β|) : ℝ) : ℂ) * ⟨α, -β⟩) =
      ((-1 : ℂ) ^ k) * ((Real.exp (-α * (Real.pi / |β|)) : ℝ) : ℂ) ^ k := by
  have harg : -(((k : ℝ) * (Real.pi / |β|) : ℝ) : ℂ) * ⟨α, -β⟩ =
      (k : ℕ) • (-((Real.pi / |β| : ℝ) : ℂ) * ⟨α, -β⟩) := by
    rw [nsmul_eq_mul]; push_cast; ring
  rw [harg, Complex.exp_nsmul, complex_exp_neg_period_eq hβ, neg_eq_neg_one_mul, mul_pow]

/-- **Theorem (`L1.tex:896`, boundary curves of `attainableSetInf`)**: for `0 < α`, `β ≠ 0`, and
`t ∈ [0, π / |β|]`, both `ofComplex2 (spiralBoundaryPlus α β t)` and
`ofComplex2 (spiralBoundaryMinus α β t)` lie on `frontier (attainableSetInf (spiralMat2 α β)
(colVec2 0 1))`. -/
theorem mem_frontier_attainableSetInf_spiral {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (Real.pi / |β|)) :
    ofComplex2 (spiralBoundaryPlus α β t) ∈
        frontier (attainableSetInf (spiralMat2 α β) (colVec2 0 1)) ∧
      ofComplex2 (spiralBoundaryMinus α β t) ∈
        frontier (attainableSetInf (spiralMat2 α β) (colVec2 0 1)) := by
  have hsum : α ^ 2 + β ^ 2 ≠ 0 := by positivity
  let Tπ : ℝ := Real.pi / |β|
  have hTπ_pos : 0 < Tπ := div_pos Real.pi_pos (abs_pos.mpr hβ)
  let r : ℝ := Real.exp (-α * Tπ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hTπ_pos)
  have h1mr_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne'
  let ω : ℂ := ⟨α, -β⟩
  let u_N (N : ℕ) (τ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
    if τ ≤ t then EuclideanSpace.single 0 (1 : ℝ)
    else EuclideanSpace.single 0 ((-1 : ℝ) ^ (Nat.floor ((τ - t) / Tπ) + 1))
  have hu_N_meas (N : ℕ) : AEStronglyMeasurable (u_N N) volume := by
    have heq : u_N N = fun τ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun _ : Fin 1 ↦ if τ ≤ t then (1 : ℝ)
          else (-1 : ℝ) ^ (Nat.floor ((τ - t) / Tπ) + 1)) := by
      ext τ i; fin_cases i; dsimp only [u_N]; split_ifs <;> simp
    rw [heq]
    have hidx : Measurable (fun τ : ℝ ↦ Nat.floor ((τ - t) / Tπ) + 1) := by
      refine measurable_to_countable fun (y : ℝ) ↦ ?_
      let m : ℕ := Nat.floor ((y - t) / Tπ)
      change MeasurableSet ((fun τ : ℝ ↦ Nat.floor ((τ - t) / Tπ) + 1) ⁻¹' {m + 1})
      by_cases hm : m = 0
      · have hpre : (fun τ : ℝ ↦ Nat.floor ((τ - t) / Tπ) + 1) ⁻¹' {m + 1} =
            (fun τ : ℝ ↦ (τ - t) / Tπ) ⁻¹' Iio 1 := by
          ext τ
          simp only [mem_preimage, mem_singleton_iff, hm, Nat.add_right_cancel_iff,
            mem_Iio, Nat.floor_eq_zero]
        rw [hpre]; exact measurableSet_Iio.preimage (by fun_prop)
      · have hpre : (fun τ : ℝ ↦ Nat.floor ((τ - t) / Tπ) + 1) ⁻¹' {m + 1} =
            (fun τ : ℝ ↦ (τ - t) / Tπ) ⁻¹' Ico (m : ℝ) ((m : ℝ) + 1) := by
          ext τ
          simp only [mem_preimage, mem_singleton_iff, Nat.add_right_cancel_iff, mem_Ico]
          refine ⟨fun hfl ↦ ?_, fun ⟨h1, h2⟩ ↦ (Nat.floor_eq_iff ?_).mpr ⟨h1, h2⟩⟩
          · by_contra hnot
            by_cases hnn : 0 ≤ (τ - t) / Tπ
            · exact hnot ((Nat.floor_eq_iff hnn).mp hfl)
            · push Not at hnn; rw [Nat.floor_of_nonpos hnn.le] at hfl; omega
          · exact (Nat.cast_nonneg m).trans h1
        rw [hpre]; exact measurableSet_Ico.preimage (by fun_prop)
    have hmeas : Measurable (fun τ (_ : Fin 1) ↦
        if τ ≤ t then (1 : ℝ) else (-1 : ℝ) ^ (Nat.floor ((τ - t) / Tπ) + 1)) :=
      measurable_pi_iff.mpr fun _ ↦
        Measurable.ite (measurableSet_Iic (a := t)) measurable_const (measurable_const.pow hidx)
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_aestronglyMeasurable
      hmeas.aestronglyMeasurable
  have hu_N_bdd (N : ℕ) (τ : ℝ) : ‖u_N N τ‖ ≤ 1 := by
    dsimp only [u_N]; split_ifs <;> simp
  let T_N (N : ℕ) : ℝ := t + ((N : ℝ) + 1) * Tπ
  have hT_N_nonneg (N : ℕ) : 0 ≤ T_N N := by
    have := ht.1; dsimp only [T_N]; positivity
  let y_N (N : ℕ) : EuclideanSpace ℝ (Fin 2) :=
    ∫ τ in (0 : ℝ)..(T_N N),
      matCLM (NormedSpace.exp ((-τ) • spiralMat2 α β) * colVec2 0 1) (u_N N τ)
  have hy_N_mem (N : ℕ) : y_N N ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1) := by
    refine mem_attainableSetInf_iff.mpr ⟨T_N N + 1, by linarith [hT_N_nonneg N], ?_⟩
    have hy0 : y_N N ∈ attainableSet (spiralMat2 α β) (colVec2 0 1) (T_N N) :=
      mem_attainableSet_iff_integral.mpr
        ⟨u_N N, ⟨(hu_N_meas N).restrict, fun τ _ ↦ hu_N_bdd N τ⟩, rfl⟩
    exact attainableSet_mono (spiralMat2 α β) (colVec2 0 1) (hT_N_nonneg N) (by linarith) hy0
  have hy_N_complex (N : ℕ) :
      toComplex2 (y_N N) =
        -spiralZBar α β * (1 - Complex.exp (-(t : ℂ) * ω)) +
          spiralZBar α β * Complex.exp (-(t : ℂ) * ω) * ((1 + r : ℝ) : ℂ) *
            (((1 - r ^ (N + 1)) / (1 - r) : ℝ) : ℂ) := by
    have hu_adm : IsAdmissibleControl (T_N N) (u_N N) :=
      ⟨(hu_N_meas N).restrict, fun τ _ ↦ hu_N_bdd N τ⟩
    rw [toComplex2_integral_spiral (hT_N_nonneg N) hu_adm]
    let g_c : ℝ → ℂ := fun τ ↦
      Complex.I * Complex.exp (-(τ : ℂ) * ω) * ((u_N N τ).ofLp 0 : ℂ)
    have hg_int (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable g_c volume a b :=
      intervalIntegrable_complex_spiral hab (hu_N_meas N).restrict fun τ _ ↦ hu_N_bdd N τ
    change (∫ τ in (0 : ℝ)..(T_N N), g_c τ) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 t ht.1) (hg_int t (T_N N) (by dsimp only [T_N]; nlinarith [hTπ_pos]))]
    have hleft : (∫ τ in (0 : ℝ)..t, g_c τ) =
        -spiralZBar α β * (1 - Complex.exp (-(t : ℂ) * ω)) := by
      have heq : (∫ τ in (0 : ℝ)..t, g_c τ) =
          ∫ τ in (0 : ℝ)..t, Complex.I * Complex.exp (-(τ : ℂ) * ω) * (1 : ℂ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hτ
        simp [g_c, u_N, hτ.2]
      rw [heq, intervalIntegral.integral_mul_const, integral_complex_spiral_const hsum]
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]; ring
    have hright : (∫ τ in t..(T_N N), g_c τ) =
        ∑ k ∈ Finset.range (N + 1),
          ∫ τ in (t + (k : ℝ) * Tπ)..(t + ((k : ℝ) + 1) * Tπ), g_c τ := by
      have hsum_int : ∀ m : ℕ, (∫ τ in t..(t + (m : ℝ) * Tπ), g_c τ) =
          ∑ k ∈ Finset.range m,
            ∫ τ in (t + (k : ℝ) * Tπ)..(t + ((k : ℝ) + 1) * Tπ), g_c τ := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih, Nat.cast_succ,
            show t + ((m : ℝ) + 1) * Tπ = (t + (m : ℝ) * Tπ) + Tπ by ring,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hg_int t (t + (m : ℝ) * Tπ) (by nlinarith [hTπ_pos]))
              (hg_int (t + (m : ℝ) * Tπ) (t + (m : ℝ) * Tπ + Tπ) (by linarith [hTπ_pos]))]
      simpa [T_N, Nat.cast_succ] using hsum_int (N + 1)
    have hpiece (k : ℕ) :
        (∫ τ in (t + (k : ℝ) * Tπ)..(t + ((k : ℝ) + 1) * Tπ), g_c τ) =
          spiralZBar α β * Complex.exp (-(t : ℂ) * ω) * ((1 + r : ℝ) : ℂ) *
            ((r : ℂ) ^ k) := by
      have hle_k : t + (k : ℝ) * Tπ ≤ t + ((k : ℝ) + 1) * Tπ := by nlinarith [hTπ_pos]
      have hcongr :
          (∫ τ in (t + (k : ℝ) * Tπ)..(t + ((k : ℝ) + 1) * Tπ), g_c τ) =
            ∫ τ in (t + (k : ℝ) * Tπ)..(t + ((k : ℝ) + 1) * Tπ),
              Complex.I * Complex.exp (-(τ : ℂ) * ω) * (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le hle_k, intervalIntegral.integral_of_le hle_k,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hgt_t : ¬ τ ≤ t := not_le.mpr (by nlinarith [hτ.1, hTπ_pos])
        have hfl : Nat.floor ((τ - t) / Tπ) = k := by
          rw [Nat.floor_eq_iff (div_nonneg (by nlinarith [hτ.1, hTπ_pos]) hTπ_pos.le)]
          exact ⟨(le_div_iff₀ hTπ_pos).mpr (by linarith [hτ.1]),
            (div_lt_iff₀ hTπ_pos).mpr (by linarith [hτ.2])⟩
        simp [g_c, u_N, hgt_t, hfl]
      rw [hcongr, intervalIntegral.integral_mul_const, integral_complex_spiral_const hsum]
      have hexp1 : Complex.exp (-((t + (k : ℝ) * Tπ : ℝ) : ℂ) * ω) =
          Complex.exp (-(t : ℂ) * ω) * ((-1 : ℂ) ^ k * (r : ℂ) ^ k) := by
        have harg : -((t + (k : ℝ) * Tπ : ℝ) : ℂ) * ω =
            -(t : ℂ) * ω + -(((k : ℝ) * Tπ : ℝ) : ℂ) * ω := by push_cast; ring
        rw [harg, Complex.exp_add, complex_exp_neg_nat_period_eq hβ k]
      have hexp2 : Complex.exp (-((t + ((k : ℝ) + 1) * Tπ : ℝ) : ℂ) * ω) =
          Complex.exp (-(t : ℂ) * ω) * ((-1 : ℂ) ^ (k + 1) * (r : ℂ) ^ (k + 1)) := by
        have harg : -((t + ((k : ℝ) + 1) * Tπ : ℝ) : ℂ) * ω =
            -(t : ℂ) * ω + -((((k + 1 : ℕ) : ℝ) * Tπ : ℝ) : ℂ) * ω := by push_cast; ring
        rw [harg, Complex.exp_add, complex_exp_neg_nat_period_eq hβ (k + 1)]
      rw [hexp1, hexp2]
      have hsq (m : ℕ) : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      push_cast
      calc -spiralZBar α β *
              (Complex.exp (-(t : ℂ) * ω) * ((-1 : ℂ) ^ k * (r : ℂ) ^ k) -
                Complex.exp (-(t : ℂ) * ω) * ((-1 : ℂ) ^ (k + 1) * (r : ℂ) ^ (k + 1))) *
              (-1 : ℂ) ^ (k + 1)
          = spiralZBar α β * Complex.exp (-(t : ℂ) * ω) *
              (-(((-1 : ℂ) ^ k * (-1 : ℂ) ^ k * (-1 : ℂ)) * (r : ℂ) ^ k) +
                (((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1)) * (r : ℂ) ^ (k + 1))) := by
            rw [pow_succ]; ring
        _ = spiralZBar α β * Complex.exp (-(t : ℂ) * ω) * (1 + (r : ℂ)) * ((r : ℂ) ^ k) := by
            rw [hsq k, hsq (k + 1), pow_succ]; ring
    rw [hleft, hright]
    simp_rw [hpiece, ← Finset.mul_sum]
    have hgeom : (∑ k ∈ Finset.range (N + 1), (r : ℂ) ^ k) =
        (((1 - r ^ (N + 1)) / (1 - r) : ℝ) : ℂ) := by
      have hr1 : (r : ℂ) ≠ 1 := by exact_mod_cast hr_lt_one.ne
      rw [geom_sum_eq hr1]; push_cast
      rw [← neg_div_neg_eq (1 - (r : ℂ) ^ (N + 1)) (1 - (r : ℂ))]
      congr 1 <;> ring
    rw [hgeom]
  have hy_N_tendsto : Tendsto y_N atTop (𝓝 (ofComplex2 (spiralBoundaryPlus α β t))) := by
    have h_eq : y_N = fun N ↦ ofComplex2 (toComplex2 (y_N N)) :=
      funext fun N ↦ (ofComplex2_toComplex2 (y_N N)).symm
    rw [h_eq]
    refine continuous_ofComplex2.continuousAt.tendsto.comp ?_
    have hr_pow : Tendsto (fun N : ℕ ↦ r ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).comp (tendsto_add_atTop_nat 1)
    have hfrac : Tendsto (fun N : ℕ ↦ (((1 - r ^ (N + 1)) / (1 - r) : ℝ) : ℂ)) atTop
        (𝓝 (((1 / (1 - r) : ℝ) : ℂ))) := by
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hsub : Tendsto (fun N : ℕ ↦ 1 - r ^ (N + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hr_pow
      simpa [sub_zero] using hsub.div_const (1 - r)
    have hlim_eq : spiralBoundaryPlus α β t =
        -spiralZBar α β * (1 - Complex.exp (-(t : ℂ) * ω)) +
          spiralZBar α β * Complex.exp (-(t : ℂ) * ω) * ((1 + r : ℝ) : ℂ) *
            (((1 / (1 - r) : ℝ) : ℂ)) := by
      dsimp only [spiralBoundaryPlus, spiralZLim, Tπ, r, ω]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_add]
      ring
    simp_rw [hy_N_complex]
    rw [hlim_eq]
    exact (tendsto_const_nhds (x := -spiralZBar α β * (1 - Complex.exp (-(t : ℂ) * ω)))).add
      ((tendsto_const_nhds (x := spiralZBar α β * Complex.exp (-(t : ℂ) * ω) *
        ((1 + r : ℝ) : ℂ))).mul hfrac)
  have hplus_clos :
      ofComplex2 (spiralBoundaryPlus α β t) ∈
        closure (attainableSetInf (spiralMat2 α β) (colVec2 0 1)) :=
    mem_closure_of_tendsto hy_N_tendsto (Filter.Eventually.of_forall hy_N_mem)
  have hplus_not_mem :
      ofComplex2 (spiralBoundaryPlus α β t) ∉
        attainableSetInf (spiralMat2 α β) (colVec2 0 1) := by
    intro hmem
    let θ_raw : ℝ := if 0 < β then β * t else β * t + Real.pi
    let m : ℤ := Int.floor (θ_raw / (2 * Real.pi))
    let θ : ℝ := θ_raw - (m : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      dsimp only [θ]
      refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi_pos).mp (Int.floor_le _)), ?_⟩
      have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ_raw / (2 * Real.pi)))
      linarith
    have hlt := (mem_attainableSetInf_spiral_iff hα hβ _).mp hmem θ hθ_mem
    rw [toComplex2_ofComplex2] at hlt
    have hexp_θ_eq : Complex.exp (-(θ : ℂ) * Complex.I) =
        Complex.exp (-(θ_raw : ℂ) * Complex.I) := by
      have ha : -(θ : ℂ) * Complex.I =
          -(θ_raw : ℂ) * Complex.I + (m : ℤ) * ((2 * Real.pi : ℂ) * Complex.I) := by
        dsimp only [θ]; push_cast; ring
      rw [ha, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsupp_θ_eq : spiralSupport α β θ = spiralSupport α β θ_raw := by
      dsimp only [spiralSupport]; refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
      congr 2
      have ha : β * τ - θ = (β * τ - θ_raw) + (m : ℤ) * (2 * Real.pi) := by
        dsimp only [θ]; ring
      rw [ha, Real.sin_add_int_mul_two_pi]
    rw [hexp_θ_eq, hsupp_θ_eq] at hlt
    have heq_N (N : ℕ) :
        (Complex.exp (-(θ_raw : ℂ) * Complex.I) * toComplex2 (y_N N)).re =
          ∫ τ in Ioc (0 : ℝ) (T_N N), Real.exp (-α * τ) * |Real.sin (β * τ - θ_raw)| := by
      let projDir : ℂ →L[ℝ] ℝ :=
        Complex.reCLM.comp
          ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (-(θ_raw : ℂ) * Complex.I)))
      have hu_adm : IsAdmissibleControl (T_N N) (u_N N) :=
        ⟨(hu_N_meas N).restrict, fun τ _ ↦ hu_N_bdd N τ⟩
      have hint_c := intervalIntegrable_complex_spiral (α := α) (β := β) (hT_N_nonneg N)
        (hu_N_meas N).restrict fun τ _ ↦ hu_N_bdd N τ
      dsimp only [y_N]
      rw [toComplex2_integral_spiral (hT_N_nonneg N) hu_adm]
      change projDir (∫ τ in (0 : ℝ)..(T_N N), _) = _
      rw [← projDir.intervalIntegral_comp_comm hint_c,
        intervalIntegral.integral_of_le (hT_N_nonneg N)]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      change (Complex.exp (-(θ_raw : ℂ) * Complex.I) *
        (Complex.I * Complex.exp (-(τ : ℂ) * ω) * ((u_N N τ).ofLp 0 : ℂ))).re = _
      rw [re_exp_neg_mul_I_mul_spiral, mul_assoc]
      congr 1
      have harg_eq : Real.sin (β * τ - θ_raw) = Real.sin (|β| * (τ - t)) := by
        dsimp only [θ_raw]; split_ifs with hbp
        · rw [abs_of_pos hbp]; congr 1; ring
        · push Not at hbp
          have hbn : β < 0 := lt_of_le_of_ne hbp hβ
          rw [abs_of_neg hbn,
            show β * τ - (β * t + Real.pi) = (-β) * (t - τ) - Real.pi by ring,
            Real.sin_sub_pi, ← Real.sin_neg]
          congr 1; ring
      by_cases hτt : τ ≤ t
      · have hnonpos : Real.sin (|β| * (τ - t)) ≤ 0 := by
          have h1 : -Real.pi ≤ |β| * (τ - t) := by
            have hle_pi : |β| * (t - τ) ≤ Real.pi := by
              have hsub : t - τ ≤ Real.pi / |β| := by linarith [ht.2, hτ.1]
              have h1' := (le_div_iff₀ (abs_pos.mpr hβ)).mp hsub
              linarith [mul_comm (t - τ) |β|]
            linarith
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr hτt)) h1
        rw [harg_eq, abs_of_nonpos hnonpos]; simp [u_N, hτt]
      · push Not at hτt
        let k : ℕ := Nat.floor ((τ - t) / Tπ)
        have hcancel : |β| * Tπ = Real.pi := by
          dsimp only [Tπ]; exact mul_div_cancel₀ _ (abs_ne_zero.mpr hβ)
        have hk_le : (k : ℝ) * Tπ ≤ τ - t :=
          (le_div_iff₀ hTπ_pos).mp
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr hτt.le) hTπ_pos.le))
        have hk_lt : τ - t < ((k : ℝ) + 1) * Tπ :=
          (div_lt_iff₀ hTπ_pos).mp (Nat.lt_floor_add_one _)
        have hshift : |β| * (τ - t) = |β| * (τ - t - (k : ℝ) * Tπ) + (k : ℤ) * Real.pi := by
          calc |β| * (τ - t)
              = |β| * (τ - t - (k : ℝ) * Tπ) + (k : ℝ) * (|β| * Tπ) := by ring
            _ = |β| * (τ - t - (k : ℝ) * Tπ) + (k : ℤ) * Real.pi := by rw [hcancel]; norm_cast
        have hsin_rem : 0 ≤ Real.sin (|β| * (τ - t - (k : ℝ) * Tπ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hk_le)) (by nlinarith [abs_pos.mpr hβ])
        have hsin_k : Real.sin (|β| * (τ - t)) =
            (-1 : ℝ) ^ k * Real.sin (|β| * (τ - t - (k : ℝ) * Tπ)) := by
          have hk_int : (-1 : ℝ) ^ (k : ℤ) = (-1 : ℝ) ^ k := zpow_natCast (-1) k
          rw [hshift, Real.sin_add_int_mul_pi, hk_int]
        have hu_val : (u_N N τ).ofLp 0 = (-1 : ℝ) ^ (k + 1) := by
          simp [u_N, not_le.mpr hτt, k]
        have hsq_k : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
          rw [pow_succ', mul_left_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
        rw [harg_eq, hsin_k, hu_val, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hsin_rem]
        calc -((-1 : ℝ) ^ k * Real.sin (|β| * (τ - t - (k : ℝ) * Tπ))) * (-1 : ℝ) ^ (k + 1)
            = -((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1)) *
                Real.sin (|β| * (τ - t - (k : ℝ) * Tπ)) := by ring
          _ = Real.sin (|β| * (τ - t - (k : ℝ) * Tπ)) := by rw [hsq_k]; ring
    let F : ℕ → ℝ → ℝ := fun N τ ↦
      (Ioc (0 : ℝ) (T_N N)).indicator
        (fun τ ↦ Real.exp (-α * τ) * |Real.sin (β * τ - θ_raw)|) τ
    have hF_lim : Tendsto (fun N ↦ ∫ τ in Ioi (0 : ℝ), F N τ) atTop
        (𝓝 (spiralSupport α β θ_raw)) := by
      have hsupp : spiralSupport α β θ_raw =
          ∫ τ in Ioi (0 : ℝ), Real.exp (-α * τ) * |Real.sin (β * τ - θ_raw)| :=
        setIntegral_congr_set Ioi_ae_eq_Ici.symm
      rw [hsupp]
      refine tendsto_integral_of_dominated_convergence (fun τ ↦ Real.exp (-α * τ))
        (fun N ↦ (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc)
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0)
        (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
      · dsimp only [F]; rw [norm_indicator_eq_indicator_norm]
        refine (Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) τ).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
      · have hT_top : Tendsto T_N atTop atTop := tendsto_atTop.mpr fun b ↦
          eventually_atTop.mpr (by
            obtain ⟨N, hN⟩ := exists_nat_gt (b / Tπ)
            exact ⟨N, fun n hn ↦ by
              have h1 : b < (n : ℝ) * Tπ :=
                (div_lt_iff₀ hTπ_pos).mp (hN.trans_le (Nat.cast_le.mpr hn))
              dsimp only [T_N]; linarith [ht.1, hTπ_pos]⟩)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_atTop.mp hT_top τ] with N hN
        dsimp only [F]
        rw [Set.indicator_of_mem (show τ ∈ Ioc (0 : ℝ) (T_N N) from ⟨mem_Ioi.mp hτ, hN⟩)]
    have hF_eq (N : ℕ) : (∫ τ in Ioi (0 : ℝ), F N τ) =
        (Complex.exp (-(θ_raw : ℂ) * Complex.I) * toComplex2 (y_N N)).re := by
      have hinter : Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) (T_N N) = Ioc (0 : ℝ) (T_N N) := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto
      dsimp only [F]; rw [setIntegral_indicator measurableSet_Ioc, hinter, heq_N N]
    have hcont_re : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (Complex.exp (-(θ_raw : ℂ) * Complex.I) * toComplex2 z).re) :=
      Complex.continuous_re.comp (continuous_const.mul continuous_toComplex2)
    have htend := (hcont_re.tendsto (ofComplex2 (spiralBoundaryPlus α β t))).comp hy_N_tendsto
    rw [Function.comp_def, toComplex2_ofComplex2] at htend
    simp_rw [← hF_eq] at htend
    exact hlt.ne (tendsto_nhds_unique htend hF_lim)
  have hplus_fr : ofComplex2 (spiralBoundaryPlus α β t) ∈
      frontier (attainableSetInf (spiralMat2 α β) (colVec2 0 1)) := by
    rw [(isOpen_attainableSetInf_spiral hα hβ).frontier_eq]; exact ⟨hplus_clos, hplus_not_mem⟩
  have hminus_eq :
      ofComplex2 (spiralBoundaryMinus α β t) = -ofComplex2 (spiralBoundaryPlus α β t) := by
    ext i; fin_cases i <;> simp [ofComplex2, spiralBoundaryMinus, spiralBoundaryPlus] <;> ring
  have hsymm : ∀ x : EuclideanSpace ℝ (Fin 2),
      -x ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1) ↔
        x ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1) := by
    suffices h : ∀ x : EuclideanSpace ℝ (Fin 2),
        x ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1) →
          -x ∈ attainableSetInf (spiralMat2 α β) (colVec2 0 1) from
      fun x ↦ ⟨fun hx ↦ by simpa using h (-x) hx, h x⟩
    intro x hx; obtain ⟨T, hT, hxT⟩ := mem_attainableSetInf_iff.mp hx
    exact mem_attainableSetInf_iff.mpr ⟨T, hT, neg_mem_attainableSet hxT⟩
  have hminus_fr : ofComplex2 (spiralBoundaryMinus α β t) ∈
      frontier (attainableSetInf (spiralMat2 α β) (colVec2 0 1)) := by
    rw [hminus_eq, (isOpen_attainableSetInf_spiral hα hβ).frontier_eq]
    refine ⟨?_, fun hmem ↦ hplus_not_mem ((hsymm _).mp hmem)⟩
    refine mem_closure_of_tendsto
      ((continuous_neg.tendsto (ofComplex2 (spiralBoundaryPlus α β t))).comp hy_N_tendsto)
      (Filter.Eventually.of_forall fun N ↦ (hsymm _).mpr (hy_N_mem N))
  exact ⟨hplus_fr, hminus_fr⟩

/-- Erratum witness for `L1.tex:896`: `L1.tex:896`'s boundary parameterization
`z_lim e^{(α - iβ) t} + z̄` omits `+ z̄` inside the prefactor `(z_lim + z̄)` and flips the sign of
the outer `- z̄`, disagreeing with `spiralBoundaryPlus 1 1 0 = z_lim` at `t = 0`. -/
theorem exists_spiralBoundary_paper_ne_true :
    spiralBoundaryPlus 1 1 0 ≠
      spiralZLim 1 1 * Complex.exp ((0 : ℂ) * ⟨1, -1⟩) + spiralZBar 1 1 := by
  dsimp only [spiralBoundaryPlus, spiralZBar]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one,
    add_sub_cancel_right]
  intro heq; have hre := congrArg Complex.re heq; norm_num at hre

/-- Switching function `p(t) B = r₀ e^{-α t} sin(θ₀ - β t)` for `spiralMat2 α β`, `colVec2 0 1`
(`L1.tex:899, 903`). -/
theorem switchingFun_spiralMat2 (α β t : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)).ofLp 0 =
      Real.exp (-α * t) * (p₀.ofLp 1 * Real.cos (β * t) - p₀.ofLp 0 * Real.sin (β * t)) := by
  rw [adjointTrajectory_def]
  have htr : (-t) • (spiralMat2 α β)ᵀ = t • spiralMat2 (-α) β := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [htr, exp_smul_spiralMat2]
  simp [matCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  ring

/-- Polar representation of the nontrivial spiral switching function: for `p₀ ≠ 0`, there exist
`r₀ > 0` and `θ₀ ∈ [0, 2π)` such that
`p(t) B = r₀ e^{-α t} sin(θ₀ - β t)` for all `t ∈ ℝ` (`L1.tex:899`). -/
theorem exists_polar_switchingFun_spiralMat2 (α β : ℝ) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ≠ 0) :
    ∃ r₀ θ₀ : ℝ, 0 < r₀ ∧ θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      ∀ t : ℝ, (matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)).ofLp 0 =
        r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t) := by
  let w : ℂ := ⟨p₀.ofLp 0, p₀.ofLp 1⟩
  have hw_ne : w ≠ 0 := fun hw0 ↦ hp₀ (by
    ext i; fin_cases i
    · exact congrArg Complex.re hw0
    · exact congrArg Complex.im hw0)
  let r₀ : ℝ := ‖w‖
  let θ₀ : ℝ := if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi
  refine ⟨r₀, θ₀, norm_pos_iff.mpr hw_ne, ?_, fun t ↦ ?_⟩
  · dsimp only [θ₀]; split_ifs with harg
    · exact ⟨harg, (Complex.arg_le_pi w).trans_lt (by linarith [Real.pi_pos])⟩
    · push Not at harg; exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩
  · rw [switchingFun_spiralMat2]
    have hpolar : (r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) = w := by
      have harg_eq : Complex.exp ((θ₀ : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
        dsimp only [θ₀]; split_ifs
        · rfl
        · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [harg_eq]; exact Complex.norm_mul_exp_arg_mul_I w
    have hp0 : p₀.ofLp 0 = r₀ * Real.cos θ₀ := by
      simpa [w, Complex.exp_ofReal_mul_I_re] using (congrArg Complex.re hpolar).symm
    have hp1 : p₀.ofLp 1 = r₀ * Real.sin θ₀ := by
      simpa [w, Complex.exp_ofReal_mul_I_im] using (congrArg Complex.im hpolar).symm
    rw [hp1, hp0, Real.sin_sub]; ring

/-- **Lemma (`L1.tex:904`, last crossing of `±1` for the spiral switching function)**: for
`0 < α`, `0 < r₀`, and any `t₀ : ℝ` with `1 ≤ |r₀ e^{-α t₀} sin(θ₀ - β t₀)|`, there exists a
unique maximal crossing time `s_f : ℝ` such that `|f(s_f)| = 1` and `|f(t)| < 1` for all
`t > s_f`. -/
theorem exists_lastCrossing_spiralSwitching {α : ℝ} (hα : 0 < α) (β θ₀ : ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {t₀ : ℝ}
    (ht₀ : 1 ≤ |r₀ * Real.exp (-α * t₀) * Real.sin (θ₀ - β * t₀)|) :
    ∃! s_f : ℝ,
      |r₀ * Real.exp (-α * s_f) * Real.sin (θ₀ - β * s_f)| = 1 ∧
      ∀ t : ℝ, s_f < t → |r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)| < 1 := by
  let f : ℝ → ℝ := fun t ↦ r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
  have hf_cont : Continuous f := by fun_prop
  let S : Set ℝ := {t : ℝ | 1 ≤ |f t|}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀⟩
  have hS_closed : IsClosed S := isClosed_le continuous_const hf_cont.abs
  have hS_bdd : BddAbove S := by
    refine ⟨max 0 (Real.log (r₀ + 1) / α) + 1, fun t ht ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) hgt
    have ht_log : Real.log (r₀ + 1) / α < t :=
      lt_of_le_of_lt (by linarith [le_max_right 0 (Real.log (r₀ + 1) / α)]) hgt
    have h1 : Real.log (r₀ + 1) < α * t := by linarith [(div_lt_iff₀ hα).mp ht_log]
    have h2 : r₀ + 1 < Real.exp (α * t) := by
      have := Real.exp_lt_exp.mpr h1; rwa [Real.exp_log (by linarith)] at this
    have habs : |f t| ≤ r₀ * Real.exp (-α * t) := by
      dsimp only [f]; rw [abs_mul, abs_mul, abs_of_pos hr₀, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hexp_lt : r₀ * Real.exp (-α * t) < 1 := by
      rw [show -α * t = -(α * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_lt_one (Real.exp_pos _)]; linarith
    linarith [show (1 : ℝ) ≤ |f t| from ht]
  let s_f : ℝ := sSup S
  have hs_mem : s_f ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hlt_after : ∀ t : ℝ, s_f < t → |f t| < 1 := fun t ht ↦ by
    by_contra hge; push Not at hge; exact ht.not_ge (le_csSup hS_bdd hge)
  have heq_one : |f s_f| = 1 := by
    refine le_antisymm ?_ hs_mem
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const hf_cont.abs) s_f hgt
    have hmem_right : s_f + δ / 2 ∈ {t : ℝ | 1 < |f t|} := hball (by
      change dist (s_f + δ / 2) s_f < δ
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith)
    linarith [hlt_after (s_f + δ / 2) (by linarith),
      show (1 : ℝ) < |f (s_f + δ / 2)| from hmem_right]
  refine ⟨s_f, ⟨heq_one, hlt_after⟩, fun s' ⟨hs'_eq, hs'_lt⟩ ↦ ?_⟩
  rcases lt_trichotomy s' s_f with hlt | rfl | hgt
  · linarith [hs'_lt s_f hlt, heq_one]
  · rfl
  · linarith [hlt_after s' hgt, hs'_eq]

/-- Erratum witness for `L1.tex:904`: `L1.tex:904` claims there is a *unique* `s_f ∈ ℝ` such that
`|f(s_f)| = 1` and `|f(t)| ≤ 1` for all `t ≥ s_f`. For `α = 1, β = 1, θ₀ = 0, r₀ = √2 e^{5π/4}`,
both `s₂ = 5π/4` (a tangent peak where `f(s₂) = 1`) and a preceding crossing `s₁ ∈ (3π/4, π)`
(where `f(s₁) = -1`) satisfy `|f(sᵢ)| = 1` and `|f(t)| ≤ 1` for all `t ≥ sᵢ`. -/
theorem exists_two_crossing_spiralSwitching :
    let r₀ : ℝ := Real.sqrt 2 * Real.exp (5 * Real.pi / 4)
    let f : ℝ → ℝ := fun t ↦ r₀ * Real.exp (-1 * t) * Real.sin (0 - 1 * t)
    ∃ s₁ s₂ : ℝ, s₁ ≠ s₂ ∧
      (|f s₁| = 1 ∧ ∀ t : ℝ, s₁ ≤ t → |f t| ≤ 1) ∧
      (|f s₂| = 1 ∧ ∀ t : ℝ, s₂ ≤ t → |f t| ≤ 1) := by
  intro r₀ f
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_lt_exp_pi : Real.sqrt 2 < Real.exp Real.pi := by
    have h1 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [Real.add_one_le_exp Real.pi]
  have hf_eq (t : ℝ) : f t = -Real.sqrt 2 * Real.exp (5 * Real.pi / 4 - t) * Real.sin t := by
    dsimp only [f, r₀]
    rw [zero_sub, one_mul, Real.sin_neg, Real.exp_sub, div_eq_mul_inv, neg_one_mul, Real.exp_neg]
    ring
  have hs2_val : f (5 * Real.pi / 4) = 1 := by
    rw [hf_eq, sub_self, Real.exp_zero, mul_one,
      show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_four,
      show -Real.sqrt 2 * -(Real.sqrt 2 / 2) = Real.sqrt 2 * Real.sqrt 2 / 2 by ring, hsq]
    norm_num
  have hf_deriv (s : ℝ) : HasDerivAt f
      (Real.sqrt 2 * Real.exp (5 * Real.pi / 4 - s) * (Real.sin s - Real.cos s)) s := by
    rw [show f = fun s ↦ -Real.sqrt 2 * Real.exp (5 * Real.pi / 4 - s) * Real.sin s from
      funext hf_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (5 * Real.pi / 4 - s))
        (-Real.exp (5 * Real.pi / 4 - s)) s :=
      ((hasDerivAt_const s (5 * Real.pi / 4)).sub (hasDerivAt_id s)).exp.congr_deriv (by simp)
    exact ((h1.const_mul (-Real.sqrt 2)).mul (Real.hasDerivAt_sin s)).congr_deriv (by ring)
  have hs2_tail : ∀ t : ℝ, 5 * Real.pi / 4 ≤ t → |f t| ≤ 1 := by
    intro t ht
    by_cases ht_hi : t ≤ 9 * Real.pi / 4
    · have hantitone : AntitoneOn f (Icc (5 * Real.pi / 4) (9 * Real.pi / 4)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (Continuous.continuousOn (by fun_prop))
          (fun s _ ↦ (hf_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
        have hs' := interior_subset hs
        rw [(hf_deriv s).deriv]
        have hsc : Real.sin s ≤ Real.cos s := by
          have hsin_le : Real.sin (s - Real.pi / 4) ≤ 0 := by
            have hnn : 0 ≤ Real.sin (s - Real.pi / 4 - Real.pi) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs'.1]) (by linarith [hs'.2])
            rw [show Real.sin (s - Real.pi / 4) = -Real.sin (s - Real.pi / 4 - Real.pi) by
              rw [Real.sin_sub_pi, neg_neg]]; linarith
          rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hsin_le
          nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsc)
      have hle1 : f t ≤ 1 := by
        rw [← hs2_val]; exact hantitone ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht, ht_hi⟩ ht
      have hge_m1 : -1 ≤ f t := by
        have h9 : f (9 * Real.pi / 4) = -Real.exp (-Real.pi) := by
          rw [hf_eq, show 5 * Real.pi / 4 - 9 * Real.pi / 4 = -Real.pi by ring,
            show (9 * Real.pi / 4 : ℝ) = Real.pi / 4 + 2 * Real.pi by ring,
            Real.sin_add_two_pi, Real.sin_pi_div_four,
            show -Real.sqrt 2 * Real.exp (-Real.pi) * (Real.sqrt 2 / 2) =
              -(Real.sqrt 2 * Real.sqrt 2) / 2 * Real.exp (-Real.pi) by ring, hsq]; ring
        have h9_ge : -1 ≤ f (9 * Real.pi / 4) := by
          rw [h9, Real.exp_neg, neg_le_neg_iff, inv_le_one_iff₀]
          right; exact Real.one_le_exp (by linarith)
        exact h9_ge.trans (hantitone ⟨ht, ht_hi⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ht_hi)
      exact abs_le.mpr ⟨hge_m1, hle1⟩
    · push Not at ht_hi
      rw [hf_eq, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        abs_of_pos (Real.exp_pos _)]
      have hbd : Real.sqrt 2 * Real.exp (5 * Real.pi / 4 - t) * |Real.sin t| ≤
          Real.sqrt 2 * Real.exp (-Real.pi) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
          (Real.abs_sin_le_one t) (abs_nonneg _) (by positivity)
      refine hbd.trans ?_
      rw [mul_one, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hsqrt2_lt_exp_pi.le
  have h3pi4 : f (3 * Real.pi / 4) < -1 := by
    have hval : f (3 * Real.pi / 4) = -Real.exp (Real.pi / 2) := by
      rw [hf_eq, show 5 * Real.pi / 4 - 3 * Real.pi / 4 = Real.pi / 2 by ring,
        show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_four,
        show -Real.sqrt 2 * Real.exp (Real.pi / 2) * (Real.sqrt 2 / 2) =
          -(Real.sqrt 2 * Real.sqrt 2) / 2 * Real.exp (Real.pi / 2) by ring, hsq]; ring
    linarith [Real.one_lt_exp_iff.mpr (half_pos Real.pi_pos)]
  have hpi_val : f Real.pi = 0 := by rw [hf_eq, Real.sin_pi, mul_zero]
  obtain ⟨s₁, hs₁_mem, hs₁_val⟩ := intermediate_value_Icc
    (by linarith [Real.pi_pos] : 3 * Real.pi / 4 ≤ Real.pi)
    (Continuous.continuousOn (by fun_prop)) ⟨h3pi4.le, by linarith⟩
  refine ⟨s₁, 5 * Real.pi / 4, by linarith [hs₁_mem.2, Real.pi_pos],
    ⟨by rw [hs₁_val]; norm_num, fun t ht ↦ ?_⟩, ⟨by rw [hs2_val]; norm_num, hs2_tail⟩⟩
  by_cases ht_pi : t ≤ Real.pi
  · have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs₁_mem.1, Real.pi_pos]) ht_pi
    have hnonpos : f t ≤ 0 := by
      rw [hf_eq]; exact mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [Real.exp_pos (5 * Real.pi / 4 - t), Real.sqrt_nonneg 2]) hsin_nn
    have hge_m1 : -1 ≤ f t := by
      rw [hf_eq]
      have hsin_le : Real.sin t ≤ Real.sin s₁ := by
        rw [← Real.sin_pi_sub t, ← Real.sin_pi_sub s₁]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [hs₁_mem.1]) (by linarith)
      have hprod : Real.sqrt 2 * Real.exp (5 * Real.pi / 4 - t) * Real.sin t ≤
          Real.sqrt 2 * Real.exp (5 * Real.pi / 4 - s₁) * Real.sin s₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
          hsin_le hsin_nn (by positivity)
      have hs₁_eq := hs₁_val; rw [hf_eq] at hs₁_eq; linarith
    exact abs_le.mpr ⟨hge_m1, by linarith⟩
  · push Not at ht_pi
    by_cases ht_s2 : t ≤ 5 * Real.pi / 4
    · have hsin_np : Real.sin t ≤ 0 := by
        have hnn : 0 ≤ Real.sin (t - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        rw [show Real.sin t = -Real.sin (t - Real.pi) by rw [Real.sin_sub_pi, neg_neg]]; linarith
      have hnonneg : 0 ≤ f t := by
        rw [hf_eq]; exact mul_nonneg_of_nonpos_of_nonpos
          (by nlinarith [Real.exp_pos (5 * Real.pi / 4 - t), Real.sqrt_nonneg 2]) hsin_np
      have hmonotone : MonotoneOn f (Icc Real.pi (5 * Real.pi / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Continuous.continuousOn (by fun_prop))
          (fun s _ ↦ (hf_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
        have hs' := interior_subset hs
        rw [(hf_deriv s).deriv]
        have hsc : Real.cos s ≤ Real.sin s := by
          have hsin_nn : 0 ≤ Real.sin (s - Real.pi / 4) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs'.1, Real.pi_pos])
              (by linarith [hs'.2])
          rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hsin_nn
          nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hsc)
      have hle1 : f t ≤ 1 := by
        rw [← hs2_val]; exact hmonotone ⟨ht_pi.le, ht_s2⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ht_s2
      exact abs_le.mpr ⟨by linarith, hle1⟩
    · exact hs2_tail t (by linarith)

/-- **Proposition 9 (finite-horizon uniqueness, `L1.tex:898–900`)**: for `0 < α`, `β ≠ 0`, and
`0 < T`, any two finite-horizon optimal controls for `(spiralMat2 α β, colVec2 0 1)` agree
a.e. on `[0, T]`. -/
theorem ae_eq_of_isOptimalFinite_spiral {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ (Fin 2))
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu₁ : IsOptimalFinite (spiralMat2 α β) (colVec2 0 1) T x₀ u₁)
    (hu₂ : IsOptimalFinite (spiralMat2 α β) (colVec2 0 1) T x₀ u₂) :
    u₁ =ᵐ[volume.restrict (Icc 0 T)] u₂ :=
  ae_eq_of_isOptimalFinite_of_isSpectrallyHyperbolic
    ((isControllable_spiralMat2_iff α β 0 1).mpr ⟨hβ, by norm_num⟩)
    ((isSpectrallyHyperbolic_spiralMat2_iff α β).mpr hα.ne')
    hT hu₁.1 hu₁.2.1 hu₂.1 hu₂.2.1
    (fun _ hv hxv ↦ hu₁.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv)
    (fun _ hv hxv ↦ hu₂.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv)

/-- **Proposition 9 (switching structure, `L1.tex:898–913`)**: for `α : ℝ`, `β ≠ 0`, and `0 < T`
(in particular for `0 < α`), every finite-horizon optimal control `u` for
`(spiralMat2 α β, colVec2 0 1)` is either a.e. zero on `[0, T]`, governed a.e. on `[0, T]` by a
damped sinusoidal normal switching function `f(t) = r₀ e^{-α t} sin(θ₀ - β t)` (`r₀ > 0`,
`θ₀ ∈ [0, 2π)`) with `u(t) = sign(f(t))` when `|f(t)| > 1` and `u(t) = 0` when `|f(t)| < 1`, or a
boundary bang-bang abnormal extremal with `u(t) = sign(f(t))` whenever `f(t) ≠ 0`. -/
theorem spiralSwitching_control_finiteOptimal {α β : ℝ} (hβ : β ≠ 0)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsOptimalFinite (spiralMat2 α β) (colVec2 0 1) T x₀ u) :
    (u =ᵐ[volume.restrict (Icc 0 T)] 0) ∨
    (∃ r₀ θ₀ : ℝ, 0 < r₀ ∧ θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        let f : ℝ := r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
        (1 < f → u t = EuclideanSpace.single 0 1) ∧
        (f < -1 → u t = EuclideanSpace.single 0 (-1)) ∧ (|f| < 1 → u t = 0)) ∨
    (∃ r₀ θ₀ : ℝ, 0 < r₀ ∧ θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        let f : ℝ := r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)
        (0 < f → u t = EuclideanSpace.single 0 1) ∧
        (f < 0 → u t = EuclideanSpace.single 0 (-1))) := by
  have hctrl : Matrix.IsControllable (spiralMat2 α β) (colVec2 0 1) :=
    (isControllable_spiralMat2_iff α β 0 1).mpr ⟨hβ, by norm_num⟩
  rcases exists_extremal_of_optimalFinite hctrl hT hu.1 hu.2.1
    (fun v hv hxv ↦ hu.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv) with hnorm | habn
  · obtain ⟨_, _, p₀, hp₀_max⟩ := hnorm
    by_cases hp₀ : p₀ = 0
    · left
      filter_upwards [hp₀_max,
        ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.1.2 t ht] with t ht_max hut
      have hlt1 : ‖matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)‖ < 1 := by
        simp [hp₀, adjointTrajectory_def]
      exact ((normalHamiltonian_max_iff (spiralMat2 α β) (colVec2 0 1) _ _ hut).mp ht_max).2.1 hlt1
    · right; left
      obtain ⟨r₀, θ₀, hr₀, hθ₀, hf_eq⟩ := exists_polar_switchingFun_spiralMat2 α β hp₀
      refine ⟨r₀, θ₀, hr₀, hθ₀, ?_⟩
      filter_upwards [hp₀_max,
        ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.1.2 t ht] with t ht_max hut
      obtain ⟨hgt, hlt, _⟩ :=
        (normalHamiltonian_max_iff (spiralMat2 α β) (colVec2 0 1) _ _ hut).mp ht_max
      have hnorm_eq : ‖matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t)‖ =
          |r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs, hf_eq]
      rw [hnorm_eq] at hgt hlt
      refine ⟨fun hf1 ↦ ?_, fun hf1 ↦ ?_, fun hf1 ↦ hlt hf1⟩
      · have habs : 1 < |r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)| :=
          hf1.trans_le (le_abs_self _)
        have hsmul := hgt habs; ext j; fin_cases j
        rw [hsmul, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, hf_eq,
          abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]; simp
      · have habs : 1 < |r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t)| := by
          rw [abs_of_neg (by linarith)]; linarith
        have hsmul := hgt habs
        have hne : r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t) ≠ 0 := by linarith
        ext j; fin_cases j
        rw [hsmul, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, hf_eq,
          abs_of_neg (by linarith), inv_neg, neg_mul, inv_mul_cancel₀ hne]; simp
  · obtain ⟨_, _, p₀, hp₀, hp₀_max⟩ := habn
    obtain ⟨r₀, θ₀, hr₀, hθ₀, hf_eq⟩ := exists_polar_switchingFun_spiralMat2 α β hp₀
    right; right
    refine ⟨r₀, θ₀, hr₀, hθ₀, ?_⟩
    filter_upwards [hp₀_max,
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.1.2 t ht] with t ht_max hut
    have hmax := (abnormalHamiltonian_max_iff (spiralMat2 α β) (colVec2 0 1) _ _ hut).mp ht_max
    have hne (hf : r₀ * Real.exp (-α * t) * Real.sin (θ₀ - β * t) ≠ 0) :
        matCLM (colVec2 0 1)ᵀ (adjointTrajectory (spiralMat2 α β) p₀ t) ≠ 0 :=
      fun h0 ↦ hf (by rw [← hf_eq t, h0]; rfl)
    refine ⟨fun hf_pos ↦ ?_, fun hf_neg ↦ ?_⟩
    · have hsmul := hmax (hne hf_pos.ne'); ext j; fin_cases j
      rw [hsmul, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Fin.zero_eta, hf_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs,
        abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']; simp
    · have hsmul := hmax (hne hf_neg.ne); ext j; fin_cases j
      rw [hsmul, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Fin.zero_eta, hf_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs,
        abs_of_neg hf_neg, inv_neg, neg_mul, inv_mul_cancel₀ hf_neg.ne]; simp

end ThirdHyperbolicCase

end Papers.arxiv_2404_07913
