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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_07913.HyperbolicNormalForms2D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First Two-Dimensional Hyperbolic Case ($A = \mathrm{diag}(\lambda_1, \lambda_2)$)

Formalization of the first two-dimensional hyperbolic case
($A = \mathrm{diag}(\lambda_1, \lambda_2)$, $B = (1, 1)^{\mathsf{T}}$, $\lambda_1, \lambda_2 > 0$)
from Section 4.2 (`\subsubsection{First Hyperbolic case}`, lines 678–792) of Andrei Agrachev and
Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07913».isControllable_diagMat2_iff`,
  `Papers.«arxiv-2404.07913».not_isControllable_diagMat2_eq`,
  `Papers.«arxiv-2404.07913».diagReduceMat`:
  Kalman controllability characterization (`b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ lam₁ ≠ lam₂`) and commuting diagonal
  reduction (`L1.tex:683–686`).
- `Papers.«arxiv-2404.07913».exp_smul_diagMat2`,
  `Papers.«arxiv-2404.07913».switchingFun_diagMat2`,
  `Papers.«arxiv-2404.07913».exists_twoBranchSwitch_ae_of_isOptimalFinite_diag`,
  `Papers.«arxiv-2404.07913».ae_eq_of_isOptimalFinite_diag`:
  Proposition 7 (`L1.tex:703–737`), switching structure and uniqueness of optimal controls.
- `Papers.«arxiv-2404.07913».diagBoundaryPlus`, `Papers.«arxiv-2404.07913».diagBoundaryMinus`,
  `Papers.«arxiv-2404.07913».diagSwitch0Plus1`, `Papers.«arxiv-2404.07913».diagSwitch0Minus1`,
  `Papers.«arxiv-2404.07913».diagSwitchPlus10`, `Papers.«arxiv-2404.07913».diagSwitchMinus10`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_diag_iff`,
  `Papers.«arxiv-2404.07913».isOpen_attainableSetInf_diag`:
  Theorem 7 (`L1.tex:739–753`), exact characterization of the global attainable region and
  trajectory verification along all four switching curves.

## Source correspondence

Formalizes Section 4.2.1 (`L1.tex:678–792`) of `L1.tex`.

## Formalization notes

Notes the omitted $\lambda_1 \ne \lambda_2$ condition in `L1.tex:683`
(`not_isControllable_diagMat2_eq`) and the `-1 -> +1` versus `-1 -> 0` label typo in `L1.tex:749`
(`diagSwitchMinus10_ne_diagSwitch0Plus1`).
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_07913

/-! ### Controllability, Basis Reduction, and Proposition 7 (`L1.tex:678–737`) -/

section FirstHyperbolicCase

/-- Kalman controllability for `diagMat2 lam₁ lam₂` with `colVec2 b₁ b₂`: requires `b₁ ≠ 0`,
`b₂ ≠ 0`, AND `lam₁ ≠ lam₂` (correcting the omission of `lam₁ ≠ lam₂` in `L1.tex:683`). -/
theorem isControllable_diagMat2_iff (lam₁ lam₂ b₁ b₂ : ℝ) :
    Matrix.IsControllable (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂) ↔
      b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ lam₁ ≠ lam₂ := by
  rw [isControllable_fin_two_col_iff]
  have hdet : colVec2 b₁ b₂ 0 0 * (diagMat2 lam₁ lam₂ *ᵥ fun i ↦ colVec2 b₁ b₂ i 0) 1 -
      colVec2 b₁ b₂ 1 0 * (diagMat2 lam₁ lam₂ *ᵥ fun i ↦ colVec2 b₁ b₂ i 0) 0 =
      b₁ * b₂ * (lam₂ - lam₁) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hdet, mul_ne_zero_iff, mul_ne_zero_iff, sub_ne_zero]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3.symm⟩⟩

/-- Counterexample witnessing `L1.tex:683`'s omitted condition `lam₁ ≠ lam₂`: when `lam₁ = lam₂`,
`(diagMat2 lam lam, colVec2 b₁ b₂)` is never controllable. -/
theorem not_isControllable_diagMat2_eq (lam b₁ b₂ : ℝ) :
    ¬ Matrix.IsControllable (diagMat2 lam lam) (colVec2 b₁ b₂) := by
  rw [isControllable_diagMat2_iff]; rintro ⟨_, _, hne⟩; exact hne rfl

/-- Commuting change-of-basis matrix `P = diag(b₁⁻¹, b₂⁻¹)` (`L1.tex:683–685`). -/
@[expose] noncomputable def diagReduceMat (b₁ b₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagMat2 b₁⁻¹ b₂⁻¹

/-- Definitional unfolding of `diagReduceMat`. -/
theorem diagReduceMat_def (b₁ b₂ : ℝ) :
    diagReduceMat b₁ b₂ = diagMat2 b₁⁻¹ b₂⁻¹ :=
  rfl

/-- Invertibility of `diagReduceMat b₁ b₂` when `b₁ ≠ 0` and `b₂ ≠ 0`. -/
theorem diagReduceMat_det_ne_zero {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (diagReduceMat b₁ b₂).det ≠ 0 := by
  rw [diagReduceMat_def, Matrix.det_fin_two]; simp [hb₁, hb₂]

/-- `diagReduceMat b₁ b₂` commutes with `diagMat2 lam₁ lam₂` and maps `colVec2 b₁ b₂` to
`colVec2 1 1` (`L1.tex:683–686`). -/
theorem diagReduceMat_conj_eq (lam₁ lam₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    diagReduceMat b₁ b₂ * diagMat2 lam₁ lam₂ * (diagReduceMat b₁ b₂)⁻¹ = diagMat2 lam₁ lam₂ ∧
      diagReduceMat b₁ b₂ * colVec2 b₁ b₂ = colVec2 1 1 := by
  refine ⟨mul_inv_eq_of_commute (diagReduceMat_det_ne_zero hb₁ hb₂) ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagReduceMat_def, Matrix.mul_apply, mul_comm]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagReduceMat_def, Matrix.mul_apply, Fin.sum_univ_two, hb₁, hb₂]

/-- Transport of `attainableSetInf` and `optCostInf` under `diagReduceMat b₁ b₂`. -/
theorem attainableSetInf_optCostInf_diag_reduce (lam₁ lam₂ : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (matCLM (diagReduceMat b₁ b₂) x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1) ↔
      x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂)) ∧
    optCostInf (diagMat2 lam₁ lam₂) (colVec2 1 1) (matCLM (diagReduceMat b₁ b₂) x₀) =
      optCostInf (diagMat2 lam₁ lam₂) (colVec2 b₁ b₂) x₀ := by
  obtain ⟨hA, hB⟩ := diagReduceMat_conj_eq lam₁ lam₂ hb₁ hb₂
  have hdet := diagReduceMat_det_ne_zero hb₁ hb₂
  refine ⟨?_, ?_⟩
  · simpa only [hA, hB] using mem_attainableSetInf_conj_iff
      (A := diagMat2 lam₁ lam₂) (B := colVec2 b₁ b₂) hdet x₀
  · simpa only [hA, hB] using optCostInf_conj
      (A := diagMat2 lam₁ lam₂) (B := colVec2 b₁ b₂) hdet x₀

/-- Matrix exponential of `t • diagMat2 lam₁ lam₂`. -/
theorem exp_smul_diagMat2 (lam₁ lam₂ t : ℝ) :
    NormedSpace.exp (t • diagMat2 lam₁ lam₂) =
      diagMat2 (Real.exp (t * lam₁)) (Real.exp (t * lam₂)) := by
  refine exp_smul_eq_of_hasDerivAt
    (M := fun s ↦ diagMat2 (Real.exp (s * lam₁)) (Real.exp (s * lam₂)))
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) ?_ t
  intro s
  have hexp1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r * lam₁)) (lam₁ * Real.exp (s * lam₁)) s := by
    convert (Real.hasDerivAt_exp (s * lam₁)).comp s ((hasDerivAt_id s).mul_const lam₁) using 1
    · ext r; simp
    · ring
  have hexp2 : HasDerivAt (fun r : ℝ ↦ Real.exp (r * lam₂)) (lam₂ * Real.exp (s * lam₂)) s := by
    convert (Real.hasDerivAt_exp (s * lam₂)).comp s ((hasDerivAt_id s).mul_const lam₂) using 1
    · ext r; simp
    · ring
  have hM_eq : (fun s ↦ diagMat2 (Real.exp (s * lam₁)) (Real.exp (s * lam₂))) =
      fun s ↦ Real.exp (s * lam₁) • diagMat2 1 0 + Real.exp (s * lam₂) • diagMat2 0 1 := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp
  rw [hM_eq]
  refine ((hexp1.smul_const (diagMat2 1 0)).add (hexp2.smul_const (diagMat2 0 1))).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Switching function `f(t) = p(t) · B = p₁⁰ e^{-λ₁ t} + p₂⁰ e^{-λ₂ t}` (`L1.tex:735`). -/
theorem switchingFun_diagMat2 (lam₁ lam₂ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (matCLM (colVec2 1 1)ᵀ (adjointTrajectory (diagMat2 lam₁ lam₂) p₀ t)).ofLp 0 =
      p₀.ofLp 0 * Real.exp (-lam₁ * t) + p₀.ofLp 1 * Real.exp (-lam₂ * t) := by
  have hT : (diagMat2 lam₁ lam₂)ᵀ = diagMat2 lam₁ lam₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [adjointTrajectory_def, hT, exp_smul_diagMat2]
  simp [matCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, mul_comm]

/-- **Proposition 7 (`L1.tex:703–737`, finite-horizon switching structure)**: for `0 < lam₁, lam₂`
with `lam₁ ≠ lam₂` and `0 < T`, every finite-horizon optimal control agrees a.e. on `[0, T]` with
one of the three finite-switch bang-off-bang forms `IsTwoBranchSwitchControl`. -/
theorem exists_twoBranchSwitch_ae_of_isOptimalFinite_diag {lam₁ lam₂ : ℝ}
    (h1 : 0 < lam₁) (h2 : 0 < lam₂) (hne : lam₁ ≠ lam₂) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsOptimalFinite (diagMat2 lam₁ lam₂) (colVec2 1 1) T x₀ u) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      u =ᵐ[volume.restrict (Icc 0 T)] v ∧
      ∀ t : ℝ, T < t → v t = 0 := by
  have hctrl : Matrix.IsControllable (diagMat2 lam₁ lam₂) (colVec2 1 1) :=
    (isControllable_diagMat2_iff lam₁ lam₂ 1 1).mpr ⟨one_ne_zero, one_ne_zero, hne⟩
  refine exists_twoBranchSwitch_of_isOptimalFinite_fun hctrl hT hu fun p₀ hp₀ ↦ ?_
  let a := p₀.ofLp 0
  let b := p₀.ofLp 1
  let f : ℝ → ℝ := fun t ↦ a * Real.exp (-lam₁ * t) + b * Real.exp (-lam₂ * t)
  let f' : ℝ → ℝ := fun t ↦ -a * lam₁ * Real.exp (-lam₁ * t) - b * lam₂ * Real.exp (-lam₂ * t)
  have hf_deriv (t : ℝ) : HasDerivAt f (f' t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ a * Real.exp (-lam₁ * s))
        (-a * lam₁ * Real.exp (-lam₁ * t)) t := by
      convert ((Real.hasDerivAt_exp (-lam₁ * t)).comp t
        ((hasDerivAt_id t).const_mul (-lam₁))).const_mul a using 1
      · ext s; simp
      · ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ b * Real.exp (-lam₂ * s))
        (-b * lam₂ * Real.exp (-lam₂ * t)) t := by
      convert ((Real.hasDerivAt_exp (-lam₂ * t)).comp t
        ((hasDerivAt_id t).const_mul (-lam₂))).const_mul b using 1
      · ext s; simp
      · ring
    convert hd1.add hd2 using 1; dsimp only [f']; ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ a * Real.exp (-lam₁ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h1))).const_mul a
    have ht2 : Tendsto (fun t : ℝ ↦ b * Real.exp (-lam₂ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h2))).const_mul b
    simpa only [add_zero] using ht1.add ht2
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hp₀; ext i; fin_cases i
    · exact hboth.1
    · exact hboth.2
  refine ⟨f, f', fun t ↦ switchingFun_diagMat2 lam₁ lam₂ p₀ t, hf_deriv, hlim, ?_, ?_⟩
  · intro s t hs ht
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := hab_ne.resolve_left (not_not.mpr ha0)
      exfalso; dsimp only [f'] at hs; rw [ha0] at hs
      ring_nf at hs
      exact mul_ne_zero (mul_ne_zero hb0 h2.ne') (Real.exp_ne_zero _) (by linarith)
    · by_cases hb0 : b = 0
      · exfalso; dsimp only [f'] at hs; rw [hb0] at hs
        ring_nf at hs
        exact mul_ne_zero (mul_ne_zero ha0 h1.ne') (Real.exp_ne_zero _) (by linarith)
      · have hratio (r : ℝ) (hr : f' r = 0) :
            Real.exp ((lam₁ - lam₂) * r) = -(a * lam₁) / (b * lam₂) := by
          dsimp only [f'] at hr
          have hexp_eq : Real.exp ((lam₁ - lam₂) * r) =
              Real.exp (-lam₂ * r) / Real.exp (-lam₁ * r) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [hexp_eq]; field_simp [hb0, h2.ne', Real.exp_ne_zero (-lam₁ * r)]
          ring_nf at hr ⊢; linarith
        exact mul_left_cancel₀ (sub_ne_zero.mpr hne)
          (Real.exp_injective (by rw [hratio s hs, hratio t ht]))
  · intro s t hs ht
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := hab_ne.resolve_left (not_not.mpr ha0)
      exfalso; dsimp only [f] at hs; rw [ha0, zero_mul, zero_add] at hs
      exact mul_ne_zero hb0 (Real.exp_ne_zero _) hs
    · by_cases hb0 : b = 0
      · exfalso; dsimp only [f] at hs; rw [hb0, zero_mul, add_zero] at hs
        exact mul_ne_zero ha0 (Real.exp_ne_zero _) hs
      · have hratio (r : ℝ) (hr : f r = 0) :
            Real.exp ((lam₁ - lam₂) * r) = -a / b := by
          dsimp only [f] at hr
          have hexp_eq : Real.exp ((lam₁ - lam₂) * r) =
              Real.exp (-lam₂ * r) / Real.exp (-lam₁ * r) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [hexp_eq]; field_simp [hb0, Real.exp_ne_zero (-lam₁ * r)]
          ring_nf at hr ⊢; linarith
        exact mul_left_cancel₀ (sub_ne_zero.mpr hne)
          (Real.exp_injective (by rw [hratio s hs, hratio t ht]))

/-- **Proposition 7 (`L1.tex:703–733`, uniqueness)**: any two finite-horizon optimal controls for
`(diagMat2 lam₁ lam₂, colVec2 1 1)` (`lam₁, lam₂ > 0`, `lam₁ ≠ lam₂`) agree a.e. on `[0, T]`. -/
theorem ae_eq_of_isOptimalFinite_diag {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    (hne : lam₁ ≠ lam₂) {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {u w : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsOptimalFinite (diagMat2 lam₁ lam₂) (colVec2 1 1) T x₀ u)
    (hw : IsOptimalFinite (diagMat2 lam₁ lam₂) (colVec2 1 1) T x₀ w) :
    u =ᵐ[volume.restrict (Icc 0 T)] w :=
  ae_eq_of_isOptimalFinite_of_isSpectrallyHyperbolic
    ((isControllable_diagMat2_iff lam₁ lam₂ 1 1).mpr ⟨one_ne_zero, one_ne_zero, hne⟩)
    ((isSpectrallyHyperbolic_diagMat2_iff lam₁ lam₂).mpr ⟨h1.ne', h2.ne'⟩)
    hT hu.1 hu.2.1 hw.1 hw.2.1
    (fun _ hv hxv ↦ hu.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv)
    (fun _ hv hxv ↦ hw.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv)

/-! ### Theorem 7: Global Attainable Set and Switching Curves (`L1.tex:739–792`) -/

/-- Boundary curve `𝒞₊` of Theorem 7 (`L1.tex:743`). -/
@[expose] noncomputable def diagBoundaryPlus (lam₁ lam₂ x₁ : ℝ) : ℝ :=
  (2 * ((lam₁ * x₁ + 1) / 2) ^ (lam₂ / lam₁) - 1) / lam₂

/-- Boundary curve `𝒞₋` of Theorem 7 (`L1.tex:743`). -/
@[expose] noncomputable def diagBoundaryMinus (lam₁ lam₂ x₁ : ℝ) : ℝ :=
  (1 - 2 * ((1 - lam₁ * x₁) / 2) ^ (lam₂ / lam₁)) / lam₂

/-- Switching curve `𝒞_{0,+1}` of Theorem 7 (`L1.tex:747`). -/
@[expose] noncomputable def diagSwitch0Plus1 (lam₁ lam₂ x₁ : ℝ) : ℝ :=
  ((lam₁ * x₁ + 1) ^ (lam₂ / lam₁) - 1) / lam₂

/-- Switching curve `𝒞_{0,-1}` of Theorem 7 (`L1.tex:747`). -/
@[expose] noncomputable def diagSwitch0Minus1 (lam₁ lam₂ x₁ : ℝ) : ℝ :=
  (-(1 - lam₁ * x₁) ^ (lam₂ / lam₁) + 1) / lam₂

/-- Switching curve `𝒞_{+1,0}` of Theorem 7 (`L1.tex:751`). -/
@[expose] noncomputable def diagSwitchPlus10 (lam₁ lam₂ x₁ : ℝ) : ℝ :=
  (lam₁ * x₁) ^ (lam₂ / lam₁) / lam₂

/-- Switching curve `𝒞_{-1,0}` of Theorem 7 (`L1.tex:751`). -/
@[expose] noncomputable def diagSwitchMinus10 (lam₁ lam₂ x₁ : ℝ) : ℝ :=
  -((-lam₁ * x₁) ^ (lam₂ / lam₁)) / lam₂

private theorem diag_exp_neg_mul_integral {lam₁ lam₂ T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsAdmissibleControl T u) :
    (∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) * colVec2 1 1)
        (u τ)).ofLp 0 =
      (∫ τ in (0 : ℝ)..T, Real.exp (-lam₁ * τ) * (u τ).ofLp 0) ∧
    (∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) * colVec2 1 1)
        (u τ)).ofLp 1 =
      (∫ τ in (0 : ℝ)..T, Real.exp (-lam₂ * τ) * (u τ).ofLp 0) ∧
    IntervalIntegrable (fun τ ↦ Real.exp (-lam₁ * τ) * (u τ).ofLp 0) volume 0 T ∧
    IntervalIntegrable (fun τ ↦ Real.exp (-lam₂ * τ) * (u τ).ofLp 0) volume 0 T := by
  have hint := intervalIntegrable_exp_mul_control
    (A := diagMat2 lam₁ lam₂) (B := colVec2 1 1) hT hu
  let pr (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hpt (i : Fin 2) (τ : ℝ) :
      pr i (matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) * colVec2 1 1) (u τ)) =
        Real.exp (-(if i = 0 then lam₁ else lam₂) * τ) * (u τ).ofLp 0 := by
    change (matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) * colVec2 1 1) (u τ)).ofLp i = _
    rw [exp_smul_diagMat2]
    fin_cases i <;>
      simp [matCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  have hint_i (i : Fin 2) :
      IntervalIntegrable
        (fun τ ↦ Real.exp (-(if i = 0 then lam₁ else lam₂) * τ) * (u τ).ofLp 0) volume 0 T := by
    have hpr : IntervalIntegrable
        (fun τ ↦ pr i (matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) * colVec2 1 1) (u τ)))
        volume 0 T :=
      ⟨(pr i).integrable_comp hint.1, (pr i).integrable_comp hint.2⟩
    exact hpr.congr fun τ _ ↦ hpt i τ
  refine ⟨?_, ?_, hint_i 0, hint_i 1⟩
  · change pr 0 (∫ τ in (0 : ℝ)..T, _) = _
    rw [← (pr 0).intervalIntegral_comp_comm hint]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simpa using hpt 0 τ
  · change pr 1 (∫ τ in (0 : ℝ)..T, _) = _
    rw [← (pr 1).intervalIntegral_comp_comm hint]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simpa using hpt 1 τ

private theorem rpow_exp_neg_mul {lam₁ lam₂ t : ℝ} (h1 : lam₁ ≠ 0) :
    (Real.exp (-lam₁ * t)) ^ (lam₂ / lam₁) = Real.exp (-lam₂ * t) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1; field_simp [h1]

private theorem diag_switch_step_integral {lam T t₁ s₁ s₂ : ℝ} (hlam : lam ≠ 0)
    (ht1 : 0 ≤ t₁) (ht1T : t₁ ≤ T) :
    (∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (if τ ≤ t₁ then s₁ else s₂)) =
      (s₁ * (1 - Real.exp (-lam * t₁)) +
        s₂ * (Real.exp (-lam * t₁) - Real.exp (-lam * T))) / lam := by
  let f : ℝ → ℝ := fun τ ↦ Real.exp (-lam * τ) * (if τ ≤ t₁ then s₁ else s₂)
  have hf1 : IntervalIntegrable f volume 0 t₁ := by
    have hcont1 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * τ) * s₁) volume 0 t₁ :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t₁).mul_const s₁
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht1] at hcont1 ⊢
    exact hcont1.congr_fun (fun τ hτ ↦ by simp [f, hτ.2]) measurableSet_Ioc
  have hf2 : IntervalIntegrable f volume t₁ T := by
    have hcont : IntervalIntegrable (fun τ ↦ Real.exp (-lam * τ) * s₂) volume t₁ T :=
      (Continuous.intervalIntegrable (by fun_prop) t₁ T).mul_const s₂
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht1T] at hcont ⊢
    exact hcont.congr_fun (fun τ hτ ↦ by simp [f, not_le.mpr hτ.1]) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
  have hleft : (∫ τ in (0 : ℝ)..t₁, f τ) = s₁ * ((1 - Real.exp (-lam * t₁)) / lam) := by
    have heq : (∫ τ in (0 : ℝ)..t₁, f τ) = ∫ τ in (0 : ℝ)..t₁, Real.exp (-lam * τ) * s₁ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht1] at hτ; simp [f, hτ.2]
    rw [heq, intervalIntegral.integral_mul_const, mul_comm _ s₁,
      integral_exp_neg_mul lam 0 t₁ hlam]
    simp
  have hright :
      (∫ τ in t₁..T, f τ) = s₂ * ((Real.exp (-lam * t₁) - Real.exp (-lam * T)) / lam) := by
    simp only [intervalIntegral.integral_of_le ht1T]
    have heq : (∫ τ in Ioc t₁ T, f τ) = ∫ τ in Ioc t₁ T, Real.exp (-lam * τ) * s₂ :=
      setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by simp [f, not_le.mpr hτ.1]
    rw [heq, ← intervalIntegral.integral_of_le ht1T, intervalIntegral.integral_mul_const,
      mul_comm _ s₂, integral_exp_neg_mul lam t₁ T hlam]
  rw [hleft, hright]; ring

private theorem mem_attainableSetInf_diag_lower {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1)) :
    |x₀.ofLp 0| < 1 / lam₁ ∧
      ((lam₁ < lam₂ → diagBoundaryPlus lam₁ lam₂ (x₀.ofLp 0) < x₀.ofLp 1) ∧
       (lam₂ < lam₁ → x₀.ofLp 1 < diagBoundaryPlus lam₁ lam₂ (x₀.ofLp 0))) := by
  obtain ⟨T, hT, hxT⟩ := mem_attainableSetInf_iff.mp hx₀
  obtain ⟨u, hu, rfl⟩ := mem_attainableSet_iff_integral.mp hxT
  obtain ⟨hx1, hx2, hint1, _⟩ := diag_exp_neg_mul_integral (lam₁ := lam₁) (lam₂ := lam₂) hT.le hu
  set X₁ := (∫ τ in (0 : ℝ)..T,
    matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) * colVec2 1 1) (u τ)).ofLp 0
  set X₂ := (∫ τ in (0 : ℝ)..T,
    matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) * colVec2 1 1) (u τ)).ofLp 1
  have hw_bdd : ∀ τ ∈ Icc 0 T, |(u τ).ofLp 0| ≤ 1 := fun τ hτ ↦ by
    have := hu.2 τ hτ
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs] at this
  have hX1_abs : |X₁| < 1 / lam₁ := by
    rw [hx1]
    have hle1 : |∫ τ in (0 : ℝ)..T, Real.exp (-lam₁ * τ) * (u τ).ofLp 0| ≤
        ∫ τ in (0 : ℝ)..T, Real.exp (-lam₁ * τ) := by
      calc |∫ τ in (0 : ℝ)..T, Real.exp (-lam₁ * τ) * (u τ).ofLp 0|
          ≤ ∫ τ in (0 : ℝ)..T, |Real.exp (-lam₁ * τ) * (u τ).ofLp 0| :=
            intervalIntegral.abs_integral_le_integral_abs hT.le
        _ ≤ ∫ τ in (0 : ℝ)..T, Real.exp (-lam₁ * τ) := by
            refine intervalIntegral.integral_mono_on hT.le hint1.abs
              (Continuous.intervalIntegrable (by fun_prop) 0 T) fun τ hτ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (hw_bdd τ hτ)
    rw [integral_exp_neg_mul lam₁ 0 T h1.ne', mul_zero, Real.exp_zero] at hle1
    exact hle1.trans_lt (div_lt_div_of_pos_right (by linarith [Real.exp_pos (-lam₁ * T)]) h1)
  have harg_pos : 0 < (lam₁ * X₁ + 1) / 2 := by
    have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hX1_abs).1 h1
    rw [mul_neg, mul_one_div_cancel h1.ne'] at hmul; linarith
  have harg_lt : (lam₁ * X₁ + 1) / 2 < 1 := by
    have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hX1_abs).2 h1
    rw [mul_one_div_cancel h1.ne'] at hmul; linarith
  let t₁ : ℝ := -Real.log ((lam₁ * X₁ + 1) / 2) / lam₁
  have ht1_pos : 0 < t₁ := div_pos (neg_pos.mpr (Real.log_neg harg_pos harg_lt)) h1
  have hexp_t1 : Real.exp (-lam₁ * t₁) = (lam₁ * X₁ + 1) / 2 := by
    have : -lam₁ * t₁ = Real.log ((lam₁ * X₁ + 1) / 2) := by dsimp only [t₁]; field_simp [h1.ne']
    rw [this, Real.exp_log harg_pos]
  have hexp2_t1 : Real.exp (-lam₂ * t₁) = ((lam₁ * X₁ + 1) / 2) ^ (lam₂ / lam₁) := by
    rw [← rpow_exp_neg_mul (lam₁ := lam₁) (lam₂ := lam₂) h1.ne', hexp_t1]
  let M : ℝ := max T t₁ + 1
  have hTM : T ≤ M := (le_max_left T t₁).trans (by linarith)
  have ht1M : t₁ < M := (le_max_right T t₁).trans_lt (by linarith)
  have hM_pos : 0 ≤ M := hT.le.trans hTM
  let u_ext := extendControlByZero T u
  have hu_ext : IsAdmissibleControl M u_ext := hu.extendControlByZero
  obtain ⟨_, _, he1', he2'⟩ := diag_exp_neg_mul_integral (lam₁ := lam₁) (lam₂ := lam₂) hM_pos hu_ext
  have hu_ext_eq (lam : ℝ) :
      (∫ τ in (0 : ℝ)..M, Real.exp (-lam * τ) * (u_ext τ).ofLp 0) =
        ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (u τ).ofLp 0 := by
    have ha := (diag_exp_neg_mul_integral (lam₁ := lam) (lam₂ := lam) hT.le
      (hu_ext.mono_horizon hTM)).2.2.1
    have hb : IntervalIntegrable (fun τ ↦ Real.exp (-lam * τ) * (u_ext τ).ofLp 0) volume T M := by
      have h0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume T M := intervalIntegrable_const
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hTM] at h0 ⊢
      exact h0.congr_fun (fun τ hτ ↦ by simp [u_ext, extendControlByZero_of_gt hτ.1])
        measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
    have h1_eq : (∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (u_ext τ).ofLp 0) =
        ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (u τ).ofLp 0 :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le hT.le] at hτ; simp [u_ext, extendControlByZero_of_le hτ.2]
    have h2_eq : (∫ τ in T..M, Real.exp (-lam * τ) * (u_ext τ).ofLp 0) = 0 := by
      rw [intervalIntegral.integral_of_le hTM]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
        simp [u_ext, extendControlByZero_of_gt hτ.1]
    rw [h1_eq, h2_eq, add_zero]
  have hX1_ext : X₁ = ∫ τ in (0 : ℝ)..M, Real.exp (-lam₁ * τ) * (u_ext τ).ofLp 0 := by
    rw [hx1, hu_ext_eq lam₁]
  have hX2_ext : X₂ = ∫ τ in (0 : ℝ)..M, Real.exp (-lam₂ * τ) * (u_ext τ).ofLp 0 := by
    rw [hx2, hu_ext_eq lam₂]
  let wStar : ℝ → ℝ := fun τ ↦ if τ ≤ t₁ then -1 else 1
  let vStar : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun τ ↦ if τ ≤ t₁ then EuclideanSpace.single 0 (-1 : ℝ) else EuclideanSpace.single 0 (1 : ℝ)
  have hvStar_eq (τ : ℝ) : (vStar τ).ofLp 0 = wStar τ := by
    dsimp only [vStar, wStar]; split_ifs <;> simp
  have hvStar_adm : IsAdmissibleControl M vStar := by
    have heq : vStar = fun τ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun _ : Fin 1 ↦ if τ ≤ t₁ then (-1 : ℝ) else (1 : ℝ)) := by
      ext τ i; fin_cases i; dsimp only [vStar]; split_ifs <;> simp
    refine ⟨?_, fun τ _ ↦ by dsimp only [vStar]; split_ifs <;> simp⟩
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_aestronglyMeasurable
      (measurable_pi_iff.mpr fun _ ↦
        Measurable.ite (measurableSet_Iic (a := t₁))
          measurable_const measurable_const).aestronglyMeasurable
  obtain ⟨_, _, hint_s1, hint_s2⟩ :=
    diag_exp_neg_mul_integral (lam₁ := lam₁) (lam₂ := lam₂) hM_pos hvStar_adm
  have hwStar_1 :
      (∫ τ in (0 : ℝ)..M, Real.exp (-lam₁ * τ) * wStar τ) = X₁ - Real.exp (-lam₁ * M) / lam₁ := by
    rw [diag_switch_step_integral h1.ne' ht1_pos.le ht1M.le, hexp_t1]
    field_simp [h1.ne']; ring
  have hwStar_2 : (∫ τ in (0 : ℝ)..M, Real.exp (-lam₂ * τ) * wStar τ) =
      diagBoundaryPlus lam₁ lam₂ X₁ - Real.exp (-lam₂ * M) / lam₂ := by
    rw [diag_switch_step_integral h2.ne' ht1_pos.le ht1M.le, hexp2_t1, diagBoundaryPlus]
    field_simp [h2.ne']; ring
  let c : ℝ := Real.exp (-(lam₂ - lam₁) * t₁)
  have hs1' : IntervalIntegrable (fun τ ↦ Real.exp (-lam₁ * τ) * wStar τ) volume 0 M :=
    hint_s1.congr fun τ _ ↦ by simp [hvStar_eq]
  have hs2' : IntervalIntegrable (fun τ ↦ Real.exp (-lam₂ * τ) * wStar τ) volume 0 M :=
    hint_s2.congr fun τ _ ↦ by simp [hvStar_eq]
  have hfun : (fun τ ↦ (Real.exp (-lam₂ * τ) - c * Real.exp (-lam₁ * τ)) *
        ((u_ext τ).ofLp 0 - wStar τ)) =
      fun τ ↦ (Real.exp (-lam₂ * τ) * (u_ext τ).ofLp 0 - Real.exp (-lam₂ * τ) * wStar τ) -
        (c * (Real.exp (-lam₁ * τ) * (u_ext τ).ofLp 0) -
          c * (Real.exp (-lam₁ * τ) * wStar τ)) := by
    ext τ; ring
  have hint_val :
      (∫ τ in (0 : ℝ)..M, (Real.exp (-lam₂ * τ) - c * Real.exp (-lam₁ * τ)) *
        ((u_ext τ).ofLp 0 - wStar τ)) =
      X₂ - diagBoundaryPlus lam₁ lam₂ X₁ -
        (c * Real.exp (-lam₁ * M) / lam₁ - Real.exp (-lam₂ * M) / lam₂) := by
    rw [hfun, intervalIntegral.integral_sub (he2'.sub hs2')
        ((he1'.const_mul c).sub (hs1'.const_mul c)),
      intervalIntegral.integral_sub he2' hs2',
      intervalIntegral.integral_sub (he1'.const_mul c) (hs1'.const_mul c),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← hX2_ext, ← hX1_ext, hwStar_1, hwStar_2]
    ring
  have hu_ext_bdd : ∀ τ ∈ Icc 0 M, |(u_ext τ).ofLp 0| ≤ 1 := fun τ hτ ↦ by
    have := hu_ext.2 τ hτ
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs] at this
  have hkernel (τ : ℝ) :
      Real.exp (-lam₂ * τ) - c * Real.exp (-lam₁ * τ) =
        Real.exp (-lam₁ * τ) *
          (Real.exp (-(lam₂ - lam₁) * τ) - Real.exp (-(lam₂ - lam₁) * t₁)) := by
    dsimp only [c]
    have h_a : Real.exp (-lam₂ * τ) = Real.exp (-lam₁ * τ) * Real.exp (-(lam₂ - lam₁) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_b : Real.exp (-(lam₂ - lam₁) * t₁) * Real.exp (-lam₁ * τ) =
        Real.exp (-lam₁ * τ) * Real.exp (-(lam₂ - lam₁) * t₁) := mul_comm _ _
    rw [mul_sub, h_a, h_b]
  have hrem_pos (hl : lam₁ < lam₂) :
      0 < c * Real.exp (-lam₁ * M) / lam₁ - Real.exp (-lam₂ * M) / lam₂ := by
    have hexp_c : c * Real.exp (-lam₁ * M) =
        Real.exp (-lam₁ * M) * Real.exp (-(lam₂ - lam₁) * t₁) := mul_comm _ _
    have hexp_2 : Real.exp (-lam₂ * M) = Real.exp (-lam₁ * M) * Real.exp (-(lam₂ - lam₁) * M) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlt_exp : Real.exp (-(lam₂ - lam₁) * M) < Real.exp (-(lam₂ - lam₁) * t₁) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ht1M (by linarith))
    have hdiv : Real.exp (-(lam₂ - lam₁) * M) / lam₂ < Real.exp (-(lam₂ - lam₁) * t₁) / lam₁ := by
      calc Real.exp (-(lam₂ - lam₁) * M) / lam₂
          = Real.exp (-(lam₂ - lam₁) * M) * (1 / lam₂) := div_eq_mul_one_div _ _
        _ < Real.exp (-(lam₂ - lam₁) * t₁) * (1 / lam₁) :=
            mul_lt_mul' hlt_exp.le (one_div_lt_one_div_of_lt h1 hl) (one_div_pos.mpr h2).le
              (Real.exp_pos _)
        _ = Real.exp (-(lam₂ - lam₁) * t₁) / lam₁ := (div_eq_mul_one_div _ _).symm
    rw [hexp_c, hexp_2, mul_div_assoc, mul_div_assoc, ← mul_sub]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hdiv)
  have hrem_neg (hl : lam₂ < lam₁) :
      c * Real.exp (-lam₁ * M) / lam₁ - Real.exp (-lam₂ * M) / lam₂ < 0 := by
    have hexp_c : c * Real.exp (-lam₁ * M) =
        Real.exp (-lam₁ * M) * Real.exp (-(lam₂ - lam₁) * t₁) := mul_comm _ _
    have hexp_2 : Real.exp (-lam₂ * M) = Real.exp (-lam₁ * M) * Real.exp (-(lam₂ - lam₁) * M) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlt_exp : Real.exp (-(lam₂ - lam₁) * t₁) < Real.exp (-(lam₂ - lam₁) * M) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht1M (by linarith))
    have hdiv : Real.exp (-(lam₂ - lam₁) * t₁) / lam₁ < Real.exp (-(lam₂ - lam₁) * M) / lam₂ := by
      calc Real.exp (-(lam₂ - lam₁) * t₁) / lam₁
          = Real.exp (-(lam₂ - lam₁) * t₁) * (1 / lam₁) := div_eq_mul_one_div _ _
        _ < Real.exp (-(lam₂ - lam₁) * M) * (1 / lam₂) :=
            mul_lt_mul' hlt_exp.le (one_div_lt_one_div_of_lt h2 hl) (one_div_pos.mpr h1).le
              (Real.exp_pos _)
        _ = Real.exp (-(lam₂ - lam₁) * M) / lam₂ := (div_eq_mul_one_div _ _).symm
    rw [hexp_c, hexp_2, mul_div_assoc, mul_div_assoc, ← mul_sub]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hdiv)
  refine ⟨hX1_abs, fun hl ↦ ?_, fun hl ↦ ?_⟩
  · have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..M,
        (Real.exp (-lam₂ * τ) - c * Real.exp (-lam₁ * τ)) * ((u_ext τ).ofLp 0 - wStar τ) := by
      refine intervalIntegral.integral_nonneg hM_pos fun τ hτ ↦ ?_
      rw [hkernel τ]; obtain ⟨hlo, hhi⟩ := abs_le.mp (hu_ext_bdd τ hτ)
      dsimp only [wStar]; split_ifs with hτt1
      · refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hτt1 (by linarith))))) (by linarith)
      · have ht1τ : t₁ ≤ τ := (not_le.mp hτt1).le
        refine mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (Real.exp_pos _).le (sub_nonpos.mpr (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left ht1τ (by linarith))))) (by linarith)
    linarith [hint_val, hrem_pos hl]
  · have hnonpos : (∫ τ in (0 : ℝ)..M,
        (Real.exp (-lam₂ * τ) - c * Real.exp (-lam₁ * τ)) * ((u_ext τ).ofLp 0 - wStar τ)) ≤ 0 := by
      have hneg_nn : 0 ≤ ∫ τ in (0 : ℝ)..M,
          -((Real.exp (-lam₂ * τ) - c * Real.exp (-lam₁ * τ)) * ((u_ext τ).ofLp 0 - wStar τ)) := by
        refine intervalIntegral.integral_nonneg hM_pos fun τ hτ ↦ ?_
        rw [hkernel τ]; obtain ⟨hlo, hhi⟩ := abs_le.mp (hu_ext_bdd τ hτ)
        dsimp only [wStar]; split_ifs with hτt1
        · have h1' : 0 ≤ Real.exp (-lam₁ * τ) *
              (Real.exp (-(lam₂ - lam₁) * t₁) - Real.exp (-(lam₂ - lam₁) * τ)) :=
            mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτt1 (by linarith))))
          have h2' : 0 ≤ (u_ext τ).ofLp 0 - (-1) := by linarith
          have h3' := mul_nonneg h1' h2'
          linarith
        · have ht1τ : t₁ ≤ τ := (not_le.mp hτt1).le
          have h1' : 0 ≤ Real.exp (-lam₁ * τ) *
              (Real.exp (-(lam₂ - lam₁) * τ) - Real.exp (-(lam₂ - lam₁) * t₁)) :=
            mul_nonneg (Real.exp_pos _).le
              (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht1τ (by linarith))))
          have h2' : 0 ≤ 1 - (u_ext τ).ofLp 0 := by linarith
          have h3' := mul_nonneg h1' h2'
          linarith
      rw [intervalIntegral.integral_neg] at hneg_nn
      linarith
    linarith [hint_val, hrem_neg hl]

/-- **Theorem 7 (`L1.tex:739–744`)**: exact characterization of the global attainable region
`attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1)` for `0 < lam₁, lam₂`, `lam₁ ≠ lam₂`. -/
theorem mem_attainableSetInf_diag_iff {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    (hne : lam₁ ≠ lam₂) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1) ↔
      |x₀.ofLp 0| < 1 / lam₁ ∧
      min (diagBoundaryPlus lam₁ lam₂ (x₀.ofLp 0)) (diagBoundaryMinus lam₁ lam₂ (x₀.ofLp 0)) <
        x₀.ofLp 1 ∧
      x₀.ofLp 1 <
        max (diagBoundaryPlus lam₁ lam₂ (x₀.ofLp 0)) (diagBoundaryMinus lam₁ lam₂ (x₀.ofLp 0)) := by
  have hsymm (z : ℝ) : -diagBoundaryPlus lam₁ lam₂ (-z) = diagBoundaryMinus lam₁ lam₂ z := by
    simp only [diagBoundaryPlus, diagBoundaryMinus]; ring_nf
  constructor
  · intro hx₀
    obtain ⟨habs, h12, h21⟩ := mem_attainableSetInf_diag_lower h1 h2 hx₀
    have hneg_mem : -x₀ ∈ attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1) := by
      obtain ⟨T, hT, hxT⟩ := mem_attainableSetInf_iff.mp hx₀
      exact mem_attainableSetInf_iff.mpr ⟨T, hT, neg_mem_attainableSet hxT⟩
    obtain ⟨_, h12n, h21n⟩ := mem_attainableSetInf_diag_lower h1 h2 hneg_mem
    have hupper1 : lam₁ < lam₂ → x₀.ofLp 1 < diagBoundaryMinus lam₁ lam₂ (x₀.ofLp 0) :=
      fun hl ↦ by have h := h12n hl; simp only [PiLp.neg_apply] at h; rw [← hsymm]; linarith
    have hupper2 : lam₂ < lam₁ → diagBoundaryMinus lam₁ lam₂ (x₀.ofLp 0) < x₀.ofLp 1 :=
      fun hl ↦ by have h := h21n hl; simp only [PiLp.neg_apply] at h; rw [← hsymm]; linarith
    refine ⟨habs, ?_, ?_⟩ <;> rcases lt_or_gt_of_ne hne with hl | hl
    · exact lt_of_le_of_lt (min_le_left _ _) (h12 hl)
    · exact lt_of_le_of_lt (min_le_right _ _) (hupper2 hl)
    · exact lt_of_lt_of_le (hupper1 hl) (le_max_right _ _)
    · exact lt_of_lt_of_le (h21 hl) (le_max_left _ _)
  · rintro ⟨habs, hmin, hmax⟩
    set x₁ := x₀.ofLp 0; set x₂ := x₀.ofLp 1
    set cP := diagBoundaryPlus lam₁ lam₂ x₁
    set cM := diagBoundaryMinus lam₁ lam₂ x₁
    let ε : ℝ := min (x₂ - min cP cM) (max cP cM - x₂) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith [lt_min (sub_pos.mpr hmin) (sub_pos.mpr hmax)]
    have harg1 : 0 < (lam₁ * x₁ + 1) / 2 := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp habs).1 h1
      rw [mul_neg, mul_one_div_cancel h1.ne'] at this; linarith
    have harg1_lt : (lam₁ * x₁ + 1) / 2 < 1 := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp habs).2 h1
      rw [mul_one_div_cancel h1.ne'] at this; linarith
    have harg2 : 0 < (1 - lam₁ * x₁) / 2 := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp habs).2 h1
      rw [mul_one_div_cancel h1.ne'] at this; linarith
    have harg2_lt : (1 - lam₁ * x₁) / 2 < 1 := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp habs).1 h1
      rw [mul_neg, mul_one_div_cancel h1.ne'] at this; linarith
    let s₁ : ℝ → ℝ := fun T ↦ x₁ + Real.exp (-lam₁ * T) / lam₁
    let s₂ : ℝ → ℝ := fun T ↦ x₁ - Real.exp (-lam₁ * T) / lam₁
    have hexp_lim (c : ℝ) (hc : 0 < c) : Tendsto (fun T : ℝ ↦ Real.exp (-c * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    have hs1_lim : Tendsto s₁ atTop (𝓝 x₁) := by
      simpa [s₁] using tendsto_const_nhds.add ((hexp_lim lam₁ h1).div_const lam₁)
    have hs2_lim : Tendsto s₂ atTop (𝓝 x₁) := by
      simpa [s₂] using tendsto_const_nhds.sub ((hexp_lim lam₁ h1).div_const lam₁)
    have hcontP : ContinuousAt (diagBoundaryPlus lam₁ lam₂) x₁ := by
      change ContinuousAt (fun s ↦ (2 * ((lam₁ * s + 1) / 2) ^ (lam₂ / lam₁) - 1) / lam₂) x₁
      fun_prop (disch := positivity)
    have hcontM : ContinuousAt (diagBoundaryMinus lam₁ lam₂) x₁ := by
      change ContinuousAt (fun s ↦ (1 - 2 * ((1 - lam₁ * s) / 2) ^ (lam₂ / lam₁)) / lam₂) x₁
      fun_prop (disch := positivity)
    let t₁_fn : ℝ → ℝ := fun s ↦ -Real.log ((lam₁ * s + 1) / 2) / lam₁
    let t₂_fn : ℝ → ℝ := fun s ↦ -Real.log ((1 - lam₁ * s) / 2) / lam₁
    have hcont_t1 : ContinuousAt t₁_fn x₁ := by
      have hlin : ContinuousAt (fun s ↦ (lam₁ * s + 1) / 2) x₁ :=
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div_const 2
      have hlog : ContinuousAt (fun s ↦ Real.log ((lam₁ * s + 1) / 2)) x₁ :=
        (Real.continuousAt_log harg1.ne').comp (f := fun s ↦ (lam₁ * s + 1) / 2) hlin
      exact hlog.neg.div_const lam₁
    have hcont_t2 : ContinuousAt t₂_fn x₁ := by
      have hlin : ContinuousAt (fun s ↦ (1 - lam₁ * s) / 2) x₁ :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div_const 2
      have hlog : ContinuousAt (fun s ↦ Real.log ((1 - lam₁ * s) / 2)) x₁ :=
        (Real.continuousAt_log harg2.ne').comp (f := fun s ↦ (1 - lam₁ * s) / 2) hlin
      exact hlog.neg.div_const lam₁
    have hev_t1 : ∀ᶠ T in atTop,
        0 < t₁_fn (s₁ T) ∧ t₁_fn (s₁ T) < T ∧ 0 < (lam₁ * s₁ T + 1) / 2 := by
      have h1_ev : ∀ᶠ T in atTop, t₁_fn (s₁ T) < t₁_fn x₁ + 1 :=
        (hcont_t1.tendsto.comp hs1_lim).eventually (gt_mem_nhds (by linarith))
      have h2_ev : ∀ᶠ T in atTop, 0 < (lam₁ * s₁ T + 1) / 2 ∧ (lam₁ * s₁ T + 1) / 2 < 1 :=
        ((tendsto_const_nhds.mul hs1_lim |>.add tendsto_const_nhds).div_const 2).eventually
          (Ioo_mem_nhds harg1 harg1_lt)
      filter_upwards [h1_ev, h2_ev, eventually_ge_atTop (max (t₁_fn x₁ + 1) 1)] with
        T hT1 hT2 hTbig
      exact ⟨div_pos (neg_pos.mpr (Real.log_neg hT2.1 hT2.2)) h1,
        hT1.trans_le ((le_max_left _ _).trans hTbig), hT2.1⟩
    have hev_t2 : ∀ᶠ T in atTop,
        0 < t₂_fn (s₂ T) ∧ t₂_fn (s₂ T) < T ∧ 0 < (1 - lam₁ * s₂ T) / 2 := by
      have h1_ev : ∀ᶠ T in atTop, t₂_fn (s₂ T) < t₂_fn x₁ + 1 :=
        (hcont_t2.tendsto.comp hs2_lim).eventually (gt_mem_nhds (by linarith))
      have h2_ev : ∀ᶠ T in atTop, 0 < (1 - lam₁ * s₂ T) / 2 ∧ (1 - lam₁ * s₂ T) / 2 < 1 :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hs2_lim)).div_const 2).eventually
          (Ioo_mem_nhds harg2 harg2_lt)
      filter_upwards [h1_ev, h2_ev, eventually_ge_atTop (max (t₂_fn x₁ + 1) 1)] with
        T hT1 hT2 hTbig
      exact ⟨div_pos (neg_pos.mpr (Real.log_neg hT2.1 hT2.2)) h1,
        hT1.trans_le ((le_max_left _ _).trans hTbig), hT2.1⟩
    let yP_fn : ℝ → ℝ := fun T ↦ diagBoundaryPlus lam₁ lam₂ (s₁ T) - Real.exp (-lam₂ * T) / lam₂
    let yM_fn : ℝ → ℝ := fun T ↦ diagBoundaryMinus lam₁ lam₂ (s₂ T) + Real.exp (-lam₂ * T) / lam₂
    have hyP_lim : Tendsto yP_fn atTop (𝓝 cP) := by
      simpa [yP_fn, cP] using
        (hcontP.tendsto.comp hs1_lim).sub ((hexp_lim lam₂ h2).div_const lam₂)
    have hyM_lim : Tendsto yM_fn atTop (𝓝 cM) := by
      simpa [yM_fn, cM] using
        (hcontM.tendsto.comp hs2_lim).add ((hexp_lim lam₂ h2).div_const lam₂)
    have hev_yP : ∀ᶠ T in atTop, |yP_fn T - cP| < ε :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hyP_lim ε hε)
    have hev_yM : ∀ᶠ T in atTop, |yM_fn T - cM| < ε :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hyM_lim ε hε)
    obtain ⟨T, hTpos, ht1b, ht2b, hyP_close, hyM_close⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and
        (hev_t1.and (hev_t2.and (hev_yP.and hev_yM)))).exists
    let t₁ := t₁_fn (s₁ T)
    let t₂ := t₂_fn (s₂ T)
    let uP : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun τ ↦ if τ ≤ t₁ then EuclideanSpace.single 0 (-1 : ℝ) else EuclideanSpace.single 0 (1 : ℝ)
    let uM : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun τ ↦ if τ ≤ t₂ then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (-1 : ℝ)
    have huP_adm : IsAdmissibleControl T uP := by
      have heq : uP = fun τ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
          (fun _ : Fin 1 ↦ if τ ≤ t₁ then (-1 : ℝ) else (1 : ℝ)) := by
        ext τ i; fin_cases i; dsimp only [uP]; split_ifs <;> simp
      refine ⟨?_, fun τ _ ↦ by dsimp only [uP]; split_ifs <;> simp⟩
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_aestronglyMeasurable
        (measurable_pi_iff.mpr fun _ ↦
          Measurable.ite (measurableSet_Iic (a := t₁))
            measurable_const measurable_const).aestronglyMeasurable
    have huM_adm : IsAdmissibleControl T uM := by
      have heq : uM = fun τ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
          (fun _ : Fin 1 ↦ if τ ≤ t₂ then (1 : ℝ) else (-1 : ℝ)) := by
        ext τ i; fin_cases i; dsimp only [uM]; split_ifs <;> simp
      refine ⟨?_, fun τ _ ↦ by dsimp only [uM]; split_ifs <;> simp⟩
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_aestronglyMeasurable
        (measurable_pi_iff.mpr fun _ ↦
          Measurable.ite (measurableSet_Iic (a := t₂))
            measurable_const measurable_const).aestronglyMeasurable
    have hexp_t1 : Real.exp (-lam₁ * t₁) = (lam₁ * s₁ T + 1) / 2 := by
      have : -lam₁ * t₁ = Real.log ((lam₁ * s₁ T + 1) / 2) := by
        dsimp only [t₁, t₁_fn]; field_simp [h1.ne']
      rw [this, Real.exp_log ht1b.2.2]
    have hexp_t2 : Real.exp (-lam₁ * t₂) = (1 - lam₁ * s₂ T) / 2 := by
      have : -lam₁ * t₂ = Real.log ((1 - lam₁ * s₂ T) / 2) := by
        dsimp only [t₂, t₂_fn]; field_simp [h1.ne']
      rw [this, Real.exp_log ht2b.2.2]
    have hexp2_t1 : Real.exp (-lam₂ * t₁) = ((lam₁ * s₁ T + 1) / 2) ^ (lam₂ / lam₁) := by
      rw [← rpow_exp_neg_mul (lam₁ := lam₁) (lam₂ := lam₂) h1.ne', hexp_t1]
    have hexp2_t2 : Real.exp (-lam₂ * t₂) = ((1 - lam₁ * s₂ T) / 2) ^ (lam₂ / lam₁) := by
      rw [← rpow_exp_neg_mul (lam₁ := lam₁) (lam₂ := lam₂) h1.ne', hexp_t2]
    let qP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, yP_fn T]
    let qM : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, yM_fn T]
    have hqP_mem : qP ∈ attainableSet (diagMat2 lam₁ lam₂) (colVec2 1 1) T := by
      refine mem_attainableSet_iff_integral.mpr ⟨uP, huP_adm, ?_⟩
      obtain ⟨hI1, hI2, _, _⟩ :=
        diag_exp_neg_mul_integral (lam₁ := lam₁) (lam₂ := lam₂) hTpos.le huP_adm
      ext i; fin_cases i
      · change qP.ofLp 0 =
          (∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) *
            colVec2 1 1) (uP τ)).ofLp 0
        rw [hI1]
        have hu_of (τ : ℝ) : (uP τ).ofLp 0 = if τ ≤ t₁ then -1 else 1 := by
          dsimp only [uP]; split_ifs <;> simp
        simp_rw [hu_of]
        rw [diag_switch_step_integral h1.ne' ht1b.1.le ht1b.2.1.le, hexp_t1]
        simp only [qP, Matrix.cons_val_zero, s₁]; field_simp [h1.ne']; ring
      · change qP.ofLp 1 =
          (∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) *
            colVec2 1 1) (uP τ)).ofLp 1
        rw [hI2]
        have hu_of (τ : ℝ) : (uP τ).ofLp 0 = if τ ≤ t₁ then -1 else 1 := by
          dsimp only [uP]; split_ifs <;> simp
        simp_rw [hu_of]
        rw [diag_switch_step_integral h2.ne' ht1b.1.le ht1b.2.1.le, hexp2_t1]
        simp only [qP, Matrix.cons_val_one, Matrix.cons_val_fin_one, yP_fn, diagBoundaryPlus]
        field_simp [h2.ne']; ring
    have hqM_mem : qM ∈ attainableSet (diagMat2 lam₁ lam₂) (colVec2 1 1) T := by
      refine mem_attainableSet_iff_integral.mpr ⟨uM, huM_adm, ?_⟩
      obtain ⟨hI1, hI2, _, _⟩ :=
        diag_exp_neg_mul_integral (lam₁ := lam₁) (lam₂ := lam₂) hTpos.le huM_adm
      ext i; fin_cases i
      · change qM.ofLp 0 =
          (∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) *
            colVec2 1 1) (uM τ)).ofLp 0
        rw [hI1]
        have hu_of (τ : ℝ) : (uM τ).ofLp 0 = if τ ≤ t₂ then 1 else -1 := by
          dsimp only [uM]; split_ifs <;> simp
        simp_rw [hu_of]
        rw [diag_switch_step_integral h1.ne' ht2b.1.le ht2b.2.1.le, hexp_t2]
        simp only [qM, Matrix.cons_val_zero, s₂]; field_simp [h1.ne']; ring
      · change qM.ofLp 1 =
          (∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) *
            colVec2 1 1) (uM τ)).ofLp 1
        rw [hI2]
        have hu_of (τ : ℝ) : (uM τ).ofLp 0 = if τ ≤ t₂ then 1 else -1 := by
          dsimp only [uM]; split_ifs <;> simp
        simp_rw [hu_of]
        rw [diag_switch_step_integral h2.ne' ht2b.1.le ht2b.2.1.le, hexp2_t2]
        simp only [qM, Matrix.cons_val_one, Matrix.cons_val_fin_one, yM_fn, diagBoundaryMinus]
        field_simp [h2.ne']; ring
    have hx₀_conv : x₀ ∈ attainableSet (diagMat2 lam₁ lam₂) (colVec2 1 1) T := by
      have hne_c : cP ≠ cM := fun heq ↦ by
        simp only [heq, min_self, max_self] at hmin hmax; linarith
      have hyP_b := abs_lt.mp hyP_close
      have hyM_b := abs_lt.mp hyM_close
      rcases lt_or_gt_of_ne hne_c with hPM | hMP
      · rw [min_eq_left hPM.le] at hmin
        rw [max_eq_right hPM.le] at hmax
        have hε_eq : ε = min (x₂ - cP) (cM - x₂) / 2 := by
          dsimp only [ε]; rw [min_eq_left hPM.le, max_eq_right hPM.le]
        have hlo : yP_fn T < x₂ := by linarith [min_le_left (x₂ - cP) (cM - x₂)]
        have hhi : x₂ < yM_fn T := by linarith [min_le_right (x₂ - cP) (cM - x₂)]
        let a := (yM_fn T - x₂) / (yM_fn T - yP_fn T)
        let b := (x₂ - yP_fn T) / (yM_fn T - yP_fn T)
        have hden : 0 < yM_fn T - yP_fn T := by linarith
        have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
        have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
        have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
        have hcomb : a • qP + b • qM = x₀ := by
          have hqP1 : qP.ofLp 1 = yP_fn T := rfl
          have hqM1 : qM.ofLp 1 = yM_fn T := rfl
          ext i; fin_cases i
          · change (a • qP + b • qM).ofLp 0 = x₀.ofLp 0
            simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc a * x₀.ofLp 0 + b * x₀.ofLp 0 = (a + b) * x₀.ofLp 0 := by ring
              _ = x₀.ofLp 0 := by rw [hab, one_mul]
          · change (a • qP + b • qM).ofLp 1 = x₀.ofLp 1
            simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [hqP1, hqM1]; dsimp only [a, b, x₂]; field_simp [hden.ne']; ring
        rw [← hcomb]
        exact (convex_attainableSet (diagMat2 lam₁ lam₂) (colVec2 1 1) hTpos.le)
          hqP_mem hqM_mem ha hb hab
      · rw [min_eq_right hMP.le] at hmin
        rw [max_eq_left hMP.le] at hmax
        have hε_eq : ε = min (x₂ - cM) (cP - x₂) / 2 := by
          dsimp only [ε]; rw [min_eq_right hMP.le, max_eq_left hMP.le]
        have hlo : yM_fn T < x₂ := by linarith [min_le_left (x₂ - cM) (cP - x₂)]
        have hhi : x₂ < yP_fn T := by linarith [min_le_right (x₂ - cM) (cP - x₂)]
        let a := (x₂ - yM_fn T) / (yP_fn T - yM_fn T)
        let b := (yP_fn T - x₂) / (yP_fn T - yM_fn T)
        have hden : 0 < yP_fn T - yM_fn T := by linarith
        have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
        have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
        have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
        have hcomb : a • qP + b • qM = x₀ := by
          have hqP1 : qP.ofLp 1 = yP_fn T := rfl
          have hqM1 : qM.ofLp 1 = yM_fn T := rfl
          ext i; fin_cases i
          · change (a • qP + b • qM).ofLp 0 = x₀.ofLp 0
            simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc a * x₀.ofLp 0 + b * x₀.ofLp 0 = (a + b) * x₀.ofLp 0 := by ring
              _ = x₀.ofLp 0 := by rw [hab, one_mul]
          · change (a • qP + b • qM).ofLp 1 = x₀.ofLp 1
            simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [hqP1, hqM1]; dsimp only [a, b, x₂]; field_simp [hden.ne']; ring
        rw [← hcomb]
        exact (convex_attainableSet (diagMat2 lam₁ lam₂) (colVec2 1 1) hTpos.le)
          hqP_mem hqM_mem ha hb hab
    exact mem_attainableSetInf_iff.mpr ⟨T, hTpos, hx₀_conv⟩

/-- **Theorem 7 (`L1.tex:740`)**: the global attainable set `attainableSetInf` for the first
hyperbolic case is open in `ℝ²`. -/
theorem isOpen_attainableSetInf_diag {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    (hne : lam₁ ≠ lam₂) :
    IsOpen (attainableSetInf (diagMat2 lam₁ lam₂) (colVec2 1 1)) := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  obtain ⟨habs, hmin, hmax⟩ := (mem_attainableSetInf_diag_iff h1 h2 hne x₀).mp hx₀
  have harg1 : 0 < (lam₁ * x₀.ofLp 0 + 1) / 2 := by
    have := mul_lt_mul_of_pos_left (abs_lt.mp habs).1 h1
    rw [mul_neg, mul_one_div_cancel h1.ne'] at this; linarith
  have harg2 : 0 < (1 - lam₁ * x₀.ofLp 0) / 2 := by
    have := mul_lt_mul_of_pos_left (abs_lt.mp habs).2 h1
    rw [mul_one_div_cancel h1.ne'] at this; linarith
  let pr0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0
  let pr1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 1
  have hpr0 : Continuous pr0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hpr1 : Continuous pr1 :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hcontP : ContinuousAt (fun x ↦ diagBoundaryPlus lam₁ lam₂ (x.ofLp 0)) x₀ := by
    have h1' : ContinuousAt (fun z ↦ (2 * ((lam₁ * z + 1) / 2) ^ (lam₂ / lam₁) - 1) / lam₂)
        (pr0 x₀) := by fun_prop (disch := positivity)
    exact h1'.comp hpr0.continuousAt
  have hcontM : ContinuousAt (fun x ↦ diagBoundaryMinus lam₁ lam₂ (x.ofLp 0)) x₀ := by
    have h1' : ContinuousAt (fun z ↦ (1 - 2 * ((1 - lam₁ * z) / 2) ^ (lam₂ / lam₁)) / lam₂)
        (pr0 x₀) := by fun_prop (disch := positivity)
    exact h1'.comp hpr0.continuousAt
  have hev1 : ∀ᶠ x in 𝓝 x₀, |x.ofLp 0| < 1 / lam₁ :=
    hpr0.continuousAt.abs.eventually (gt_mem_nhds habs)
  have hev2 : ∀ᶠ x in 𝓝 x₀,
      min (diagBoundaryPlus lam₁ lam₂ (x.ofLp 0)) (diagBoundaryMinus lam₁ lam₂ (x.ofLp 0)) <
        x.ofLp 1 :=
    (hpr1.continuousAt.sub (hcontP.min hcontM)).eventually (lt_mem_nhds (sub_pos.mpr hmin)) |>.mono
      fun _ h ↦ sub_pos.mp h
  have hev3 : ∀ᶠ x in 𝓝 x₀,
      x.ofLp 1 <
        max (diagBoundaryPlus lam₁ lam₂ (x.ofLp 0)) (diagBoundaryMinus lam₁ lam₂ (x.ofLp 0)) :=
    ((hcontP.max hcontM).sub hpr1.continuousAt).eventually (lt_mem_nhds (sub_pos.mpr hmax)) |>.mono
      fun _ h ↦ sub_pos.mp h
  filter_upwards [hev1, hev2, hev3] with x hx1 hx2 hx3
  exact (mem_attainableSetInf_diag_iff h1 h2 hne x).mpr ⟨hx1, hx2, hx3⟩

private theorem stateTrajectory_diag_const {lam₁ lam₂ T c : ℝ} (h1 : lam₁ ≠ 0) (h2 : lam₂ ≠ 0)
    (hT : 0 ≤ T) (hc : |c| ≤ 1) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (stateTrajectory (diagMat2 lam₁ lam₂) (colVec2 1 1) x₀
        (fun _ ↦ EuclideanSpace.single 0 c) T).ofLp 0 =
      Real.exp (lam₁ * T) * x₀.ofLp 0 + c * (Real.exp (lam₁ * T) - 1) / lam₁ ∧
    (stateTrajectory (diagMat2 lam₁ lam₂) (colVec2 1 1) x₀
        (fun _ ↦ EuclideanSpace.single 0 c) T).ofLp 1 =
      Real.exp (lam₂ * T) * x₀.ofLp 1 + c * (Real.exp (lam₂ * T) - 1) / lam₂ := by
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 c
  have hu : IsAdmissibleControl T u :=
    ⟨aestronglyMeasurable_const, fun _ _ ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs]; simpa [u] using hc⟩
  obtain ⟨hI1, hI2, _, _⟩ := diag_exp_neg_mul_integral (lam₁ := lam₁) (lam₂ := lam₂) hT hu
  have hint1 : (∫ τ in (0 : ℝ)..T, Real.exp (-lam₁ * τ) * (u τ).ofLp 0) =
      c * ((1 - Real.exp (-lam₁ * T)) / lam₁) := by
    simp only [u, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    rw [intervalIntegral.integral_mul_const, mul_comm _ c, integral_exp_neg_mul lam₁ 0 T h1]
    simp
  have hint2 : (∫ τ in (0 : ℝ)..T, Real.exp (-lam₂ * τ) * (u τ).ofLp 0) =
      c * ((1 - Real.exp (-lam₂ * T)) / lam₂) := by
    simp only [u, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    rw [intervalIntegral.integral_mul_const, mul_comm _ c, integral_exp_neg_mul lam₂ 0 T h2]
    simp
  rw [stateTrajectory_def, exp_smul_diagMat2]
  set intVec := ∫ τ in (0 : ℝ)..T,
    matCLM (NormedSpace.exp ((-τ) • diagMat2 lam₁ lam₂) * colVec2 1 1) (u τ)
  have hlin_add := map_add (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))))
    x₀ intVec
  change (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))) (x₀ + intVec)).ofLp 0 = _ ∧
    (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))) (x₀ + intVec)).ofLp 1 = _
  simp only [hlin_add, WithLp.ofLp_add, Pi.add_apply]
  have hmul0 (v : EuclideanSpace ℝ (Fin 2)) :
      (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))) v).ofLp 0 =
        Real.exp (lam₁ * T) * v.ofLp 0 := by
    simp [diagMat2_def, matCLM_apply, Matrix.mulVec, dotProduct, mul_comm T lam₁]
  have hmul1 (v : EuclideanSpace ℝ (Fin 2)) :
      (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))) v).ofLp 1 =
        Real.exp (lam₂ * T) * v.ofLp 1 := by
    simp [diagMat2_def, matCLM_apply, Matrix.mulVec, dotProduct, mul_comm T lam₂]
  refine ⟨?_, ?_⟩
  · have hstep :
        (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))) x₀).ofLp 0 +
          (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))) intVec).ofLp 0 =
        Real.exp (lam₁ * T) * x₀.ofLp 0 +
          Real.exp (lam₁ * T) * (c * ((1 - Real.exp (-lam₁ * T)) / lam₁)) := by
      rw [hmul0 x₀, hmul0 intVec, hI1, hint1]
    rw [hstep]
    have he1 : Real.exp (lam₁ * T) * Real.exp (-lam₁ * T) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (lam₁ * T) * x₀.ofLp 0 +
          Real.exp (lam₁ * T) * (c * ((1 - Real.exp (-lam₁ * T)) / lam₁))
        = Real.exp (lam₁ * T) * x₀.ofLp 0 +
            c * (Real.exp (lam₁ * T) - Real.exp (lam₁ * T) * Real.exp (-lam₁ * T)) / lam₁ := by
          ring
      _ = Real.exp (lam₁ * T) * x₀.ofLp 0 + c * (Real.exp (lam₁ * T) - 1) / lam₁ := by rw [he1]
  · have hstep :
        (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))) x₀).ofLp 1 +
          (matCLM (diagMat2 (Real.exp (T * lam₁)) (Real.exp (T * lam₂))) intVec).ofLp 1 =
        Real.exp (lam₂ * T) * x₀.ofLp 1 +
          Real.exp (lam₂ * T) * (c * ((1 - Real.exp (-lam₂ * T)) / lam₂)) := by
      rw [hmul1 x₀, hmul1 intVec, hI2, hint2]
    rw [hstep]
    have he2 : Real.exp (lam₂ * T) * Real.exp (-lam₂ * T) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (lam₂ * T) * x₀.ofLp 1 +
          Real.exp (lam₂ * T) * (c * ((1 - Real.exp (-lam₂ * T)) / lam₂))
        = Real.exp (lam₂ * T) * x₀.ofLp 1 +
            c * (Real.exp (lam₂ * T) - Real.exp (lam₂ * T) * Real.exp (-lam₂ * T)) / lam₂ := by
          ring
      _ = Real.exp (lam₂ * T) * x₀.ofLp 1 + c * (Real.exp (lam₂ * T) - 1) / lam₂ := by rw [he2]

/-- Every point on the switching curve `𝒞_{0,+1}` (`x₁ ∈ (-1/λ₁, 0]`) reaches `0` under constant
control `u ≡ +1` (`L1.tex:745–747, 771`). -/
theorem stateTrajectory_diag_switch0Plus1_eq_zero {lam₁ lam₂ x₁ : ℝ} (h1 : 0 < lam₁)
    (h2 : 0 < lam₂) (hx_lo : -1 / lam₁ < x₁) (hx_hi : x₁ ≤ 0) :
    let T := -Real.log (lam₁ * x₁ + 1) / lam₁
    0 ≤ T ∧ stateTrajectory (diagMat2 lam₁ lam₂) (colVec2 1 1)
      (WithLp.toLp 2 ![x₁, diagSwitch0Plus1 lam₁ lam₂ x₁])
      (fun _ ↦ EuclideanSpace.single 0 1) T = 0 := by
  intro T
  have harg_pos : 0 < lam₁ * x₁ + 1 := by
    have := mul_lt_mul_of_pos_left hx_lo h1
    rw [mul_div_cancel₀ _ h1.ne'] at this; linarith
  have harg_le : lam₁ * x₁ + 1 ≤ 1 := by nlinarith
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)) h1.le
  have hexp1 : Real.exp (lam₁ * T) = (lam₁ * x₁ + 1)⁻¹ := by
    have : lam₁ * T = -Real.log (lam₁ * x₁ + 1) := by dsimp only [T]; field_simp [h1.ne']
    rw [this, Real.exp_neg, Real.exp_log harg_pos]
  have hexp2 : Real.exp (lam₂ * T) = ((lam₁ * x₁ + 1) ^ (lam₂ / lam₁))⁻¹ := by
    have hpow : Real.exp (-lam₂ * T) = (lam₁ * x₁ + 1) ^ (lam₂ / lam₁) := by
      rw [← rpow_exp_neg_mul (lam₁ := lam₁) (lam₂ := lam₂) h1.ne']
      have : -lam₁ * T = Real.log (lam₁ * x₁ + 1) := by dsimp only [T]; field_simp [h1.ne']
      rw [this, Real.exp_log harg_pos]
    have hlam2_eq : lam₂ * T = -(-lam₂ * T) := by ring
    rw [hlam2_eq, Real.exp_neg, hpow]
  obtain ⟨hc0, hc1⟩ := stateTrajectory_diag_const (c := 1) h1.ne' h2.ne' hT (by norm_num)
    (WithLp.toLp 2 ![x₁, diagSwitch0Plus1 lam₁ lam₂ x₁])
  refine ⟨hT, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta]; rw [hc0]
    simp only [hexp1, Matrix.cons_val_zero, PiLp.zero_apply]
    field_simp [h1.ne', harg_pos.ne']; ring
  · simp only [Fin.mk_one]; rw [hc1]
    have hpow_ne : (lam₁ * x₁ + 1) ^ (lam₂ / lam₁) ≠ 0 := (Real.rpow_pos_of_pos harg_pos _).ne'
    simp only [diagSwitch0Plus1, hexp2, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, PiLp.zero_apply]
    field_simp [h2.ne', hpow_ne]; ring

/-- Every point on the switching curve `𝒞_{0,-1}` (`x₁ ∈ [0, 1/λ₁)`) reaches `0` under constant
control `u ≡ -1` (`L1.tex:745–747, 786`). -/
theorem stateTrajectory_diag_switch0Minus1_eq_zero {lam₁ lam₂ x₁ : ℝ} (h1 : 0 < lam₁)
    (h2 : 0 < lam₂) (hx_lo : 0 ≤ x₁) (hx_hi : x₁ < 1 / lam₁) :
    let T := -Real.log (1 - lam₁ * x₁) / lam₁
    0 ≤ T ∧ stateTrajectory (diagMat2 lam₁ lam₂) (colVec2 1 1)
      (WithLp.toLp 2 ![x₁, diagSwitch0Minus1 lam₁ lam₂ x₁])
      (fun _ ↦ EuclideanSpace.single 0 (-1)) T = 0 := by
  intro T
  have harg_pos : 0 < 1 - lam₁ * x₁ := by
    have := mul_lt_mul_of_pos_left hx_hi h1
    rw [mul_one_div_cancel h1.ne'] at this; linarith
  have harg_le : 1 - lam₁ * x₁ ≤ 1 := by nlinarith
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)) h1.le
  have hexp1 : Real.exp (lam₁ * T) = (1 - lam₁ * x₁)⁻¹ := by
    have : lam₁ * T = -Real.log (1 - lam₁ * x₁) := by dsimp only [T]; field_simp [h1.ne']
    rw [this, Real.exp_neg, Real.exp_log harg_pos]
  have hexp2 : Real.exp (lam₂ * T) = ((1 - lam₁ * x₁) ^ (lam₂ / lam₁))⁻¹ := by
    have hpow : Real.exp (-lam₂ * T) = (1 - lam₁ * x₁) ^ (lam₂ / lam₁) := by
      rw [← rpow_exp_neg_mul (lam₁ := lam₁) (lam₂ := lam₂) h1.ne']
      have : -lam₁ * T = Real.log (1 - lam₁ * x₁) := by dsimp only [T]; field_simp [h1.ne']
      rw [this, Real.exp_log harg_pos]
    have hlam2_eq : lam₂ * T = -(-lam₂ * T) := by ring
    rw [hlam2_eq, Real.exp_neg, hpow]
  obtain ⟨hc0, hc1⟩ := stateTrajectory_diag_const (c := -1) h1.ne' h2.ne' hT (by norm_num)
    (WithLp.toLp 2 ![x₁, diagSwitch0Minus1 lam₁ lam₂ x₁])
  refine ⟨hT, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta]; rw [hc0]
    simp only [hexp1, Matrix.cons_val_zero, PiLp.zero_apply]
    field_simp [h1.ne', harg_pos.ne']; ring
  · simp only [Fin.mk_one]; rw [hc1]
    have hpow_ne : (1 - lam₁ * x₁) ^ (lam₂ / lam₁) ≠ 0 := (Real.rpow_pos_of_pos harg_pos _).ne'
    simp only [diagSwitch0Minus1, hexp2, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_mul, one_mul, neg_sub, PiLp.zero_apply]
    field_simp [h2.ne', hpow_ne]; ring

/-- Under zero control `u ≡ 0`, trajectories starting on `𝒞_{+1,0}` (`x₁ ∈ (0, 1/λ₁]`) stay on
`𝒞_{+1,0}` and reach `(1/λ₁, 1/λ₂)` (`L1.tex:749–751, 782–786`). -/
theorem stateTrajectory_diag_switchPlus10_zero {lam₁ lam₂ x₁ : ℝ} (h1 : 0 < lam₁)
    (h2 : 0 < lam₂) (hx_lo : 0 < x₁) (hx_hi : x₁ ≤ 1 / lam₁) :
    let T := -Real.log (lam₁ * x₁) / lam₁
    0 ≤ T ∧
    (∀ t : ℝ, 0 ≤ t →
      let y := stateTrajectory (diagMat2 lam₁ lam₂) (colVec2 1 1)
        (WithLp.toLp 2 ![x₁, diagSwitchPlus10 lam₁ lam₂ x₁]) 0 t
      y.ofLp 1 = diagSwitchPlus10 lam₁ lam₂ (y.ofLp 0)) ∧
    stateTrajectory (diagMat2 lam₁ lam₂) (colVec2 1 1)
      (WithLp.toLp 2 ![x₁, diagSwitchPlus10 lam₁ lam₂ x₁]) 0 T =
      WithLp.toLp 2 ![1 / lam₁, 1 / lam₂] := by
  intro T
  have harg_pos : 0 < lam₁ * x₁ := mul_pos h1 hx_lo
  have harg_le : lam₁ * x₁ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hx_hi h1.le
    rwa [mul_one_div_cancel h1.ne'] at this
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)) h1.le
  have h0_eq : (0 : ℝ → EuclideanSpace ℝ (Fin 1)) = fun _ ↦ EuclideanSpace.single 0 0 := by
    ext t j; simp
  refine ⟨hT, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    obtain ⟨hc0, hc1⟩ := stateTrajectory_diag_const (c := 0) h1.ne' h2.ne' ht (by norm_num)
      (WithLp.toLp 2 ![x₁, diagSwitchPlus10 lam₁ lam₂ x₁])
    rw [← h0_eq] at hc0 hc1
    rw [hc1, hc0]
    simp only [diagSwitchPlus10, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_div,
      add_zero]
    have hrpow : (Real.exp (lam₁ * t)) ^ (lam₂ / lam₁) = Real.exp (lam₂ * t) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; field_simp [h1.ne']
    rw [show lam₁ * (Real.exp (lam₁ * t) * x₁) = Real.exp (lam₁ * t) * (lam₁ * x₁) by ring,
      Real.mul_rpow (Real.exp_pos _).le harg_pos.le, hrpow]
    ring
  · obtain ⟨hc0, hc1⟩ := stateTrajectory_diag_const (c := 0) h1.ne' h2.ne' hT (by norm_num)
      (WithLp.toLp 2 ![x₁, diagSwitchPlus10 lam₁ lam₂ x₁])
    rw [← h0_eq] at hc0 hc1
    have hexp1 : Real.exp (lam₁ * T) = (lam₁ * x₁)⁻¹ := by
      have : lam₁ * T = -Real.log (lam₁ * x₁) := by dsimp only [T]; field_simp [h1.ne']
      rw [this, Real.exp_neg, Real.exp_log harg_pos]
    have hexp2 : Real.exp (lam₂ * T) = ((lam₁ * x₁) ^ (lam₂ / lam₁))⁻¹ := by
      have hpow : Real.exp (-lam₂ * T) = (lam₁ * x₁) ^ (lam₂ / lam₁) := by
        rw [← rpow_exp_neg_mul (lam₁ := lam₁) (lam₂ := lam₂) h1.ne']
        have : -lam₁ * T = Real.log (lam₁ * x₁) := by dsimp only [T]; field_simp [h1.ne']
        rw [this, Real.exp_log harg_pos]
      have hlam2_eq : lam₂ * T = -(-lam₂ * T) := by ring
      rw [hlam2_eq, Real.exp_neg, hpow]
    ext i; fin_cases i
    · simp only [Fin.zero_eta]; rw [hc0]; simp only [hexp1, Matrix.cons_val_zero, zero_mul,
        zero_div, add_zero]
      field_simp [h1.ne', hx_lo.ne']
    · simp only [Fin.mk_one]; rw [hc1]; simp only [diagSwitchPlus10, hexp2, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_div, add_zero]
      have hpow_ne : (lam₁ * x₁) ^ (lam₂ / lam₁) ≠ 0 := (Real.rpow_pos_of_pos harg_pos _).ne'
      field_simp [h2.ne', hpow_ne]

/-- Under zero control `u ≡ 0`, trajectories starting on `𝒞_{-1,0}` (`x₁ ∈ [-1/λ₁, 0)`) stay on
`𝒞_{-1,0}` and reach `(-1/λ₁, -1/λ₂)` (`L1.tex:749–751, 784`). -/
theorem stateTrajectory_diag_switchMinus10_zero {lam₁ lam₂ x₁ : ℝ} (h1 : 0 < lam₁)
    (h2 : 0 < lam₂) (hx_lo : -1 / lam₁ ≤ x₁) (hx_hi : x₁ < 0) :
    let T := -Real.log (-lam₁ * x₁) / lam₁
    0 ≤ T ∧
    (∀ t : ℝ, 0 ≤ t →
      let y := stateTrajectory (diagMat2 lam₁ lam₂) (colVec2 1 1)
        (WithLp.toLp 2 ![x₁, diagSwitchMinus10 lam₁ lam₂ x₁]) 0 t
      y.ofLp 1 = diagSwitchMinus10 lam₁ lam₂ (y.ofLp 0)) ∧
    stateTrajectory (diagMat2 lam₁ lam₂) (colVec2 1 1)
      (WithLp.toLp 2 ![x₁, diagSwitchMinus10 lam₁ lam₂ x₁]) 0 T =
      WithLp.toLp 2 ![-1 / lam₁, -1 / lam₂] := by
  intro T
  have harg_pos : 0 < -lam₁ * x₁ := by nlinarith
  have harg_le : -lam₁ * x₁ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hx_lo h1.le
    rw [mul_div_cancel₀ _ h1.ne'] at this; linarith
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)) h1.le
  have h0_eq : (0 : ℝ → EuclideanSpace ℝ (Fin 1)) = fun _ ↦ EuclideanSpace.single 0 0 := by
    ext t j; simp
  refine ⟨hT, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    obtain ⟨hc0, hc1⟩ := stateTrajectory_diag_const (c := 0) h1.ne' h2.ne' ht (by norm_num)
      (WithLp.toLp 2 ![x₁, diagSwitchMinus10 lam₁ lam₂ x₁])
    rw [← h0_eq] at hc0 hc1
    rw [hc1, hc0]
    simp only [diagSwitchMinus10, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_div,
      add_zero]
    have hrpow : (Real.exp (lam₁ * t)) ^ (lam₂ / lam₁) = Real.exp (lam₂ * t) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; field_simp [h1.ne']
    rw [show -lam₁ * (Real.exp (lam₁ * t) * x₁) = Real.exp (lam₁ * t) * (-lam₁ * x₁) by ring,
      Real.mul_rpow (Real.exp_pos _).le harg_pos.le, hrpow]
    ring
  · obtain ⟨hc0, hc1⟩ := stateTrajectory_diag_const (c := 0) h1.ne' h2.ne' hT (by norm_num)
      (WithLp.toLp 2 ![x₁, diagSwitchMinus10 lam₁ lam₂ x₁])
    rw [← h0_eq] at hc0 hc1
    have hexp1 : Real.exp (lam₁ * T) = (-lam₁ * x₁)⁻¹ := by
      have : lam₁ * T = -Real.log (-lam₁ * x₁) := by dsimp only [T]; field_simp [h1.ne']
      rw [this, Real.exp_neg, Real.exp_log harg_pos]
    have hexp2 : Real.exp (lam₂ * T) = ((-lam₁ * x₁) ^ (lam₂ / lam₁))⁻¹ := by
      have hpow : Real.exp (-lam₂ * T) = (-lam₁ * x₁) ^ (lam₂ / lam₁) := by
        rw [← rpow_exp_neg_mul (lam₁ := lam₁) (lam₂ := lam₂) h1.ne']
        have : -lam₁ * T = Real.log (-lam₁ * x₁) := by dsimp only [T]; field_simp [h1.ne']
        rw [this, Real.exp_log harg_pos]
      have hlam2_eq : lam₂ * T = -(-lam₂ * T) := by ring
      rw [hlam2_eq, Real.exp_neg, hpow]
    ext i; fin_cases i
    · simp only [Fin.zero_eta]; rw [hc0]; simp only [hexp1, Matrix.cons_val_zero, zero_mul,
        zero_div, add_zero]
      field_simp [h1.ne', hx_hi.ne]
    · simp only [Fin.mk_one]; rw [hc1]; simp only [diagSwitchMinus10, hexp2, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_div, add_zero]
      have hpow_ne : (-lam₁ * x₁) ^ (lam₂ / lam₁) ≠ 0 := (Real.rpow_pos_of_pos harg_pos _).ne'
      have hpow_ne' : (-(lam₁ * x₁)) ^ (lam₂ / lam₁) ≠ 0 := by convert hpow_ne using 2; ring
      field_simp [h2.ne', hpow_ne']

/-- Erratum witness for `L1.tex:749`: the curve `𝒞_{-1,0}` corresponds to the `-1 → 0` switch
(moving along `u ≡ 0` toward `(-1/λ₁, -1/λ₂)`), NOT `-1 → +1` (normal extremals cannot jump
directly from `-1` to `+1`), and differs from `𝒞_{0,+1}` (e.g., at `λ₁ = 1, λ₂ = 2, x₁ = -1/2`). -/
theorem diagSwitchMinus10_ne_diagSwitch0Plus1 :
    diagSwitchMinus10 1 2 (-1 / 2) ≠ diagSwitch0Plus1 1 2 (-1 / 2) := by
  simp only [diagSwitchMinus10, diagSwitch0Plus1]
  norm_num

end FirstHyperbolicCase

end Papers.arxiv_2404_07913
