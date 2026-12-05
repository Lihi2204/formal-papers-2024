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
public import Papers.arxiv_2404_07913.HyperbolicNormalForms2D

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second Two-Dimensional Hyperbolic Case (Upper-Triangular Jordan Block)

Formalization of the second two-dimensional hyperbolic case
($A = \begin{pmatrix} \lambda & 1 \\ 0 & \lambda \end{pmatrix}$, $B = (b, 1)^{\mathsf{T}}$,
$\lambda > 0$) from Section 4.2 (`\subsection{Hyperbolic systems}`, lines 793–870) of Andrei
Agrachev and Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*,
`arXiv:2404.07913`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07913».isControllable_shearMat2_iff`,
  `Papers.«arxiv-2404.07913».shearReduceMat`,
  `Papers.«arxiv-2404.07913».attainableSetInf_optCostInf_shear_reduce`:
  Kalman controllability (`b₂ ≠ 0`) and commuting scaling reduction (`L1.tex:798–801`).
- `Papers.«arxiv-2404.07913».exp_smul_shearMat2`,
  `Papers.«arxiv-2404.07913».switchingFun_shearMat2`,
  `Papers.«arxiv-2404.07913».exists_switchingFun_shearMat2_ne_paper`,
  `Papers.«arxiv-2404.07913».exists_twoBranchSwitch_ae_of_isOptimalFinite_shear`,
  `Papers.«arxiv-2404.07913».ae_eq_of_isOptimalFinite_shear`:
  Proposition 8 (`L1.tex:818–845`), two-branch switching structure and finite-time uniqueness.
- `Papers.«arxiv-2404.07913».shearBoundaryPlus`, `Papers.«arxiv-2404.07913».shearBoundaryMinus`,
  `Papers.«arxiv-2404.07913».shearSwitch0Plus1`, `Papers.«arxiv-2404.07913».shearSwitch0Minus1`,
  `Papers.«arxiv-2404.07913».shearSwitchPlus10`, `Papers.«arxiv-2404.07913».shearSwitchMinus10`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_shear_iff`,
  `Papers.«arxiv-2404.07913».isOpen_attainableSetInf_shear`,
  `Papers.«arxiv-2404.07913».exists_shearSwitch_paper_ne_true`:
  Theorem 8 (`L1.tex:847–862`), exact global attainable region and switching curves.

## Source correspondence

Formalizes Section 4.2.2 (`L1.tex:793–870`) of `L1.tex`.

## Formalization notes

Records and witnesses the typographical errors in `L1.tex:844` (switching function coefficients)
and `L1.tex:858, 860` (`-1 -> +1` label, hardcoded `b = 1`, and swapped `±λ x²` inside `ln`).
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_07913

/-! ### Second Hyperbolic Case: Upper-Triangular Jordan Block (`L1.tex:793–870`) -/

section SecondHyperbolicCase

/-- Kalman controllability for `shearMat2 lam` with `colVec2 b₁ b₂`: holds iff `b₂ ≠ 0`
(`L1.tex:798`). -/
theorem isControllable_shearMat2_iff (lam b₁ b₂ : ℝ) :
    Matrix.IsControllable (shearMat2 lam) (colVec2 b₁ b₂) ↔ b₂ ≠ 0 := by
  rw [isControllable_fin_two_col_iff]
  have hdet : colVec2 b₁ b₂ 0 0 * (shearMat2 lam *ᵥ fun i ↦ colVec2 b₁ b₂ i 0) 1 -
      colVec2 b₁ b₂ 1 0 * (shearMat2 lam *ᵥ fun i ↦ colVec2 b₁ b₂ i 0) 0 = -(b₂ ^ 2) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hdet, neg_ne_zero]; exact sq_eq_zero_iff.not

/-- Commuting scaling matrix `P = diag(b₂⁻¹, b₂⁻¹)` (`L1.tex:798–801`). -/
@[expose] noncomputable def shearReduceMat (b₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagMat2 b₂⁻¹ b₂⁻¹

/-- Definitional unfolding of `shearReduceMat`. -/
theorem shearReduceMat_def (b₂ : ℝ) :
    shearReduceMat b₂ = diagMat2 b₂⁻¹ b₂⁻¹ :=
  rfl

/-- Invertibility of `shearReduceMat b₂` when `b₂ ≠ 0`. -/
theorem shearReduceMat_det_ne_zero {b₂ : ℝ} (hb₂ : b₂ ≠ 0) :
    (shearReduceMat b₂).det ≠ 0 := by
  rw [shearReduceMat_def, Matrix.det_fin_two]; simp [hb₂]

/-- `shearReduceMat b₂` commutes with `shearMat2 lam` and maps `colVec2 b₁ b₂` to
`colVec2 (b₁ / b₂) 1` (`L1.tex:798–801`). -/
theorem shearReduceMat_conj_eq (lam b₁ : ℝ) {b₂ : ℝ} (hb₂ : b₂ ≠ 0) :
    shearReduceMat b₂ * shearMat2 lam * (shearReduceMat b₂)⁻¹ = shearMat2 lam ∧
      shearReduceMat b₂ * colVec2 b₁ b₂ = colVec2 (b₁ / b₂) 1 := by
  refine ⟨mul_inv_eq_of_commute (shearReduceMat_det_ne_zero hb₂) ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [shearReduceMat_def, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [shearReduceMat_def, Matrix.mul_apply, Fin.sum_univ_two, hb₂, div_eq_inv_mul]

/-- Transport of `attainableSetInf` and `optCostInf` under `shearReduceMat b₂`. -/
theorem attainableSetInf_optCostInf_shear_reduce (lam b₁ : ℝ) {b₂ : ℝ} (hb₂ : b₂ ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (matCLM (shearReduceMat b₂) x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 (b₁ / b₂) 1) ↔
      x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b₁ b₂)) ∧
    optCostInf (shearMat2 lam) (colVec2 (b₁ / b₂) 1) (matCLM (shearReduceMat b₂) x₀) =
      optCostInf (shearMat2 lam) (colVec2 b₁ b₂) x₀ := by
  obtain ⟨hA, hB⟩ := shearReduceMat_conj_eq lam b₁ hb₂
  have hdet := shearReduceMat_det_ne_zero hb₂
  refine ⟨?_, ?_⟩
  · simpa only [hA, hB] using mem_attainableSetInf_conj_iff
      (A := shearMat2 lam) (B := colVec2 b₁ b₂) hdet x₀
  · simpa only [hA, hB] using optCostInf_conj
      (A := shearMat2 lam) (B := colVec2 b₁ b₂) hdet x₀

/-- Matrix exponential of `t • shearMat2 lam`. -/
theorem exp_smul_shearMat2 (lam t : ℝ) :
    NormedSpace.exp (t • shearMat2 lam) =
      Matrix.of fun i j ↦
        if i = j then Real.exp (t * lam)
        else if i = 0 ∧ j = 1 then t * Real.exp (t * lam) else 0 := by
  refine exp_smul_eq_of_hasDerivAt
    (M := fun s ↦ Matrix.of fun i j ↦
      if i = j then Real.exp (s * lam)
      else if i = 0 ∧ j = 1 then s * Real.exp (s * lam) else 0)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) ?_ t
  intro s
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (r * lam)) (lam * Real.exp (s * lam)) s := by
    convert (Real.hasDerivAt_exp (s * lam)).comp s ((hasDerivAt_id s).mul_const lam) using 1
    · ext r; simp
    · ring
  have hM_eq : (fun s ↦ Matrix.of fun i j : Fin 2 ↦
      if i = j then Real.exp (s * lam)
      else if i = 0 ∧ j = 1 then s * Real.exp (s * lam) else 0) =
      fun s ↦ Real.exp (s * lam) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (s * Real.exp (s * lam)) • shearMat2 0 := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp
  rw [hM_eq]
  refine ((hexp.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
    (((hasDerivAt_id s).mul hexp).smul_const (shearMat2 0))).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Switching function `f(t) = p(t) · B = (b p₁⁰ + p₂⁰ - p₁⁰ t) e^{-λ t}` (correcting
`(p₁⁰ + p₂⁰ - p₂⁰ t) e^{-λ t}` in `L1.tex:844`). -/
theorem switchingFun_shearMat2 (lam b : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (matCLM (colVec2 b 1)ᵀ (adjointTrajectory (shearMat2 lam) p₀ t)).ofLp 0 =
      (b * p₀.ofLp 0 + p₀.ofLp 1 - p₀.ofLp 0 * t) * Real.exp (-lam * t) := by
  have hT : (shearMat2 lam)ᵀ =
      Matrix.of fun i j ↦ if i = j then lam else if i = 1 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hexpT : NormedSpace.exp ((-t) • (shearMat2 lam)ᵀ) =
      (NormedSpace.exp ((-t) • shearMat2 lam))ᵀ := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [adjointTrajectory_def, hexpT, exp_smul_shearMat2]
  simp [matCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, neg_mul,
    mul_comm t lam]
  ring

/-- Erratum witness for `L1.tex:844`: for `λ = 1, b = 1, p₀ = (1, 0), t = 1`, the true switching
function is `0`, whereas `L1.tex:844`'s formula `(p₁⁰ + p₂⁰ - p₂⁰ t) e^{-λ t}` gives `e⁻¹ ≠ 0`. -/
theorem exists_switchingFun_shearMat2_ne_paper :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (matCLM (colVec2 1 1)ᵀ (adjointTrajectory (shearMat2 1) p₀ 1)).ofLp 0 ≠
      (p₀.ofLp 0 + p₀.ofLp 1 - p₀.ofLp 1 * 1) * Real.exp (-1 * 1) := by
  intro p₀
  rw [switchingFun_shearMat2]
  simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_zero, sub_self, zero_mul,
    sub_zero, neg_mul]
  exact ne_of_lt (Real.exp_pos _)

/-- **Proposition 8 (`L1.tex:818–845`, finite-horizon switching structure)**: for `0 < lam`,
`b ∈ ℝ`, and `0 < T`, every finite-horizon optimal control agrees a.e. on `[0, T]` with one of
the three finite-switch bang-off-bang forms `IsTwoBranchSwitchControl`. -/
theorem exists_twoBranchSwitch_ae_of_isOptimalFinite_shear {lam : ℝ} (hlam : 0 < lam) (b : ℝ)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsOptimalFinite (shearMat2 lam) (colVec2 b 1) T x₀ u) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      u =ᵐ[volume.restrict (Icc 0 T)] v ∧
      ∀ t : ℝ, T < t → v t = 0 := by
  have hctrl : Matrix.IsControllable (shearMat2 lam) (colVec2 b 1) :=
    (isControllable_shearMat2_iff lam b 1).mpr one_ne_zero
  refine exists_twoBranchSwitch_of_isOptimalFinite_fun hctrl hT hu fun p₀ hp₀ ↦ ?_
  let c₁ := b * p₀.ofLp 0 + p₀.ofLp 1
  let c₂ := p₀.ofLp 0
  let f : ℝ → ℝ := fun t ↦ (c₁ - c₂ * t) * Real.exp (-lam * t)
  let f' : ℝ → ℝ := fun t ↦ (-c₂ - lam * (c₁ - c₂ * t)) * Real.exp (-lam * t)
  have hf_deriv (t : ℝ) : HasDerivAt f (f' t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ c₁ - c₂ * s) (-c₂) t := by
      convert (hasDerivAt_const t c₁).sub ((hasDerivAt_id t).const_mul c₂) using 1
      · ext s; simp
      · ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
      convert (Real.hasDerivAt_exp (-lam * t)).comp t ((hasDerivAt_id t).const_mul (-lam)) using 1
      · ext s; simp
      · ring
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [f']; ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ c₁ * Real.exp (-lam * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).const_mul c₁
    have ht_pow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hlam)
    have ht2 : Tendsto (fun t : ℝ ↦ (c₂ / lam) * ((lam * t) ^ 1 * Real.exp (-(lam * t))))
        atTop (𝓝 0) := by
      simpa using ht_pow.const_mul (c₂ / lam)
    have hsub : Tendsto (fun t : ℝ ↦
        c₁ * Real.exp (-lam * t) - (c₂ / lam) * ((lam * t) ^ 1 * Real.exp (-(lam * t))))
        atTop (𝓝 0) := by
      simpa only [sub_zero] using ht1.sub ht2
    refine hsub.congr fun t ↦ ?_
    dsimp only [f]; rw [pow_one, show -(lam * t) = -lam * t by ring]; field_simp [hlam.ne']
  have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hp0 : p₀.ofLp 0 = 0 := hboth.2
    have hp1 : p₀.ofLp 1 = 0 := by dsimp only [c₁] at hboth; rw [hp0] at hboth; linarith
    apply hp₀; ext i; fin_cases i
    · exact hp0
    · exact hp1
  refine ⟨f, f', fun t ↦ switchingFun_shearMat2 lam b p₀ t, hf_deriv, hlim, ?_, ?_⟩
  · intro s t hs ht
    have hlin (r : ℝ) (hr : f' r = 0) : -c₂ - lam * (c₁ - c₂ * r) = 0 :=
      (mul_eq_zero.mp hr).resolve_right (Real.exp_ne_zero _)
    have h1 := hlin s hs; have h2 := hlin t ht
    by_cases hc2 : c₂ = 0
    · exfalso; rw [hc2] at h1
      exact mul_ne_zero hlam.ne' (hc_ne.resolve_right (not_not.mpr hc2)) (by linarith)
    · exact mul_left_cancel₀ (mul_ne_zero hlam.ne' hc2) (by linear_combination h1 - h2)
  · intro s t hs ht
    have hlin (r : ℝ) (hr : f r = 0) : c₁ - c₂ * r = 0 :=
      (mul_eq_zero.mp hr).resolve_right (Real.exp_ne_zero _)
    have h1 := hlin s hs; have h2 := hlin t ht
    by_cases hc2 : c₂ = 0
    · exfalso; rw [hc2] at h1
      exact (hc_ne.resolve_right (not_not.mpr hc2)) (by linarith)
    · exact mul_left_cancel₀ hc2 (by linear_combination h2 - h1)

/-- **Proposition 8 (`L1.tex:818–842`, uniqueness)**: any two finite-horizon optimal controls for
`(shearMat2 lam, colVec2 b 1)` (`lam > 0`) agree a.e. on `[0, T]`. -/
theorem ae_eq_of_isOptimalFinite_shear {lam : ℝ} (hlam : 0 < lam) (b : ℝ)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)}
    {u w : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsOptimalFinite (shearMat2 lam) (colVec2 b 1) T x₀ u)
    (hw : IsOptimalFinite (shearMat2 lam) (colVec2 b 1) T x₀ w) :
    u =ᵐ[volume.restrict (Icc 0 T)] w :=
  ae_eq_of_isOptimalFinite_of_isSpectrallyHyperbolic
    ((isControllable_shearMat2_iff lam b 1).mpr one_ne_zero)
    ((isSpectrallyHyperbolic_shearMat2_iff lam).mpr hlam.ne')
    hT hu.1 hu.2.1 hw.1 hw.2.1
    (fun _ hv hxv ↦ hu.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv)
    (fun _ hv hxv ↦ hw.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv)

/-! ### Theorem 8: Global Attainable Set and Switching Curves (`L1.tex:847–870`) -/

/-- Boundary curve `𝒞₊` of Theorem 8 (`L1.tex:851`). -/
@[expose] noncomputable def shearBoundaryPlus (lam b x₂ : ℝ) : ℝ :=
  -(b - 1 / lam) / lam +
    ((lam * x₂ + 1) * (lam * b - 1 + Real.log ((lam * x₂ + 1) / 2))) / lam ^ 2

/-- Boundary curve `𝒞₋` of Theorem 8 (`L1.tex:852`). -/
@[expose] noncomputable def shearBoundaryMinus (lam b x₂ : ℝ) : ℝ :=
  (b - 1 / lam) / lam +
    ((lam * x₂ - 1) * (lam * b - 1 + Real.log ((1 - lam * x₂) / 2))) / lam ^ 2

/-- Switching curve `𝒞_{0,+1}` of Theorem 8 (`L1.tex:855`). -/
@[expose] noncomputable def shearSwitch0Plus1 (lam b x₂ : ℝ) : ℝ :=
  -(b - 1 / lam) / lam +
    ((lam * x₂ + 1) * (lam * b - 1 + Real.log (lam * x₂ + 1))) / lam ^ 2

/-- Switching curve `𝒞_{0,-1}` of Theorem 8 (`L1.tex:856`). -/
@[expose] noncomputable def shearSwitch0Minus1 (lam b x₂ : ℝ) : ℝ :=
  (b - 1 / lam) / lam +
    ((lam * x₂ - 1) * (lam * b - 1 + Real.log (1 - lam * x₂))) / lam ^ 2

/-- Switching curve `𝒞_{+1,0}` of Theorem 8 (`L1.tex:860`, corrected with general `b` and
`+λ x²` inside `ln` on `(0, 1/λ]`). -/
@[expose] noncomputable def shearSwitchPlus10 (lam b x₂ : ℝ) : ℝ :=
  x₂ * (b - 1 / lam + Real.log (lam * x₂) / lam)

/-- Switching curve `𝒞_{-1,0}` of Theorem 8 (`L1.tex:860`, corrected with general `b` and
`-λ x²` inside `ln` on `[-1/λ, 0)`). -/
@[expose] noncomputable def shearSwitchMinus10 (lam b x₂ : ℝ) : ℝ :=
  x₂ * (b - 1 / lam + Real.log (-lam * x₂) / lam)

private theorem integral_mul_exp_neg_mul (c a b : ℝ) (hc : c ≠ 0) :
    (∫ t in a..b, t * Real.exp (-c * t)) =
      ((a + 1 / c) * Real.exp (-c * a) - (b + 1 / c) * Real.exp (-c * b)) / c := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -(s + 1 / c) * Real.exp (-c * s) / c)
        (t * Real.exp (-c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s + 1 / c)) (-1) t :=
      ((hasDerivAt_id t).add_const (1 / c)).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
      convert (Real.hasDerivAt_exp (-c * t)).comp t ((hasDerivAt_id t).const_mul (-c)) using 1
      · ext s; simp
      · ring
    convert ((h1.mul h2).div_const c).congr_deriv ?_ using 1
    field_simp [hc]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private theorem shear_exp_neg_mul_integral {lam b T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hu : IsAdmissibleControl T u) :
    (∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • shearMat2 lam) * colVec2 b 1)
        (u τ)).ofLp 0 =
      (∫ τ in (0 : ℝ)..T, (b - τ) * Real.exp (-lam * τ) * (u τ).ofLp 0) ∧
    (∫ τ in (0 : ℝ)..T, matCLM (NormedSpace.exp ((-τ) • shearMat2 lam) * colVec2 b 1)
        (u τ)).ofLp 1 =
      (∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (u τ).ofLp 0) ∧
    IntervalIntegrable (fun τ ↦ τ * Real.exp (-lam * τ) * (u τ).ofLp 0) volume 0 T ∧
    IntervalIntegrable (fun τ ↦ Real.exp (-lam * τ) * (u τ).ofLp 0) volume 0 T := by
  have hint := intervalIntegrable_exp_mul_control
    (A := shearMat2 lam) (B := colVec2 b 1) hT hu
  let pr (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hpt (i : Fin 2) (τ : ℝ) :
      pr i (matCLM (NormedSpace.exp ((-τ) • shearMat2 lam) * colVec2 b 1) (u τ)) =
        (if i = 0 then b - τ else 1) * Real.exp (-lam * τ) * (u τ).ofLp 0 := by
    change (matCLM (NormedSpace.exp ((-τ) • shearMat2 lam) * colVec2 b 1) (u τ)).ofLp i = _
    rw [exp_smul_shearMat2]
    fin_cases i <;>
      (simp only [matCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, colVec2_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        zero_ne_one, one_ne_zero, and_self, ↓reduceIte, neg_mul, mul_comm τ lam]; ring)
  have hint0 : IntervalIntegrable
      (fun τ ↦ (b - τ) * Real.exp (-lam * τ) * (u τ).ofLp 0) volume 0 T := by
    have hpr : IntervalIntegrable
        (fun τ ↦ pr 0 (matCLM (NormedSpace.exp ((-τ) • shearMat2 lam) * colVec2 b 1) (u τ)))
        volume 0 T :=
      ⟨(pr 0).integrable_comp hint.1, (pr 0).integrable_comp hint.2⟩
    exact hpr.congr fun τ _ ↦ by simpa using hpt 0 τ
  have hint1 : IntervalIntegrable
      (fun τ ↦ Real.exp (-lam * τ) * (u τ).ofLp 0) volume 0 T := by
    have hpr : IntervalIntegrable
        (fun τ ↦ pr 1 (matCLM (NormedSpace.exp ((-τ) • shearMat2 lam) * colVec2 b 1) (u τ)))
        volume 0 T :=
      ⟨(pr 1).integrable_comp hint.1, (pr 1).integrable_comp hint.2⟩
    exact hpr.congr fun τ _ ↦ by simpa using hpt 1 τ
  have hint_t : IntervalIntegrable
      (fun τ ↦ τ * Real.exp (-lam * τ) * (u τ).ofLp 0) volume 0 T := by
    have hfun : (fun τ ↦ τ * Real.exp (-lam * τ) * (u τ).ofLp 0) =
        fun τ ↦ b * (Real.exp (-lam * τ) * (u τ).ofLp 0) -
          (b - τ) * Real.exp (-lam * τ) * (u τ).ofLp 0 := by
      ext τ; ring
    rw [hfun]; exact (hint1.const_mul b).sub hint0
  refine ⟨?_, ?_, hint_t, hint1⟩
  · change pr 0 (∫ τ in (0 : ℝ)..T, _) = _
    rw [← (pr 0).intervalIntegral_comp_comm hint]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simpa using hpt 0 τ
  · change pr 1 (∫ τ in (0 : ℝ)..T, _) = _
    rw [← (pr 1).intervalIntegral_comp_comm hint]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simpa using hpt 1 τ

private theorem shear_switch_step_integral {lam T t₁ s₁ s₂ : ℝ} (hlam : lam ≠ 0)
    (ht1 : 0 ≤ t₁) (ht1T : t₁ ≤ T) :
    (∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (if τ ≤ t₁ then s₁ else s₂)) =
      (s₁ * (1 - Real.exp (-lam * t₁)) +
        s₂ * (Real.exp (-lam * t₁) - Real.exp (-lam * T))) / lam ∧
    (∫ τ in (0 : ℝ)..T, τ * Real.exp (-lam * τ) * (if τ ≤ t₁ then s₁ else s₂)) =
      (s₁ * (1 / lam - (t₁ + 1 / lam) * Real.exp (-lam * t₁)) +
        s₂ * ((t₁ + 1 / lam) * Real.exp (-lam * t₁) -
          (T + 1 / lam) * Real.exp (-lam * T))) / lam := by
  refine ⟨?_, ?_⟩
  · let f : ℝ → ℝ := fun τ ↦ Real.exp (-lam * τ) * (if τ ≤ t₁ then s₁ else s₂)
    have hcont1 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * τ) * s₁) volume 0 t₁ :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t₁).mul_const s₁
    have hf1 : IntervalIntegrable f volume 0 t₁ :=
      hcont1.congr fun τ hτ ↦ by rw [Set.uIoc_of_le ht1] at hτ; simp [f, hτ.2]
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
        integral_exp_neg_mul lam 0 t₁ hlam]; simp
    have hright :
        (∫ τ in t₁..T, f τ) = s₂ * ((Real.exp (-lam * t₁) - Real.exp (-lam * T)) / lam) := by
      simp only [intervalIntegral.integral_of_le ht1T]
      have heq : (∫ τ in Ioc t₁ T, f τ) = ∫ τ in Ioc t₁ T, Real.exp (-lam * τ) * s₂ :=
        setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by simp [f, not_le.mpr hτ.1]
      rw [heq, ← intervalIntegral.integral_of_le ht1T, intervalIntegral.integral_mul_const,
        mul_comm _ s₂, integral_exp_neg_mul lam t₁ T hlam]
    rw [hleft, hright]; ring
  · let g : ℝ → ℝ := fun τ ↦ τ * Real.exp (-lam * τ) * (if τ ≤ t₁ then s₁ else s₂)
    have hcont1 : IntervalIntegrable (fun τ ↦ τ * Real.exp (-lam * τ) * s₁) volume 0 t₁ :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t₁).mul_const s₁
    have hg1 : IntervalIntegrable g volume 0 t₁ :=
      hcont1.congr fun τ hτ ↦ by rw [Set.uIoc_of_le ht1] at hτ; simp [g, hτ.2]
    have hg2 : IntervalIntegrable g volume t₁ T := by
      have hcont : IntervalIntegrable (fun τ ↦ τ * Real.exp (-lam * τ) * s₂) volume t₁ T :=
        (Continuous.intervalIntegrable (by fun_prop) t₁ T).mul_const s₂
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht1T] at hcont ⊢
      exact hcont.congr_fun (fun τ hτ ↦ by simp [g, not_le.mpr hτ.1]) measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
    have hleft :
        (∫ τ in (0 : ℝ)..t₁, g τ) =
          s₁ * ((1 / lam - (t₁ + 1 / lam) * Real.exp (-lam * t₁)) / lam) := by
      have heq : (∫ τ in (0 : ℝ)..t₁, g τ) = ∫ τ in (0 : ℝ)..t₁, τ * Real.exp (-lam * τ) * s₁ :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [Set.uIcc_of_le ht1] at hτ; simp [g, hτ.2]
      rw [heq, intervalIntegral.integral_mul_const, mul_comm _ s₁,
        integral_mul_exp_neg_mul lam 0 t₁ hlam]; simp
    have hright : (∫ τ in t₁..T, g τ) =
        s₂ * (((t₁ + 1 / lam) * Real.exp (-lam * t₁) -
          (T + 1 / lam) * Real.exp (-lam * T)) / lam) := by
      simp only [intervalIntegral.integral_of_le ht1T]
      have heq : (∫ τ in Ioc t₁ T, g τ) = ∫ τ in Ioc t₁ T, τ * Real.exp (-lam * τ) * s₂ :=
        setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by simp [g, not_le.mpr hτ.1]
      rw [heq, ← intervalIntegral.integral_of_le ht1T, intervalIntegral.integral_mul_const,
        mul_comm _ s₂, integral_mul_exp_neg_mul lam t₁ T hlam]
    rw [hleft, hright]; ring

private theorem aestronglyMeasurable_step_fin1 (t₀ a b : ℝ) :
    AEStronglyMeasurable
      (fun τ : ℝ ↦
        if τ ≤ t₀ then EuclideanSpace.single (0 : Fin 1) a
        else EuclideanSpace.single (0 : Fin 1) b)
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun _ : Fin 1 ↦ if τ ≤ t₀ then a else b)) volume :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp_aestronglyMeasurable
      (measurable_pi_iff.mpr fun _ ↦
        Measurable.ite (measurableSet_Iic (a := t₀)) measurable_const
          measurable_const).aestronglyMeasurable
  refine hmeas.congr (ae_of_all _ fun τ ↦ ?_)
  ext i; fin_cases i; dsimp only; split_ifs <;> simp

private theorem mem_attainableSetInf_shear_lower {lam : ℝ} (hlam : 0 < lam) (b : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b 1)) :
    |x₀.ofLp 1| < 1 / lam ∧ shearBoundaryPlus lam b (x₀.ofLp 1) < x₀.ofLp 0 := by
  obtain ⟨T, hT, hxT⟩ := mem_attainableSetInf_iff.mp hx₀
  obtain ⟨u, hu, rfl⟩ := mem_attainableSet_iff_integral.mp hxT
  obtain ⟨hx1, hx2, _, hint1⟩ := shear_exp_neg_mul_integral (lam := lam) (b := b) hT.le hu
  set X₁ := (∫ τ in (0 : ℝ)..T,
    matCLM (NormedSpace.exp ((-τ) • shearMat2 lam) * colVec2 b 1) (u τ)).ofLp 0
  set X₂ := (∫ τ in (0 : ℝ)..T,
    matCLM (NormedSpace.exp ((-τ) • shearMat2 lam) * colVec2 b 1) (u τ)).ofLp 1
  have hw_bdd : ∀ τ ∈ Icc 0 T, |(u τ).ofLp 0| ≤ 1 := fun τ hτ ↦ by
    have := hu.2 τ hτ
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs] at this
  have hX2_abs : |X₂| < 1 / lam := by
    rw [hx2]
    have hle1 : |∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (u τ).ofLp 0| ≤
        ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) := by
      calc |∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (u τ).ofLp 0|
          ≤ ∫ τ in (0 : ℝ)..T, |Real.exp (-lam * τ) * (u τ).ofLp 0| :=
            intervalIntegral.abs_integral_le_integral_abs hT.le
        _ ≤ ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) := by
            refine intervalIntegral.integral_mono_on hT.le hint1.abs
              (Continuous.intervalIntegrable (by fun_prop) 0 T) fun τ hτ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (hw_bdd τ hτ)
    rw [integral_exp_neg_mul lam 0 T hlam.ne', mul_zero, Real.exp_zero] at hle1
    exact hle1.trans_lt (div_lt_div_of_pos_right (by linarith [Real.exp_pos (-lam * T)]) hlam)
  have harg_pos : 0 < (lam * X₂ + 1) / 2 := by
    have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hX2_abs).1 hlam
    rw [mul_neg, mul_one_div_cancel hlam.ne'] at hmul; linarith
  have harg_lt : (lam * X₂ + 1) / 2 < 1 := by
    have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hX2_abs).2 hlam
    rw [mul_one_div_cancel hlam.ne'] at hmul; linarith
  let t₁ : ℝ := -Real.log ((lam * X₂ + 1) / 2) / lam
  have ht1_pos : 0 < t₁ := div_pos (neg_pos.mpr (Real.log_neg harg_pos harg_lt)) hlam
  have hexp_t1 : Real.exp (-lam * t₁) = (lam * X₂ + 1) / 2 := by
    have : -lam * t₁ = Real.log ((lam * X₂ + 1) / 2) := by dsimp only [t₁]; field_simp [hlam.ne']
    rw [this, Real.exp_log harg_pos]
  let M : ℝ := max T t₁ + 1
  have hTM : T ≤ M := (le_max_left T t₁).trans (by linarith)
  have ht1M : t₁ < M := (le_max_right T t₁).trans_lt (by linarith)
  have hM_pos : 0 ≤ M := hT.le.trans hTM
  let u_ext := extendControlByZero T u
  have hu_ext : IsAdmissibleControl M u_ext := hu.extendControlByZero
  obtain ⟨_, _, het, he1⟩ := shear_exp_neg_mul_integral (lam := lam) (b := b) hM_pos hu_ext
  have hu_ext_eq1 :
      (∫ τ in (0 : ℝ)..M, Real.exp (-lam * τ) * (u_ext τ).ofLp 0) =
        ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (u τ).ofLp 0 := by
    have ha := (shear_exp_neg_mul_integral (lam := lam) (b := b) hT.le
      (hu_ext.mono_horizon hTM)).2.2.2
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
  have hu_ext_eqt :
      (∫ τ in (0 : ℝ)..M, τ * Real.exp (-lam * τ) * (u_ext τ).ofLp 0) =
        ∫ τ in (0 : ℝ)..T, τ * Real.exp (-lam * τ) * (u τ).ofLp 0 := by
    have ha := (shear_exp_neg_mul_integral (lam := lam) (b := b) hT.le
      (hu_ext.mono_horizon hTM)).2.2.1
    have hb : IntervalIntegrable (fun τ ↦ τ * Real.exp (-lam * τ) * (u_ext τ).ofLp 0)
        volume T M := by
      have h0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume T M := intervalIntegrable_const
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hTM] at h0 ⊢
      exact h0.congr_fun (fun τ hτ ↦ by simp [u_ext, extendControlByZero_of_gt hτ.1])
        measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
    have h1_eq : (∫ τ in (0 : ℝ)..T, τ * Real.exp (-lam * τ) * (u_ext τ).ofLp 0) =
        ∫ τ in (0 : ℝ)..T, τ * Real.exp (-lam * τ) * (u τ).ofLp 0 :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le hT.le] at hτ; simp [u_ext, extendControlByZero_of_le hτ.2]
    have h2_eq : (∫ τ in T..M, τ * Real.exp (-lam * τ) * (u_ext τ).ofLp 0) = 0 := by
      rw [intervalIntegral.integral_of_le hTM]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
        simp [u_ext, extendControlByZero_of_gt hτ.1]
    rw [h1_eq, h2_eq, add_zero]
  have hX1_ext :
      X₁ = b * X₂ - ∫ τ in (0 : ℝ)..M, τ * Real.exp (-lam * τ) * (u_ext τ).ofLp 0 := by
    rw [hx1, hx2, hu_ext_eqt]
    obtain ⟨_, _, h_t, h_1⟩ := shear_exp_neg_mul_integral (lam := lam) (b := b) hT.le hu
    have hfun : (fun τ ↦ (b - τ) * Real.exp (-lam * τ) * (u τ).ofLp 0) =
        fun τ ↦ b * (Real.exp (-lam * τ) * (u τ).ofLp 0) -
          τ * Real.exp (-lam * τ) * (u τ).ofLp 0 := by ext τ; ring
    rw [hfun, intervalIntegral.integral_sub (h_1.const_mul b) h_t,
      intervalIntegral.integral_const_mul]
  let wStar : ℝ → ℝ := fun τ ↦ if τ ≤ t₁ then -1 else 1
  let vStar : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun τ ↦ if τ ≤ t₁ then EuclideanSpace.single 0 (-1) else EuclideanSpace.single 0 1
  have hvStar_eq (τ : ℝ) : (vStar τ).ofLp 0 = wStar τ := by
    dsimp only [vStar, wStar]; split_ifs <;> simp
  have hvStar_adm : IsAdmissibleControl M vStar :=
    ⟨by dsimp only [vStar]; exact (aestronglyMeasurable_step_fin1 t₁ (-1) 1).restrict,
      fun τ _ ↦ by dsimp only [vStar]; split_ifs <;> simp⟩
  obtain ⟨_, _, hst, hs1⟩ := shear_exp_neg_mul_integral (lam := lam) (b := b) hM_pos hvStar_adm
  obtain ⟨hwStar_1, hwStar_t⟩ := shear_switch_step_integral hlam.ne' ht1_pos.le ht1M.le
  have ht1_eq : t₁ = -Real.log ((lam * X₂ + 1) / 2) / lam := rfl
  have hZStar :
      b * (X₂ - Real.exp (-lam * M) / lam) -
        (∫ τ in (0 : ℝ)..M, τ * Real.exp (-lam * τ) * wStar τ) =
      shearBoundaryPlus lam b X₂ -
        (b - (M + 1 / lam)) * Real.exp (-lam * M) / lam := by
    rw [hwStar_t, hexp_t1, ht1_eq, shearBoundaryPlus]
    field_simp [hlam.ne']; ring
  have hwStar_1' :
      (∫ τ in (0 : ℝ)..M, Real.exp (-lam * τ) * wStar τ) = X₂ - Real.exp (-lam * M) / lam := by
    rw [hwStar_1, hexp_t1]; field_simp [hlam.ne']; ring
  have hs1' : IntervalIntegrable (fun τ ↦ Real.exp (-lam * τ) * wStar τ) volume 0 M :=
    hs1.congr fun τ _ ↦ by simp [hvStar_eq]
  have hst' : IntervalIntegrable (fun τ ↦ τ * Real.exp (-lam * τ) * wStar τ) volume 0 M :=
    hst.congr fun τ _ ↦ by simp [hvStar_eq]
  have hfun : (fun τ ↦ (τ - t₁) * Real.exp (-lam * τ) * ((u_ext τ).ofLp 0 - wStar τ)) =
      fun τ ↦ (τ * Real.exp (-lam * τ) * (u_ext τ).ofLp 0 - τ * Real.exp (-lam * τ) * wStar τ) -
        (t₁ * (Real.exp (-lam * τ) * (u_ext τ).ofLp 0) -
          t₁ * (Real.exp (-lam * τ) * wStar τ)) := by ext τ; ring
  have hint_val :
      (∫ τ in (0 : ℝ)..M, (τ - t₁) * Real.exp (-lam * τ) * ((u_ext τ).ofLp 0 - wStar τ)) =
        shearBoundaryPlus lam b X₂ - X₁ + (M + 1 / lam - t₁) * Real.exp (-lam * M) / lam := by
    rw [hfun, intervalIntegral.integral_sub (het.sub hst')
        ((he1.const_mul t₁).sub (hs1'.const_mul t₁)),
      intervalIntegral.integral_sub het hst',
      intervalIntegral.integral_sub (he1.const_mul t₁) (hs1'.const_mul t₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hu_ext_eq1, ← hx2, hwStar_1']
    linear_combination hX1_ext + hZStar
  have hu_ext_bdd : ∀ τ ∈ Icc 0 M, |(u_ext τ).ofLp 0| ≤ 1 := fun τ hτ ↦ by
    have := hu_ext.2 τ hτ
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs] at this
  have hnonpos : (∫ τ in (0 : ℝ)..M,
      (τ - t₁) * Real.exp (-lam * τ) * ((u_ext τ).ofLp 0 - wStar τ)) ≤ 0 := by
    have hneg_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..M,
        -((τ - t₁) * Real.exp (-lam * τ) * ((u_ext τ).ofLp 0 - wStar τ)) := by
      refine intervalIntegral.integral_nonneg hM_pos fun τ hτ ↦ ?_
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hu_ext_bdd τ hτ)
      dsimp only [wStar]; split_ifs with hτt1
      · have hprod : (τ - t₁) * Real.exp (-lam * τ) * ((u_ext τ).ofLp 0 - -1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le) (by linarith)
        linarith
      · have hprod : (τ - t₁) * Real.exp (-lam * τ) * ((u_ext τ).ofLp 0 - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by linarith [not_le.mp hτt1]) (Real.exp_pos _).le) (by linarith)
        linarith
    rw [intervalIntegral.integral_neg] at hneg_nonneg
    linarith
  have hrem_pos : 0 < (M + 1 / lam - t₁) * Real.exp (-lam * M) / lam := by
    have h1 : 0 < 1 / lam := div_pos one_pos hlam
    exact div_pos (mul_pos (by linarith) (Real.exp_pos _)) hlam
  exact ⟨hX2_abs, by linarith⟩

/-- **Theorem 8 (`L1.tex:847–852`)**: exact characterization of the global attainable region
`attainableSetInf (shearMat2 lam) (colVec2 b 1)` for `0 < lam` and `b ∈ ℝ`. -/
theorem mem_attainableSetInf_shear_iff {lam : ℝ} (hlam : 0 < lam) (b : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b 1) ↔
      |x₀.ofLp 1| < 1 / lam ∧
      shearBoundaryPlus lam b (x₀.ofLp 1) < x₀.ofLp 0 ∧
      x₀.ofLp 0 < shearBoundaryMinus lam b (x₀.ofLp 1) := by
  have hsymm (z : ℝ) : shearBoundaryPlus lam b (-z) = -shearBoundaryMinus lam b z := by
    simp only [shearBoundaryPlus, shearBoundaryMinus]; ring_nf
  constructor
  · intro hx₀
    obtain ⟨habs, hlo⟩ := mem_attainableSetInf_shear_lower hlam b hx₀
    have hneg_mem : -x₀ ∈ attainableSetInf (shearMat2 lam) (colVec2 b 1) := by
      obtain ⟨T, hT, hxT⟩ := mem_attainableSetInf_iff.mp hx₀
      exact mem_attainableSetInf_iff.mpr ⟨T, hT, neg_mem_attainableSet hxT⟩
    obtain ⟨_, hup⟩ := mem_attainableSetInf_shear_lower hlam b hneg_mem
    simp only [PiLp.neg_apply] at hup
    rw [hsymm] at hup
    exact ⟨habs, hlo, by linarith⟩
  · rintro ⟨habs, hlo, hup⟩
    set x₁ := x₀.ofLp 0; set x₂ := x₀.ofLp 1
    set cP := shearBoundaryPlus lam b x₂
    set cM := shearBoundaryMinus lam b x₂
    let ε : ℝ := min (x₁ - cP) (cM - x₁) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith [lt_min (sub_pos.mpr hlo) (sub_pos.mpr hup)]
    have harg1 : 0 < (lam * x₂ + 1) / 2 := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp habs).1 hlam
      rw [mul_neg, mul_one_div_cancel hlam.ne'] at this; linarith
    have harg1_lt : (lam * x₂ + 1) / 2 < 1 := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp habs).2 hlam
      rw [mul_one_div_cancel hlam.ne'] at this; linarith
    have harg2 : 0 < (1 - lam * x₂) / 2 := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp habs).2 hlam
      rw [mul_one_div_cancel hlam.ne'] at this; linarith
    have harg2_lt : (1 - lam * x₂) / 2 < 1 := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp habs).1 hlam
      rw [mul_neg, mul_one_div_cancel hlam.ne'] at this; linarith
    let s₁ : ℝ → ℝ := fun T ↦ x₂ + Real.exp (-lam * T) / lam
    let s₂ : ℝ → ℝ := fun T ↦ x₂ - Real.exp (-lam * T) / lam
    have hexp_lim : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have hs1_lim : Tendsto s₁ atTop (𝓝 x₂) := by
      simpa [s₁] using tendsto_const_nhds.add (hexp_lim.div_const lam)
    have hs2_lim : Tendsto s₂ atTop (𝓝 x₂) := by
      simpa [s₂] using tendsto_const_nhds.sub (hexp_lim.div_const lam)
    have hcontP : ContinuousAt (shearBoundaryPlus lam b) x₂ := by
      have h1 : ContinuousAt (fun z : ℝ ↦ (lam * z + 1) / 2) x₂ := by fun_prop
      have hlog : ContinuousAt (fun z : ℝ ↦ Real.log ((lam * z + 1) / 2)) x₂ :=
        ContinuousAt.comp (g := Real.log) (f := fun z : ℝ ↦ (lam * z + 1) / 2)
          (Real.continuousAt_log harg1.ne') h1
      have h2 : ContinuousAt (fun z : ℝ ↦ (lam * z + 1) *
          (lam * b - 1 + Real.log ((lam * z + 1) / 2)) / lam ^ 2) x₂ :=
        ((by fun_prop : ContinuousAt (fun z : ℝ ↦ lam * z + 1) x₂).mul
          (continuousAt_const.add hlog)).div_const (lam ^ 2)
      exact continuousAt_const.add h2
    have hcontM : ContinuousAt (shearBoundaryMinus lam b) x₂ := by
      have h1 : ContinuousAt (fun z : ℝ ↦ (1 - lam * z) / 2) x₂ := by fun_prop
      have hlog : ContinuousAt (fun z : ℝ ↦ Real.log ((1 - lam * z) / 2)) x₂ :=
        ContinuousAt.comp (g := Real.log) (f := fun z : ℝ ↦ (1 - lam * z) / 2)
          (Real.continuousAt_log harg2.ne') h1
      have h2 : ContinuousAt (fun z : ℝ ↦ (lam * z - 1) *
          (lam * b - 1 + Real.log ((1 - lam * z) / 2)) / lam ^ 2) x₂ :=
        ((by fun_prop : ContinuousAt (fun z : ℝ ↦ lam * z - 1) x₂).mul
          (continuousAt_const.add hlog)).div_const (lam ^ 2)
      exact continuousAt_const.add h2
    let t₁_fn : ℝ → ℝ := fun s ↦ -Real.log ((lam * s + 1) / 2) / lam
    let t₂_fn : ℝ → ℝ := fun s ↦ -Real.log ((1 - lam * s) / 2) / lam
    have hcont_t1 : ContinuousAt t₁_fn x₂ := by
      have h1 : ContinuousAt (fun z : ℝ ↦ (lam * z + 1) / 2) x₂ := by fun_prop
      have hlog : ContinuousAt (fun z : ℝ ↦ Real.log ((lam * z + 1) / 2)) x₂ :=
        ContinuousAt.comp (g := Real.log) (f := fun z : ℝ ↦ (lam * z + 1) / 2)
          (Real.continuousAt_log harg1.ne') h1
      exact hlog.neg.div_const lam
    have hcont_t2 : ContinuousAt t₂_fn x₂ := by
      have h1 : ContinuousAt (fun z : ℝ ↦ (1 - lam * z) / 2) x₂ := by fun_prop
      have hlog : ContinuousAt (fun z : ℝ ↦ Real.log ((1 - lam * z) / 2)) x₂ :=
        ContinuousAt.comp (g := Real.log) (f := fun z : ℝ ↦ (1 - lam * z) / 2)
          (Real.continuousAt_log harg2.ne') h1
      exact hlog.neg.div_const lam
    have hev_t1 : ∀ᶠ T in atTop,
        0 < t₁_fn (s₁ T) ∧ t₁_fn (s₁ T) < T ∧ 0 < (lam * s₁ T + 1) / 2 := by
      have h1_ev : ∀ᶠ T in atTop, t₁_fn (s₁ T) < t₁_fn x₂ + 1 :=
        (hcont_t1.tendsto.comp hs1_lim).eventually (gt_mem_nhds (by linarith))
      have h2_ev : ∀ᶠ T in atTop, 0 < (lam * s₁ T + 1) / 2 ∧ (lam * s₁ T + 1) / 2 < 1 :=
        ((tendsto_const_nhds.mul hs1_lim |>.add tendsto_const_nhds).div_const 2).eventually
          (Ioo_mem_nhds harg1 harg1_lt)
      filter_upwards [h1_ev, h2_ev, eventually_ge_atTop (max (t₁_fn x₂ + 1) 1)] with
        T hT1 hT2 hTbig
      exact ⟨div_pos (neg_pos.mpr (Real.log_neg hT2.1 hT2.2)) hlam,
        hT1.trans_le ((le_max_left _ _).trans hTbig), hT2.1⟩
    have hev_t2 : ∀ᶠ T in atTop,
        0 < t₂_fn (s₂ T) ∧ t₂_fn (s₂ T) < T ∧ 0 < (1 - lam * s₂ T) / 2 := by
      have h1_ev : ∀ᶠ T in atTop, t₂_fn (s₂ T) < t₂_fn x₂ + 1 :=
        (hcont_t2.tendsto.comp hs2_lim).eventually (gt_mem_nhds (by linarith))
      have h2_ev : ∀ᶠ T in atTop, 0 < (1 - lam * s₂ T) / 2 ∧ (1 - lam * s₂ T) / 2 < 1 :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hs2_lim)).div_const 2).eventually
          (Ioo_mem_nhds harg2 harg2_lt)
      filter_upwards [h1_ev, h2_ev, eventually_ge_atTop (max (t₂_fn x₂ + 1) 1)] with
        T hT1 hT2 hTbig
      exact ⟨div_pos (neg_pos.mpr (Real.log_neg hT2.1 hT2.2)) hlam,
        hT1.trans_le ((le_max_left _ _).trans hTbig), hT2.1⟩
    let x1P_fn : ℝ → ℝ := fun T ↦
      shearBoundaryPlus lam b (s₁ T) - (b - (T + 1 / lam)) * Real.exp (-lam * T) / lam
    let x1M_fn : ℝ → ℝ := fun T ↦
      shearBoundaryMinus lam b (s₂ T) + (b - (T + 1 / lam)) * Real.exp (-lam * T) / lam
    have hrem_lim : Tendsto
        (fun T : ℝ ↦ (b - (T + 1 / lam)) * Real.exp (-lam * T) / lam) atTop (𝓝 0) := by
      have ht_pow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hlam)
      have ht_lin : Tendsto (fun T : ℝ ↦ (1 / lam ^ 2) * ((lam * T) ^ 1 * Real.exp (-(lam * T))))
          atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def, id_eq] using ht_pow.const_mul (1 / lam ^ 2)
      have ht_c : Tendsto (fun T : ℝ ↦ ((b - 1 / lam) / lam) * Real.exp (-lam * T))
          atTop (𝓝 0) := by simpa using hexp_lim.const_mul ((b - 1 / lam) / lam)
      have hsub := ht_c.sub ht_lin
      rw [sub_zero] at hsub
      refine hsub.congr fun T ↦ ?_
      rw [pow_one, show -(lam * T) = -lam * T by ring]; field_simp [hlam.ne']; ring
    have hx1P_lim : Tendsto x1P_fn atTop (𝓝 cP) := by
      simpa [x1P_fn, cP] using (hcontP.tendsto.comp hs1_lim).sub hrem_lim
    have hx1M_lim : Tendsto x1M_fn atTop (𝓝 cM) := by
      simpa [x1M_fn, cM] using (hcontM.tendsto.comp hs2_lim).add hrem_lim
    obtain ⟨T, hTpos, ht1b, ht2b, hx1P_close, hx1M_close⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and
        (hev_t1.and (hev_t2.and
          ((eventually_atTop.mpr (Metric.tendsto_atTop.mp hx1P_lim ε hε)).and
            (eventually_atTop.mpr (Metric.tendsto_atTop.mp hx1M_lim ε hε)))))).exists
    let t₁ := t₁_fn (s₁ T)
    let t₂ := t₂_fn (s₂ T)
    let uP : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun τ ↦ if τ ≤ t₁ then EuclideanSpace.single 0 (-1) else EuclideanSpace.single 0 1
    let uM : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun τ ↦ if τ ≤ t₂ then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)
    have huP_adm : IsAdmissibleControl T uP :=
      ⟨by dsimp only [uP]; exact (aestronglyMeasurable_step_fin1 t₁ (-1) 1).restrict,
        fun τ _ ↦ by dsimp only [uP]; split_ifs <;> simp⟩
    have huM_adm : IsAdmissibleControl T uM :=
      ⟨by dsimp only [uM]; exact (aestronglyMeasurable_step_fin1 t₂ 1 (-1)).restrict,
        fun τ _ ↦ by dsimp only [uM]; split_ifs <;> simp⟩
    have hexp_t1 : Real.exp (-lam * t₁) = (lam * s₁ T + 1) / 2 := by
      have : -lam * t₁ = Real.log ((lam * s₁ T + 1) / 2) := by
        dsimp only [t₁, t₁_fn]; field_simp [hlam.ne']
      rw [this, Real.exp_log ht1b.2.2]
    have hexp_t2 : Real.exp (-lam * t₂) = (1 - lam * s₂ T) / 2 := by
      have : -lam * t₂ = Real.log ((1 - lam * s₂ T) / 2) := by
        dsimp only [t₂, t₂_fn]; field_simp [hlam.ne']
      rw [this, Real.exp_log ht2b.2.2]
    let qP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x1P_fn T, x₂]
    let qM : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x1M_fn T, x₂]
    have hqP0 : qP.ofLp 0 = x1P_fn T := rfl
    have hqP1 : qP.ofLp 1 = x₂ := rfl
    have hqM0 : qM.ofLp 0 = x1M_fn T := rfl
    have hqM1 : qM.ofLp 1 = x₂ := rfl
    have hqP_mem : qP ∈ attainableSet (shearMat2 lam) (colVec2 b 1) T := by
      refine mem_attainableSet_iff_integral.mpr ⟨uP, huP_adm, ?_⟩
      obtain ⟨hI0, hI1, hIt, hI_1⟩ :=
        shear_exp_neg_mul_integral (lam := lam) (b := b) hTpos.le huP_adm
      obtain ⟨hstep1, hstept⟩ :=
        shear_switch_step_integral (t₁ := t₁) (s₁ := -1) (s₂ := 1) hlam.ne' ht1b.1.le ht1b.2.1.le
      have hu_of (τ : ℝ) : (uP τ).ofLp 0 = if τ ≤ t₁ then -1 else 1 := by
        dsimp only [uP]; split_ifs <;> simp
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [hI0, hqP0]
        have hfun : (fun τ ↦ (b - τ) * Real.exp (-lam * τ) * (uP τ).ofLp 0) =
            fun τ ↦ b * (Real.exp (-lam * τ) * (uP τ).ofLp 0) -
              τ * Real.exp (-lam * τ) * (uP τ).ofLp 0 := by ext τ; ring
        rw [hfun, intervalIntegral.integral_sub (hI_1.const_mul b) hIt,
          intervalIntegral.integral_const_mul]
        simp_rw [hu_of, hstep1, hstept, hexp_t1]
        have ht1_def : t₁ = -Real.log ((lam * s₁ T + 1) / 2) / lam := rfl
        rw [ht1_def]; dsimp only [x1P_fn, shearBoundaryPlus, s₁]
        field_simp [hlam.ne']; ring
      · simp only [Fin.mk_one]; rw [hI1, hqP1]
        simp_rw [hu_of, hstep1, hexp_t1]
        dsimp only [s₁]; field_simp [hlam.ne']; ring
    have hqM_mem : qM ∈ attainableSet (shearMat2 lam) (colVec2 b 1) T := by
      refine mem_attainableSet_iff_integral.mpr ⟨uM, huM_adm, ?_⟩
      obtain ⟨hI0, hI1, hIt, hI_1⟩ :=
        shear_exp_neg_mul_integral (lam := lam) (b := b) hTpos.le huM_adm
      obtain ⟨hstep1, hstept⟩ :=
        shear_switch_step_integral (t₁ := t₂) (s₁ := 1) (s₂ := -1) hlam.ne' ht2b.1.le ht2b.2.1.le
      have hu_of (τ : ℝ) : (uM τ).ofLp 0 = if τ ≤ t₂ then 1 else -1 := by
        dsimp only [uM]; split_ifs <;> simp
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [hI0, hqM0]
        have hfun : (fun τ ↦ (b - τ) * Real.exp (-lam * τ) * (uM τ).ofLp 0) =
            fun τ ↦ b * (Real.exp (-lam * τ) * (uM τ).ofLp 0) -
              τ * Real.exp (-lam * τ) * (uM τ).ofLp 0 := by ext τ; ring
        rw [hfun, intervalIntegral.integral_sub (hI_1.const_mul b) hIt,
          intervalIntegral.integral_const_mul]
        simp_rw [hu_of, hstep1, hstept, hexp_t2]
        have ht2_def : t₂ = -Real.log ((1 - lam * s₂ T) / 2) / lam := rfl
        rw [ht2_def]; dsimp only [x1M_fn, shearBoundaryMinus, s₂]
        field_simp [hlam.ne']; ring
      · simp only [Fin.mk_one]; rw [hI1, hqM1]
        simp_rw [hu_of, hstep1, hexp_t2]
        dsimp only [s₂]; field_simp [hlam.ne']; ring
    have hx1P_b := abs_lt.mp hx1P_close
    have hx1M_b := abs_lt.mp hx1M_close
    dsimp only [ε] at hx1P_b hx1M_b
    have hlo' : x1P_fn T < x₁ := by linarith [min_le_left (x₁ - cP) (cM - x₁)]
    have hhi' : x₁ < x1M_fn T := by linarith [min_le_right (x₁ - cP) (cM - x₁)]
    let α := (x1M_fn T - x₁) / (x1M_fn T - x1P_fn T)
    let β := (x₁ - x1P_fn T) / (x1M_fn T - x1P_fn T)
    have hden : 0 < x1M_fn T - x1P_fn T := by linarith
    have hα : 0 ≤ α := div_nonneg (by linarith) hden.le
    have hβ : 0 ≤ β := div_nonneg (by linarith) hden.le
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hden.ne']; ring
    have hcomb : α • qP + β • qM = x₀ := by
      ext i; fin_cases i <;> dsimp
      · simp only [qP, qM, Matrix.cons_val_zero]
        dsimp only [α, β, x₁]; field_simp [hden.ne']; ring
      · simp only [qP, qM, Matrix.cons_val_one, Matrix.cons_val_zero, x₂]
        calc α * x₀.ofLp 1 + β * x₀.ofLp 1 = (α + β) * x₀.ofLp 1 := by ring
          _ = x₀.ofLp 1 := by rw [hαβ, one_mul]
    rw [← hcomb]
    exact mem_attainableSetInf_iff.mpr ⟨T, hTpos,
      (convex_attainableSet (shearMat2 lam) (colVec2 b 1) hTpos.le) hqP_mem hqM_mem hα hβ hαβ⟩

/-- **Theorem 8 (`L1.tex:848`)**: the global attainable set `attainableSetInf` for the second
hyperbolic case is open in `ℝ²`. -/
theorem isOpen_attainableSetInf_shear {lam : ℝ} (hlam : 0 < lam) (b : ℝ) :
    IsOpen (attainableSetInf (shearMat2 lam) (colVec2 b 1)) := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  obtain ⟨habs, hlo, hup⟩ := (mem_attainableSetInf_shear_iff hlam b x₀).mp hx₀
  have harg1 : 0 < (lam * x₀.ofLp 1 + 1) / 2 := by
    have := mul_lt_mul_of_pos_left (abs_lt.mp habs).1 hlam
    rw [mul_neg, mul_one_div_cancel hlam.ne'] at this; linarith
  have harg2 : 0 < (1 - lam * x₀.ofLp 1) / 2 := by
    have := mul_lt_mul_of_pos_left (abs_lt.mp habs).2 hlam
    rw [mul_one_div_cancel hlam.ne'] at this; linarith
  let pr0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0
  let pr1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 1
  have hpr0 : Continuous pr0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hpr1 : Continuous pr1 :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hcontP : ContinuousAt (fun x ↦ shearBoundaryPlus lam b (x.ofLp 1)) x₀ := by
    have h1 : ContinuousAt (fun z : ℝ ↦ (lam * z + 1) / 2) (pr1 x₀) := by fun_prop
    have hlog : ContinuousAt (fun z : ℝ ↦ Real.log ((lam * z + 1) / 2)) (pr1 x₀) :=
      ContinuousAt.comp (g := Real.log) (f := fun z : ℝ ↦ (lam * z + 1) / 2)
        (Real.continuousAt_log harg1.ne') h1
    have h2 : ContinuousAt (fun z : ℝ ↦ (lam * z + 1) *
        (lam * b - 1 + Real.log ((lam * z + 1) / 2)) / lam ^ 2) (pr1 x₀) :=
      ((by fun_prop : ContinuousAt (fun z : ℝ ↦ lam * z + 1) (pr1 x₀)).mul
        (continuousAt_const.add hlog)).div_const (lam ^ 2)
    exact (continuousAt_const.add h2).comp hpr1.continuousAt
  have hcontM : ContinuousAt (fun x ↦ shearBoundaryMinus lam b (x.ofLp 1)) x₀ := by
    have h1 : ContinuousAt (fun z : ℝ ↦ (1 - lam * z) / 2) (pr1 x₀) := by fun_prop
    have hlog : ContinuousAt (fun z : ℝ ↦ Real.log ((1 - lam * z) / 2)) (pr1 x₀) :=
      ContinuousAt.comp (g := Real.log) (f := fun z : ℝ ↦ (1 - lam * z) / 2)
        (Real.continuousAt_log harg2.ne') h1
    have h2 : ContinuousAt (fun z : ℝ ↦ (lam * z - 1) *
        (lam * b - 1 + Real.log ((1 - lam * z) / 2)) / lam ^ 2) (pr1 x₀) :=
      ((by fun_prop : ContinuousAt (fun z : ℝ ↦ lam * z - 1) (pr1 x₀)).mul
        (continuousAt_const.add hlog)).div_const (lam ^ 2)
    exact (continuousAt_const.add h2).comp hpr1.continuousAt
  have hev1 : ∀ᶠ x in 𝓝 x₀, |x.ofLp 1| < 1 / lam :=
    hpr1.continuousAt.abs.eventually (gt_mem_nhds habs)
  have hev2 : ∀ᶠ x in 𝓝 x₀, shearBoundaryPlus lam b (x.ofLp 1) < x.ofLp 0 :=
    (hpr0.continuousAt.sub hcontP).eventually (lt_mem_nhds (sub_pos.mpr hlo)) |>.mono
      fun _ h ↦ sub_pos.mp h
  have hev3 : ∀ᶠ x in 𝓝 x₀, x.ofLp 0 < shearBoundaryMinus lam b (x.ofLp 1) :=
    (hcontM.sub hpr0.continuousAt).eventually (lt_mem_nhds (sub_pos.mpr hup)) |>.mono
      fun _ h ↦ sub_pos.mp h
  filter_upwards [hev1, hev2, hev3] with x hx1 hx2 hx3
  exact (mem_attainableSetInf_shear_iff hlam b x).mpr ⟨hx1, hx2, hx3⟩

private theorem stateTrajectory_shear_const {lam b T c : ℝ} (hlam : lam ≠ 0) (hT : 0 ≤ T)
    (hc : |c| ≤ 1) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (stateTrajectory (shearMat2 lam) (colVec2 b 1) x₀
        (fun _ ↦ EuclideanSpace.single 0 c) T).ofLp 0 =
      Real.exp (lam * T) * (x₀.ofLp 0 + T * x₀.ofLp 1) +
        c * ((b - 1 / lam) * (Real.exp (lam * T) - 1) + T * Real.exp (lam * T)) / lam ∧
    (stateTrajectory (shearMat2 lam) (colVec2 b 1) x₀
        (fun _ ↦ EuclideanSpace.single 0 c) T).ofLp 1 =
      Real.exp (lam * T) * x₀.ofLp 1 + c * (Real.exp (lam * T) - 1) / lam := by
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 c
  have hu : IsAdmissibleControl T u :=
    ⟨aestronglyMeasurable_const, fun _ _ ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]; simpa [u] using hc⟩
  obtain ⟨hI0, hI1, hIt, hI_1⟩ := shear_exp_neg_mul_integral (lam := lam) (b := b) hT hu
  have hu_of (τ : ℝ) : (u τ).ofLp 0 = c := by simp [u]
  have hint1 : (∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * (u τ).ofLp 0) =
      c * ((1 - Real.exp (-lam * T)) / lam) := by
    simp_rw [hu_of]; rw [intervalIntegral.integral_mul_const, mul_comm _ c,
      integral_exp_neg_mul lam 0 T hlam]; simp
  have hintt : (∫ τ in (0 : ℝ)..T, τ * Real.exp (-lam * τ) * (u τ).ofLp 0) =
      c * ((1 / lam - (T + 1 / lam) * Real.exp (-lam * T)) / lam) := by
    simp_rw [hu_of]; rw [intervalIntegral.integral_mul_const, mul_comm _ c,
      integral_mul_exp_neg_mul lam 0 T hlam]; simp
  have hint0 : (∫ τ in (0 : ℝ)..T, (b - τ) * Real.exp (-lam * τ) * (u τ).ofLp 0) =
      b * (c * ((1 - Real.exp (-lam * T)) / lam)) -
        c * ((1 / lam - (T + 1 / lam) * Real.exp (-lam * T)) / lam) := by
    have hfun : (fun τ ↦ (b - τ) * Real.exp (-lam * τ) * (u τ).ofLp 0) =
        fun τ ↦ b * (Real.exp (-lam * τ) * (u τ).ofLp 0) -
          τ * Real.exp (-lam * τ) * (u τ).ofLp 0 := by ext τ; ring
    rw [hfun, intervalIntegral.integral_sub (hI_1.const_mul b) hIt,
      intervalIntegral.integral_const_mul, hint1, hintt]
  have he : Real.exp (lam * T) * Real.exp (-lam * T) = 1 := by rw [← Real.exp_add]; simp
  rw [stateTrajectory_def, exp_smul_shearMat2]
  refine ⟨?_, ?_⟩
  · rw [matCLM_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, and_self, PiLp.add_apply, mul_comm T lam]
    rw [hI0, hI1, hint0, hint1]
    calc Real.exp (lam * T) * (x₀.ofLp 0 + (b * (c * ((1 - Real.exp (-lam * T)) / lam)) -
            c * ((1 / lam - (T + 1 / lam) * Real.exp (-lam * T)) / lam))) +
          T * Real.exp (lam * T) * (x₀.ofLp 1 + c * ((1 - Real.exp (-lam * T)) / lam))
        = Real.exp (lam * T) * (x₀.ofLp 0 + T * x₀.ofLp 1) +
            c * ((b - 1 / lam + T) * Real.exp (lam * T) +
              (1 / lam - b) * (Real.exp (lam * T) * Real.exp (-lam * T))) / lam := by
          field_simp [hlam]; ring
      _ = Real.exp (lam * T) * (x₀.ofLp 0 + T * x₀.ofLp 1) +
            c * ((b - 1 / lam) * (Real.exp (lam * T) - 1) + T * Real.exp (lam * T)) / lam := by
          rw [he]; ring
  · rw [matCLM_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      one_ne_zero, false_and, ↓reduceIte, zero_mul, zero_add, PiLp.add_apply, mul_comm T lam]
    rw [hI1, hint1]
    calc Real.exp (lam * T) * (x₀.ofLp 1 + c * ((1 - Real.exp (-lam * T)) / lam))
        = Real.exp (lam * T) * x₀.ofLp 1 +
            c * (Real.exp (lam * T) - Real.exp (lam * T) * Real.exp (-lam * T)) / lam := by ring
      _ = Real.exp (lam * T) * x₀.ofLp 1 + c * (Real.exp (lam * T) - 1) / lam := by rw [he]

/-- Every point on `𝒞_{0,+1}` (`x₂ ∈ (-1/λ, 0]`) reaches `0` under constant control `u ≡ +1`
(`L1.tex:853–855`). -/
theorem stateTrajectory_shear_switch0Plus1_eq_zero {lam b x₂ : ℝ} (hlam : 0 < lam)
    (hx_lo : -1 / lam < x₂) (hx_hi : x₂ ≤ 0) :
    let T := -Real.log (lam * x₂ + 1) / lam
    0 ≤ T ∧ stateTrajectory (shearMat2 lam) (colVec2 b 1)
      (WithLp.toLp 2 ![shearSwitch0Plus1 lam b x₂, x₂])
      (fun _ ↦ EuclideanSpace.single 0 1) T = 0 := by
  intro T
  have harg_pos : 0 < lam * x₂ + 1 := by
    have := mul_lt_mul_of_pos_left hx_lo hlam
    rw [mul_div_cancel₀ _ hlam.ne'] at this; linarith
  have harg_le : lam * x₂ + 1 ≤ 1 := by nlinarith
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)) hlam.le
  have hlamT : lam * T = -Real.log (lam * x₂ + 1) := by dsimp only [T]; field_simp [hlam.ne']
  have hexp : Real.exp (lam * T) = (lam * x₂ + 1)⁻¹ := by
    rw [hlamT, Real.exp_neg, Real.exp_log harg_pos]
  obtain ⟨hc0, hc1⟩ := stateTrajectory_shear_const (b := b) (c := 1) hlam.ne' hT (by norm_num)
    (WithLp.toLp 2 ![shearSwitch0Plus1 lam b x₂, x₂])
  refine ⟨hT, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.zero_apply]
    rw [hc0, hexp]; dsimp only [T]
    simp only [shearSwitch0Plus1, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hlam.ne', harg_pos.ne']; ring
  · simp only [Fin.isValue, Fin.mk_one, PiLp.zero_apply]
    rw [hc1, hexp]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hlam.ne', harg_pos.ne']; ring

/-- Every point on `𝒞_{0,-1}` (`x₂ ∈ [0, 1/λ)`) reaches `0` under constant control `u ≡ -1`
(`L1.tex:853–856`). -/
theorem stateTrajectory_shear_switch0Minus1_eq_zero {lam b x₂ : ℝ} (hlam : 0 < lam)
    (hx_lo : 0 ≤ x₂) (hx_hi : x₂ < 1 / lam) :
    let T := -Real.log (1 - lam * x₂) / lam
    0 ≤ T ∧ stateTrajectory (shearMat2 lam) (colVec2 b 1)
      (WithLp.toLp 2 ![shearSwitch0Minus1 lam b x₂, x₂])
      (fun _ ↦ EuclideanSpace.single 0 (-1)) T = 0 := by
  intro T
  have harg_pos : 0 < 1 - lam * x₂ := by
    have := mul_lt_mul_of_pos_left hx_hi hlam
    rw [mul_one_div_cancel hlam.ne'] at this; linarith
  have harg_le : 1 - lam * x₂ ≤ 1 := by nlinarith
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)) hlam.le
  have hlamT : lam * T = -Real.log (1 - lam * x₂) := by dsimp only [T]; field_simp [hlam.ne']
  have hexp : Real.exp (lam * T) = (1 - lam * x₂)⁻¹ := by
    rw [hlamT, Real.exp_neg, Real.exp_log harg_pos]
  obtain ⟨hc0, hc1⟩ := stateTrajectory_shear_const (b := b) (c := -1) hlam.ne' hT (by norm_num)
    (WithLp.toLp 2 ![shearSwitch0Minus1 lam b x₂, x₂])
  refine ⟨hT, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.zero_apply]
    rw [hc0, hexp]; dsimp only [T]
    simp only [shearSwitch0Minus1, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hlam.ne', harg_pos.ne']; ring
  · simp only [Fin.isValue, Fin.mk_one, PiLp.zero_apply]
    rw [hc1, hexp]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hlam.ne', harg_pos.ne']; ring

/-- Under zero control `u ≡ 0`, trajectories starting on `𝒞_{+1,0}` (`x₂ ∈ (0, 1/λ]`) stay on
`𝒞_{+1,0}` and reach `((b - 1/λ)/λ, 1/λ)` (`L1.tex:858–860`). -/
theorem stateTrajectory_shear_switchPlus10_zero {lam b x₂ : ℝ} (hlam : 0 < lam)
    (hx_lo : 0 < x₂) (hx_hi : x₂ ≤ 1 / lam) :
    let T := -Real.log (lam * x₂) / lam
    0 ≤ T ∧
    (∀ t : ℝ, 0 ≤ t →
      let y := stateTrajectory (shearMat2 lam) (colVec2 b 1)
        (WithLp.toLp 2 ![shearSwitchPlus10 lam b x₂, x₂]) 0 t
      y.ofLp 0 = shearSwitchPlus10 lam b (y.ofLp 1)) ∧
    stateTrajectory (shearMat2 lam) (colVec2 b 1)
      (WithLp.toLp 2 ![shearSwitchPlus10 lam b x₂, x₂]) 0 T =
      WithLp.toLp 2 ![(b - 1 / lam) / lam, 1 / lam] := by
  intro T
  have harg_pos : 0 < lam * x₂ := mul_pos hlam hx_lo
  have harg_le : lam * x₂ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hx_hi hlam.le
    rwa [mul_one_div_cancel hlam.ne'] at this
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)) hlam.le
  have h0_eq : (0 : ℝ → EuclideanSpace ℝ (Fin 1)) = fun _ ↦ EuclideanSpace.single 0 0 := by
    ext t j; simp
  refine ⟨hT, fun t ht ↦ ?_, ?_⟩
  · intro y
    obtain ⟨hc0, hc1⟩ := stateTrajectory_shear_const (b := b) (c := 0) hlam.ne' ht (by norm_num)
      (WithLp.toLp 2 ![shearSwitchPlus10 lam b x₂, x₂])
    rw [← h0_eq] at hc0 hc1
    dsimp only [y]
    rw [hc0, hc1]
    simp only [shearSwitchPlus10, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_div,
      add_zero]
    rw [show lam * (Real.exp (lam * t) * x₂) = Real.exp (lam * t) * (lam * x₂) by ring,
      Real.log_mul (Real.exp_ne_zero _) harg_pos.ne', Real.log_exp]
    field_simp [hlam.ne']; ring
  · obtain ⟨hc0, hc1⟩ := stateTrajectory_shear_const (b := b) (c := 0) hlam.ne' hT (by norm_num)
      (WithLp.toLp 2 ![shearSwitchPlus10 lam b x₂, x₂])
    rw [← h0_eq] at hc0 hc1
    have hlamT : lam * T = -Real.log (lam * x₂) := by dsimp only [T]; field_simp [hlam.ne']
    have hexp : Real.exp (lam * T) = (lam * x₂)⁻¹ := by
      rw [hlamT, Real.exp_neg, Real.exp_log harg_pos]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hc0, hexp]; dsimp only [T]
      simp only [shearSwitchPlus10, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_div,
        add_zero]
      field_simp [hlam.ne', hx_lo.ne]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hc1, hexp]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_div, add_zero]
      field_simp [hlam.ne', hx_lo.ne]

/-- Under zero control `u ≡ 0`, trajectories starting on `𝒞_{-1,0}` (`x₂ ∈ [-1/λ, 0)`) stay on
`𝒞_{-1,0}` and reach `(-(b - 1/λ)/λ, -1/λ)` (`L1.tex:858–860`). -/
theorem stateTrajectory_shear_switchMinus10_zero {lam b x₂ : ℝ} (hlam : 0 < lam)
    (hx_lo : -1 / lam ≤ x₂) (hx_hi : x₂ < 0) :
    let T := -Real.log (-lam * x₂) / lam
    0 ≤ T ∧
    (∀ t : ℝ, 0 ≤ t →
      let y := stateTrajectory (shearMat2 lam) (colVec2 b 1)
        (WithLp.toLp 2 ![shearSwitchMinus10 lam b x₂, x₂]) 0 t
      y.ofLp 0 = shearSwitchMinus10 lam b (y.ofLp 1)) ∧
    stateTrajectory (shearMat2 lam) (colVec2 b 1)
      (WithLp.toLp 2 ![shearSwitchMinus10 lam b x₂, x₂]) 0 T =
      WithLp.toLp 2 ![-(b - 1 / lam) / lam, -1 / lam] := by
  intro T
  have harg_pos : 0 < -lam * x₂ := by nlinarith
  have harg_le : -lam * x₂ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hx_lo hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at this; linarith
  have hT : 0 ≤ T := div_nonneg (neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)) hlam.le
  have h0_eq : (0 : ℝ → EuclideanSpace ℝ (Fin 1)) = fun _ ↦ EuclideanSpace.single 0 0 := by
    ext t j; simp
  refine ⟨hT, fun t ht ↦ ?_, ?_⟩
  · intro y
    obtain ⟨hc0, hc1⟩ := stateTrajectory_shear_const (b := b) (c := 0) hlam.ne' ht (by norm_num)
      (WithLp.toLp 2 ![shearSwitchMinus10 lam b x₂, x₂])
    rw [← h0_eq] at hc0 hc1
    dsimp only [y]
    rw [hc0, hc1]
    simp only [shearSwitchMinus10, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_div,
      add_zero]
    rw [show -lam * (Real.exp (lam * t) * x₂) = Real.exp (lam * t) * (-lam * x₂) by ring,
      Real.log_mul (Real.exp_ne_zero _) harg_pos.ne', Real.log_exp]
    field_simp [hlam.ne']; ring
  · obtain ⟨hc0, hc1⟩ := stateTrajectory_shear_const (b := b) (c := 0) hlam.ne' hT (by norm_num)
      (WithLp.toLp 2 ![shearSwitchMinus10 lam b x₂, x₂])
    rw [← h0_eq] at hc0 hc1
    have hlamT : lam * T = -Real.log (-lam * x₂) := by dsimp only [T]; field_simp [hlam.ne']
    have hexp : Real.exp (lam * T) = (-lam * x₂)⁻¹ := by
      rw [hlamT, Real.exp_neg, Real.exp_log harg_pos]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hc0, hexp]; dsimp only [T]
      simp only [shearSwitchMinus10, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_div,
        add_zero]
      field_simp [hlam.ne', hx_hi.ne]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hc1, hexp]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_div, add_zero]
      field_simp [hlam.ne', hx_hi.ne]

/-- Erratum witness for `L1.tex:860`: for `λ = 1, b = 2, x₂ = 1`, `L1.tex:860`'s formula
`x₂ (1 - 1/λ + ln(-λ x₂)/λ)` evaluates `ln(-1) = 0` (hardcoding `b = 1` and the wrong sign inside
`ln`), whereas the true endpoint of `𝒞_{+1,0}` is `((b - 1/λ)/λ, 1/λ) = (1, 1)`. -/
theorem exists_shearSwitch_paper_ne_true :
    shearSwitchPlus10 1 2 1 ≠ 1 * (1 - 1 / 1 + Real.log (-1 * 1) / 1) := by
  norm_num [shearSwitchPlus10]

end SecondHyperbolicCase

end Papers.arxiv_2404_07913
