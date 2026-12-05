module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v1), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.ModifiedBMSystem
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `SL(2, ℝ)/SO(2)` Coset Examples and Flat Limits (`arXiv:2404.18247v1`)

Formalization of Section `\ref{sec:modLP}` (`\subsection{Examples}`) of
Cardoso–Mayorga Peña–Nampuri (`arXiv:2404.18247v1`) under standard Lean axioms: the
`SL(2, ℝ)/SO(2)` symmetric-space matrix `cosetMatrixSL2`, the `AdS₄`-Schwarzschild and `AdS₄`
radial coordinate maps and currents `A_ρ`, genuine `Filter.Tendsto` limits as `L → +∞` and
`m → 0⁺`, and non-tautological compatibility `(811)` and `(849)` via `modBm_omega_sub_v0`.

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v1`), lines `707-850`.
-/

public section

namespace Papers.arxiv_2404_18247

open Matrix MeasureTheory Filter
open scoped Topology

/-! ### 1. `SL(2, ℝ)/SO(2)` Coset Matrix and `AdS₄`-Schwarzschild / `AdS₄` Realizations -/

section CosetExamples

/-- The `SL(2, ℝ)/SO(2)` symmetric-space matrix `cosetMatrixSL2 Δ Bt` has determinant `1`
whenever `Δ ≠ 0`. -/
theorem cosetMatrixSL2_det {Δ Bt : ℝ} (hΔ : Δ ≠ 0) :
    (cosetMatrixSL2 Δ Bt).det = 1 := by
  rw [cosetMatrixSL2_def, Matrix.det_matrixTwo]
  field_simp [hΔ]
  ring

/-- The `SL(2, ℝ)/SO(2)` coset matrix `cosetMatrixSL2 Δ Bt` is symmetric. -/
theorem cosetMatrixSL2_isSymm (Δ Bt : ℝ) : (cosetMatrixSL2 Δ Bt).IsSymm := by
  rw [cosetMatrixSL2_def]
  exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

/-- Element of `SL(2, ℝ)` corresponding to `cosetMatrixSL2 Δ Bt` when `Δ ≠ 0`. -/
noncomputable def cosetMatrixSL2Elem {Δ Bt : ℝ} (hΔ : Δ ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨cosetMatrixSL2 Δ Bt, cosetMatrixSL2_det hΔ⟩

/-- Explicit inverse of `cosetMatrixSL2 Δ Bt` when `Δ ≠ 0`. -/
theorem cosetMatrixSL2_inv {Δ Bt : ℝ} (hΔ : Δ ≠ 0) :
    (cosetMatrixSL2 Δ Bt)⁻¹ =
      matrixTwo (1 / Δ) (-Bt / Δ) (-Bt / Δ) (Δ + Bt ^ 2 / Δ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [cosetMatrixSL2_def, Matrix.matrixTwo_mul, ← Matrix.matrixTwo_one]
  congr 1 <;> field_simp [hΔ] <;> ring

/-- Logarithmic derivative `M⁻¹ ∂_ρ M` for `cosetMatrixSL2 Δ 0`. -/
theorem cosetMatrixSL2_inv_mul_deriv_zero {Δ : ℝ → ℝ} {Δ' : ℝ} {ρ : ℝ}
    (hΔ_deriv : HasDerivAt Δ Δ' ρ) (hΔ : Δ ρ ≠ 0) :
    (cosetMatrixSL2 (Δ ρ) 0)⁻¹ * entrywiseDeriv (fun s ↦ cosetMatrixSL2 (Δ s) 0) ρ =
      (Δ' / Δ ρ) • matrixTwo 1 0 0 (-1) := by
  have hinv : (cosetMatrixSL2 (Δ ρ) 0)⁻¹ = matrixTwo (1 / Δ ρ) 0 0 (Δ ρ) := by
    rw [cosetMatrixSL2_inv hΔ]
    simp
  have hderiv :
      HasEntryDerivAt (fun s ↦ cosetMatrixSL2 (Δ s) 0)
        (matrixTwo Δ' 0 0 (-Δ' / (Δ ρ) ^ 2)) ρ := by
    simp only [cosetMatrixSL2_def, zero_pow two_ne_zero, zero_div, add_zero]
    rw [hasEntryDerivAt_matrixTwo_iff]
    refine ⟨hΔ_deriv, hasDerivAt_const ρ 0, hasDerivAt_const ρ 0, ?_⟩
    have hd_inv : HasDerivAt (fun s ↦ 1 / Δ s) (-Δ' / (Δ ρ) ^ 2) ρ := by
      refine ((hasDerivAt_const ρ (1 : ℝ)).fun_div hΔ_deriv hΔ).congr_deriv ?_
      ring
    exact hd_inv
  rw [hinv, hderiv.entrywiseDeriv_eq, Matrix.matrixTwo_mul, Matrix.matrixTwo_smul]
  congr 1
  · simp only [mul_zero, add_zero]
    ring
  · simp
  · simp
  · simp only [zero_mul, zero_add]
    calc
      Δ ρ * (-Δ' / (Δ ρ) ^ 2) = -(Δ' * (Δ ρ / Δ ρ) / Δ ρ) := by ring
      _ = -(Δ' * 1 / Δ ρ) := by rw [div_self hΔ]
      _ = Δ' / Δ ρ * (-1) := by ring

/-- Derivative of the `AdS₄`-Schwarzschild metric factor `adsSchwarzschildFactor m L`. -/
theorem hasDerivAt_adsSchwarzschildFactor {m L r : ℝ} (hr : r ≠ 0) (hL : L ≠ 0) :
    HasDerivAt (adsSchwarzschildFactor m L)
      (2 * (L ^ 2 * m + r ^ 3) / (L ^ 2 * r ^ 2)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * m / t) (2 * m / r ^ 2) r := by
    have hdiv := ((hasDerivAt_id' r).inv hr).const_mul (2 * m)
    have hsub := (hasDerivAt_const r (1 : ℝ)).fun_sub hdiv
    refine hsub.congr_deriv ?_
    simp [div_eq_mul_inv]
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / L ^ 2) (2 * r / L ^ 2) r := by
    have hp := ((hasDerivAt_id' r).fun_pow 2).div_const (L ^ 2)
    refine hp.congr_deriv ?_
    ring
  have hsum := h1.fun_add h2
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [adsSchwarzschildFactor_def]
  · field_simp [hr, hL]

/-- Explicit current `A_ρ` for the `AdS₄`-Schwarzschild solution `(769)`. -/
theorem adsSchwarzschild_A_rho {r : ℝ → ℝ} {m L ρ : ℝ}
    (hL : L ≠ 0) (hr_ne : r ρ ≠ 0) (hf_pos : 0 < adsSchwarzschildFactor m L (r ρ))
    (hr_deriv : HasDerivAt r (r ρ * Real.sqrt (adsSchwarzschildFactor m L (r ρ))) ρ) :
    let Δ := fun s ↦ adsSchwarzschildFactor m L (r s)
    let hρ := r ρ * Real.sqrt (adsSchwarzschildFactor m L (r ρ))
    (cosetMatrixSL2 (Δ ρ) 0)⁻¹ * entrywiseDeriv (fun s ↦ cosetMatrixSL2 (Δ s) 0) ρ =
      (2 * (L ^ 2 * m + (r ρ) ^ 3) / (L ^ 2 * hρ)) • matrixTwo 1 0 0 (-1) := by
  intro Δ hρ
  have hf_deriv : HasDerivAt Δ
      (2 * (L ^ 2 * m + (r ρ) ^ 3) / (L ^ 2 * (r ρ) ^ 2) * hρ) ρ :=
    (hasDerivAt_adsSchwarzschildFactor hr_ne hL).comp ρ hr_deriv
  have hres := cosetMatrixSL2_inv_mul_deriv_zero hf_deriv (ne_of_gt hf_pos)
  rw [hres]
  congr 1
  have hsq :
      Real.sqrt (adsSchwarzschildFactor m L (r ρ)) ^ 2 = adsSchwarzschildFactor m L (r ρ) :=
    Real.sq_sqrt (le_of_lt hf_pos)
  have hsqrt_ne : Real.sqrt (adsSchwarzschildFactor m L (r ρ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hf_pos)
  have hf_ne : adsSchwarzschildFactor m L (r ρ) ≠ 0 := ne_of_gt hf_pos
  dsimp only [Δ, hρ]
  have hlhs :
      2 * (L ^ 2 * m + r ρ ^ 3) / (L ^ 2 * r ρ ^ 2) *
          (r ρ * Real.sqrt (adsSchwarzschildFactor m L (r ρ))) /
          adsSchwarzschildFactor m L (r ρ) =
        2 * (L ^ 2 * m + r ρ ^ 3) * (r ρ * Real.sqrt (adsSchwarzschildFactor m L (r ρ))) /
          (L ^ 2 * r ρ ^ 2 * adsSchwarzschildFactor m L (r ρ)) := by
    ring
  rw [hlhs, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hL) (pow_ne_zero 2 hr_ne)) hf_ne)
    (mul_ne_zero (pow_ne_zero 2 hL) (mul_ne_zero hr_ne hsqrt_ne))]
  calc
    2 * (L ^ 2 * m + r ρ ^ 3) * (r ρ * Real.sqrt (adsSchwarzschildFactor m L (r ρ))) *
        (L ^ 2 * (r ρ * Real.sqrt (adsSchwarzschildFactor m L (r ρ))))
        = 2 * (L ^ 2 * m + r ρ ^ 3) * (L ^ 2 * r ρ ^ 2) *
            Real.sqrt (adsSchwarzschildFactor m L (r ρ)) ^ 2 := by ring
    _ = 2 * (L ^ 2 * m + r ρ ^ 3) * (L ^ 2 * r ρ ^ 2 * adsSchwarzschildFactor m L (r ρ)) := by
          rw [hsq]; ring

/-- Radial coordinate `ρ(r)` for `AdS₄`-Schwarzschild vanishes at `r = c` and has derivative
`1 / (r * √(f r))` on the positive-metric region `f > 0` `(750)`. -/
theorem adsSchwarzschild_rho_hasDerivAt {m L c r : ℝ}
    (hc : 0 < c) (hcr : c ≤ r) (hL : L ≠ 0)
    (hf : ∀ t ∈ Set.Icc c r, 0 < adsSchwarzschildFactor m L t) :
    let ρ := fun x ↦ ∫ t in c..x, 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2)
    ρ c = 0 ∧ HasDerivAt ρ (1 / (r * Real.sqrt (adsSchwarzschildFactor m L r))) r := by
  intro ρ
  let q : ℝ → ℝ := fun t ↦ t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2
  let g : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (q t)
  have hq_eq : ∀ {t : ℝ}, t ≠ 0 → q t = t ^ 2 * adsSchwarzschildFactor m L t := fun {t} ht ↦ by
    dsimp only [q]
    rw [adsSchwarzschildFactor_def]
    field_simp [ht, hL]
  have hq_pos : ∀ t ∈ Set.Icc c r, 0 < q t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hc ht.1
    rw [hq_eq (ne_of_gt ht_pos)]
    exact mul_pos (sq_pos_of_pos ht_pos) (hf t ht)
  have hq_cont : Continuous q :=
    ((continuous_pow 2).sub (continuous_const.mul continuous_id)).add
      ((continuous_pow 4).div_const (L ^ 2))
  have hg_cont : ∀ t ∈ Set.Icc c r, ContinuousAt g t := fun t ht ↦ by
    have hsqrt_ne : Real.sqrt (q t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hq_pos t ht))
    exact continuousAt_const.div hq_cont.continuousAt.sqrt hsqrt_ne
  have hcont_on : ContinuousOn g (Set.Icc c r) := fun t ht ↦
    (hg_cont t ht).continuousWithinAt
  have hint : IntervalIntegrable g volume c r := hcont_on.intervalIntegrable_of_Icc hcr
  have hmeas : StronglyMeasurableAtFilter g (𝓝 r) volume :=
    (measurable_const.div hq_cont.measurable.sqrt).stronglyMeasurable.stronglyMeasurableAtFilter
  have hcont_r : ContinuousAt g r := hg_cont r ⟨hcr, le_rfl⟩
  have hderiv : HasDerivAt ρ (g r) r :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_r
  have hr_pos : 0 < r := lt_of_lt_of_le hc hcr
  have hgr : g r = 1 / (r * Real.sqrt (adsSchwarzschildFactor m L r)) := by
    dsimp only [g]
    rw [hq_eq (ne_of_gt hr_pos), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr_pos)]
  exact ⟨intervalIntegral.integral_same, hgr ▸ hderiv⟩

/-- The `AdS₄` radial coordinate transformation satisfies `ρ(c) = 0` for `c > 0`. -/
theorem adsRhoOfR_self {L c : ℝ} (hc : 0 < c) : adsRhoOfR L c c = 0 := by
  rw [adsRhoOfR_def, div_self (ne_of_gt hc), Real.log_one, add_zero, sub_self]

/-- Derivative of the `AdS₄` radial coordinate `adsRhoOfR L c` for `r > 0`, `c > 0`, `L > 0`
`(828)`. -/
theorem hasDerivAt_adsRhoOfR {L c r : ℝ} (hL : 0 < L) (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (adsRhoOfR L c) (1 / Real.sqrt (r ^ 2 + r ^ 4 / L ^ 2)) r := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hL_ne : L ≠ 0 := ne_of_gt hL
  set u := Real.sqrt (1 + r ^ 2 / L ^ 2)
  have hrad_pos : 0 < 1 + r ^ 2 / L ^ 2 := by positivity
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hrad_pos
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have h1u_ne : 1 + u ≠ 0 := by linarith
  have hu2 : u ^ 2 = 1 + r ^ 2 / L ^ 2 := Real.sq_sqrt (le_of_lt hrad_pos)
  have hlog1 : HasDerivAt (fun t ↦ Real.log (t / c)) (1 / r) r := by
    have hd := ((hasDerivAt_id' r).div_const c).log (div_ne_zero hr_ne hc_ne)
    refine hd.congr_deriv ?_
    field_simp [hr_ne, hc_ne]
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (1 + t ^ 2 / L ^ 2)) (r / (L ^ 2 * u)) r := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / L ^ 2) (2 * r / L ^ 2) r := by
      have hp := ((hasDerivAt_id' r).fun_pow 2).div_const (L ^ 2)
      refine ((hasDerivAt_const r (1 : ℝ)).fun_add hp).congr_deriv ?_
      ring
    have hsq := hpoly.sqrt (ne_of_gt hrad_pos)
    have hder : 2 * r / L ^ 2 / (2 * u) = r / (L ^ 2 * u) := by
      field_simp [hL_ne, hu_ne]
    exact hsq.congr_deriv hder
  have hlog2 : HasDerivAt (fun t ↦ Real.log (1 + Real.sqrt (1 + t ^ 2 / L ^ 2)))
      (r / (L ^ 2 * u * (1 + u))) r := by
    have hd := ((hasDerivAt_const r (1 : ℝ)).fun_add hsqrt).log h1u_ne
    have hder : (0 + r / (L ^ 2 * u)) / (1 + u) = r / (L ^ 2 * u * (1 + u)) := by
      field_simp [hL_ne, hu_ne, h1u_ne]
      ring
    exact hd.congr_deriv hder
  have htot := ((hasDerivAt_const r
      (Real.log (1 + Real.sqrt (1 + c ^ 2 / L ^ 2)))).fun_add hlog1).fun_sub hlog2
  have hfun :
      (fun t ↦ Real.log (1 + Real.sqrt (1 + c ^ 2 / L ^ 2)) + Real.log (t / c) -
        Real.log (1 + Real.sqrt (1 + t ^ 2 / L ^ 2))) = adsRhoOfR L c :=
    funext fun t ↦ (adsRhoOfR_def L c t).symm
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  have hru : Real.sqrt (r ^ 2 + r ^ 4 / L ^ 2) = r * u := by
    have hfac : r ^ 2 + r ^ 4 / L ^ 2 = (r * u) ^ 2 := by
      rw [mul_pow, hu2]; ring
    rw [hfac, Real.sqrt_sq (mul_nonneg (le_of_lt hr) (le_of_lt hu_pos))]
  have hr2 : r ^ 2 = L ^ 2 * (u ^ 2 - 1) := by
    rw [hu2]
    field_simp [hL_ne]
    ring
  rw [hru]
  have hder : 0 + 1 / r - r / (L ^ 2 * u * (1 + u)) = 1 / (r * u) := by
    field_simp [hr_ne, hL_ne, hu_ne, h1u_ne]
    rw [hr2]
    ring
  exact hder

/-- Explicit `A_ρ` formula for the `AdS₄` solution (`m = 0`) `(834)`. -/
theorem ads4_A_rho {r : ℝ → ℝ} {L ρ : ℝ} (hL : 0 < L) (hr_pos : 0 < r ρ)
    (hr_deriv : HasDerivAt r (r ρ * Real.sqrt (adsSchwarzschildFactor 0 L (r ρ))) ρ) :
    let Δ := fun s ↦ adsSchwarzschildFactor 0 L (r s)
    (cosetMatrixSL2 (Δ ρ) 0)⁻¹ * entrywiseDeriv (fun s ↦ cosetMatrixSL2 (Δ s) 0) ρ =
      (2 * (r ρ) ^ 2 / (L ^ 2 * Real.sqrt (1 + (r ρ) ^ 2 / L ^ 2))) • matrixTwo 1 0 0 (-1) := by
  intro Δ
  have hf_pos : 0 < adsSchwarzschildFactor 0 L (r ρ) := by
    rw [adsSchwarzschildFactor_def]
    simp only [mul_zero, zero_div, sub_zero]
    positivity
  have hres := adsSchwarzschild_A_rho (m := 0) (ne_of_gt hL) (ne_of_gt hr_pos) hf_pos hr_deriv
  rw [hres]
  congr 1
  rw [adsSchwarzschildFactor_def]
  simp only [mul_zero, zero_div, sub_zero]
  have hsq_pos : 0 < Real.sqrt (1 + (r ρ) ^ 2 / L ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [ne_of_gt hL, ne_of_gt hr_pos, ne_of_gt hsq_pos]
  ring

end CosetExamples

/-! ### 2. `L → +∞` and `m → 0⁺` Asymptotic Flat Limits -/

section FlatLimits

private lemma tendsto_sqrt_one_add_div_sq_atTop (x : ℝ) :
    Tendsto (fun L : ℝ ↦ Real.sqrt (1 + x ^ 2 / L ^ 2)) atTop (𝓝 1) := by
  have hrad : Tendsto (fun L : ℝ ↦ 1 + x ^ 2 / L ^ 2) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  simpa using (hrad.sqrt)

/-- As `L → +∞`, `adsSchwarzschildFactor m L r → 1 - 2 m / r`. -/
theorem tendsto_adsSchwarzschildFactor_atTop (m r : ℝ) :
    Tendsto (fun L : ℝ ↦ adsSchwarzschildFactor m L r) atTop (𝓝 (1 - 2 * m / r)) := by
  have hlim : Tendsto (fun L : ℝ ↦ 1 - 2 * m / r + r ^ 2 / L ^ 2) atTop
      (𝓝 ((1 - 2 * m / r) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  simpa [adsSchwarzschildFactor_def] using hlim

/-- As `L → +∞`, the `AdS₄` radial coordinate `adsRhoOfR L c r → log (r / c)` `(841)`. -/
theorem tendsto_adsRhoOfR_atTop {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun L : ℝ ↦ adsRhoOfR L c r) atTop (𝓝 (Real.log (r / c))) ∧
      Tendsto (fun L : ℝ ↦ Real.exp (adsRhoOfR L c r)) atTop (𝓝 (r / c)) := by
  have hlog_c : Tendsto (fun L : ℝ ↦ Real.log (1 + Real.sqrt (1 + c ^ 2 / L ^ 2)))
      atTop (𝓝 (Real.log 2)) := by
    have h1 : Tendsto (fun L : ℝ ↦ 1 + Real.sqrt (1 + c ^ 2 / L ^ 2)) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add (tendsto_sqrt_one_add_div_sq_atTop c)
    rw [one_add_one_eq_two] at h1
    exact ((Real.continuousAt_log (by norm_num)).tendsto.comp h1).congr fun _ ↦ rfl
  have hlog_r : Tendsto (fun L : ℝ ↦ Real.log (1 + Real.sqrt (1 + r ^ 2 / L ^ 2)))
      atTop (𝓝 (Real.log 2)) := by
    have h1 : Tendsto (fun L : ℝ ↦ 1 + Real.sqrt (1 + r ^ 2 / L ^ 2)) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add (tendsto_sqrt_one_add_div_sq_atTop r)
    rw [one_add_one_eq_two] at h1
    exact ((Real.continuousAt_log (by norm_num)).tendsto.comp h1).congr fun _ ↦ rfl
  have htot : Tendsto (fun L : ℝ ↦
      Real.log (1 + Real.sqrt (1 + c ^ 2 / L ^ 2)) + Real.log (r / c) -
        Real.log (1 + Real.sqrt (1 + r ^ 2 / L ^ 2)))
      atTop (𝓝 (Real.log 2 + Real.log (r / c) - Real.log 2)) :=
    (hlog_c.add tendsto_const_nhds).sub hlog_r
  have hlim : Tendsto (fun L : ℝ ↦ adsRhoOfR L c r) atTop (𝓝 (Real.log (r / c))) := by
    simpa [adsRhoOfR_def] using htot
  have hexp : Tendsto (fun L : ℝ ↦ Real.exp (adsRhoOfR L c r)) atTop (𝓝 (r / c)) := by
    have he : Tendsto (fun L : ℝ ↦ Real.exp (adsRhoOfR L c r)) atTop
        (𝓝 (Real.exp (Real.log (r / c)))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp hlim).congr fun _ ↦ rfl
    rwa [Real.exp_log (div_pos hr hc)] at he
  exact ⟨hlim, hexp⟩

/-- As `L → +∞`, the `AdS₄` current `(834)` converges to `0` `(846)`. -/
theorem tendsto_ads4_A_rho_atTop (r₀ : ℝ) :
    Tendsto (fun L : ℝ ↦
        (2 * r₀ ^ 2 / (L ^ 2 * Real.sqrt (1 + r₀ ^ 2 / L ^ 2))) • matrixTwo (1 : ℝ) 0 0 (-1))
      atTop (𝓝 0) := by
  have hnum : Tendsto (fun L : ℝ ↦ 2 * r₀ ^ 2 / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hden := tendsto_sqrt_one_add_div_sq_atTop r₀
  have hscal : Tendsto (fun L : ℝ ↦ 2 * r₀ ^ 2 / (L ^ 2 * Real.sqrt (1 + r₀ ^ 2 / L ^ 2)))
      atTop (𝓝 0) := by
    have hq : Tendsto (fun L : ℝ ↦ (2 * r₀ ^ 2 / L ^ 2) / Real.sqrt (1 + r₀ ^ 2 / L ^ 2))
        atTop (𝓝 (0 / 1)) := hnum.div hden one_ne_zero
    rw [zero_div] at hq
    exact hq.congr fun L ↦ by rw [div_div]
  have hzero : (0 : ℝ) • matrixTwo (1 : ℝ) 0 0 (-1) = 0 := zero_smul ℝ _
  simpa [hzero] using hscal.smul (tendsto_const_nhds (x := matrixTwo (1 : ℝ) 0 0 (-1)))

private lemma dual_cr_ads4 {c : ℝ} :
    let h₀ := fun s ↦ c * Real.exp s
    let rhot₀ := fun s w ↦ h₀ s * Real.sin w
    let vt₀ := fun s w ↦ -c * Real.exp s * Real.cos w
    ∀ s w : ℝ,
      partialRho rhot₀ s w = partialV vt₀ s w ∧
      partialV rhot₀ s w = -(1 : ℝ) * partialRho vt₀ s w := by
  intro h₀ rhot₀ vt₀ s w
  have hr_ρ : HasDerivAt (fun x ↦ rhot₀ x w) (h₀ s * Real.sin w) s := by
    simpa [rhot₀, h₀] using ((Real.hasDerivAt_exp s).const_mul c).mul_const (Real.sin w)
  have hr_v : HasDerivAt (fun y ↦ rhot₀ s y) (h₀ s * Real.cos w) w := by
    simpa [rhot₀] using (Real.hasDerivAt_sin w).const_mul (h₀ s)
  have hv_ρ : HasDerivAt (fun x ↦ vt₀ x w) (-(h₀ s * Real.cos w)) s := by
    refine (((Real.hasDerivAt_exp s).const_mul (-c)).mul_const (Real.cos w)).congr_deriv ?_
    dsimp only [h₀]; ring
  have hv_v : HasDerivAt (fun y ↦ vt₀ s y) (h₀ s * Real.sin w) w := by
    refine ((Real.hasDerivAt_cos w).const_mul (-c * Real.exp s)).congr_deriv ?_
    dsimp only [h₀]; ring
  rw [partialRho_def, partialV_def, partialRho_def, partialV_def,
    hr_ρ.deriv, hv_v.deriv, hr_v.deriv, hv_ρ.deriv]
  exact ⟨rfl, by ring⟩

/-- Non-tautological `L → +∞` flat limit for `AdS₄` `(841)-(850)`: deduces the `L → +∞` limits
of `adsRhoOfR`, `adsSchwarzschildFactor`, and `ads4_A_rho`, Cauchy–Riemann and harmonicity of
`(rhot₀, vt₀)`, and `Ω ρ = A_ρ ρ` and `[A_ρ ρ, Ω ρ] = 0` via `modBm_omega_sub_v0` for any
`(A_ρ, Ω)` satisfying the compatibility PDE and zero `V = 0` background at `ρ₀ = 0`. -/
theorem ads4_flat_limit {c r ρ v : ℝ} (hc : 0 < c) (hr : 0 < r)
    {A_ρ Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hzero : ∀ s ∈ Set.uIcc (0 : ℝ) ρ,
      HasEntryDerivAt (fun u ↦ (c * Real.exp u) • (Ω u - (1 : ℝ) • A_ρ u)) 0 s)
    (hinit : Ω 0 - A_ρ 0 = 0) :
    let h₀ := fun s ↦ c * Real.exp s
    let rhot₀ := fun s w ↦ h₀ s * Real.sin w
    let vt₀ := fun s w ↦ -c * Real.exp s * Real.cos w
    Tendsto (fun L : ℝ ↦ adsRhoOfR L c r) atTop (𝓝 (Real.log (r / c))) ∧
      Tendsto (fun L : ℝ ↦ adsSchwarzschildFactor 0 L r) atTop (𝓝 1) ∧
      Tendsto (fun L : ℝ ↦
        (2 * r ^ 2 / (L ^ 2 * Real.sqrt (1 + r ^ 2 / L ^ 2))) • matrixTwo (1 : ℝ) 0 0 (-1))
        atTop (𝓝 0) ∧
      0 < h₀ ρ ∧
      (partialRho rhot₀ ρ v = partialV vt₀ ρ v ∧
        partialV rhot₀ ρ v = -(1 : ℝ) * partialRho vt₀ ρ v) ∧
      (1 * partialRho (partialRho rhot₀) ρ v + partialV (partialV rhot₀) ρ v = 0 ∧
        1 * partialRho (partialRho vt₀) ρ v + partialV (partialV vt₀) ρ v = 0) ∧
      (cosetMatrixSL2 (1 : ℝ) 0)⁻¹ * entrywiseDeriv (fun _ : ℝ ↦ cosetMatrixSL2 (1 : ℝ) 0) ρ =
        0 ∧
      Ω ρ = A_ρ ρ ∧
      adCommutator (A_ρ ρ) (Ω ρ) = 0 := by
  intro h₀ rhot₀ vt₀
  have hcr : ∀ x y : ℝ, partialRho rhot₀ x y = partialV vt₀ x y ∧
      partialV rhot₀ x y = -(1 : ℝ) * partialRho vt₀ x y := dual_cr_ads4
  have hr_cd : ContDiff ℝ 2 (Function.uncurry rhot₀) :=
    (contDiff_const.mul contDiff_fst.exp).mul contDiff_snd.sin
  have hv_cd : ContDiff ℝ 2 (Function.uncurry vt₀) :=
    ((contDiff_const.mul contDiff_fst.exp)).mul contDiff_snd.cos
  have hharm := harmonic_of_cauchyRiemann2D (lam := (1 : ℝ)) (one_pow 2)
    (hr := hr_cd.contDiffAt (x := (ρ, v))) (hv := hv_cd.contDiffAt (x := (ρ, v)))
    (Eventually.of_forall fun p ↦ hcr p.1 p.2)
  have hV0 : h₀ 0 • (Ω 0 - (1 : ℝ) • A_ρ 0) =
      -((1 : ℝ) • (h₀ ρ • (0 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    simp [one_smul, hinit]
  obtain ⟨_, hOm⟩ := modBm_omega_sub_v0 (h₀ := h₀) (A_ρ := A_ρ) (A_ρ0 := fun _ ↦ 0)
    (Ω := Ω) (lam := (1 : ℝ)) (ρ₀ := 0) (ρ := ρ) (one_pow 2)
    (mul_pos hc (Real.exp_pos ρ)).ne' hzero hV0
  rw [one_smul, sub_zero] at hOm
  refine ⟨(tendsto_adsRhoOfR_atTop hc hr).1, ?_, tendsto_ads4_A_rho_atTop r,
    mul_pos hc (Real.exp_pos ρ), hcr ρ v, hharm, ?_, hOm, ?_⟩
  · simpa using tendsto_adsSchwarzschildFactor_atTop 0 r
  · rw [entrywiseDeriv_const, mul_zero]
  · rw [hOm, adCommutator_self]

/-- As `L → +∞`, the `AdS₄`-Schwarzschild integral `ρ(r)` converges to
`arcosh(r / m - 1) - arcosh(c / m - 1)` `(750) → (781), (786)`. -/
theorem tendsto_adsSchwarzschild_rho_atTop {m c r : ℝ} (hm : 0 < m) (hc : 2 * m < c) (hcr : c ≤ r) :
    Tendsto (fun L : ℝ ↦ ∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2))
      atTop (𝓝 (Real.arcosh (r / m - 1) - Real.arcosh (c / m - 1))) := by
  have hc_pos : 0 < c := by linarith
  have hlim_ftc :
      ∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t) =
        Real.arcosh (r / m - 1) - Real.arcosh (c / m - 1) := by
    have hd : ∀ t ∈ Set.uIcc c r,
        HasDerivAt (fun x ↦ Real.arcosh (x / m - 1)) (1 / Real.sqrt (t ^ 2 - 2 * m * t)) t := by
      intro t ht
      have ht_ge : c ≤ t := (Set.uIcc_of_le hcr ▸ ht).1
      have ht_gt : 1 < t / m - 1 := by
        rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hm]
        linarith
      have harg : HasDerivAt (fun x ↦ x / m - 1) (1 / m) t := by
        simpa [one_div] using ((hasDerivAt_id' t).div_const m).sub_const 1
      have harc := (Real.hasDerivAt_arcosh ht_gt).comp t harg
      refine harc.congr_deriv ?_
      have hsq : 0 < t ^ 2 - 2 * m * t := by nlinarith
      have hrad : (t / m - 1) ^ 2 - 1 = (t ^ 2 - 2 * m * t) / m ^ 2 := by
        field_simp [hm.ne']; ring
      rw [hrad, Real.sqrt_div (le_of_lt hsq), Real.sqrt_sq hm.le]
      field_simp [hm.ne', (Real.sqrt_pos.mpr hsq).ne']
    have hint : IntervalIntegrable (fun t ↦ 1 / Real.sqrt (t ^ 2 - 2 * m * t)) volume c r := by
      refine ContinuousOn.intervalIntegrable_of_Icc hcr fun t ht ↦ ?_
      have hsq : 0 < t ^ 2 - 2 * m * t := by
        have ht_ge : c ≤ t := ht.1
        nlinarith
      exact (continuousAt_const.div ((continuous_pow 2).sub
        (continuous_const.mul continuous_id)).continuousAt.sqrt
        (Real.sqrt_pos.mpr hsq).ne').continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [← hlim_ftc]
  let δ : ℝ := c ^ 2 - 2 * m * c
  have hδ : 0 < δ := by dsimp only [δ]; nlinarith
  let C : ℝ := (r - c) * (r ^ 4 / (2 * δ * Real.sqrt δ))
  have ha_ge : ∀ t ∈ Set.Icc c r, δ ≤ t ^ 2 - 2 * m * t := fun t ht ↦ by
    dsimp only [δ]
    have h1 : 0 ≤ (t - c) * (t + c - 2 * m) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
    linarith
  have hC_tendsto : Tendsto (fun L : ℝ ↦ C / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hdiff_tendsto :
      Tendsto (fun L : ℝ ↦
        (∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t)) -
          (∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2)))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tendsto ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
      have hint0 : IntervalIntegrable (fun t ↦ 1 / Real.sqrt (t ^ 2 - 2 * m * t)) volume c r := by
        refine ContinuousOn.intervalIntegrable_of_Icc hcr fun t ht ↦ ?_
        have hpos : 0 < t ^ 2 - 2 * m * t := lt_of_lt_of_le hδ (ha_ge t ht)
        exact (continuousAt_const.div ((continuous_pow 2).sub
          (continuous_const.mul continuous_id)).continuousAt.sqrt
          (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
      have hintL : IntervalIntegrable
          (fun t ↦ 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2)) volume c r := by
        refine ContinuousOn.intervalIntegrable_of_Icc hcr fun t ht ↦ ?_
        have hpos : 0 < t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2 := by
          have ha : 0 < t ^ 2 - 2 * m * t := lt_of_lt_of_le hδ (ha_ge t ht)
          positivity
        exact (continuousAt_const.div (((continuous_pow 2).sub
          (continuous_const.mul continuous_id)).add
          ((continuous_pow 4).div_const (L ^ 2))).continuousAt.sqrt
          (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
      exact sub_nonneg.mpr (intervalIntegral.integral_mono_on hcr hintL hint0 fun t ht ↦ by
        have hpos : 0 < t ^ 2 - 2 * m * t := lt_of_lt_of_le hδ (ha_ge t ht)
        have hle : t ^ 2 - 2 * m * t ≤ t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2 :=
          le_add_of_nonneg_right (by positivity)
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hle))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hint0 : IntervalIntegrable (fun t ↦ 1 / Real.sqrt (t ^ 2 - 2 * m * t)) volume c r := by
        refine ContinuousOn.intervalIntegrable_of_Icc hcr fun t ht ↦ ?_
        have hpos : 0 < t ^ 2 - 2 * m * t := lt_of_lt_of_le hδ (ha_ge t ht)
        exact (continuousAt_const.div ((continuous_pow 2).sub
          (continuous_const.mul continuous_id)).continuousAt.sqrt
          (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
      have hintL : IntervalIntegrable
          (fun t ↦ 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2)) volume c r := by
        refine ContinuousOn.intervalIntegrable_of_Icc hcr fun t ht ↦ ?_
        have hpos : 0 < t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2 := by
          have ha : 0 < t ^ 2 - 2 * m * t := lt_of_lt_of_le hδ (ha_ge t ht)
          positivity
        exact (continuousAt_const.div (((continuous_pow 2).sub
          (continuous_const.mul continuous_id)).add
          ((continuous_pow 4).div_const (L ^ 2))).continuousAt.sqrt
          (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
      have hsub_int :
          (∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t)) -
            (∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2)) =
            ∫ t in c..r, (1 / Real.sqrt (t ^ 2 - 2 * m * t) -
              1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2)) :=
        (intervalIntegral.integral_sub hint0 hintL).symm
      rw [hsub_int]
      have hbound : ∀ t ∈ Set.Icc c r,
          1 / Real.sqrt (t ^ 2 - 2 * m * t) -
            1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2) ≤
            (r ^ 4 / (2 * δ * Real.sqrt δ)) / L ^ 2 := fun t ht ↦ by
        set a := t ^ 2 - 2 * m * t
        set b := t ^ 4 / L ^ 2
        have haδ : δ ≤ a := ha_ge t ht
        have ha_pos : 0 < a := lt_of_lt_of_le hδ haδ
        have hb_nn : 0 ≤ b := by positivity
        have hsq_le : Real.sqrt δ ≤ Real.sqrt a := Real.sqrt_le_sqrt haδ
        have hsq_ab : Real.sqrt a ≤ Real.sqrt (a + b) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right hb_nn)
        have hsqrt_δ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
        have hsqrt_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
        have hsqrt_ab : 0 < Real.sqrt (a + b) := Real.sqrt_pos.mpr (by linarith)
        have hid : 1 / Real.sqrt a - 1 / Real.sqrt (a + b) =
            b / (Real.sqrt a * Real.sqrt (a + b) * (Real.sqrt (a + b) + Real.sqrt a)) := by
          have hsq1 : Real.sqrt (a + b) ^ 2 = a + b := Real.sq_sqrt (by linarith)
          have hsq2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
          have hsum_ne : Real.sqrt (a + b) + Real.sqrt a ≠ 0 := by linarith
          field_simp [hsqrt_a.ne', hsqrt_ab.ne', hsum_ne]
          linear_combination hsq1 - hsq2
        rw [hid]
        have hden_ge : 2 * δ * Real.sqrt δ ≤
            Real.sqrt a * Real.sqrt (a + b) * (Real.sqrt (a + b) + Real.sqrt a) := by
          have hsum_ge : 2 * Real.sqrt δ ≤ Real.sqrt (a + b) + Real.sqrt a := by linarith
          have hprod_ge : δ ≤ Real.sqrt a * Real.sqrt (a + b) := by
            calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
              _ ≤ Real.sqrt a * Real.sqrt (a + b) :=
                mul_le_mul hsq_le (le_trans hsq_le hsq_ab) hsqrt_δ.le hsqrt_a.le
          calc 2 * δ * Real.sqrt δ = δ * (2 * Real.sqrt δ) := by ring
            _ ≤ (Real.sqrt a * Real.sqrt (a + b)) * (Real.sqrt (a + b) + Real.sqrt a) :=
              mul_le_mul hprod_ge hsum_ge (by positivity) (by positivity)
        have ht_nn : 0 ≤ t := le_trans hc_pos.le ht.1
        have hb_le : b ≤ r ^ 4 / L ^ 2 := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ ht_nn ht.2 4) (by positivity)
        calc b / (Real.sqrt a * Real.sqrt (a + b) * (Real.sqrt (a + b) + Real.sqrt a))
            ≤ b / (2 * δ * Real.sqrt δ) :=
              div_le_div_of_nonneg_left hb_nn (by positivity) hden_ge
          _ ≤ (r ^ 4 / L ^ 2) / (2 * δ * Real.sqrt δ) :=
              div_le_div_of_nonneg_right hb_le (by positivity)
          _ = (r ^ 4 / (2 * δ * Real.sqrt δ)) / L ^ 2 := by ring
      have hmono := intervalIntegral.integral_mono_on hcr (hint0.sub hintL) intervalIntegrable_const
        hbound
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      simpa [C, mul_div_assoc'] using hmono
  have hback : Tendsto (fun L : ℝ ↦
      (∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t)) -
        ((∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t)) -
          (∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2))))
      atTop (𝓝 ((∫ t in c..r, 1 / Real.sqrt (t ^ 2 - 2 * m * t)) - 0)) :=
    tendsto_const_nhds.sub hdiff_tendsto
  simpa using hback

/-- As `L → +∞`, the `AdS₄`-Schwarzschild current `(769)` converges to `(801)`. -/
theorem tendsto_adsSchwarzschild_A_rho_atTop {m c ρ : ℝ}
    (hm : 0 < m) (hc : 2 * m < c) (hρ : 0 ≤ ρ) :
    let ρ₀ := Real.arcosh (c / m - 1)
    let r₀ := m * (1 + Real.cosh (ρ + ρ₀))
    Tendsto (fun L : ℝ ↦
        (2 * (L ^ 2 * m + r₀ ^ 3) /
          (L ^ 2 * (r₀ * Real.sqrt (adsSchwarzschildFactor m L r₀)))) •
          matrixTwo (1 : ℝ) 0 0 (-1))
      atTop (𝓝 ((2 / Real.sinh (ρ + ρ₀)) • matrixTwo (1 : ℝ) 0 0 (-1))) := by
  intro ρ₀ r₀
  have hcm : 1 < c / m - 1 := by
    rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hm]
    exact hc
  have hu_pos : 0 < ρ + ρ₀ := add_pos_of_nonneg_of_pos hρ (Real.arcosh_pos hcm)
  have hsinh_pos : 0 < Real.sinh (ρ + ρ₀) := Real.sinh_pos_iff.mpr hu_pos
  have hcosh_gt : 1 < Real.cosh (ρ + ρ₀) := Real.one_lt_cosh.mpr (ne_of_gt hu_pos)
  have hr₀_pos : 0 < r₀ := mul_pos hm (by linarith)
  have hf_eq : 1 - 2 * m / r₀ = (-1 + Real.cosh (ρ + ρ₀)) / (1 + Real.cosh (ρ + ρ₀)) := by
    dsimp only [r₀]
    field_simp [hm.ne', (show (0 : ℝ) < 1 + Real.cosh (ρ + ρ₀) by linarith).ne']
    ring
  have hden_lim : r₀ * Real.sqrt (1 - 2 * m / r₀) = m * Real.sinh (ρ + ρ₀) := by
    rw [hf_eq]
    have hcosh_sq := Real.cosh_sq_sub_sinh_sq (ρ + ρ₀)
    have h_pos : 0 < (-1 + Real.cosh (ρ + ρ₀)) / (1 + Real.cosh (ρ + ρ₀)) :=
      div_pos (by linarith) (by linarith)
    refine (sq_eq_sq₀ (mul_nonneg hr₀_pos.le (Real.sqrt_nonneg _))
      (mul_nonneg hm.le hsinh_pos.le)).mp ?_
    rw [mul_pow, Real.sq_sqrt h_pos.le]
    have hden_ne : 1 + Real.cosh (ρ + ρ₀) ≠ 0 := by linarith
    have hmul : (1 + Real.cosh (ρ + ρ₀)) * (-1 + Real.cosh (ρ + ρ₀)) =
        Real.sinh (ρ + ρ₀) ^ 2 := by linear_combination hcosh_sq
    dsimp only [r₀]
    calc (m * (1 + Real.cosh (ρ + ρ₀))) ^ 2 *
          ((-1 + Real.cosh (ρ + ρ₀)) / (1 + Real.cosh (ρ + ρ₀)))
        = m ^ 2 * (1 + Real.cosh (ρ + ρ₀)) *
            ((1 + Real.cosh (ρ + ρ₀)) *
              ((-1 + Real.cosh (ρ + ρ₀)) / (1 + Real.cosh (ρ + ρ₀)))) := by ring
      _ = m ^ 2 * (1 + Real.cosh (ρ + ρ₀)) * (-1 + Real.cosh (ρ + ρ₀)) := by
            rw [mul_div_cancel₀ _ hden_ne]
      _ = m ^ 2 * ((1 + Real.cosh (ρ + ρ₀)) * (-1 + Real.cosh (ρ + ρ₀))) := by ring
      _ = (m * Real.sinh (ρ + ρ₀)) ^ 2 := by rw [hmul]; ring
  have hnum : Tendsto (fun L : ℝ ↦ 2 * (m + r₀ ^ 3 / L ^ 2)) atTop (𝓝 (2 * (m + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))))
  have hden : Tendsto (fun L : ℝ ↦ r₀ * Real.sqrt (adsSchwarzschildFactor m L r₀))
      atTop (𝓝 (r₀ * Real.sqrt (1 - 2 * m / r₀))) :=
    tendsto_const_nhds.mul (tendsto_adsSchwarzschildFactor_atTop m r₀).sqrt
  rw [hden_lim] at hden
  have hscal : Tendsto (fun L : ℝ ↦
      2 * (L ^ 2 * m + r₀ ^ 3) / (L ^ 2 * (r₀ * Real.sqrt (adsSchwarzschildFactor m L r₀))))
      atTop (𝓝 (2 / Real.sinh (ρ + ρ₀))) := by
    have hq : Tendsto (fun L : ℝ ↦
        2 * (m + r₀ ^ 3 / L ^ 2) / (r₀ * Real.sqrt (adsSchwarzschildFactor m L r₀)))
        atTop (𝓝 (2 * (m + 0) / (m * Real.sinh (ρ + ρ₀)))) :=
      hnum.div hden (mul_ne_zero hm.ne' hsinh_pos.ne')
    have hlim_eq : 2 * (m + 0) / (m * Real.sinh (ρ + ρ₀)) = 2 / Real.sinh (ρ + ρ₀) := by
      rw [add_zero]
      field_simp [hm.ne', hsinh_pos.ne']
    rw [hlim_eq] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with L hL
    field_simp [hL]
  exact hscal.smul (tendsto_const_nhds (x := matrixTwo (1 : ℝ) 0 0 (-1)))

/-- As `m → 0⁺`, `ρ₀(m) = arcosh(c / m - 1) → +∞` (`fortschr.tex:817`). -/
theorem tendsto_rho0_zero_right {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℝ ↦ Real.arcosh (c / m - 1)) (𝓝[>] 0) atTop := by
  have harg : Tendsto (fun m : ℝ ↦ c / m - 1) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun m : ℝ ↦ c * m⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop hc
    exact (hdiv.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun m ↦ by
      simp [div_eq_mul_inv, sub_eq_add_neg]
  have harc : Tendsto Real.arcosh atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 1 (Real.exp b), fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left 1 (Real.exp b)) hx
    have hxb : Real.exp b ≤ x := le_trans (le_max_right 1 (Real.exp b)) hx
    have hle : x ≤ x + Real.sqrt (x ^ 2 - 1) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    calc b = Real.log (Real.exp b) := (Real.log_exp b).symm
      _ ≤ Real.log (x + Real.sqrt (x ^ 2 - 1)) :=
        Real.log_le_log (Real.exp_pos b) (le_trans hxb hle)
      _ = Real.arcosh x := rfl
  exact harc.comp harg

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  have hexp_neg : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hsub : Tendsto (fun x : ℝ ↦ Real.exp x - Real.exp (-x)) atTop atTop :=
    (Real.tendsto_exp_atTop.atTop_add hexp_neg.neg).congr fun x ↦ (sub_eq_add_neg _ _).symm
  have hdiv : Tendsto (fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / 2) atTop atTop :=
    (hsub.atTop_mul_const (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))).congr fun x ↦ by ring
  exact hdiv.congr fun x ↦ (Real.sinh_eq x).symm

/-- As `m → 0⁺`, the `V = 0` Schwarzschild current `(801)` shrinks to `0` (`fortschr.tex:817`). -/
theorem tendsto_schwarzschild_A_rho_mass_zero {c ρ : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℝ ↦
        (2 / Real.sinh (ρ + Real.arcosh (c / m - 1))) • matrixTwo (1 : ℝ) 0 0 (-1))
      (𝓝[>] 0) (𝓝 0) := by
  have harg : Tendsto (fun m : ℝ ↦ ρ + Real.arcosh (c / m - 1)) (𝓝[>] 0) atTop :=
    ((tendsto_rho0_zero_right hc).atTop_add (tendsto_const_nhds (x := ρ))).congr
      fun m ↦ add_comm _ _
  have hsh : Tendsto (fun m : ℝ ↦ Real.sinh (ρ + Real.arcosh (c / m - 1))) (𝓝[>] 0) atTop :=
    tendsto_sinh_atTop.comp harg
  have hscal : Tendsto (fun m : ℝ ↦ 2 / Real.sinh (ρ + Real.arcosh (c / m - 1)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsh
  have hzero : (0 : ℝ) • matrixTwo (1 : ℝ) 0 0 (-1) = 0 := zero_smul ℝ _
  simpa [hzero] using hscal.smul (tendsto_const_nhds (x := matrixTwo (1 : ℝ) 0 0 (-1)))

private lemma dual_cr_schwarzschild {m ρ₀ : ℝ} :
    let h₀ := fun s ↦ m * Real.sinh (s + ρ₀)
    let rhot₀ := fun s w ↦ h₀ s * Real.sin w
    let vt₀ := fun s w ↦ -m * Real.cosh (s + ρ₀) * Real.cos w
    ∀ s w : ℝ,
      partialRho rhot₀ s w = partialV vt₀ s w ∧
      partialV rhot₀ s w = -(1 : ℝ) * partialRho vt₀ s w := by
  intro h₀ rhot₀ vt₀ s w
  have hr_ρ : HasDerivAt (fun x ↦ rhot₀ x w) (m * Real.cosh (s + ρ₀) * Real.sin w) s := by
    simpa [rhot₀, h₀] using
      ((((hasDerivAt_id' s).add_const ρ₀).sinh).const_mul m).mul_const (Real.sin w)
  have hr_v : HasDerivAt (fun y ↦ rhot₀ s y) (h₀ s * Real.cos w) w := by
    simpa [rhot₀] using (Real.hasDerivAt_sin w).const_mul (h₀ s)
  have hv_ρ : HasDerivAt (fun x ↦ vt₀ x w) (-(h₀ s * Real.cos w)) s := by
    refine ((((hasDerivAt_id' s).add_const ρ₀).cosh).const_mul (-m)).mul_const
      (Real.cos w) |>.congr_deriv ?_
    dsimp only [h₀]; ring
  have hv_v : HasDerivAt (fun y ↦ vt₀ s y) (m * Real.cosh (s + ρ₀) * Real.sin w) w := by
    refine ((Real.hasDerivAt_cos w).const_mul (-m * Real.cosh (s + ρ₀))).congr_deriv ?_
    ring
  rw [partialRho_def, partialV_def, partialRho_def, partialV_def,
    hr_ρ.deriv, hv_v.deriv, hr_v.deriv, hv_ρ.deriv]
  exact ⟨rfl, by ring⟩

/-- Non-tautological `L → +∞` Schwarzschild limit `(778)-(817)`: derives the `L → +∞` limits of
the coordinate `ρ(r)` `(750) → (781)`, metric factor `f(r)` `(743)`, and `A_ρ` `(769) → (801)`,
the `m → 0⁺` limits of `ρ₀` and `A_ρ|_{V=0}` `(817)`, Cauchy–Riemann and harmonicity `(789)-(798)`,
the coset current `(801)`, and `Ω ρ = A_ρ ρ - A_ρ0 ρ` `(811)` and `[A_ρ ρ, Ω ρ] = 0` via
`modBm_omega_sub_v0`. -/
theorem schwarzschild_flat_limit {m c ρ v : ℝ} (hm : 0 < m) (hc : 2 * m < c) (hρ : 0 ≤ ρ)
    {A_ρ Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hzero : let ρ₀ := Real.arcosh (c / m - 1)
      let h₀ := fun s ↦ m * Real.sinh (s + ρ₀)
      ∀ s ∈ Set.uIcc (0 : ℝ) ρ, HasEntryDerivAt (fun u ↦ h₀ u • (Ω u - (1 : ℝ) • A_ρ u)) 0 s)
    (hV0 : let ρ₀ := Real.arcosh (c / m - 1)
      let A_ρ0 := fun s ↦ (2 / Real.sinh (s + ρ₀)) • matrixTwo (1 : ℝ) 0 0 (-1)
      Ω 0 - A_ρ 0 = -A_ρ0 0)
    (hcommA : adCommutator (A_ρ ρ) (matrixTwo (1 : ℝ) 0 0 (-1)) = 0) :
    let ρ₀ := Real.arcosh (c / m - 1)
    let r := fun s ↦ m * (1 + Real.cosh (s + ρ₀))
    let Δ₀ := fun s ↦ (-1 + Real.cosh (s + ρ₀)) / (1 + Real.cosh (s + ρ₀))
    let h₀ := fun s ↦ m * Real.sinh (s + ρ₀)
    let rhot₀ := fun s w ↦ h₀ s * Real.sin w
    let vt₀ := fun s w ↦ -m * Real.cosh (s + ρ₀) * Real.cos w
    let A_ρ0 := fun s ↦ (2 / Real.sinh (s + ρ₀)) • matrixTwo (1 : ℝ) 0 0 (-1)
    Tendsto (fun L : ℝ ↦
        ∫ t in c..(r ρ), 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2)) atTop (𝓝 ρ) ∧
      Tendsto (fun L : ℝ ↦ adsSchwarzschildFactor m L (r ρ)) atTop (𝓝 (Δ₀ ρ)) ∧
      Tendsto (fun L : ℝ ↦
        (2 * (L ^ 2 * m + (r ρ) ^ 3) /
          (L ^ 2 * (r ρ * Real.sqrt (adsSchwarzschildFactor m L (r ρ))))) •
          matrixTwo (1 : ℝ) 0 0 (-1))
        atTop (𝓝 (A_ρ0 ρ)) ∧
      Tendsto (fun mu : ℝ ↦ Real.arcosh (c / mu - 1)) (𝓝[>] 0) atTop ∧
      Tendsto (fun mu : ℝ ↦
        (2 / Real.sinh (ρ + Real.arcosh (c / mu - 1))) • matrixTwo (1 : ℝ) 0 0 (-1))
        (𝓝[>] 0) (𝓝 0) ∧
      r 0 = c ∧
      HasDerivAt r (Real.sqrt ((r ρ) ^ 2 - 2 * m * r ρ)) ρ ∧
      1 - 2 * m / r ρ = Δ₀ ρ ∧
      r ρ * Real.sqrt (Δ₀ ρ) = h₀ ρ ∧
      (partialRho rhot₀ ρ v = partialV vt₀ ρ v ∧
        partialV rhot₀ ρ v = -(1 : ℝ) * partialRho vt₀ ρ v) ∧
      (1 * partialRho (partialRho rhot₀) ρ v + partialV (partialV rhot₀) ρ v = 0 ∧
        1 * partialRho (partialRho vt₀) ρ v + partialV (partialV vt₀) ρ v = 0) ∧
      (cosetMatrixSL2 (Δ₀ ρ) 0)⁻¹ * entrywiseDeriv (fun s ↦ cosetMatrixSL2 (Δ₀ s) 0) ρ =
        A_ρ0 ρ ∧
      Ω ρ = A_ρ ρ - A_ρ0 ρ ∧
      adCommutator (A_ρ ρ) (Ω ρ) = 0 := by
  intro ρ₀ r Δ₀ h₀ rhot₀ vt₀ A_ρ0
  have hcm : 1 < c / m - 1 := by
    rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hm]
    exact hc
  have hρ₀_pos : 0 < ρ₀ := Real.arcosh_pos hcm
  have hu_pos : 0 < ρ + ρ₀ := add_pos_of_nonneg_of_pos hρ hρ₀_pos
  have hsinh_pos : 0 < Real.sinh (ρ + ρ₀) := Real.sinh_pos_iff.mpr hu_pos
  have hcosh_gt : 1 < Real.cosh (ρ + ρ₀) := Real.one_lt_cosh.mpr (ne_of_gt hu_pos)
  have hcosh_add_pos : 0 < 1 + Real.cosh (ρ + ρ₀) := by linarith
  have hcosh_sub_pos : 0 < -1 + Real.cosh (ρ + ρ₀) := by linarith
  have hcosh_sq : Real.cosh (ρ + ρ₀) ^ 2 - Real.sinh (ρ + ρ₀) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (ρ + ρ₀)
  have hr0 : r 0 = c := by
    dsimp only [r, ρ₀]
    rw [zero_add, Real.cosh_arcosh (le_of_lt hcm)]
    field_simp [ne_of_gt hm]
    ring
  have hc_le_r : c ≤ r ρ := by
    rw [← hr0]
    dsimp only [r]
    gcongr
    exact Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (by linarith [hρ₀_pos.le]), abs_of_nonneg (by linarith [hρ₀_pos.le, hρ])]
      linarith [hρ₀_pos.le, hρ])
  have hr_lim :
      Tendsto (fun L : ℝ ↦
          ∫ t in c..(r ρ), 1 / Real.sqrt (t ^ 2 - 2 * m * t + t ^ 4 / L ^ 2)) atTop (𝓝 ρ) := by
    have hlim := tendsto_adsSchwarzschild_rho_atTop hm hc hc_le_r
    have heq_r : Real.arcosh (r ρ / m - 1) - ρ₀ = ρ := by
      have hrm : r ρ / m - 1 = Real.cosh (ρ + ρ₀) := by
        dsimp only [r]; field_simp [hm.ne']; ring
      rw [hrm, Real.arcosh_cosh hu_pos.le]
      ring
    rwa [show Real.arcosh (r ρ / m - 1) - Real.arcosh (c / m - 1) = ρ from heq_r] at hlim
  have hΔ₀ : 1 - 2 * m / r ρ = Δ₀ ρ := by
    dsimp only [r, Δ₀]
    field_simp [ne_of_gt hm, ne_of_gt hcosh_add_pos]
    ring
  have hr_deriv : HasDerivAt r (h₀ ρ) ρ := by
    have hd := ((hasDerivAt_id' ρ).add_const ρ₀).cosh
    exact ((hd.const_add 1).const_mul m).congr_deriv (by simp [h₀])
  have hsqrt_r : Real.sqrt ((r ρ) ^ 2 - 2 * m * r ρ) = h₀ ρ := by
    have hsq : (r ρ) ^ 2 - 2 * m * r ρ = (h₀ ρ) ^ 2 := by
      dsimp only [r, h₀]
      calc (m * (1 + Real.cosh (ρ + ρ₀))) ^ 2 - 2 * m * (m * (1 + Real.cosh (ρ + ρ₀)))
          = m ^ 2 * (Real.cosh (ρ + ρ₀) ^ 2 - 1) := by ring
        _ = m ^ 2 * Real.sinh (ρ + ρ₀) ^ 2 := by rw [← hcosh_sq]; ring
        _ = (m * Real.sinh (ρ + ρ₀)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (le_of_lt hm) (le_of_lt hsinh_pos))]
  have hh₀_eq : r ρ * Real.sqrt (Δ₀ ρ) = h₀ ρ := by
    have hr_pos : 0 < r ρ := mul_pos hm hcosh_add_pos
    have hΔ₀_pos : 0 < Δ₀ ρ := div_pos hcosh_sub_pos hcosh_add_pos
    refine (sq_eq_sq₀ (mul_nonneg hr_pos.le (Real.sqrt_nonneg _))
      (mul_nonneg hm.le hsinh_pos.le)).mp ?_
    rw [mul_pow, Real.sq_sqrt hΔ₀_pos.le]
    have hden_ne : 1 + Real.cosh (ρ + ρ₀) ≠ 0 := by linarith
    have hmul : (1 + Real.cosh (ρ + ρ₀)) * (-1 + Real.cosh (ρ + ρ₀)) =
        Real.sinh (ρ + ρ₀) ^ 2 := by linear_combination hcosh_sq
    dsimp only [r, Δ₀, h₀]
    calc (m * (1 + Real.cosh (ρ + ρ₀))) ^ 2 *
          ((-1 + Real.cosh (ρ + ρ₀)) / (1 + Real.cosh (ρ + ρ₀)))
        = m ^ 2 * (1 + Real.cosh (ρ + ρ₀)) *
            ((1 + Real.cosh (ρ + ρ₀)) *
              ((-1 + Real.cosh (ρ + ρ₀)) / (1 + Real.cosh (ρ + ρ₀)))) := by ring
      _ = m ^ 2 * (1 + Real.cosh (ρ + ρ₀)) * (-1 + Real.cosh (ρ + ρ₀)) := by
            rw [mul_div_cancel₀ _ hden_ne]
      _ = m ^ 2 * ((1 + Real.cosh (ρ + ρ₀)) * (-1 + Real.cosh (ρ + ρ₀))) := by ring
      _ = (m * Real.sinh (ρ + ρ₀)) ^ 2 := by rw [hmul]; ring
  have hcr : ∀ x y : ℝ, partialRho rhot₀ x y = partialV vt₀ x y ∧
      partialV rhot₀ x y = -(1 : ℝ) * partialRho vt₀ x y := dual_cr_schwarzschild
  have hr_cd : ContDiff ℝ 2 (Function.uncurry rhot₀) :=
    ((contDiff_const.mul (contDiff_fst.add contDiff_const).sinh)).mul contDiff_snd.sin
  have hv_cd : ContDiff ℝ 2 (Function.uncurry vt₀) :=
    ((contDiff_const.mul (contDiff_fst.add contDiff_const).cosh)).mul contDiff_snd.cos
  have hharm := harmonic_of_cauchyRiemann2D (lam := (1 : ℝ)) (one_pow 2)
    (hr := hr_cd.contDiffAt (x := (ρ, v))) (hv := hv_cd.contDiffAt (x := (ρ, v)))
    (Eventually.of_forall fun p ↦ hcr p.1 p.2)
  have hΔ₀_deriv :
      HasDerivAt Δ₀ (2 * Real.sinh (ρ + ρ₀) / (1 + Real.cosh (ρ + ρ₀)) ^ 2) ρ := by
    have hc' := ((hasDerivAt_id' ρ).add_const ρ₀).cosh
    have hnum := hc'.const_add (-1 : ℝ)
    have hden := hc'.const_add (1 : ℝ)
    refine (hnum.fun_div hden hcosh_add_pos.ne').congr_deriv ?_
    ring
  have hA₀ : (cosetMatrixSL2 (Δ₀ ρ) 0)⁻¹ * entrywiseDeriv (fun s ↦ cosetMatrixSL2 (Δ₀ s) 0) ρ =
      A_ρ0 ρ := by
    rw [cosetMatrixSL2_inv_mul_deriv_zero hΔ₀_deriv
      (div_ne_zero hcosh_sub_pos.ne' hcosh_add_pos.ne')]
    congr 1
    dsimp only [Δ₀]
    have hsinh2 : Real.sinh (ρ + ρ₀) ^ 2 =
        (1 + Real.cosh (ρ + ρ₀)) * (-1 + Real.cosh (ρ + ρ₀)) := by
      linear_combination -hcosh_sq
    field_simp [hcosh_add_pos.ne', hcosh_sub_pos.ne', hsinh_pos.ne']
    rw [hsinh2]
  have hV0' : h₀ 0 • (Ω 0 - (1 : ℝ) • A_ρ 0) = -((1 : ℝ) • (h₀ ρ • A_ρ0 ρ)) := by
    have hsh0 : Real.sinh (0 + ρ₀) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
    have hshρ : Real.sinh (ρ + ρ₀) ≠ 0 := hsinh_pos.ne'
    dsimp only [h₀, A_ρ0] at hV0 ⊢
    rw [one_smul, one_smul, hV0, smul_neg, smul_smul, smul_smul]
    congr 2
    dsimp only [ρ₀] at hsh0 hshρ ⊢
    calc (m * Real.sinh (0 + Real.arcosh (c / m - 1))) *
          (2 / Real.sinh (0 + Real.arcosh (c / m - 1)))
        = 2 * m * (Real.sinh (0 + Real.arcosh (c / m - 1)) /
            Real.sinh (0 + Real.arcosh (c / m - 1))) := by ring
      _ = 2 * m * 1 := by rw [div_self hsh0]
      _ = 2 * m * (Real.sinh (ρ + Real.arcosh (c / m - 1)) /
            Real.sinh (ρ + Real.arcosh (c / m - 1))) := by rw [div_self hshρ]
      _ = (m * Real.sinh (ρ + Real.arcosh (c / m - 1))) *
            (2 / Real.sinh (ρ + Real.arcosh (c / m - 1))) := by ring
  obtain ⟨hcomm0, hOm⟩ := modBm_omega_sub_v0 (h₀ := h₀) (A_ρ := A_ρ) (A_ρ0 := A_ρ0)
    (Ω := Ω) (lam := (1 : ℝ)) (ρ₀ := 0) (ρ := ρ) (one_pow 2)
    (mul_pos hm hsinh_pos).ne' hzero hV0'
  rw [one_smul] at hOm
  rw [neg_smul, one_smul] at hcomm0
  have hcomm_res : adCommutator (A_ρ ρ) (Ω ρ) = 0 := by
    have h0 : adCommutator (A_ρ ρ) (A_ρ0 ρ) = 0 := by
      dsimp only [A_ρ0]
      rw [map_smul, hcommA, smul_zero]
    rw [h0] at hcomm0
    exact neg_eq_zero.mp hcomm0.symm
  refine ⟨hr_lim, hΔ₀ ▸ tendsto_adsSchwarzschildFactor_atTop m (r ρ),
    tendsto_adsSchwarzschild_A_rho_atTop hm hc hρ, tendsto_rho0_zero_right (by linarith),
    tendsto_schwarzschild_A_rho_mass_zero (by linarith), hr0, hsqrt_r ▸ hr_deriv, hΔ₀, hh₀_eq,
    hcr ρ v, hharm, hA₀, hOm, hcomm_res⟩

end FlatLimits

end Papers.arxiv_2404_18247
