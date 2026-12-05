module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.ProportionalMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Section 7 Case (II): Mitscherlich Growth Model for `Y(t)` (`arXiv:2405.06123v1`)

This module formalizes Section 7 Case (II) and the corresponding rows of Table 4
(`\label{tab:Tabella11}`) in Di Crescenzo and Paraggio (`arXiv:2405.06123v1`) under standard
Lean axioms:

1. **Inactivity Rate and Cumulative Intensity**:
   `mitscherlichInact`, `mitscherlichCumInact`, continuity on `[0, ∞)`, strict positivity, and
   exact integral evaluation `cumInact_mitscherlich`, together with a `canonicalMeasure`
   counterexample refuting Table 4's formula `(1 / (ρ - 1)) * log(2 - exp(-α t))` whenever
   `β ≠ j / (ρ - 1)`.
2. **Closed-Form Moments and Dispersion**:
   `meanY_mitscherlich`, `meanX_mitscherlich`, `varX_mitscherlich`, `fanoX_mitscherlich`, and
   `cvX_mitscherlich` matching Table 4.
3. **Sharp Mean-Comparison and Underdispersion Regimes**:
   `tildeTimeMitscherlich`, `meanY_lt_meanX_mitscherlich_of_ge`, `meanY_lt_meanX_mitscherlich_iff`,
   `underdispTimeMitscherlich`, `isUnderdispersed_X_mitscherlich_of_le`, and
   `isUnderdispersed_X_mitscherlich_iff`, with `canonicalMeasure` counterexamples for the reversed
   inequality `t ≥ t̃` (and prose claim for large `t`), the missing boundary equality
   `ρ = (2 β - j) / β`, the missing `j < β (ρ + 1)` guard, and strict `<` vs `≤` at `t = t̃`.
4. **Table 4 Asymptotic Limits**:
   Exact limits as `t → +∞`, `α → 0⁺`, `α → +∞`, and `β → 0⁺` for `m_X`, `m_Y`, `Var_X`,
   `Var_Y`, `Cov`, and `r`, verifying finite limits for `Var_Y`, `Cov`, and `r`.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 7 (`\label{Sec:special-cases}`),
  Case (II) and Table 4 (`\label{tab:Tabella11}`, L1207–L1256).

## Formalization notes

* **Table 4 L1219 (`M(t)`)**: the paper writes `(1 / (ρ - 1)) log(2 - exp(-α t))`, omitting the
  factor `(ρ - 1) β / j` inside `1 + ((ρ - 1) β / j)(1 - exp(-α t))`
  (`erratum_mitscherlich_cumInact_counterexample`).
* **Table 4 L1219–L1222 and L1209 prose (`m_X > m_Y`)**: `m_X > m_Y` holds for all `t ≥ 0` when
  `ρ ≥ (2 β - j) / β` (including equality), and for `t < t̃` (not `t ≥ t̃`, nor large `t`) when
  `1 < ρ < (2 β - j) / β` (`erratum_mitscherlich_mean_comparison_counterexample`).
* **Table 4 L1233 (underdispersion)**: `X(t)` is underdispersed for all `t ≥ 0` when
  `β (ρ + 1) ≤ j`, and iff `t < t̃` (strict `<`, not `≤`) when `j < β (ρ + 1)`
  (`erratum_mitscherlich_underdispersion_counterexample`).
-/

public section

open MeasureTheory Filter Topology
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_06123

section SharedProportionalLimits

/-- Convergence of all six conditional observables (`m_X, m_Y, Var_X, Var_Y, Cov, r`) along a
filter `F` whenever `cumInact (mu i) (t_fn i) → M₀ > 0` for proportional rates with `ρ > 1`. -/
theorem tendsto_prop_moments_of_tendsto_pos {ι Ω : Type*} [MeasurableSpace Ω]
    {F : Filter ι} (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    (X Y : ι → ℝ → Ω → ℕ) (mu : ι → ℝ → ℝ) (t_fn : ι → ℝ)
    {rho M₀ : ℝ} (hrho : 1 < rho) (hM₀ : 0 < M₀) {j : ℕ} (hj : 1 ≤ j)
    (hmu : ∀ᶠ i in F, ContinuousOn (mu i) (Set.Ici 0))
    (hmu_nn : ∀ᶠ i in F, ∀ s ≥ 0, 0 ≤ mu i s)
    (ht_nn : ∀ᶠ i in F, 0 ≤ t_fn i)
    (hproc : ∀ᶠ i in F,
      IsTwoDimBirthDeathProcess (P i) (X i) (Y i) (fun s ↦ rho * mu i s) (mu i) j)
    (hM : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F (𝓝 M₀)) :
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F
        (𝓝 ((j : ℝ) * Real.exp ((rho - 1) * M₀))) ∧
      Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F
        (𝓝 ((j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * M₀) - 1))) ∧
      Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F
        (𝓝 ((j : ℝ) * (rho + 1) / (rho - 1) * Real.exp ((rho - 1) * M₀) *
          (Real.exp ((rho - 1) * M₀) - 1))) ∧
      Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F (𝓝 (let L := (rho - 1) * M₀
        (j : ℝ) * ((rho + 1) * Real.exp (2 * L) +
          (rho ^ 2 - 4 * rho * L - 1) * Real.exp L - rho * (rho + 1)) / (rho - 1) ^ 3)) ∧
      Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F (𝓝 (let L := (rho - 1) * M₀
        (j : ℝ) * Real.exp L *
          ((rho + 1) * Real.exp L - 1 - rho * (1 + 2 * L)) / (rho - 1) ^ 2)) ∧
      Tendsto (fun i ↦ corrIndex (P i) (X i) (Y i) (t_fn i)) F
        (𝓝 (1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
          2 * M₀ * rho / ((j : ℝ) * (Real.exp ((rho - 1) * M₀) - 1)))) := by
  have hrho0 : 0 < rho := by linarith
  have hne : rho ≠ 1 := hrho.ne'
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hev_M : ∀ᶠ i in F, 0 < cumInact (mu i) (t_fn i) := hM (Ioi_mem_nhds hM₀)
  have hev_all := hmu.and (hmu_nn.and (ht_nn.and (hproc.and hev_M)))
  have hL : Tendsto (fun i ↦ (rho - 1) * cumInact (mu i) (t_fn i)) F (𝓝 ((rho - 1) * M₀)) :=
    hM.const_mul (rho - 1)
  have hexp1 : Tendsto (fun i ↦ Real.exp ((rho - 1) * cumInact (mu i) (t_fn i))) F
      (𝓝 (Real.exp ((rho - 1) * M₀))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hL
  have hexp2 : Tendsto (fun i ↦ Real.exp (2 * ((rho - 1) * cumInact (mu i) (t_fn i)))) F
      (𝓝 (Real.exp (2 * ((rho - 1) * M₀)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hL.const_mul 2)
  have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hne).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hexp1.const_mul (j : ℝ)).congr' (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
      have := hp
      exact (meanX_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht).symm)
  · exact ((hexp1.sub_const 1).const_mul ((j : ℝ) / (rho - 1))).congr'
      (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
        have := hp; dsimp only
        rw [meanY_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht, hite])
  · exact (((hexp1.const_mul ((j : ℝ) * (rho + 1) / (rho - 1))).mul (hexp1.sub_const 1))).congr'
      (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
        have := hp; dsimp only
        rw [varX_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht, hite])
  · refine (((((hexp2.const_mul (rho + 1)).add
        ((((tendsto_const_nhds (x := rho ^ 2)).sub (hL.const_mul (4 * rho))).sub_const 1).mul
          hexp1)).sub_const (rho * (rho + 1))).const_mul (j : ℝ)).div_const ((rho - 1) ^ 3)).congr'
      (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
        have := hp; dsimp only
        rw [varY_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht, hite])
  · refine ((((hexp1.const_mul (j : ℝ)).mul
        (((hexp1.const_mul (rho + 1)).sub_const 1).sub
          (((hL.const_mul 2).const_add 1).const_mul rho))).div_const ((rho - 1) ^ 2))).congr'
      (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
        have := hp; dsimp only
        rw [covXY_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht, hite])
  · have hden0 : (j : ℝ) * (Real.exp ((rho - 1) * M₀) - 1) ≠ 0 :=
      mul_ne_zero hj0 (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr1 hM₀)).ne')
    refine (tendsto_const_nhds.sub
      (((hM.const_mul 2).mul_const rho).div
        ((hexp1.sub_const 1).const_mul (j : ℝ)) hden0)).congr'
      (hev_all.mono fun i ⟨hm, hnn, ht, hp, hMt⟩ ↦ by
        have := hp; dsimp only; rw [Pi.div_apply]
        rw [corrIndex_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn hj ht hMt, hite])

/-- Convergence of all six conditional observables along a filter `F` whenever
`cumInact (mu i) (t_fn i) → 0⁺` for proportional rates with `ρ > 1`. -/
theorem tendsto_prop_moments_of_tendsto_zero {ι Ω : Type*} [MeasurableSpace Ω]
    {F : Filter ι} (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    (X Y : ι → ℝ → Ω → ℕ) (mu : ι → ℝ → ℝ) (t_fn : ι → ℝ)
    {rho : ℝ} (hrho : 1 < rho) {j : ℕ} (hj : 1 ≤ j)
    (hmu : ∀ᶠ i in F, ContinuousOn (mu i) (Set.Ici 0))
    (hmu_nn : ∀ᶠ i in F, ∀ s ≥ 0, 0 ≤ mu i s)
    (ht_nn : ∀ᶠ i in F, 0 ≤ t_fn i)
    (hproc : ∀ᶠ i in F,
      IsTwoDimBirthDeathProcess (P i) (X i) (Y i) (fun s ↦ rho * mu i s) (mu i) j)
    (hM : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F (𝓝[>] 0)) :
    Tendsto (fun i ↦ meanX (P i) (X i) (t_fn i)) F (𝓝 (j : ℝ)) ∧
      Tendsto (fun i ↦ meanY (P i) (Y i) (t_fn i)) F (𝓝 0) ∧
      Tendsto (fun i ↦ varX (P i) (X i) (t_fn i)) F (𝓝 0) ∧
      Tendsto (fun i ↦ varY (P i) (Y i) (t_fn i)) F (𝓝 0) ∧
      Tendsto (fun i ↦ covXY (P i) (X i) (Y i) (t_fn i)) F (𝓝 0) ∧
      Tendsto (fun i ↦ corrIndex (P i) (X i) (Y i) (t_fn i)) F (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hrho0 : 0 < rho := by linarith
  have hne : rho ≠ 1 := hrho.ne'
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : Tendsto (fun i ↦ cumInact (mu i) (t_fn i)) F (𝓝 0) :=
    hM.mono_right nhdsWithin_le_nhds
  have hev_M : ∀ᶠ i in F, 0 < cumInact (mu i) (t_fn i) := hM self_mem_nhdsWithin
  have hev_all := hmu.and (hmu_nn.and (ht_nn.and (hproc.and hev_M)))
  have hL : Tendsto (fun i ↦ (rho - 1) * cumInact (mu i) (t_fn i)) F (𝓝 0) := by
    simpa only [mul_zero] using hM0.const_mul (rho - 1)
  have hexp1 : Tendsto (fun i ↦ Real.exp ((rho - 1) * cumInact (mu i) (t_fn i))) F (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hL
  have hexp2 : Tendsto (fun i ↦ Real.exp (2 * ((rho - 1) * cumInact (mu i) (t_fn i)))) F
      (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp (hL.const_mul 2)
  have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hne).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun i ↦ (j : ℝ) * Real.exp ((rho - 1) * cumInact (mu i) (t_fn i))) F
        (𝓝 (j : ℝ)) := by
      simpa only [mul_one] using hexp1.const_mul (j : ℝ)
    exact hlim.congr' (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
      have := hp
      exact (meanX_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht).symm)
  · have hlim : Tendsto (fun i ↦ (j : ℝ) / (rho - 1) *
        (Real.exp ((rho - 1) * cumInact (mu i) (t_fn i)) - 1)) F (𝓝 0) := by
      simpa only [sub_self, mul_zero] using ((hexp1.sub_const 1).const_mul ((j : ℝ) / (rho - 1)))
    exact hlim.congr' (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
      have := hp; dsimp only
      rw [meanY_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht, hite])
  · have hlim : Tendsto (fun i ↦ (j : ℝ) * (rho + 1) / (rho - 1) *
        Real.exp ((rho - 1) * cumInact (mu i) (t_fn i)) *
        (Real.exp ((rho - 1) * cumInact (mu i) (t_fn i)) - 1)) F (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        ((hexp1.const_mul ((j : ℝ) * (rho + 1) / (rho - 1))).mul (hexp1.sub_const 1))
    exact hlim.congr' (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
      have := hp; dsimp only
      rw [varX_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht, hite])
  · have hlim := (((((hexp2.const_mul (rho + 1)).add
        ((((tendsto_const_nhds (x := rho ^ 2)).sub (hL.const_mul (4 * rho))).sub_const 1).mul
          hexp1)).sub_const (rho * (rho + 1))).const_mul (j : ℝ)).div_const ((rho - 1) ^ 3))
    have hzero : (j : ℝ) * ((rho + 1) * 1 + (rho ^ 2 - 4 * rho * 0 - 1) * 1 -
        rho * (rho + 1)) / (rho - 1) ^ 3 = 0 := by ring
    exact (hzero ▸ hlim).congr' (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
      have := hp; dsimp only
      rw [varY_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht, hite])
  · have hlim := ((((hexp1.const_mul (j : ℝ)).mul
        (((hexp1.const_mul (rho + 1)).sub_const 1).sub
          (((hL.const_mul 2).const_add 1).const_mul rho))).div_const ((rho - 1) ^ 2)))
    have hzero : (j : ℝ) * 1 * ((rho + 1) * 1 - 1 - rho * (1 + 2 * 0)) / (rho - 1) ^ 2 = 0 := by
      ring
    exact (hzero ▸ hlim).congr' (hev_all.mono fun i ⟨hm, hnn, ht, hp, _⟩ ↦ by
      have := hp; dsimp only
      rw [covXY_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn j ht, hite])
  · have hinv : Tendsto (fun m ↦ m / (Real.exp ((rho - 1) * m) - 1)) (𝓝[≠] 0)
        (𝓝 ((rho - 1)⁻¹)) := by
      simpa only [inv_div] using ((Real.tendsto_exp_mul_sub_one_div (rho - 1)).inv₀ hr1)
    have hratio : Tendsto
        (fun i ↦ cumInact (mu i) (t_fn i) /
          (Real.exp ((rho - 1) * cumInact (mu i) (t_fn i)) - 1))
        F (𝓝 ((rho - 1)⁻¹)) :=
      hinv.comp (hM.mono_right (nhdsWithin_mono 0 fun _ hx ↦ hx.ne'))
    have hlim_eq : 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
        2 * rho / (j : ℝ) * (rho - 1)⁻¹ = ((j : ℝ) - 1) / (j : ℝ) := by
      field_simp; ring
    refine (hlim_eq ▸ (tendsto_const_nhds.sub (hratio.const_mul (2 * rho / (j : ℝ))))).congr'
      (hev_all.mono fun i ⟨hm, hnn, ht, hp, hMt⟩ ↦ by
        have := hp; dsimp only
        rw [corrIndex_prop (P i) (X i) (Y i) (rho := rho) hrho0 hm hnn hj ht hMt, hite]
        have hexp0 : Real.exp ((rho - 1) * cumInact (mu i) (t_fn i)) - 1 ≠ 0 :=
          sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hr1 hMt.ne'))
        field_simp)

end SharedProportionalLimits

/-! ### 1. Mitscherlich inactivity rate, cumulative intensity, and Table 4 L1219 erratum -/

section MitscherlichRates

/-- Mitscherlich per-capita inactivity rate
`μ(t) = α β e^{-α t} / (j + (ρ - 1) β (1 - e^{-α t}))` yielding `m_Y(t; j) = β(1 - e^{-α t})`
under proportional intensities `λ(t) = ρ μ(t)`. -/
noncomputable def mitscherlichInact (rho alpha beta : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (alpha * beta * Real.exp (-alpha * t)) /
    ((j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t)))

/-- Unapplied definitional unfolding of `mitscherlichInact`. -/
theorem mitscherlichInact_def (rho alpha beta : ℝ) (j : ℕ) :
    mitscherlichInact rho alpha beta j = fun t ↦
      (alpha * beta * Real.exp (-alpha * t)) /
        ((j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t))) := by rfl

/-- Pointwise evaluation of `mitscherlichInact`. -/
@[simp, grind =]
theorem mitscherlichInact_apply (rho alpha beta : ℝ) (j : ℕ) (t : ℝ) :
    mitscherlichInact rho alpha beta j t =
      (alpha * beta * Real.exp (-alpha * t)) /
        ((j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t))) := by rfl

/-- True cumulative Mitscherlich inactivity intensity
`M(t) = (1 / (ρ - 1)) * log (1 + ((ρ - 1) β / j) * (1 - e^{-α t}))`. -/
noncomputable def mitscherlichCumInact (rho alpha beta : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (1 / (rho - 1)) * Real.log (1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * t)))

/-- Unapplied definitional unfolding of `mitscherlichCumInact`. -/
theorem mitscherlichCumInact_def (rho alpha beta : ℝ) (j : ℕ) :
    mitscherlichCumInact rho alpha beta j = fun t ↦
      (1 / (rho - 1)) *
        Real.log (1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * t))) := by rfl

/-- Pointwise evaluation of `mitscherlichCumInact`. -/
@[simp, grind =]
theorem mitscherlichCumInact_apply (rho alpha beta : ℝ) (j : ℕ) (t : ℝ) :
    mitscherlichCumInact rho alpha beta j t =
      (1 / (rho - 1)) *
        Real.log (1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * t))) := by rfl

/-- Initial value `mitscherlichCumInact rho alpha beta j 0 = 0`. -/
theorem mitscherlichCumInact_zero (rho alpha beta : ℝ) (j : ℕ) :
    mitscherlichCumInact rho alpha beta j 0 = 0 := by simp [mitscherlichCumInact_apply]

private lemma mitscherlichInact_denom_pos {rho alpha beta : ℝ} (hrho : 1 < rho)
    (halpha : 0 < alpha) (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    0 < (j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h1 : 0 ≤ 1 - Real.exp (-alpha * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      halpha.le) ht))
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  have hprod : 0 ≤ (rho - 1) * beta * (1 - Real.exp (-alpha * t)) :=
    mul_nonneg (mul_nonneg hr1.le hbeta.le) h1
  linarith

/-- Strict positivity of `mitscherlichInact` on `[0, ∞)` when `1 < ρ`, `α, β > 0`, `1 ≤ j`. -/
theorem mitscherlichInact_pos {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    0 < mitscherlichInact rho alpha beta j t := by
  rw [mitscherlichInact_apply]
  exact div_pos (mul_pos (mul_pos halpha hbeta) (Real.exp_pos _))
    (mitscherlichInact_denom_pos hrho halpha hbeta hj ht)

/-- Nonnegativity of `mitscherlichInact` on `[0, ∞)` when `1 < ρ`, `α, β > 0`, `1 ≤ j`. -/
theorem mitscherlichInact_nonneg {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ mitscherlichInact rho alpha beta j t :=
  (mitscherlichInact_pos hrho halpha hbeta hj ht).le

/-- Continuity of `mitscherlichInact` on `[0, ∞)` when `1 < ρ`, `α, β > 0`, `1 ≤ j`. -/
theorem continuousOn_mitscherlichInact {rho alpha beta : ℝ} (hrho : 1 < rho)
    (halpha : 0 < alpha) (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) :
    ContinuousOn (mitscherlichInact rho alpha beta j) (Set.Ici 0) := by
  have hnum : Continuous fun t : ℝ ↦ alpha * beta * Real.exp (-alpha * t) := by fun_prop
  have hden : Continuous fun t : ℝ ↦
      (j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t)) := by fun_prop
  exact hnum.continuousOn.div hden.continuousOn
    fun t ht ↦ (mitscherlichInact_denom_pos hrho halpha hbeta hj ht).ne'

/-- Exact cumulative inactivity intensity for the Mitscherlich model on `[0, ∞)`:
`cumInact (mitscherlichInact rho alpha beta j) t = mitscherlichCumInact rho alpha beta j t`. -/
theorem cumInact_mitscherlich {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    cumInact (mitscherlichInact rho alpha beta j) t = mitscherlichCumInact rho alpha beta j t := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have harg_pos : ∀ s ≥ 0, 0 < 1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * s)) :=
    fun s hs ↦ by
      have h1 : 0 ≤ 1 - Real.exp (-alpha * s) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr halpha.le) hs))
      have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
      positivity
  have hcont : ContinuousOn (mitscherlichCumInact rho alpha beta j) (Set.Icc 0 t) :=
    continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn))).log
      fun s hs ↦ (harg_pos s hs.1).ne')
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (mitscherlichCumInact rho alpha beta j) (mitscherlichInact rho alpha beta j s) s :=
    fun s hs ↦ by
      have hexp : HasDerivAt (fun τ ↦ Real.exp (-alpha * τ)) (-alpha * Real.exp (-alpha * s)) s :=
        (((hasDerivAt_id s).const_mul (-alpha)).exp).congr_deriv (by simp only [id_eq]; ring)
      have harg : HasDerivAt
          (fun τ ↦ 1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * τ)))
          (((rho - 1) * beta / (j : ℝ)) * (alpha * Real.exp (-alpha * s))) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub hexp).const_mul
          ((rho - 1) * beta / (j : ℝ))).const_add 1 |>.congr_deriv (by ring)
      refine ((harg.log (harg_pos s hs.1.le).ne').const_mul (1 / (rho - 1))).congr_deriv ?_
      rw [mitscherlichInact_apply]
      have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho.ne'
      have hj0 : (j : ℝ) ≠ 0 := hj_pos.ne'
      have hden0 : (j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * s)) ≠ 0 :=
        (mitscherlichInact_denom_pos hrho halpha hbeta hj hs.1.le).ne'
      have harg0 : 1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * s)) ≠ 0 :=
        (harg_pos s hs.1.le).ne'
      field_simp
  have hint : IntervalIntegrable (mitscherlichInact rho alpha beta j) volume 0 t :=
    ((continuousOn_mitscherlichInact hrho halpha hbeta hj).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [cumInact_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint,
    mitscherlichCumInact_zero, sub_zero]

/-- Strict positivity of `mitscherlichCumInact` for `t > 0` when `1 < ρ`, `α, β > 0`, `1 ≤ j`. -/
theorem mitscherlichCumInact_pos {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) :
    0 < mitscherlichCumInact rho alpha beta j t := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h1 : 0 < 1 - Real.exp (-alpha * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos halpha) ht))
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  rw [mitscherlichCumInact_apply]
  exact mul_pos (one_div_pos.mpr hr1)
    (Real.log_pos (by nlinarith [div_pos (mul_pos hr1 hbeta) hj_pos]))

/-- Exponential identity `exp ((ρ - 1) M(t)) = 1 + ((ρ - 1) β / j) (1 - e^{-α t})`. -/
theorem exp_mitscherlichCumInact {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((rho - 1) * cumInact (mitscherlichInact rho alpha beta j) t) =
      1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * t)) := by
  rw [cumInact_mitscherlich hrho halpha hbeta hj ht, mitscherlichCumInact_apply]
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho.ne'
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h1 : 0 ≤ 1 - Real.exp (-alpha * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      halpha.le) ht))
  have harg_pos : 0 < 1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * t)) := by
    have := sub_pos.mpr hrho; positivity
  rw [← mul_assoc, mul_one_div_cancel hr1, one_mul, Real.exp_log harg_pos]

/-- **Table 4 L1219 erratum counterexample (`M(t)`)**: at `ρ = 2`, `α = 1`, `β = 2`, `j = 1`,
`t = 1`, the cumulative intensity `M(1)` differs from the paper's `(1 / (ρ - 1)) log(2 - e^{-α t})`
(missing the `(ρ - 1) β / j` factor), and the paper's `M(1)` fails to recover `m_Y(1; 1)`. -/
theorem erratum_mitscherlich_cumInact_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun t ↦ (2 : ℝ) * mitscherlichInact 2 1 2 1 t) (mitscherlichInact 2 1 2 1) 1),
      cumInact (mitscherlichInact 2 1 2 1) 1 ≠
        (1 / ((2 : ℝ) - 1)) * Real.log (2 - Real.exp (-(1 : ℝ) * 1)) ∧
      meanY P canonicalInactives 1 = 2 * (1 - Real.exp (-1)) ∧
      meanY P canonicalInactives 1 ≠ ((1 : ℕ) : ℝ) / (2 - 1) * (Real.exp ((2 - 1) *
        ((1 / ((2 : ℝ) - 1)) * Real.log (2 - Real.exp (-(1 : ℝ) * 1)))) - 1) := by
  let mu := mitscherlichInact 2 1 2 1
  have hcont : ContinuousOn mu (Set.Ici 0) :=
    continuousOn_mitscherlichInact (by norm_num) zero_lt_one (by norm_num) le_rfl
  have hnn : ∀ t ≥ 0, 0 ≤ mu t := fun _ ht ↦
    mitscherlichInact_nonneg (by norm_num) zero_lt_one (by norm_num) le_rfl ht
  let P := canonicalMeasure (fun t ↦ (2 : ℝ) * mu t) mu
    (continuousOn_const.mul hcont) hcont (fun _ ht ↦ mul_nonneg (by norm_num) (hnn _ ht)) hnn 1
  have hmY : meanY P canonicalInactives 1 = 2 * (1 - Real.exp (-1)) := by
    rw [meanY_prop P canonicalSpreaders canonicalInactives (rho := 2)
        (by norm_num) hcont hnn 1 zero_le_one,
      ite_eq_left_iff.mpr (by norm_num),
      exp_mitscherlichCumInact (by norm_num) zero_lt_one (by norm_num) le_rfl zero_le_one]
    norm_num
  have hM1 : cumInact mu 1 = Real.log (3 - 2 * Real.exp (-1)) := by
    rw [cumInact_mitscherlich (by norm_num) zero_lt_one (by norm_num) le_rfl zero_le_one,
      mitscherlichCumInact_apply]
    norm_num; ring_nf
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h2_pos : 0 < 2 - Real.exp (-1 : ℝ) := by linarith
  have h3_gt : 2 - Real.exp (-1 : ℝ) < 3 - 2 * Real.exp (-1 : ℝ) := by linarith
  refine ⟨P, inferInstance, inferInstance, ?_, hmY, ?_⟩
  · rw [hM1, show (1 / ((2 : ℝ) - 1)) * Real.log (2 - Real.exp (-(1 : ℝ) * 1)) =
      Real.log (2 - Real.exp (-1 : ℝ)) by norm_num]
    exact ((Real.log_lt_log h2_pos h3_gt).ne')
  · rw [hmY, show ((1 : ℕ) : ℝ) / (2 - 1) * (Real.exp ((2 - 1) *
        ((1 / ((2 : ℝ) - 1)) * Real.log (2 - Real.exp (-(1 : ℝ) * 1)))) - 1) =
        1 - Real.exp (-1 : ℝ) by
      norm_num; rw [Real.exp_log h2_pos]; ring]
    linarith

end MitscherlichRates

/-! ### 2. Closed-form Mitscherlich moments, Fano factor, CV, and comparison/dispersion -/

section MitscherlichMoments

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma mitscherlich_rate_hyp {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) :
    ContinuousOn (mitscherlichInact rho alpha beta j) (Set.Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ mitscherlichInact rho alpha beta j s :=
  ⟨continuousOn_mitscherlichInact hrho halpha hbeta hj,
    fun _ hs ↦ mitscherlichInact_nonneg hrho halpha hbeta hj hs⟩

/-- Conditional expected number of inactives `m_Y(t; j) = β (1 - e^{-α t})` for `t ≥ 0`
(Table 4 Case (II)). -/
theorem meanY_mitscherlich (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t = beta * (1 - Real.exp (-alpha * t)) := by
  obtain ⟨hcont, hnn⟩ := mitscherlich_rate_hyp hrho halpha hbeta hj
  rw [meanY_prop P X Y (rho := rho) (by linarith) hcont hnn j ht,
    ite_eq_left_iff.mpr (fun h ↦ (h hrho.ne').elim),
    exp_mitscherlichCumInact hrho halpha hbeta hj ht]
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho.ne'
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Conditional expected number of spreaders `m_X(t; j) = j + (ρ - 1) β (1 - e^{-α t})` for
`t ≥ 0` (Case (II)). -/
theorem meanX_mitscherlich (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = (j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t)) := by
  obtain ⟨hcont, hnn⟩ := mitscherlich_rate_hyp hrho halpha hbeta hj
  rw [meanX_prop P X Y (rho := rho) (by linarith) hcont hnn j ht,
    exp_mitscherlichCumInact hrho halpha hbeta hj ht]
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Conditional variance of spreaders `Var_X(t; j)` for the Mitscherlich model (`t ≥ 0`). -/
theorem varX_mitscherlich (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = (rho + 1) / (j : ℝ) * beta * (1 - Real.exp (-alpha * t)) *
      ((j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t))) := by
  obtain ⟨hcont, hnn⟩ := mitscherlich_rate_hyp hrho halpha hbeta hj
  rw [varX_prop P X Y (rho := rho) (by linarith) hcont hnn j ht,
    ite_eq_left_iff.mpr (fun h ↦ (h hrho.ne').elim),
    exp_mitscherlichCumInact hrho halpha hbeta hj ht]
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho.ne'
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Closed-form Fano factor `D_X(t; j) = ((ρ + 1) / j) β (1 - e^{-α t})` for `t ≥ 0`
(Table 4 Case (II), L1233). -/
theorem fanoX_mitscherlich (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = (rho + 1) / (j : ℝ) * beta * (1 - Real.exp (-alpha * t)) := by
  rw [fanoX_def, ProbabilityTheory.fanoFactor_def, ← varX_def, ← meanX_def,
    varX_mitscherlich P X Y hrho halpha hbeta hj ht,
    meanX_mitscherlich P X Y hrho halpha hbeta hj ht]
  have hpos : 0 < (j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t)) := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
    have h1 : 0 ≤ 1 - Real.exp (-alpha * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    positivity
  exact mul_div_cancel_right₀ _ hpos.ne'

/-- Closed-form coefficient of variation `σ_X(t; j)` for `t > 0` (Table 4 Case (II), L1234). -/
theorem cvX_mitscherlich (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 < t) :
    cvX P X t = Real.sqrt ((rho + 1) / ((j : ℝ) *
      (rho - 1 + Real.exp (alpha * t) * (j : ℝ) / (beta * (Real.exp (alpha * t) - 1))))) := by
  have hcont := continuousOn_mitscherlichInact hrho halpha hbeta hj
  have hnn : ∀ s ≥ 0, 0 ≤ mitscherlichInact rho alpha beta j s := fun _ hs ↦
    mitscherlichInact_nonneg hrho halpha hbeta hj hs
  rw [cvX_prop P X Y (rho := rho) (by linarith) hcont hnn hj ht.le,
    ite_eq_left_iff.mpr (fun h ↦ (h hrho.ne').elim), Real.exp_neg,
    exp_mitscherlichCumInact hrho halpha hbeta hj ht.le]
  congr 1
  have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho.ne'
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbeta0 : beta ≠ 0 := hbeta.ne'
  have hexp_pos : 0 < Real.exp (alpha * t) := Real.exp_pos _
  have hexp1 : Real.exp (alpha * t) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos halpha ht)).ne'
  have hinv_eq : Real.exp (-alpha * t) = (Real.exp (alpha * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hden1 : 1 + (rho - 1) * beta / (j : ℝ) * (1 - (Real.exp (alpha * t))⁻¹) ≠ 0 := by
    have h1 : 0 ≤ 1 - (Real.exp (alpha * t))⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (Real.one_le_exp (mul_pos halpha ht).le))
    have : 0 < rho - 1 := sub_pos.mpr hrho
    have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    positivity
  have hden2 :
      rho - 1 + Real.exp (alpha * t) * (j : ℝ) / (beta * (Real.exp (alpha * t) - 1)) ≠ 0 := by
    have h1 : 0 < rho - 1 := sub_pos.mpr hrho
    have h2 : 0 < Real.exp (alpha * t) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos halpha ht))
    have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    positivity
  set E := Real.exp (alpha * t)
  set A := 1 + (rho - 1) * beta / (j : ℝ) * (1 - E⁻¹)
  have hA0 : A ≠ 0 := hden1
  have hB : 0 < beta * (E - 1) :=
    mul_pos hbeta (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos halpha ht)))
  have hA1_eq : A - 1 = (rho - 1) * (beta * (E - 1)) / ((j : ℝ) * E) := by
    dsimp [A]; field_simp; ring
  have hA1_ne : A - 1 ≠ 0 := by
    rw [hA1_eq]
    exact div_ne_zero (mul_ne_zero hr1 hB.ne') (mul_ne_zero hj0 hexp_pos.ne')
  have hsub : 1 - A⁻¹ = (A - 1) / A := by
    rw [eq_div_iff hA0, sub_mul, one_mul, inv_mul_cancel₀ hA0]
  have hRHS_den : rho - 1 + E * (j : ℝ) / (beta * (E - 1)) = (rho - 1) * A / (A - 1) := by
    calc rho - 1 + E * (j : ℝ) / (beta * (E - 1))
        = (rho - 1) + (rho - 1) / ((rho - 1) * (beta * (E - 1)) / ((j : ℝ) * E)) := by
            congr 1; field_simp
      _ = (rho - 1) * (A - 1) / (A - 1) + (rho - 1) / (A - 1) := by
            rw [← hA1_eq, mul_div_cancel_right₀ (rho - 1) hA1_ne]
      _ = (rho - 1) * A / (A - 1) := by
            rw [← add_div, show (rho - 1) * (A - 1) + (rho - 1) = (rho - 1) * A by ring]
  rw [hinv_eq]
  change (rho + 1) / ((j : ℝ) * (rho - 1)) * (1 - A⁻¹) =
    (rho + 1) / ((j : ℝ) * (rho - 1 + E * (j : ℝ) / (beta * (E - 1))))
  rw [hsub, hRHS_den]
  field_simp [hA0, hA1_ne]

/-- Critical time threshold `t̃` separating `m_X(t; j) > m_Y(t; j)` (`t < t̃`) and
`m_X(t; j) < m_Y(t; j)` (`t > t̃`) in the Mitscherlich model when `1 < ρ < (2 β - j) / β`. -/
noncomputable def tildeTimeMitscherlich (rho alpha beta : ℝ) (j : ℕ) : ℝ :=
  if (2 * beta - (j : ℝ)) / beta ≤ rho then 0
  else (1 / alpha) * Real.log (beta * (2 - rho) / (beta * (2 - rho) - (j : ℝ)))

/-- Unapplied definitional unfolding of `tildeTimeMitscherlich`. -/
theorem tildeTimeMitscherlich_def (rho alpha beta : ℝ) (j : ℕ) :
    tildeTimeMitscherlich rho alpha beta j =
      if (2 * beta - (j : ℝ)) / beta ≤ rho then 0
      else (1 / alpha) * Real.log (beta * (2 - rho) / (beta * (2 - rho) - (j : ℝ))) := by rfl

/-- Pointwise evaluation of `tildeTimeMitscherlich`. -/
@[simp, grind =]
theorem tildeTimeMitscherlich_apply (rho alpha beta : ℝ) (j : ℕ) :
    tildeTimeMitscherlich rho alpha beta j =
      if (2 * beta - (j : ℝ)) / beta ≤ rho then 0
      else (1 / alpha) * Real.log (beta * (2 - rho) / (beta * (2 - rho) - (j : ℝ))) := by rfl

/-- First regime of `m_X > m_Y` for the Mitscherlich model (fixing Table 4 L1220 strict `>` to
non-strict `≥`): whenever `(2 β - j) / β ≤ ρ`, `m_Y(t; j) < m_X(t; j)` for all `t ≥ 0`. -/
theorem meanY_lt_meanX_mitscherlich_of_ge (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j) (hge : (2 * beta - (j : ℝ)) / beta ≤ rho)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t < meanX P X t := by
  rw [meanY_mitscherlich P X Y hrho halpha hbeta hj ht,
    meanX_mitscherlich P X Y hrho halpha hbeta hj ht]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h1_lt : 1 - Real.exp (-alpha * t) < 1 := by linarith [Real.exp_pos (-alpha * t)]
  have h1_nn : 0 ≤ 1 - Real.exp (-alpha * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      halpha.le) ht))
  have hle_j : beta * (2 - rho) ≤ (j : ℝ) := by
    rw [div_le_iff₀ hbeta] at hge; linarith
  rcases le_or_gt 2 rho with h2 | hlt2
  · have : 0 ≤ (rho - 2) * beta * (1 - Real.exp (-alpha * t)) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h2) hbeta.le) h1_nn
    linarith
  · have hpos : 0 < beta * (2 - rho) := mul_pos hbeta (sub_pos.mpr hlt2)
    have : beta * (2 - rho) * (1 - Real.exp (-alpha * t)) < beta * (2 - rho) :=
      mul_lt_of_lt_one_right hpos h1_lt
    linarith

/-- Sharp second regime of `m_X > m_Y` for the Mitscherlich model (fixing Table 4 L1219–L1221
`t ≥ t̃` to `t < t̃`): when `1 < ρ < (2 β - j) / β`, `m_Y(t; j) < m_X(t; j)` iff
`t < tildeTimeMitscherlich rho alpha beta j`. -/
theorem meanY_lt_meanX_mitscherlich_iff (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j) (hlt : rho < (2 * beta - (j : ℝ)) / beta)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanY P Y t < meanX P X t ↔ t < tildeTimeMitscherlich rho alpha beta j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj_lt : (j : ℝ) < beta * (2 - rho) := by
    rw [lt_div_iff₀ hbeta] at hlt; linarith
  have hden_pos : 0 < beta * (2 - rho) - (j : ℝ) := sub_pos.mpr hj_lt
  have hnum_pos : 0 < beta * (2 - rho) := lt_trans hj_pos hj_lt
  have hratio_pos : 0 < beta * (2 - rho) / (beta * (2 - rho) - (j : ℝ)) :=
    div_pos hnum_pos hden_pos
  rw [meanY_mitscherlich P X Y hrho halpha hbeta hj ht,
    meanX_mitscherlich P X Y hrho halpha hbeta hj ht,
    tildeTimeMitscherlich_apply, ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hlt h).elim)]
  have hexp_pos : 0 < Real.exp (alpha * t) := Real.exp_pos _
  have hinv : Real.exp (-alpha * t) = (Real.exp (alpha * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [show beta * (1 - Real.exp (-alpha * t)) <
      (j : ℝ) + (rho - 1) * beta * (1 - Real.exp (-alpha * t)) ↔
      beta * (2 - rho) * (1 - Real.exp (-alpha * t)) < (j : ℝ) by
    constructor <;> intro h <;> linarith,
    hinv, show beta * (2 - rho) * (1 - (Real.exp (alpha * t))⁻¹) < (j : ℝ) ↔
      (beta * (2 - rho) - (j : ℝ)) * Real.exp (alpha * t) < beta * (2 - rho) by
    have hmul : beta * (2 - rho) * (1 - (Real.exp (alpha * t))⁻¹) * Real.exp (alpha * t) =
        beta * (2 - rho) * Real.exp (alpha * t) - beta * (2 - rho) := by
      field_simp [hexp_pos.ne']
    constructor <;> intro h
    · nlinarith [mul_lt_mul_of_pos_right h hexp_pos]
    · nlinarith [mul_lt_mul_of_pos_right (show beta * (2 - rho) * Real.exp (alpha * t) -
        beta * (2 - rho) < (j : ℝ) * Real.exp (alpha * t) by linarith) (inv_pos.mpr hexp_pos)],
    ← lt_div_iff₀' hden_pos, ← Real.lt_log_iff_exp_lt hratio_pos,
    show 1 / alpha * Real.log (beta * (2 - rho) / (beta * (2 - rho) - (j : ℝ))) =
      Real.log (beta * (2 - rho) / (beta * (2 - rho) - (j : ℝ))) / alpha by ring,
    lt_div_iff₀' halpha]

/-- **Table 4 L1219–L1222 and L1209 erratum counterexamples (`m_X > m_Y`)**:
1. At `ρ = 3/2, α = 1, β = 4, j = 1` (`1 < ρ < (2 β - j) / β`), `m_Y(0; 1) < m_X(0; 1)` at
   `t = 0 < t̃ = log 2`, whereas `m_X(1; 1) < m_Y(1; 1)` at `t = 1 ≥ t̃` (refuting `t ≥ t̃` and
   L1209's claim for large `t`).
2. At the boundary `ρ = 3/2, α = 1, β = 2, j = 1` (`ρ = (2 β - j) / β`), `β (2 - ρ) - j = 0`
   causes division by zero in the "otherwise" branch, yet `m_Y(t; 1) < m_X(t; 1)` for all
   `t ≥ 0`. -/
theorem erratum_mitscherlich_mean_comparison_counterexample :
    (∃ (P₀ : Measure CanonicalSpace) (_ : IsProbabilityMeasure P₀)
        (_ : IsTwoDimBirthDeathProcess P₀ canonicalSpreaders canonicalInactives
          (fun t ↦ (3 / 2 : ℝ) * mitscherlichInact (3 / 2) 1 4 1 t)
          (mitscherlichInact (3 / 2) 1 4 1) 1),
      (0 : ℝ) < tildeTimeMitscherlich (3 / 2) 1 4 1 ∧
      meanY P₀ canonicalInactives 0 < meanX P₀ canonicalSpreaders 0 ∧
      tildeTimeMitscherlich (3 / 2) 1 4 1 ≤ 1 ∧
      meanX P₀ canonicalSpreaders 1 < meanY P₀ canonicalInactives 1) ∧
    (∃ (P₁ : Measure CanonicalSpace) (_ : IsProbabilityMeasure P₁)
        (_ : IsTwoDimBirthDeathProcess P₁ canonicalSpreaders canonicalInactives
          (fun t ↦ (3 / 2 : ℝ) * mitscherlichInact (3 / 2) 1 2 1 t)
          (mitscherlichInact (3 / 2) 1 2 1) 1),
      (3 / 2 : ℝ) = (2 * (2 : ℝ) - ((1 : ℕ) : ℝ)) / 2 ∧
      (2 : ℝ) * (2 - (3 / 2 : ℝ)) - ((1 : ℕ) : ℝ) = 0 ∧
      ∀ t ≥ 0, meanY P₁ canonicalInactives t < meanX P₁ canonicalSpreaders t) := by
  refine ⟨?_, ?_⟩
  · let mu₀ := mitscherlichInact (3 / 2) 1 4 1
    have hcont₀ : ContinuousOn mu₀ (Set.Ici 0) :=
      continuousOn_mitscherlichInact (by norm_num) zero_lt_one (by norm_num) le_rfl
    have hnn₀ : ∀ t ≥ 0, 0 ≤ mu₀ t := fun _ ht ↦
      mitscherlichInact_nonneg (rho := 3 / 2) (alpha := 1) (beta := 4)
        (by norm_num) zero_lt_one (by norm_num) le_rfl ht
    let P₀ := canonicalMeasure (fun t ↦ (3 / 2 : ℝ) * mu₀ t) mu₀
      (continuousOn_const.mul hcont₀) hcont₀
      (fun _ ht ↦ mul_nonneg (by norm_num) (hnn₀ _ ht)) hnn₀ 1
    have ht_eq : tildeTimeMitscherlich (3 / 2) 1 4 1 = Real.log 2 := by
      rw [tildeTimeMitscherlich_apply, ite_eq_right_iff.mpr (by norm_num)]
      norm_num
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hmY0 : meanY P₀ canonicalInactives 0 < meanX P₀ canonicalSpreaders 0 := by
      rw [meanY_mitscherlich P₀ canonicalSpreaders canonicalInactives
          (rho := 3 / 2) (alpha := 1) (beta := 4)
          (by norm_num) zero_lt_one (by norm_num) le_rfl le_rfl,
        meanX_mitscherlich P₀ canonicalSpreaders canonicalInactives
          (rho := 3 / 2) (alpha := 1) (beta := 4)
          (by norm_num) zero_lt_one (by norm_num) le_rfl le_rfl]
      norm_num
    have hmX1 : meanX P₀ canonicalSpreaders 1 < meanY P₀ canonicalInactives 1 := by
      rw [meanY_mitscherlich P₀ canonicalSpreaders canonicalInactives
          (rho := 3 / 2) (alpha := 1) (beta := 4)
          (by norm_num) zero_lt_one (by norm_num) le_rfl zero_le_one,
        meanX_mitscherlich P₀ canonicalSpreaders canonicalInactives
          (rho := 3 / 2) (alpha := 1) (beta := 4)
          (by norm_num) zero_lt_one (by norm_num) le_rfl zero_le_one]
      have hexp : Real.exp (-1 : ℝ) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      norm_num; linarith
    exact ⟨P₀, inferInstance, inferInstance, ht_eq ▸ hlog2_pos, hmY0,
      ht_eq ▸ hlog2_lt.le, hmX1⟩
  · let mu₁ := mitscherlichInact (3 / 2) 1 2 1
    have hcont₁ : ContinuousOn mu₁ (Set.Ici 0) :=
      continuousOn_mitscherlichInact (by norm_num) zero_lt_one (by norm_num) le_rfl
    have hnn₁ : ∀ t ≥ 0, 0 ≤ mu₁ t := fun _ ht ↦
      mitscherlichInact_nonneg (rho := 3 / 2) (alpha := 1) (beta := 2)
        (by norm_num) zero_lt_one (by norm_num) le_rfl ht
    let P₁ := canonicalMeasure (fun t ↦ (3 / 2 : ℝ) * mu₁ t) mu₁
      (continuousOn_const.mul hcont₁) hcont₁
      (fun _ ht ↦ mul_nonneg (by norm_num) (hnn₁ _ ht)) hnn₁ 1
    refine ⟨P₁, inferInstance, inferInstance, by norm_num, by norm_num, fun t ht ↦ ?_⟩
    exact meanY_lt_meanX_mitscherlich_of_ge P₁ canonicalSpreaders canonicalInactives
      (rho := 3 / 2) (alpha := 1) (beta := 2)
      (by norm_num) zero_lt_one (by norm_num) le_rfl (by norm_num) ht

/-- Critical time threshold `t̃ = (1 / α) log (β (ρ + 1) / (β (ρ + 1) - j))` separating
underdispersion (`t < t̃`) and overdispersion (`t > t̃`) in the Mitscherlich model when
`j < β (ρ + 1)`. -/
noncomputable def underdispTimeMitscherlich (rho alpha beta : ℝ) (j : ℕ) : ℝ :=
  (1 / alpha) * Real.log (beta * (rho + 1) / (beta * (rho + 1) - (j : ℝ)))

/-- Unapplied definitional unfolding of `underdispTimeMitscherlich`. -/
theorem underdispTimeMitscherlich_def (rho alpha beta : ℝ) (j : ℕ) :
    underdispTimeMitscherlich rho alpha beta j =
      (1 / alpha) * Real.log (beta * (rho + 1) / (beta * (rho + 1) - (j : ℝ))) := by rfl

/-- Pointwise evaluation of `underdispTimeMitscherlich`. -/
@[simp, grind =]
theorem underdispTimeMitscherlich_apply (rho alpha beta : ℝ) (j : ℕ) :
    underdispTimeMitscherlich rho alpha beta j =
      (1 / alpha) * Real.log (beta * (rho + 1) / (beta * (rho + 1) - (j : ℝ))) := by rfl

/-- First underdispersion regime for the Mitscherlich model (fixing Table 4 L1233's missing
`j < β (ρ + 1)` guard): when `β (ρ + 1) ≤ j`, `X(t)` is underdispersed for all `t ≥ 0`. -/
theorem isUnderdispersed_X_mitscherlich_of_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) (hle : beta * (rho + 1) ≤ (j : ℝ))
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P := by
  rw [ProbabilityTheory.isUnderdispersed_iff, ← fanoX_def,
    fanoX_mitscherlich P X Y hrho halpha hbeta hj ht]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h1_lt : 1 - Real.exp (-alpha * t) < 1 := by linarith [Real.exp_pos (-alpha * t)]
  have hbr_pos : 0 < beta * (rho + 1) := mul_pos hbeta (by linarith)
  rw [show (rho + 1) / (j : ℝ) * beta * (1 - Real.exp (-alpha * t)) =
      (beta * (rho + 1) * (1 - Real.exp (-alpha * t))) / (j : ℝ) by ring, div_lt_one hj_pos]
  exact (mul_lt_of_lt_one_right hbr_pos h1_lt).trans_le hle

/-- Sharp second underdispersion regime for the Mitscherlich model (fixing Table 4 L1233 `≤` to
strict `<`): when `j < β (ρ + 1)`, `X(t)` is underdispersed iff
`t < underdispTimeMitscherlich rho alpha beta j`. -/
theorem isUnderdispersed_X_mitscherlich_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha)
    (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j) (hlt : (j : ℝ) < beta * (rho + 1))
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      t < underdispTimeMitscherlich rho alpha beta j := by
  rw [ProbabilityTheory.isUnderdispersed_iff, ← fanoX_def,
    fanoX_mitscherlich P X Y hrho halpha hbeta hj ht, underdispTimeMitscherlich_apply]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hden_pos : 0 < beta * (rho + 1) - (j : ℝ) := sub_pos.mpr hlt
  have hnum_pos : 0 < beta * (rho + 1) := lt_trans hj_pos hlt
  have hratio_pos : 0 < beta * (rho + 1) / (beta * (rho + 1) - (j : ℝ)) :=
    div_pos hnum_pos hden_pos
  have hexp_pos : 0 < Real.exp (alpha * t) := Real.exp_pos _
  have hinv : Real.exp (-alpha * t) = (Real.exp (alpha * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [show (rho + 1) / (j : ℝ) * beta * (1 - Real.exp (-alpha * t)) =
      (beta * (rho + 1) * (1 - Real.exp (-alpha * t))) / (j : ℝ) by ring,
    div_lt_one hj_pos, hinv,
    show beta * (rho + 1) * (1 - (Real.exp (alpha * t))⁻¹) < (j : ℝ) ↔
      (beta * (rho + 1) - (j : ℝ)) * Real.exp (alpha * t) < beta * (rho + 1) by
    have hmul : beta * (rho + 1) * (1 - (Real.exp (alpha * t))⁻¹) * Real.exp (alpha * t) =
        beta * (rho + 1) * Real.exp (alpha * t) - beta * (rho + 1) := by
      field_simp [hexp_pos.ne']
    constructor <;> intro h
    · nlinarith [mul_lt_mul_of_pos_right h hexp_pos]
    · nlinarith [mul_lt_mul_of_pos_right (show beta * (rho + 1) * Real.exp (alpha * t) -
        beta * (rho + 1) < (j : ℝ) * Real.exp (alpha * t) by linarith) (inv_pos.mpr hexp_pos)],
    ← lt_div_iff₀' hden_pos, ← Real.lt_log_iff_exp_lt hratio_pos,
    show 1 / alpha * Real.log (beta * (rho + 1) / (beta * (rho + 1) - (j : ℝ))) =
      Real.log (beta * (rho + 1) / (beta * (rho + 1) - (j : ℝ))) / alpha by ring,
    lt_div_iff₀' halpha]

/-- **Table 4 L1233 erratum counterexamples (Mitscherlich underdispersion)**:
1. At `ρ = 2, α = 1, β = 1, j = 1` (`j < β (ρ + 1)`), at `t = t̃ = log (3 / 2)` we have
   `t ≤ t̃` yet `fanoX(t̃) = 1` (equidispersed, so `¬ IsUnderdispersed`, refuting `≤`).
2. At `ρ = 2, α = 1, β = 1/4, j = 1` (`β (ρ + 1) = 3/4 < 1`), at `t = 2` we have
   `t > t̃ = log 3` yet `X(2)` is underdispersed (refuting the missing `j < β (ρ + 1)` guard). -/
theorem erratum_mitscherlich_underdispersion_counterexample :
    (∃ (P₀ : Measure CanonicalSpace) (_ : IsProbabilityMeasure P₀)
        (_ : IsTwoDimBirthDeathProcess P₀ canonicalSpreaders canonicalInactives
          (fun t ↦ (2 : ℝ) * mitscherlichInact 2 1 1 1 t) (mitscherlichInact 2 1 1 1) 1),
      let t0 := underdispTimeMitscherlich 2 1 1 1
      0 < t0 ∧ fanoX P₀ canonicalSpreaders t0 = 1 ∧
      ¬ ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders t0 ω : ℝ)) P₀) ∧
    (∃ (P₁ : Measure CanonicalSpace) (_ : IsProbabilityMeasure P₁)
        (_ : IsTwoDimBirthDeathProcess P₁ canonicalSpreaders canonicalInactives
          (fun t ↦ (2 : ℝ) * mitscherlichInact 2 1 (1 / 4) 1 t)
          (mitscherlichInact 2 1 (1 / 4) 1) 1),
      underdispTimeMitscherlich 2 1 (1 / 4) 1 < 2 ∧
      ProbabilityTheory.IsUnderdispersed (fun ω ↦ (canonicalSpreaders 2 ω : ℝ)) P₁) := by
  refine ⟨?_, ?_⟩
  · let mu₀ := mitscherlichInact 2 1 1 1
    have hcont₀ : ContinuousOn mu₀ (Set.Ici 0) :=
      continuousOn_mitscherlichInact (by norm_num) zero_lt_one zero_lt_one le_rfl
    have hnn₀ : ∀ t ≥ 0, 0 ≤ mu₀ t := fun _ ht ↦
      mitscherlichInact_nonneg (rho := 2) (alpha := 1) (beta := 1)
        (by norm_num) zero_lt_one zero_lt_one le_rfl ht
    let P₀ := canonicalMeasure (fun t ↦ (2 : ℝ) * mu₀ t) mu₀
      (continuousOn_const.mul hcont₀) hcont₀
      (fun _ ht ↦ mul_nonneg (by norm_num) (hnn₀ _ ht)) hnn₀ 1
    have ht0 : underdispTimeMitscherlich 2 1 1 1 = Real.log (3 / 2) := by
      rw [underdispTimeMitscherlich_apply]; norm_num
    have ht0_pos : 0 < underdispTimeMitscherlich 2 1 1 1 :=
      ht0 ▸ Real.log_pos (by norm_num)
    have hf1 : fanoX P₀ canonicalSpreaders (underdispTimeMitscherlich 2 1 1 1) = 1 := by
      rw [fanoX_mitscherlich P₀ canonicalSpreaders canonicalInactives
          (rho := 2) (alpha := 1) (beta := 1)
          (by norm_num) zero_lt_one zero_lt_one le_rfl ht0_pos.le, ht0]
      simp only [Nat.cast_one, neg_mul, one_mul]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    refine ⟨P₀, inferInstance, inferInstance, ht0_pos, hf1, ?_⟩
    rw [ProbabilityTheory.isUnderdispersed_iff, ← fanoX_def, hf1]
    exact lt_irrefl 1
  · let mu₁ := mitscherlichInact 2 1 (1 / 4) 1
    have hcont₁ : ContinuousOn mu₁ (Set.Ici 0) :=
      continuousOn_mitscherlichInact (by norm_num) zero_lt_one (by norm_num) le_rfl
    have hnn₁ : ∀ t ≥ 0, 0 ≤ mu₁ t := fun _ ht ↦
      mitscherlichInact_nonneg (rho := 2) (alpha := 1) (beta := 1 / 4)
        (by norm_num) zero_lt_one (by norm_num) le_rfl ht
    let P₁ := canonicalMeasure (fun t ↦ (2 : ℝ) * mu₁ t) mu₁
      (continuousOn_const.mul hcont₁) hcont₁
      (fun _ ht ↦ mul_nonneg (by norm_num) (hnn₁ _ ht)) hnn₁ 1
    have hlt2 : underdispTimeMitscherlich 2 1 (1 / 4) 1 < 2 := by
      rw [underdispTimeMitscherlich_apply,
        show (1 / (1 : ℝ)) * Real.log (1 / 4 * (2 + 1) / (1 / 4 * (2 + 1) - ((1 : ℕ) : ℝ))) =
          Real.log 3 by norm_num]
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (3 : ℝ) < 2 ^ 2 := by norm_num
        _ < Real.exp 1 ^ 2 := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    refine ⟨P₁, inferInstance, inferInstance, hlt2, ?_⟩
    exact isUnderdispersed_X_mitscherlich_of_le P₁ canonicalSpreaders canonicalInactives
      (rho := 2) (alpha := 1) (beta := 1 / 4)
      (by norm_num) zero_lt_one (by norm_num) le_rfl (by norm_num) (by norm_num)

end MitscherlichMoments

/-! ### 3. Table 4 Case (II) Mitscherlich asymptotic limits -/

section MitscherlichLimits

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Table 4 Case (II) time limit `t → +∞` for `m_X`, `m_Y`, `Var_X`, `Var_Y`, `Cov`, `r`,
confirming exact finite limits for `Var_Y`, `Cov`, and `r`. -/
theorem tendsto_mitscherlich_atTop_t (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {rho alpha beta : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {j : ℕ} (hj : 1 ≤ j)
    [hproc : IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mitscherlichInact rho alpha beta j t)
      (mitscherlichInact rho alpha beta j) j] :
    Tendsto (meanX P X) atTop (𝓝 ((j : ℝ) + beta * (rho - 1))) ∧
      Tendsto (meanY P Y) atTop (𝓝 beta) ∧
      Tendsto (varX P X) atTop (𝓝 (beta * (rho + 1) * ((j : ℝ) + beta * (rho - 1)) / (j : ℝ))) ∧
      Tendsto (varY P Y) atTop (𝓝 (let A := 1 + (rho - 1) * beta / (j : ℝ)
        (j : ℝ) * ((rho + 1) * A ^ 2 +
          (rho ^ 2 - 4 * rho * Real.log A - 1) * A - rho * (rho + 1)) / (rho - 1) ^ 3)) ∧
      Tendsto (covXY P X Y) atTop (𝓝 (let A := 1 + (rho - 1) * beta / (j : ℝ)
        (j : ℝ) * A *
          ((rho + 1) * A - 1 - rho * (1 + 2 * Real.log A)) / (rho - 1) ^ 2)) ∧
      Tendsto (corrIndex P X Y) atTop
        (𝓝 (1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
          2 * rho * Real.log (1 + (rho - 1) * beta / (j : ℝ)) / (beta * (rho - 1) ^ 2))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  let A : ℝ := 1 + (rho - 1) * beta / (j : ℝ)
  have hA_gt : 1 < A := by dsimp [A]; nlinarith [div_pos (mul_pos hr1 hbeta) hj_pos]
  let M₀ : ℝ := (1 / (rho - 1)) * Real.log A
  have hM₀_pos : 0 < M₀ := mul_pos (one_div_pos.mpr hr1) (Real.log_pos hA_gt)
  have hcont := continuousOn_mitscherlichInact hrho halpha hbeta hj
  have hnn : ∀ s ≥ 0, 0 ≤ mitscherlichInact rho alpha beta j s := fun _ hs ↦
    mitscherlichInact_nonneg hrho halpha hbeta hj hs
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-alpha * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos halpha))
  have hM_lim : Tendsto (fun t : ℝ ↦ cumInact (mitscherlichInact rho alpha beta j) t) atTop
      (𝓝 M₀) := by
    have hlog : Tendsto (fun t : ℝ ↦
        (1 / (rho - 1)) * Real.log (1 + ((rho - 1) * beta / (j : ℝ)) *
          (1 - Real.exp (-alpha * t)))) atTop (𝓝 M₀) := by
      simpa only [sub_zero, mul_one, M₀, A] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul
          ((rho - 1) * beta / (j : ℝ)) |>.const_add 1).log (by linarith) |>.const_mul
          (1 / (rho - 1))
    refine hlog.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    exact (cumInact_mitscherlich hrho halpha hbeta hj ht).symm
  have hbase := tendsto_prop_moments_of_tendsto_pos (F := atTop) (fun _ ↦ P)
    (fun _ ↦ X) (fun _ ↦ Y) (fun _ ↦ mitscherlichInact rho alpha beta j) id hrho hM₀_pos hj
    (Filter.Eventually.of_forall fun _ ↦ hcont)
    (Filter.Eventually.of_forall fun _ ↦ hnn)
    (Filter.eventually_ge_atTop 0)
    (Filter.Eventually.of_forall fun _ ↦ hproc) hM_lim
  have hL_eq : (rho - 1) * M₀ = Real.log A := by
    dsimp [M₀]; field_simp [hr1.ne']
  have hexp_eq : Real.exp ((rho - 1) * M₀) = A := by rw [hL_eq, Real.exp_log (by linarith)]
  have hj0 := hj_pos.ne'
  have hr10 := hr1.ne'
  have hbeta0 := hbeta.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (show (j : ℝ) * Real.exp ((rho - 1) * M₀) = (j : ℝ) + beta * (rho - 1) by
      rw [hexp_eq]; dsimp [A]; field_simp) ▸ hbase.1
  · refine (show (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * M₀) - 1) = beta by
      rw [hexp_eq]; dsimp [A]; field_simp; ring) ▸ hbase.2.1
  · refine (show (j : ℝ) * (rho + 1) / (rho - 1) * Real.exp ((rho - 1) * M₀) *
        (Real.exp ((rho - 1) * M₀) - 1) =
        beta * (rho + 1) * ((j : ℝ) + beta * (rho - 1)) / (j : ℝ) by
      rw [hexp_eq]; dsimp [A]; field_simp; ring) ▸ hbase.2.2.1
  · have h4 := hbase.2.2.2.1
    dsimp only at h4
    rw [hL_eq, show Real.exp (2 * Real.log A) = A ^ 2 by
        rw [show 2 * Real.log A = (2 : ℕ) * Real.log A by norm_num, Real.exp_nat_mul,
          Real.exp_log (by linarith)],
      Real.exp_log (by linarith)] at h4
    exact h4
  · have h5 := hbase.2.2.2.2.1
    dsimp only at h5
    rw [hL_eq, Real.exp_log (by linarith)] at h5
    exact h5
  · refine (show 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
        2 * M₀ * rho / ((j : ℝ) * (Real.exp ((rho - 1) * M₀) - 1)) =
        1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
          2 * rho * Real.log (1 + (rho - 1) * beta / (j : ℝ)) / (beta * (rho - 1) ^ 2) by
      rw [hexp_eq]; dsimp [M₀, A]; field_simp; ring) ▸ hbase.2.2.2.2.2

/-- Table 4 Case (II) parameter limit `α → 0⁺` for fixed `t > 0`. -/
theorem tendsto_mitscherlich_nhdsGT_zero_alpha (P : ℝ → Measure Ω)
    [∀ alpha, IsProbabilityMeasure (P alpha)] (X Y : ℝ → ℝ → Ω → ℕ)
    {rho beta : ℝ} (hrho : 1 < rho) (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ alpha > 0, IsTwoDimBirthDeathProcess (P alpha) (X alpha) (Y alpha)
      (fun s ↦ rho * mitscherlichInact rho alpha beta j s)
      (mitscherlichInact rho alpha beta j) j) :
    Tendsto (fun alpha ↦ meanX (P alpha) (X alpha) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
      Tendsto (fun alpha ↦ meanY (P alpha) (Y alpha) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun alpha ↦ varX (P alpha) (X alpha) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun alpha ↦ varY (P alpha) (Y alpha) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun alpha ↦ covXY (P alpha) (X alpha) (Y alpha) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun alpha ↦ corrIndex (P alpha) (X alpha) (Y alpha) t) (𝓝[>] 0)
        (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hev_a : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), 0 < alpha := self_mem_nhdsWithin
  have hM_lim : Tendsto (fun alpha ↦ cumInact (mitscherlichInact rho alpha beta j) t)
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev_a.mono fun alpha ha ↦ ?_⟩
    · have hexp0 : Tendsto (fun alpha : ℝ ↦ Real.exp (-alpha * t)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous fun alpha : ℝ ↦ Real.exp (-alpha * t) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlog : Tendsto (fun alpha : ℝ ↦
          (1 / (rho - 1)) * Real.log (1 + ((rho - 1) * beta / (j : ℝ)) *
            (1 - Real.exp (-alpha * t)))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul
          ((rho - 1) * beta / (j : ℝ)) |>.const_add 1).log (by norm_num)).const_mul
          (1 / (rho - 1))
      refine hlog.congr' (hev_a.mono fun alpha ha ↦ ?_)
      exact (cumInact_mitscherlich hrho ha hbeta hj ht.le).symm
    · rw [cumInact_mitscherlich hrho ha hbeta hj ht.le]
      exact mitscherlichCumInact_pos hrho ha hbeta hj ht
  exact tendsto_prop_moments_of_tendsto_zero (F := 𝓝[>] 0) P X Y
    (fun alpha ↦ mitscherlichInact rho alpha beta j) (fun _ ↦ t) hrho hj
    (hev_a.mono fun alpha ha ↦ continuousOn_mitscherlichInact hrho ha hbeta hj)
    (hev_a.mono fun alpha ha _ hs ↦ mitscherlichInact_nonneg hrho ha hbeta hj hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    (hev_a.mono fun alpha ha ↦ hproc alpha ha) hM_lim

/-- Table 4 Case (II) parameter limit `α → +∞` for fixed `t > 0`, confirming exact finite limits
for `Var_Y`, `Cov`, and `r`. -/
theorem tendsto_mitscherlich_atTop_alpha (P : ℝ → Measure Ω)
    [∀ alpha, IsProbabilityMeasure (P alpha)] (X Y : ℝ → ℝ → Ω → ℕ)
    {rho beta : ℝ} (hrho : 1 < rho) (hbeta : 0 < beta) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ alpha > 0, IsTwoDimBirthDeathProcess (P alpha) (X alpha) (Y alpha)
      (fun s ↦ rho * mitscherlichInact rho alpha beta j s)
      (mitscherlichInact rho alpha beta j) j) :
    Tendsto (fun alpha ↦ meanX (P alpha) (X alpha) t) atTop
        (𝓝 ((j : ℝ) + beta * (rho - 1))) ∧
      Tendsto (fun alpha ↦ meanY (P alpha) (Y alpha) t) atTop (𝓝 beta) ∧
      Tendsto (fun alpha ↦ varX (P alpha) (X alpha) t) atTop
        (𝓝 (beta * (rho + 1) * ((j : ℝ) + beta * (rho - 1)) / (j : ℝ))) ∧
      Tendsto (fun alpha ↦ varY (P alpha) (Y alpha) t) atTop
        (𝓝 (let A := 1 + (rho - 1) * beta / (j : ℝ)
          (j : ℝ) * ((rho + 1) * A ^ 2 +
            (rho ^ 2 - 4 * rho * Real.log A - 1) * A - rho * (rho + 1)) / (rho - 1) ^ 3)) ∧
      Tendsto (fun alpha ↦ covXY (P alpha) (X alpha) (Y alpha) t) atTop
        (𝓝 (let A := 1 + (rho - 1) * beta / (j : ℝ)
          (j : ℝ) * A *
            ((rho + 1) * A - 1 - rho * (1 + 2 * Real.log A)) / (rho - 1) ^ 2)) ∧
      Tendsto (fun alpha ↦ corrIndex (P alpha) (X alpha) (Y alpha) t) atTop
        (𝓝 (1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
          2 * rho * Real.log (1 + (rho - 1) * beta / (j : ℝ)) / (beta * (rho - 1) ^ 2))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr1 : 0 < rho - 1 := sub_pos.mpr hrho
  let A : ℝ := 1 + (rho - 1) * beta / (j : ℝ)
  have hA_gt : 1 < A := by dsimp [A]; nlinarith [div_pos (mul_pos hr1 hbeta) hj_pos]
  let M₀ : ℝ := (1 / (rho - 1)) * Real.log A
  have hM₀_pos : 0 < M₀ := mul_pos (one_div_pos.mpr hr1) (Real.log_pos hA_gt)
  have hev_a : ∀ᶠ alpha in atTop, (0 : ℝ) < alpha := eventually_gt_atTop (0 : ℝ)
  have hexp_lim : Tendsto (fun alpha : ℝ ↦ Real.exp (-alpha * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (((tendsto_id.atTop_mul_const ht).const_mul_atTop_of_neg
        (by norm_num : (-1 : ℝ) < 0)).congr fun alpha ↦ by simp only [id_eq]; ring)
  have hM_lim : Tendsto (fun alpha ↦ cumInact (mitscherlichInact rho alpha beta j) t)
      atTop (𝓝 M₀) := by
    have hlog : Tendsto (fun alpha : ℝ ↦
        (1 / (rho - 1)) * Real.log (1 + ((rho - 1) * beta / (j : ℝ)) *
          (1 - Real.exp (-alpha * t)))) atTop (𝓝 M₀) := by
      simpa only [sub_zero, mul_one, M₀, A] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul
          ((rho - 1) * beta / (j : ℝ)) |>.const_add 1).log (by linarith) |>.const_mul
          (1 / (rho - 1))
    refine hlog.congr' (hev_a.mono fun alpha ha ↦ ?_)
    exact (cumInact_mitscherlich hrho ha hbeta hj ht.le).symm
  have hbase := tendsto_prop_moments_of_tendsto_pos (F := atTop) P X Y
    (fun alpha ↦ mitscherlichInact rho alpha beta j) (fun _ ↦ t) hrho hM₀_pos hj
    (hev_a.mono fun alpha ha ↦ continuousOn_mitscherlichInact hrho ha hbeta hj)
    (hev_a.mono fun alpha ha _ hs ↦ mitscherlichInact_nonneg hrho ha hbeta hj hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    (hev_a.mono fun alpha ha ↦ hproc alpha ha) hM_lim
  have hL_eq : (rho - 1) * M₀ = Real.log A := by dsimp [M₀]; field_simp [hr1.ne']
  have hexp_eq : Real.exp ((rho - 1) * M₀) = A := by rw [hL_eq, Real.exp_log (by linarith)]
  have hj0 := hj_pos.ne'
  have hr10 := hr1.ne'
  have hbeta0 := hbeta.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (show (j : ℝ) * Real.exp ((rho - 1) * M₀) = (j : ℝ) + beta * (rho - 1) by
      rw [hexp_eq]; dsimp [A]; field_simp) ▸ hbase.1
  · refine (show (j : ℝ) / (rho - 1) * (Real.exp ((rho - 1) * M₀) - 1) = beta by
      rw [hexp_eq]; dsimp [A]; field_simp; ring) ▸ hbase.2.1
  · refine (show (j : ℝ) * (rho + 1) / (rho - 1) * Real.exp ((rho - 1) * M₀) *
        (Real.exp ((rho - 1) * M₀) - 1) =
        beta * (rho + 1) * ((j : ℝ) + beta * (rho - 1)) / (j : ℝ) by
      rw [hexp_eq]; dsimp [A]; field_simp; ring) ▸ hbase.2.2.1
  · have h4 := hbase.2.2.2.1
    dsimp only at h4
    rw [hL_eq, show Real.exp (2 * Real.log A) = A ^ 2 by
        rw [show 2 * Real.log A = (2 : ℕ) * Real.log A by norm_num, Real.exp_nat_mul,
          Real.exp_log (by linarith)],
      Real.exp_log (by linarith)] at h4
    exact h4
  · have h5 := hbase.2.2.2.2.1
    dsimp only at h5
    rw [hL_eq, Real.exp_log (by linarith)] at h5
    exact h5
  · refine (show 1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
        2 * M₀ * rho / ((j : ℝ) * (Real.exp ((rho - 1) * M₀) - 1)) =
        1 + 1 / (j : ℝ) + 2 / ((j : ℝ) * (rho - 1)) -
          2 * rho * Real.log (1 + (rho - 1) * beta / (j : ℝ)) / (beta * (rho - 1) ^ 2) by
      rw [hexp_eq]; dsimp [M₀, A]; field_simp; ring) ▸ hbase.2.2.2.2.2

/-- Table 4 Case (II) parameter limit `β → 0⁺` for fixed `t > 0`. -/
theorem tendsto_mitscherlich_nhdsGT_zero_beta (P : ℝ → Measure Ω)
    [∀ beta, IsProbabilityMeasure (P beta)] (X Y : ℝ → ℝ → Ω → ℕ)
    {rho alpha : ℝ} (hrho : 1 < rho) (halpha : 0 < alpha) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 < t)
    (hproc : ∀ beta > 0, IsTwoDimBirthDeathProcess (P beta) (X beta) (Y beta)
      (fun s ↦ rho * mitscherlichInact rho alpha beta j s)
      (mitscherlichInact rho alpha beta j) j) :
    Tendsto (fun beta ↦ meanX (P beta) (X beta) t) (𝓝[>] 0) (𝓝 (j : ℝ)) ∧
      Tendsto (fun beta ↦ meanY (P beta) (Y beta) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun beta ↦ varX (P beta) (X beta) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun beta ↦ varY (P beta) (Y beta) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun beta ↦ covXY (P beta) (X beta) (Y beta) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun beta ↦ corrIndex (P beta) (X beta) (Y beta) t) (𝓝[>] 0)
        (𝓝 (((j : ℝ) - 1) / (j : ℝ))) := by
  have hev_b : ∀ᶠ beta in 𝓝[>] (0 : ℝ), 0 < beta := self_mem_nhdsWithin
  have hM_lim : Tendsto (fun beta ↦ cumInact (mitscherlichInact rho alpha beta j) t)
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev_b.mono fun beta hb ↦ ?_⟩
    · have hlin : Tendsto (fun beta : ℝ ↦
          1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * t))) (𝓝[>] 0) (𝓝 1) := by
        have hc0 : Continuous fun beta : ℝ ↦
            1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * t)) := by fun_prop
        simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlog : Tendsto (fun beta : ℝ ↦ (1 / (rho - 1)) * Real.log
          (1 + ((rho - 1) * beta / (j : ℝ)) * (1 - Real.exp (-alpha * t)))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hlin.log one_ne_zero).const_mul (1 / (rho - 1))
      refine hlog.congr' (hev_b.mono fun beta hb ↦ ?_)
      exact (cumInact_mitscherlich hrho halpha hb hj ht.le).symm
    · rw [cumInact_mitscherlich hrho halpha hb hj ht.le]
      exact mitscherlichCumInact_pos hrho halpha hb hj ht
  exact tendsto_prop_moments_of_tendsto_zero (F := 𝓝[>] 0) P X Y
    (fun beta ↦ mitscherlichInact rho alpha beta j) (fun _ ↦ t) hrho hj
    (hev_b.mono fun beta hb ↦ continuousOn_mitscherlichInact hrho halpha hb hj)
    (hev_b.mono fun beta hb _ hs ↦ mitscherlichInact_nonneg hrho halpha hb hj hs)
    (Filter.Eventually.of_forall fun _ ↦ ht.le)
    (hev_b.mono fun beta hb ↦ hproc beta hb) hM_lim

end MitscherlichLimits

end Papers.arxiv_2405_06123
