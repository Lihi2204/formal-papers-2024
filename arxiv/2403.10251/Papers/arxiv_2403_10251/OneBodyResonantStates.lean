module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v3), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.SchrodingerEq
public import Papers.arxiv_2403_10251.StationaryResonantStates
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Time-Evolving One-Body Resonant States

This module formalizes Section 4.1 of Nishino and Hatano (`arXiv:2403.10251v3`), constructing the
time-evolving one-body resonant states for both non-degenerate parameters ($\eta \neq 0$) and
exceptional points ($\eta = 0$), verifying their initial conditions and time-dependent Schrödinger
equations, establishing their causal stationary resonant state decomposition and retarded lead-dot
relation, proving causal compact support and $L^2$-normalizability for all real times, and proving
exact total probability conservation for all $t \ge 0$.

## Main declarations

- `DoubleQuantumDot.oneBodyResonantLead`, `DoubleQuantumDot.oneBodyResonantDot`,
  `DoubleQuantumDot.oneBodyResonantWavefunction`,
  `DoubleQuantumDot.oneBodyResonantWavefunction_lead`,
  `DoubleQuantumDot.oneBodyResonantWavefunction_dot`: time-evolving one-body resonant wavefunction
  $(g_m(x, t), e_\alpha(t))$ for $\eta \neq 0$.
- `DoubleQuantumDot.oneBodyResonantLead_zero_time`,
  `DoubleQuantumDot.oneBodyResonantDot_zero_time`,
  `DoubleQuantumDot.oneBodyResonantWavefunction_initial`,
  `DoubleQuantumDot.oneBodyResonantWavefunction_isSol`: localized dot initial condition $g_m(x, 0)
  = 0$, $e_\alpha(0) = \psi_\alpha$ and verification of `IsOneElectronSchrodingerSol` for
  $\eta \neq 0$.
- `DoubleQuantumDot.oneBodyResonantLeadEP`, `DoubleQuantumDot.oneBodyResonantDotEP`,
  `DoubleQuantumDot.oneBodyResonantWavefunctionEP`,
  `DoubleQuantumDot.oneBodyResonantWavefunctionEP_lead`,
  `DoubleQuantumDot.oneBodyResonantWavefunctionEP_dot`,
  `DoubleQuantumDot.oneBodyResonantLeadEP_zero_time`,
  `DoubleQuantumDot.oneBodyResonantDotEP_zero_time`,
  `DoubleQuantumDot.oneBodyResonantWavefunctionEP_initial`,
  `DoubleQuantumDot.oneBodyResonantWavefunctionEP_isSol`: exceptional-point ($\eta = 0$)
  polynomial-exponential resonant state, initial condition, and Schrödinger solution proof.
- `DoubleQuantumDot.oneBodyResonantLead_eq_sum_stationary`,
  `DoubleQuantumDot.oneBodyResonantDot_eq_sum_stationary`,
  `DoubleQuantumDot.oneBodyResonantLead_eq_dot_retarded`,
  `DoubleQuantumDot.oneBodyResonantLeadEP_eq_dot_retarded`: causal superposition of stationary
  resonant eigenstates with $\tilde{\theta}(t - x)$ wavefront truncation and retarded lead-dot
  representation $g_m(x, t) = -\mathrm{i} \tilde{\theta}(t - x) \theta(x) \sum_\alpha v_{m\alpha}
  e_\alpha(t - x)$.
- `DoubleQuantumDot.oneBodyResonantLead_eq_zero_of_notMem_Ico`,
  `DoubleQuantumDot.oneBodyResonantLead_eq_zero_of_notMem_Ioo`,
  `DoubleQuantumDot.oneBodyResonantLeadEP_eq_zero_of_notMem_Ico`,
  `DoubleQuantumDot.oneBodyResonantLeadEP_eq_zero_of_notMem_Ioo`,
  `DoubleQuantumDot.oneBodyResonantWavefunction_isNormalizableAt`,
  `DoubleQuantumDot.oneBodyResonantWavefunctionEP_isNormalizableAt`,
  `DoubleQuantumDot.oneBodyResonantWavefunction_totalProb`,
  `DoubleQuantumDot.oneBodyResonantWavefunctionEP_totalProb`: causal support on $[0, t)$,
  $L^2$-normalizability for all $t \in \mathbb{R}$, and exact unitarity / probability conservation
  $\sum_m \int_{\mathbb{R}} |g_m(x, t)|^2\,dx + \sum_\alpha |e_\alpha(t)|^2 = |\psi_0|^2 +
  |\psi_1|^2$ for all $t \ge 0$.
- `parallelDQD_oneBodyResonant_unitary`, `parallelDQD_oneBodyResonantEP_unitary`: concrete
  non-vacuity benchmarks on the parallel-coupled double quantum dot.

## Source correspondence

In `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v3`):
- Section 4.1 (lines 1811–2060):
  - Localized dot initial condition: lines
    1845–1851.
  - Proposition 4.1(i) ($\eta \neq 0$): lines 1861–1879.
  - Proposition 4.1(ii) ($\eta = 0$): lines 1880–1900.
  - Retarded lead-dot identity: lines 1986–1999.
  - Causal stationary resonant state decomposition: lines 2019–2043.
  - Causal spatial truncation, $L^2$-normalizability, and total probability conservation: lines
    2044–2059.

## Formalization Notes

None. Routine formalization conventions (zero-based `Fin 2` indexing, explicit $\eta \neq 0$ and
$\eta = 0$ hypotheses, and $x \neq 0$ outside $(0, t)$ due to the symmetric junction value
$\theta(0) = 1/2$) are made explicit.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

/-! ### Private algebraic, calculus, and measure-theoretic helpers -/

private theorem gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β :=
  rfl

private theorem vPrimeDot_zero (dqd : DoubleQuantumDot) :
    dqd.vPrimeDot 0 = dqd.vPrime :=
  rfl

private theorem vPrimeDot_one (dqd : DoubleQuantumDot) :
    dqd.vPrimeDot 1 = star dqd.vPrime :=
  rfl

private theorem couplingY_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign) :
    dqd.couplingY m α s =
      (1 / dqd.etaSigned s) *
        (Complex.I * dqd.lambda α s.flip * dqd.v m (otherDot α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) :=
  rfl

private theorem oneBodyStationaryResDot_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (α : Fin 2) :
    dqd.oneBodyStationaryResDot ψ s α =
      (1 / dqd.etaSigned s.flip) *
        (ψ α * dqd.lambda α s.flip +
          ψ (otherDot α) * Complex.I *
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α))) :=
  rfl

private theorem oneBodyStationaryResLead_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2) (x : ℝ) :
    dqd.oneBodyStationaryResLead ψ s m x =
      (∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergy s * x) * heavisideHalf x :=
  rfl

private theorem step_product_at_zero_time (x : ℝ) :
    heavisideZero (0 - x) * heavisideHalf x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [heavisideHalf_neg hx, mul_zero]
  · rw [sub_zero, heavisideZero_zero, zero_mul]
  · have hnx : 0 - x ≤ 0 := by linarith
    rw [heavisideZero_nonpos hnx, zero_mul]

private theorem step_product_eq_zero_of_notMem_Ico {x t : ℝ} (hx : x ∉ Set.Ico 0 t) :
    heavisideZero (t - x) * heavisideHalf x = 0 := by
  rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
  rcases hx with hx_neg | htx
  · simp [heavisideHalf_neg hx_neg]
  · have hsub : t - x ≤ 0 := sub_nonpos.mpr htx
    simp [heavisideZero_nonpos hsub]

private theorem step_product_eq_zero_of_notMem_Ioo {x t : ℝ}
    (hx : x ∉ Set.Ioo 0 t) (hx0 : x ≠ 0) :
    heavisideZero (t - x) * heavisideHalf x = 0 := by
  refine step_product_eq_zero_of_notMem_Ico ?_
  intro hico
  exact hx ⟨lt_of_le_of_ne hico.1 hx0.symm, hico.2⟩

private theorem step_product_eq_one_of_mem_Ioo {x t : ℝ} (hx : x ∈ Set.Ioo 0 t) :
    heavisideZero (t - x) * heavisideHalf x = 1 := by
  have htx : 0 < t - x := sub_pos.mpr hx.2
  rw [heavisideZero_pos htx, heavisideHalf_pos hx.1, mul_one]

private theorem ofReal_step_product_eq_zero {x t : ℝ}
    (h : heavisideZero (t - x) * heavisideHalf x = 0) :
    (heavisideZero (t - x) : ℂ) * (heavisideHalf x : ℂ) = 0 := by
  rw [← Complex.ofReal_mul, h, Complex.ofReal_zero]

private theorem ofReal_step_product_eq_one {x t : ℝ} (hx : x ∈ Set.Ioo 0 t) :
    (heavisideZero (t - x) : ℂ) * (heavisideHalf x : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, step_product_eq_one_of_mem_Ioo hx, Complex.ofReal_one]

private theorem chiral_wavefront_lead_pde
    (H : Fin 2 → ℂ → ℂ) (hdiff : ∀ m : Fin 2, Differentiable ℂ (H m))
    (g : Fin 2 → ℝ → ℝ → ℂ)
    (hg : ∀ m x t, g m x t = H m ((x : ℂ) - t) * heavisideZero (t - x) * heavisideHalf x) :
    ∀ t : ℝ, 0 < t → ∀ m : Fin 2, ∀ x : ℝ, x ≠ 0 → x ≠ t →
      ∃ gx gt : ℂ,
        HasDerivAt (fun y : ℝ ↦ g m y t) gx x ∧
        HasDerivAt (fun τ : ℝ ↦ g m x τ) gt t ∧
        Complex.I * gt = (1 / Complex.I) * gx := by
  intro t ht m x hx0 hxt
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · refine ⟨0, 0, ?_, ?_, by simp⟩
    · have hev : (fun y : ℝ ↦ g m y t) =ᶠ[nhds x] fun _ ↦ 0 := by
        filter_upwards [eventuallyEq_heavisideHalf_of_neg hx_neg] with y hy
        simp [hg, hy]
      exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
    · have hconst : (fun τ : ℝ ↦ g m x τ) = fun _ ↦ 0 := by
        ext τ
        simp [hg, heavisideHalf_neg hx_neg]
      rw [hconst]
      exact hasDerivAt_const t (0 : ℂ)
  · rcases lt_or_gt_of_ne hxt with hxt_lt | hxt_gt
    · have hx_mem : x ∈ Set.Ioo 0 t := ⟨hx_pos, hxt_lt⟩
      set d : ℂ := deriv (H m) ((x : ℂ) - t)
      have hH : HasDerivAt (H m) d ((x : ℂ) - t) := (hdiff m ((x : ℂ) - t)).hasDerivAt
      refine ⟨d, -d, ?_, ?_, ?_⟩
      · have hev : (fun y : ℝ ↦ g m y t) =ᶠ[nhds x] fun y : ℝ ↦ H m ((y : ℂ) - t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
          rw [hg, mul_assoc, ofReal_step_product_eq_one hy, mul_one]
        have hsub : HasDerivAt (fun y : ℝ ↦ (y : ℂ) - t) 1 x := by
          simpa using ((hasDerivAt_id (x : ℂ)).sub_const (t : ℂ)).comp_ofReal
        have hcomp : HasDerivAt (fun y : ℝ ↦ H m ((y : ℂ) - t)) (d * 1) x := hH.comp x hsub
        rw [mul_one] at hcomp
        exact hcomp.congr_of_eventuallyEq hev
      · have hev : (fun τ : ℝ ↦ g m x τ) =ᶠ[nhds t] fun τ : ℝ ↦ H m ((x : ℂ) - τ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hxt_lt] with τ hτ
          rw [hg, mul_assoc, ofReal_step_product_eq_one ⟨hx_pos, hτ⟩, mul_one]
        have hsub : HasDerivAt (fun τ : ℝ ↦ (x : ℂ) - τ) (-1) t := by
          simpa using ((hasDerivAt_id (t : ℂ)).const_sub (x : ℂ)).comp_ofReal
        have hcomp : HasDerivAt (fun τ : ℝ ↦ H m ((x : ℂ) - τ)) (d * (-1)) t := hH.comp t hsub
        rw [mul_neg_one] at hcomp
        exact hcomp.congr_of_eventuallyEq hev
      · rw [one_div, Complex.inv_I]
        ring
    · refine ⟨0, 0, ?_, ?_, by simp⟩
      · have hev : (fun y : ℝ ↦ g m y t) =ᶠ[nhds x] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hxt_gt] with y (hy : t < y)
          have hsub : t - y ≤ 0 := by linarith
          simp [hg, heavisideZero_nonpos hsub]
        exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
      · have hev : (fun τ : ℝ ↦ g m x τ) =ᶠ[nhds t] fun _ ↦ 0 := by
          filter_upwards [isOpen_Iio.mem_nhds hxt_gt] with τ (hτ : τ < x)
          have hsub : τ - x ≤ 0 := by linarith
          simp [hg, heavisideZero_nonpos hsub]
        exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev

private theorem chiral_wavefront_lead_characteristic
    (H : Fin 2 → ℂ → ℂ) (g : Fin 2 → ℝ → ℝ → ℂ)
    (hg : ∀ m x t, g m x t = H m ((x : ℂ) - t) * heavisideZero (t - x) * heavisideHalf x) :
    ∀ m : Fin 2, ∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, 0 ≤ t → ∀ a : ℝ,
      0 < x * (x + a) → 0 ≤ t + a → g m (x + a) (t + a) = g m x t := by
  intro m x hx0 t _ a hxa _
  rw [hg m (x + a) (t + a), hg m x t]
  have harg : ((x + a : ℝ) : ℂ) - ((t + a : ℝ) : ℂ) = (x : ℂ) - (t : ℂ) := by
    push_cast
    ring
  have hdiff : (t + a) - (x + a) = t - x := by ring
  have hhalf : heavisideHalf (x + a) = heavisideHalf x := by
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hxa_neg : x + a < 0 := neg_of_mul_pos_right hxa hx_neg.le
      rw [heavisideHalf_neg hxa_neg, heavisideHalf_neg hx_neg]
    · have hxa_pos : 0 < x + a := pos_of_mul_pos_right hxa hx_pos.le
      rw [heavisideHalf_pos hxa_pos, heavisideHalf_pos hx_pos]
  rw [harg, hdiff, hhalf]

private theorem chiral_wavefront_lead_matching
    (dqd : DoubleQuantumDot) (H : Fin 2 → ℂ → ℂ)
    (hcont : ∀ m : Fin 2, Continuous (H m))
    (e : Fin 2 → ℝ → ℂ)
    (hmatch : ∀ t : ℝ, 0 < t → ∀ m : Fin 2,
      H m (-t) = -Complex.I * ∑ α : Fin 2, dqd.v m α * e α t)
    (g : Fin 2 → ℝ → ℝ → ℂ)
    (hg : ∀ m x t, g m x t = H m ((x : ℂ) - t) * heavisideZero (t - x) * heavisideHalf x) :
    ∀ t : ℝ, 0 < t → ∀ m : Fin 2,
      ∃ gPlus gMinus : ℂ,
        Filter.Tendsto (fun x : ℝ ↦ g m x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds gPlus) ∧
        Filter.Tendsto (fun x : ℝ ↦ g m x t) (nhdsWithin 0 (Set.Iio 0)) (nhds gMinus) ∧
        gPlus - gMinus = -Complex.I * ∑ α : Fin 2, dqd.v m α * e α t ∧
        g m 0 t = (1 / 2 : ℂ) * (gPlus + gMinus) := by
  intro t ht m
  refine ⟨H m (-t), 0, ?_, ?_, ?_, ?_⟩
  · have hH_cont : Continuous (fun x : ℝ ↦ H m ((x : ℂ) - t)) :=
      (hcont m).comp (Complex.continuous_ofReal.sub continuous_const)
    have hH_lim : Filter.Tendsto (fun x : ℝ ↦ H m ((x : ℂ) - t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (H m (-t))) := by
      have h0 : H m (((0 : ℝ) : ℂ) - t) = H m (-t) := by simp
      rw [← h0]
      exact tendsto_nhdsWithin_of_tendsto_nhds hH_cont.continuousAt.tendsto
    refine hH_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with x hx
    rw [hg, mul_assoc, ofReal_step_product_eq_one hx, mul_one]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simp [hg, heavisideHalf_neg hx]
  · rw [sub_zero]
    exact hmatch t ht m
  · simp [hg, heavisideZero_pos ht, heavisideHalf_zero]
    ring

private theorem normSq_chiral_wavefront_integrable
    (F : ℝ → ℂ) (hF : Continuous F)
    (g : ℝ → ℂ) (t : ℝ)
    (hg : ∀ x, g x = F x * heavisideZero (t - x) * heavisideHalf x) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Complex.normSq (g x)) := by
  rcases le_or_gt t 0 with ht | ht
  · have hzero : (fun x : ℝ ↦ Complex.normSq (g x)) = fun _ ↦ 0 := by
      ext x
      have hx : x ∉ Set.Ico 0 t := by
        rw [Set.mem_Ico]
        intro ⟨h0, hxt⟩
        linarith
      rw [hg x, mul_assoc, ofReal_step_product_eq_zero (step_product_eq_zero_of_notMem_Ico hx),
        mul_zero, Complex.normSq_zero]
    rw [hzero]
    exact MeasureTheory.integrable_zero ℝ ℝ MeasureTheory.volume
  · have hcont : ContinuousOn (fun x : ℝ ↦ Complex.normSq (F x)) (Set.Icc 0 t) :=
      (Complex.continuous_normSq.comp hF).continuousOn
    have hint : MeasureTheory.Integrable
        ((Set.Ioo 0 t).indicator (fun x : ℝ ↦ Complex.normSq (F x))) :=
      integrable_indicator_Ioo_of_continuousOn hcont
    refine hint.congr ?_
    have hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hae] with x hx0
    by_cases hx : x ∈ Set.Ioo 0 t
    · rw [Set.indicator_of_mem hx, hg x, mul_assoc, ofReal_step_product_eq_one hx, mul_one]
    · rw [Set.indicator_of_notMem hx, hg x, mul_assoc,
        ofReal_step_product_eq_zero (step_product_eq_zero_of_notMem_Ioo hx hx0),
        mul_zero, Complex.normSq_zero]

private theorem normSq_chiral_wavefront_integral
    (F : ℝ → ℂ) (g : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ x, g x = F x * heavisideZero (t - x) * heavisideHalf x) :
    (∫ x : ℝ, Complex.normSq (g x)) = ∫ x in (0 : ℝ)..t, Complex.normSq (F x) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : (fun x : ℝ ↦ Complex.normSq (g x)) = fun _ ↦ 0 := by
      ext x
      rw [hg x, mul_assoc, ofReal_step_product_eq_zero (step_product_at_zero_time x),
        mul_zero, Complex.normSq_zero]
    rw [hzero, MeasureTheory.integral_zero, intervalIntegral.integral_same]
  · have hae : (fun x : ℝ ↦ Complex.normSq (g x)) =ᵐ[MeasureTheory.volume]
        (Set.Ioo 0 t).indicator (fun x : ℝ ↦ Complex.normSq (F x)) := by
      have hae0 : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hae0] with x hx0
      by_cases hx : x ∈ Set.Ioo 0 t
      · rw [hg x, mul_assoc, ofReal_step_product_eq_one hx, mul_one, Set.indicator_of_mem hx]
      · rw [hg x, mul_assoc,
          ofReal_step_product_eq_zero (step_product_eq_zero_of_notMem_Ioo hx hx0),
          mul_zero, Complex.normSq_zero, Set.indicator_of_notMem hx]
    rw [MeasureTheory.integral_congr_ae hae, integral_indicator_Ioo_of_continuousOn ht]

private theorem hasDerivAt_normSq_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ : ℝ ↦ Complex.normSq (f τ)) (2 * (star (f t) * f').re) t := by
  have hre : HasDerivAt (fun τ : ℝ ↦ (f τ).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun τ : ℝ ↦ (f τ).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsum : HasDerivAt (fun τ : ℝ ↦ (f τ).re * (f τ).re + (f τ).im * (f τ).im)
      (f'.re * (f t).re + (f t).re * f'.re + (f'.im * (f t).im + (f t).im * f'.im)) t :=
    (hre.mul hre).add (him.mul him)
  have hfn : (fun τ : ℝ ↦ Complex.normSq (f τ)) =
      fun τ : ℝ ↦ (f τ).re * (f τ).re + (f τ).im * (f τ).im := by
    ext τ
    rfl
  rw [hfn]
  convert hsum using 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem sum_normSq_deriv_eq_neg_lead_flux
    (dqd : DoubleQuantumDot) (e : Fin 2 → ℝ → ℂ)
    (hode : ∀ u : ℝ, ∀ α : Fin 2,
      ∃ et : ℂ,
        HasDerivAt (e α) et u ∧
        Complex.I * et =
          ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * e α u +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * e (otherDot α) u)
    (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∑ α : Fin 2, Complex.normSq (e α τ))
      (-∑ m : Fin 2, Complex.normSq (-Complex.I * ∑ α : Fin 2, dqd.v m α * e α u)) u := by
  obtain ⟨et0, het0, hode0⟩ := hode u 0
  obtain ⟨et1, het1, hode1⟩ := hode u 1
  have hsum_fn : (fun τ : ℝ ↦ ∑ α : Fin 2, Complex.normSq (e α τ)) =
      fun τ : ℝ ↦ Complex.normSq (e 0 τ) + Complex.normSq (e 1 τ) := by
    ext τ
    exact sum_fin2 (fun α ↦ Complex.normSq (e α τ))
  rw [hsum_fn]
  have hderiv : HasDerivAt (fun τ : ℝ ↦ Complex.normSq (e 0 τ) + Complex.normSq (e 1 τ))
      (2 * (star (e 0 u) * et0).re + 2 * (star (e 1 u) * et1).re) u :=
    (hasDerivAt_normSq_comp het0).add (hasDerivAt_normSq_comp het1)
  convert hderiv using 1
  have het_solve : ∀ α : Fin 2, ∀ et : ℂ,
      Complex.I * et =
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * e α u +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * e (otherDot α) u →
      et =
        (-Complex.I * (dqd.epsD α : ℂ) - dqd.gamma α α) * e α u +
          (-Complex.I * dqd.vPrimeDot α - dqd.gamma α (otherDot α)) * e (otherDot α) u := by
    intro α et h
    have hmul : -Complex.I * (Complex.I * et) = et := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [← hmul, h]
    ring_nf
    rw [Complex.I_sq]
    ring
  have het0_eq := het_solve 0 et0 hode0
  have het1_eq := het_solve 1 et1 hode1
  simp only [otherDot_zero] at het0_eq
  simp only [otherDot_one] at het1_eq
  have hflux_eq :
      (∑ m : Fin 2, Complex.normSq (-Complex.I * ∑ α : Fin 2, dqd.v m α * e α u)) =
        (∑ m : Fin 2,
          star (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u) *
            (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u)).re := by
    have hnormI : Complex.normSq (-Complex.I) = 1 := by norm_num [Complex.normSq_apply]
    rw [sum_fin2, map_mul, map_mul, hnormI, one_mul, one_mul]
    simp only [sum_fin2, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hflux_eq]
  set z0 : ℂ := star (e 0 u) * e 0 u
  set z1 : ℂ := star (e 1 u) * e 1 u
  set w : ℂ := dqd.vPrime * star (e 0 u) * e 1 u
  have hW :
      2 * (star (e 0 u) * et0 + star (e 1 u) * et1) +
          ∑ m : Fin 2,
            star (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u) *
              (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u) =
        -2 * Complex.I * ((dqd.epsD 0 : ℂ) * z0 + (dqd.epsD 1 : ℂ) * z1 + (w + star w)) := by
    rw [het0_eq, het1_eq]
    simp only [z0, z1, w]
    simp only [gamma_eq, sum_fin2, vPrimeDot_zero, vPrimeDot_one, star_add, star_mul, star_star]
    ring
  have hW_re :
      (2 * (star (e 0 u) * et0 + star (e 1 u) * et1) +
          ∑ m : Fin 2,
            star (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u) *
              (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u)).re = 0 := by
    rw [hW]
    have hz0_im : z0.im = 0 := by simp [z0, Complex.mul_im]; ring
    have hz1_im : z1.im = 0 := by simp [z1, Complex.mul_im]; ring
    simp [Complex.mul_re, Complex.mul_im, hz0_im, hz1_im]
  have hsplit :
      (2 * (star (e 0 u) * et0 + star (e 1 u) * et1) +
          ∑ m : Fin 2,
            star (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u) *
              (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u)).re =
        (2 * (star (e 0 u) * et0).re + 2 * (star (e 1 u) * et1).re) +
          (∑ m : Fin 2,
            star (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u) *
              (dqd.v m 0 * e 0 u + dqd.v m 1 * e 1 u)).re := by
    simp [Complex.add_re, Complex.mul_re]
    ring
  linarith

private theorem totalProb_conservation_of_retarded_and_ode
    (dqd : DoubleQuantumDot) (ψwf : OneElectronWavefunction)
    (hlead : ∀ m x t,
      ψwf.lead m x t =
        -Complex.I * (∑ α : Fin 2, dqd.v m α * ψwf.dot α (t - x)) *
          heavisideZero (t - x) * heavisideHalf x)
    (hode : ∀ u : ℝ, ∀ α : Fin 2,
      ∃ et : ℂ,
        HasDerivAt (ψwf.dot α) et u ∧
        Complex.I * et =
          ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ψwf.dot α u +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * ψwf.dot (otherDot α) u)
    {t : ℝ} (ht : 0 ≤ t) :
    ψwf.totalProb t = Complex.normSq (ψwf.dot 0 0) + Complex.normSq (ψwf.dot 1 0) := by
  rw [OneElectronWavefunction.totalProb_def, oneElectronSurvivalProb_def]
  have hcont_dot : ∀ α : Fin 2, Continuous (ψwf.dot α) := fun α ↦
    continuous_iff_continuousAt.mpr fun u ↦
      let ⟨_, hu, _⟩ := hode u α
      hu.continuousAt
  have hflux_cont : ∀ m : Fin 2, Continuous
      (fun u : ℝ ↦ Complex.normSq (-Complex.I * ∑ α : Fin 2, dqd.v m α * ψwf.dot α u)) := by
    intro m
    simp_rw [sum_fin2]
    exact Complex.continuous_normSq.comp
      (continuous_const.mul
        ((continuous_const.mul (hcont_dot 0)).add (continuous_const.mul (hcont_dot 1))))
  have hint_m : ∀ m : Fin 2,
      (∫ x : ℝ, Complex.normSq (ψwf.lead m x t)) =
        ∫ u in (0 : ℝ)..t,
          Complex.normSq (-Complex.I * ∑ α : Fin 2, dqd.v m α * ψwf.dot α u) := by
    intro m
    let F : ℝ → ℂ := fun x ↦ -Complex.I * ∑ α : Fin 2, dqd.v m α * ψwf.dot α (t - x)
    have h1 := normSq_chiral_wavefront_integral F (fun x ↦ ψwf.lead m x t) ht
      (fun x ↦ hlead m x t)
    rw [h1]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Complex.normSq (-Complex.I * ∑ α : Fin 2, dqd.v m α * ψwf.dot α u)) t
      (a := (0 : ℝ)) (b := t)
    simpa [F] using hsub
  let P : ℝ → ℝ :=
    fun u ↦ ∑ m : Fin 2, Complex.normSq (-Complex.I * ∑ α : Fin 2, dqd.v m α * ψwf.dot α u)
  have hP_eq : P = fun u ↦
      Complex.normSq (-Complex.I * ∑ α : Fin 2, dqd.v 0 α * ψwf.dot α u) +
        Complex.normSq (-Complex.I * ∑ α : Fin 2, dqd.v 1 α * ψwf.dot α u) :=
    funext fun u ↦ sum_fin2 _
  have hP_cont : Continuous P := by
    rw [hP_eq]
    exact (hflux_cont 0).add (hflux_cont 1)
  have hsum_int :
      (∑ m : Fin 2, ∫ x : ℝ, Complex.normSq (ψwf.lead m x t)) =
        ∫ u in (0 : ℝ)..t, P u := by
    rw [sum_fin2, hint_m 0, hint_m 1, hP_eq]
    exact (intervalIntegral.integral_add
      ((hflux_cont 0).intervalIntegrable 0 t)
      ((hflux_cont 1).intervalIntegrable 0 t)).symm
  let Q : ℝ → ℝ := fun τ ↦ ∑ α : Fin 2, Complex.normSq (ψwf.dot α τ)
  have hftc : (∫ u in (0 : ℝ)..t, -P u) = Q t - Q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ sum_normSq_deriv_eq_neg_lead_flux dqd ψwf.dot hode u)
      (Continuous.intervalIntegrable (Continuous.neg hP_cont) 0 t)
  have hP_int : (∫ u in (0 : ℝ)..t, P u) = Q 0 - Q t := by
    have hneg : (∫ u in (0 : ℝ)..t, -P u) = -∫ u in (0 : ℝ)..t, P u :=
      intervalIntegral.integral_neg
    linarith
  have hQ0 : Q 0 = Complex.normSq (ψwf.dot 0 0) + Complex.normSq (ψwf.dot 1 0) :=
    sum_fin2 (fun α ↦ Complex.normSq (ψwf.dot α 0))
  change (∑ m : Fin 2, ∫ x : ℝ, Complex.normSq (ψwf.lead m x t)) + Q t =
    Complex.normSq (ψwf.dot 0 0) + Complex.normSq (ψwf.dot 1 0)
  rw [hsum_int]
  linarith

namespace DoubleQuantumDot

/-! ### Time-evolving one-body resonant states for $\eta \neq 0$ -/

/-- Lead wavefunction amplitude $g_m(x, t) = \sum_{\alpha, s} y_{m\alpha,\overline{s}}
\psi_{\overline{\alpha}} \e^{\mathrm{i} E_R^{(1)s} (x - t)} \tilde{\theta}(t - x) \theta(x)$
of the time-evolving one-body resonant state for $\eta \neq 0$. -/
noncomputable def oneBodyResonantLead
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) : ℂ :=
  (∑ α : Fin 2, ∑ s : BranchSign,
    dqd.couplingY m α s.flip * ψ (otherDot α) *
      Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t))) *
    heavisideZero (t - x) * heavisideHalf x

/-- Quantum-dot amplitude $e_\alpha(t) = \sum_s \frac{1}{\eta_{\overline{s}}} \bigl(
\lambda_{\alpha,\overline{s}} \psi_\alpha + \mathrm{i}(v'_\alpha -
\mathrm{i}\Gamma_{\alpha\overline{\alpha}}) \psi_{\overline{\alpha}}\bigr)
\e^{-\mathrm{i} E_R^{(1)s} t}$ of the time-evolving one-body resonant state for $\eta \neq 0$. -/
noncomputable def oneBodyResonantDot
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) : ℂ :=
  ∑ s : BranchSign,
    (1 / dqd.etaSigned s.flip) *
      (dqd.lambda α s.flip * ψ α +
        Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          ψ (otherDot α)) *
      Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t)

/-- Time-evolving one-body resonant wavefunction for $\eta \neq 0$. -/
noncomputable def oneBodyResonantWavefunction
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) : OneElectronWavefunction where
  lead := dqd.oneBodyResonantLead ψ
  dot := dqd.oneBodyResonantDot ψ

@[simp, grind =]
theorem oneBodyResonantWavefunction_lead
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    (dqd.oneBodyResonantWavefunction ψ).lead m x t = dqd.oneBodyResonantLead ψ m x t :=
  rfl

@[simp, grind =]
theorem oneBodyResonantWavefunction_dot
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) :
    (dqd.oneBodyResonantWavefunction ψ).dot α t = dqd.oneBodyResonantDot ψ α t :=
  rfl

/-- Causal superposition form of the time-evolving one-body resonant lead wavefunction:
$g_m(x, t) = \bigl(\sum_s g_{m,R}^s(x) \e^{-\mathrm{i} E_R^{(1)s} t}\bigr) \tilde{\theta}(t - x)$
for all $x, t \in \mathbb{R}$. -/
theorem oneBodyResonantLead_eq_sum_stationary
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    dqd.oneBodyResonantLead ψ m x t =
      (∑ s : BranchSign,
        dqd.oneBodyStationaryResLead ψ s m x *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t)) *
        heavisideZero (t - x) := by
  simp only [oneBodyResonantLead, oneBodyStationaryResLead_eq]
  have hsum :
      (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.couplingY m α s.flip * ψ (otherDot α) *
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t))) =
        ∑ s : BranchSign,
          (∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip) *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy s * x) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hexp :
        Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t)) =
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s * x) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hsum, mul_right_comm _ (heavisideZero (t - x) : ℂ) (heavisideHalf x), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Stationary eigenvector expansion of the time-evolving one-body resonant dot amplitude:
$e_\alpha(t) = \sum_s e_{\alpha,R}^s \e^{-\mathrm{i} E_R^{(1)s} t}$ for all $t \in \mathbb{R}$. -/
theorem oneBodyResonantDot_eq_sum_stationary
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) :
    dqd.oneBodyResonantDot ψ α t =
      ∑ s : BranchSign,
        dqd.oneBodyStationaryResDot ψ s α *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t) := by
  simp only [oneBodyResonantDot, oneBodyStationaryResDot_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- At $t = 0$, the time-evolving one-body resonant lead wavefunction vanishes identically on
$\mathbb{R}$. -/
@[simp]
theorem oneBodyResonantLead_zero_time
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) (x : ℝ) :
    dqd.oneBodyResonantLead ψ m x 0 = 0 := by
  rw [oneBodyResonantLead, mul_assoc,
    ofReal_step_product_eq_zero (step_product_at_zero_time x), mul_zero]

/-- At $t = 0$, the time-evolving one-body resonant dot amplitude satisfies
$e_\alpha(0) = \psi_\alpha$ whenever $\eta \neq 0$. -/
@[simp]
theorem oneBodyResonantDot_zero_time
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (ψ : Fin 2 → ℂ) (α : Fin 2) :
    dqd.oneBodyResonantDot ψ α 0 = ψ α := by
  rw [dqd.oneBodyResonantDot_eq_sum_stationary]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  exact dqd.sum_oneBodyStationaryResDot hη ψ α

/-- Initial conditions for the time-evolving one-body resonant state with $\eta \neq 0$:
$g_m(x, 0) = 0$ for all $x \in \mathbb{R}$ and $e_\alpha(0) = \psi_\alpha$. -/
theorem oneBodyResonantWavefunction_initial
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (ψ : Fin 2 → ℂ) :
    (∀ m : Fin 2, ∀ x : ℝ, (dqd.oneBodyResonantWavefunction ψ).lead m x 0 = 0) ∧
      (∀ α : Fin 2, (dqd.oneBodyResonantWavefunction ψ).dot α 0 = ψ α) :=
  ⟨fun m x ↦ dqd.oneBodyResonantLead_zero_time ψ m x,
   fun α ↦ dqd.oneBodyResonantDot_zero_time hη ψ α⟩

private theorem neg_I_mul_sum_v_branch
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (ψ : Fin 2 → ℂ) (m : Fin 2) (s : BranchSign) :
    -Complex.I * ∑ α : Fin 2, dqd.v m α *
        ((1 / dqd.etaSigned s.flip) *
          (dqd.lambda α s.flip * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α))) =
      ∑ α : Fin 2, dqd.couplingY m α s.flip * ψ (otherDot α) := by
  have hs : dqd.etaSigned s.flip ≠ 0 := dqd.etaSigned_ne_zero hη s.flip
  apply (mul_right_inj' hs).mp
  simp only [sum_fin2, couplingY_eq, otherDot_zero, otherDot_one, BranchSign.flip_flip]
  have h0 : dqd.lambda 0 s = -dqd.lambda 1 s.flip := by
    simpa [otherDot_one] using dqd.lambda_otherDot 1 s
  have h1 : dqd.lambda 1 s = -dqd.lambda 0 s.flip := by
    simpa [otherDot_zero] using dqd.lambda_otherDot 0 s
  rw [h0, h1]
  have hinv : (1 / dqd.etaSigned s.flip) * dqd.etaSigned s.flip = 1 :=
    one_div_mul_cancel hs
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    dqd.etaSigned s.flip *
        (-Complex.I *
          (dqd.v m 0 *
              ((1 / dqd.etaSigned s.flip) *
                (dqd.lambda 0 s.flip * ψ 0 +
                  Complex.I * (dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1) * ψ 1)) +
            dqd.v m 1 *
              ((1 / dqd.etaSigned s.flip) *
                (dqd.lambda 1 s.flip * ψ 1 +
                  Complex.I * (dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0) * ψ 0))))
      = ((1 / dqd.etaSigned s.flip) * dqd.etaSigned s.flip) *
          (-Complex.I *
            (dqd.v m 0 *
                (dqd.lambda 0 s.flip * ψ 0 +
                  Complex.I * (dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1) * ψ 1) +
              dqd.v m 1 *
                (dqd.lambda 1 s.flip * ψ 1 +
                  Complex.I * (dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0) * ψ 0))) := by
        ring
    _ = -Complex.I *
          (dqd.v m 0 *
              (dqd.lambda 0 s.flip * ψ 0 +
                Complex.I * (dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1) * ψ 1) +
            dqd.v m 1 *
              (dqd.lambda 1 s.flip * ψ 1 +
                Complex.I * (dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0) * ψ 0)) := by
        rw [hinv, one_mul]
    _ = ((1 / dqd.etaSigned s.flip) * dqd.etaSigned s.flip) *
          ((Complex.I * (-dqd.lambda 1 s.flip) * dqd.v m 1 +
              (dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1) * dqd.v m 0) * ψ 1 +
            (Complex.I * (-dqd.lambda 0 s.flip) * dqd.v m 0 +
              (dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0) * dqd.v m 1) * ψ 0) := by
        rw [hinv, one_mul]
        linear_combination
          (dqd.v m 0 * (dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1) * ψ 1 +
            dqd.v m 1 * (dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0) * ψ 0) * (-hI2)
    _ = dqd.etaSigned s.flip *
          ((1 / dqd.etaSigned s.flip) *
              (Complex.I * (-dqd.lambda 1 s.flip) * dqd.v m 1 +
                (dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1) * dqd.v m 0) * ψ 1 +
            (1 / dqd.etaSigned s.flip) *
              (Complex.I * (-dqd.lambda 0 s.flip) * dqd.v m 0 +
                (dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0) * dqd.v m 1) * ψ 0) := by
        ring

/-- Retarded lead-dot identity for $\eta \neq 0$:
$g_m(x, t) = -\mathrm{i} \bigl(\sum_\alpha v_{m\alpha} e_\alpha(t - x)\bigr)
\tilde{\theta}(t - x) \theta(x)$ for all $x, t \in \mathbb{R}$. -/
theorem oneBodyResonantLead_eq_dot_retarded
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    dqd.oneBodyResonantLead ψ m x t =
      -Complex.I * (∑ α : Fin 2, dqd.v m α * dqd.oneBodyResonantDot ψ α (t - x)) *
        heavisideZero (t - x) * heavisideHalf x := by
  simp only [oneBodyResonantLead, oneBodyResonantDot]
  have hsum :
      -Complex.I *
          (∑ α : Fin 2, dqd.v m α *
            ∑ s : BranchSign,
              (1 / dqd.etaSigned s.flip) *
                (dqd.lambda α s.flip * ψ α +
                  Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                    ψ (otherDot α)) *
                Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((t - x : ℝ) : ℂ))) =
        ∑ α : Fin 2, ∑ s : BranchSign,
          dqd.couplingY m α s.flip * ψ (otherDot α) *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t)) := by
    calc
      -Complex.I *
          (∑ α : Fin 2, dqd.v m α *
            ∑ s : BranchSign,
              (1 / dqd.etaSigned s.flip) *
                (dqd.lambda α s.flip * ψ α +
                  Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                    ψ (otherDot α)) *
                Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((t - x : ℝ) : ℂ)))
        = ∑ s : BranchSign,
            (-Complex.I *
              ∑ α : Fin 2, dqd.v m α *
                ((1 / dqd.etaSigned s.flip) *
                  (dqd.lambda α s.flip * ψ α +
                    Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                      ψ (otherDot α)))) *
              Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hexp :
                Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((t - x : ℝ) : ℂ)) =
                  Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t)) := by
              congr 1
              push_cast
              ring
            rw [hexp]
            ring
      _ = ∑ α : Fin 2, ∑ s : BranchSign,
            dqd.couplingY m α s.flip * ψ (otherDot α) *
              Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t)) := by
            simp_rw [dqd.neg_I_mul_sum_v_branch hη ψ m, Finset.sum_mul]
            exact Finset.sum_comm
  rw [hsum]

private theorem oneBodyResonantDot_reduced_ode
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (u : ℝ) (α : Fin 2) :
    ∃ et : ℂ,
      HasDerivAt (dqd.oneBodyResonantDot ψ α) et u ∧
      Complex.I * et =
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * dqd.oneBodyResonantDot ψ α u +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            dqd.oneBodyResonantDot ψ (otherDot α) u := by
  have hterm : ∀ s : BranchSign,
      HasDerivAt
        (fun τ : ℝ ↦
          dqd.oneBodyStationaryResDot ψ s α *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * τ))
        (dqd.oneBodyStationaryResDot ψ s α *
          ((-Complex.I * dqd.oneBodyResEnergy s) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u))) u := by
    intro s
    have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * dqd.oneBodyResEnergy s * w)
        (-Complex.I * dqd.oneBodyResEnergy s) u := by
      simpa using (hasDerivAt_id (u : ℂ)).const_mul (-Complex.I * dqd.oneBodyResEnergy s)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * τ))
        ((-Complex.I * dqd.oneBodyResEnergy s) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u)) u := by
      simpa [mul_comm] using hlin.cexp.comp_ofReal
    exact hexp.const_mul (dqd.oneBodyStationaryResDot ψ s α)
  have hsum : HasDerivAt
      (fun τ : ℝ ↦ ∑ s : BranchSign,
        dqd.oneBodyStationaryResDot ψ s α *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * τ))
      (∑ s : BranchSign,
        dqd.oneBodyStationaryResDot ψ s α *
          ((-Complex.I * dqd.oneBodyResEnergy s) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u))) u :=
    HasDerivAt.fun_sum fun s _ ↦ hterm s
  have heq : dqd.oneBodyResonantDot ψ α =
      fun τ : ℝ ↦ ∑ s : BranchSign,
        dqd.oneBodyStationaryResDot ψ s α *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * τ) :=
    funext (dqd.oneBodyResonantDot_eq_sum_stationary ψ α)
  have hderiv : HasDerivAt (dqd.oneBodyResonantDot ψ α)
      (∑ s : BranchSign,
        dqd.oneBodyStationaryResDot ψ s α *
          ((-Complex.I * dqd.oneBodyResEnergy s) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u))) u := by
    rw [heq]
    exact hsum
  refine ⟨_, hderiv, ?_⟩
  rw [dqd.oneBodyResonantDot_eq_sum_stationary ψ α u,
    dqd.oneBodyResonantDot_eq_sum_stationary ψ (otherDot α) u]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hE : dqd.oneBodyResEnergy s =
      (dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α + Complex.I * dqd.lambda α s :=
    dqd.oneBodyResEnergy_eq_lambda α s
  have hrat : Complex.I * dqd.lambda α s * dqd.oneBodyStationaryResDot ψ s α =
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        dqd.oneBodyStationaryResDot ψ s (otherDot α) :=
    dqd.oneBodyStationaryResDot_ratio ψ s α
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcoeff :
      Complex.I * (dqd.oneBodyStationaryResDot ψ s α * (-Complex.I * dqd.oneBodyResEnergy s)) =
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * dqd.oneBodyStationaryResDot ψ s α +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            dqd.oneBodyStationaryResDot ψ s (otherDot α) := by
    calc
      Complex.I * (dqd.oneBodyStationaryResDot ψ s α * (-Complex.I * dqd.oneBodyResEnergy s))
        = (-(Complex.I ^ 2)) * (dqd.oneBodyResEnergy s * dqd.oneBodyStationaryResDot ψ s α) := by
          ring
      _ = dqd.oneBodyResEnergy s * dqd.oneBodyStationaryResDot ψ s α := by
          rw [hI2]
          ring
      _ = ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * dqd.oneBodyStationaryResDot ψ s α +
            Complex.I * dqd.lambda α s * dqd.oneBodyStationaryResDot ψ s α := by
          rw [hE]
          ring
      _ = ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * dqd.oneBodyStationaryResDot ψ s α +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              dqd.oneBodyStationaryResDot ψ s (otherDot α) := by
          rw [hrat]
  calc
    Complex.I *
        (dqd.oneBodyStationaryResDot ψ s α *
          ((-Complex.I * dqd.oneBodyResEnergy s) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u)))
      = (Complex.I * (dqd.oneBodyStationaryResDot ψ s α * (-Complex.I * dqd.oneBodyResEnergy s))) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u) := by
        ring
    _ = (((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * dqd.oneBodyStationaryResDot ψ s α +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            dqd.oneBodyStationaryResDot ψ s (otherDot α)) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u) := by
        rw [hcoeff]
    _ = ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) *
          (dqd.oneBodyStationaryResDot ψ s α *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u)) +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.oneBodyStationaryResDot ψ s (otherDot α) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * u)) := by
        ring

private theorem isOneElectronSchrodingerSol_of_wavefront
    (dqd : DoubleQuantumDot) (ψwf : OneElectronWavefunction)
    (H : Fin 2 → ℂ → ℂ) (hdiff : ∀ m : Fin 2, Differentiable ℂ (H m))
    (hg : ∀ m x t,
      ψwf.lead m x t = H m ((x : ℂ) - t) * heavisideZero (t - x) * heavisideHalf x)
    (hret : ∀ m x t,
      ψwf.lead m x t =
        -Complex.I * (∑ α : Fin 2, dqd.v m α * ψwf.dot α (t - x)) *
          heavisideZero (t - x) * heavisideHalf x)
    (hred : ∀ u : ℝ, ∀ α : Fin 2,
      ∃ et : ℂ,
        HasDerivAt (ψwf.dot α) et u ∧
        Complex.I * et =
          ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ψwf.dot α u +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * ψwf.dot (otherDot α) u) :
    IsOneElectronSchrodingerSol dqd ψwf := by
  have hmatch : ∀ t : ℝ, 0 < t → ∀ m : Fin 2,
      H m (-t) = -Complex.I * ∑ α : Fin 2, dqd.v m α * ψwf.dot α t := by
    intro t ht m
    have h0 := hret m 0 t
    have hL : ψwf.lead m 0 t = H m (-t) * (1 / 2 : ℂ) := by
      have h1 := hg m 0 t
      simp only [Complex.ofReal_zero, zero_sub, sub_zero, heavisideZero_pos ht, mul_one,
        heavisideHalf_zero, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h1
      exact h1
    have hR :
        -Complex.I * (∑ α : Fin 2, dqd.v m α * ψwf.dot α (t - 0)) *
            heavisideZero (t - 0) * heavisideHalf 0 =
          (-Complex.I * ∑ α : Fin 2, dqd.v m α * ψwf.dot α t) * (1 / 2 : ℂ) := by
      simp [heavisideZero_pos ht]
    rw [hL, hR] at h0
    have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
    exact (mul_left_inj' hhalf).mp h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact chiral_wavefront_lead_pde H hdiff ψwf.lead hg
  · exact chiral_wavefront_lead_characteristic H ψwf.lead hg
  · exact chiral_wavefront_lead_matching dqd H (fun m ↦ (hdiff m).continuous)
      ψwf.dot hmatch ψwf.lead hg
  · intro t ht α
    obtain ⟨et, het, hode⟩ := hred t α
    refine ⟨et, het, ?_⟩
    have hjunc : ∀ m : Fin 2,
        ψwf.lead m 0 t = -(Complex.I / 2) * ∑ β : Fin 2, dqd.v m β * ψwf.dot β t := by
      intro m
      rw [hret m 0 t]
      simp only [sub_zero, heavisideZero_pos ht, mul_one, heavisideHalf_zero,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    have hsum :
        (∑ m : Fin 2, star (dqd.v m α) * ψwf.lead m 0 t) =
          -Complex.I * dqd.gamma α α * ψwf.dot α t -
            Complex.I * dqd.gamma α (otherDot α) * ψwf.dot (otherDot α) t := by
      simp_rw [hjunc, gamma_eq, sum_fin2]
      fin_cases α <;> simp <;> ring
    rw [hode, hsum]
    ring

/-- For $\eta \neq 0$, `dqd.oneBodyResonantWavefunction ψ` solves the one-electron time-dependent
Schrödinger equation. -/
theorem oneBodyResonantWavefunction_isSol
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (ψ : Fin 2 → ℂ) :
    IsOneElectronSchrodingerSol dqd (dqd.oneBodyResonantWavefunction ψ) := by
  let H : Fin 2 → ℂ → ℂ := fun m w ↦
    ∑ α : Fin 2, ∑ s : BranchSign,
      dqd.couplingY m α s.flip * ψ (otherDot α) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergy s * w)
  have hdiff : ∀ m : Fin 2, Differentiable ℂ (H m) := by
    intro m
    refine Differentiable.fun_sum fun α _ ↦ Differentiable.fun_sum fun s _ ↦ ?_
    exact ((differentiable_id.const_mul (Complex.I * dqd.oneBodyResEnergy s)).cexp).const_mul _
  have hg : ∀ m x t,
      (dqd.oneBodyResonantWavefunction ψ).lead m x t =
        H m ((x : ℂ) - t) * heavisideZero (t - x) * heavisideHalf x := by
    intro m x t
    simp only [oneBodyResonantWavefunction_lead, oneBodyResonantLead, H]
  exact isOneElectronSchrodingerSol_of_wavefront dqd (dqd.oneBodyResonantWavefunction ψ)
    H hdiff hg
    (fun m x t ↦ dqd.oneBodyResonantLead_eq_dot_retarded hη ψ m x t)
    (fun u α ↦ dqd.oneBodyResonantDot_reduced_ode ψ u α)

/-! ### Time-evolving one-body resonant states at exceptional points $\eta = 0$ -/

/-- Lead wavefunction amplitude $g_m(x, t) = \mathrm{i} \sum_\alpha v_{m\alpha} \bigl(
(\lambda_\alpha^0 \psi_\alpha + \mathrm{i}(v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}})
\psi_{\overline{\alpha}})(t - x) - \psi_\alpha\bigr) \e^{\mathrm{i} E_R^{(1)0}(x - t)}
\tilde{\theta}(t - x) \theta(x)$ at an exceptional point $\eta = 0$. -/
noncomputable def oneBodyResonantLeadEP
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) : ℂ :=
  Complex.I *
    (∑ α : Fin 2, dqd.v m α *
      ((dqd.lambdaZero α * ψ α +
        Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          ψ (otherDot α)) * ((t : ℂ) - x) - ψ α)) *
    Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * (x - t)) *
    heavisideZero (t - x) * heavisideHalf x

/-- Quantum-dot amplitude $e_\alpha(t) = -\bigl((\lambda_\alpha^0 \psi_\alpha +
\mathrm{i}(v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}})\psi_{\overline{\alpha}}) t -
\psi_\alpha\bigr) \e^{-\mathrm{i} E_R^{(1)0} t}$ at an exceptional point $\eta = 0$. -/
noncomputable def oneBodyResonantDotEP
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) : ℂ :=
  -((dqd.lambdaZero α * ψ α +
      Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        ψ (otherDot α)) * (t : ℂ) - ψ α) *
    Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * t)

/-- Time-evolving one-body resonant wavefunction at an exceptional point $\eta = 0$. -/
noncomputable def oneBodyResonantWavefunctionEP
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) : OneElectronWavefunction where
  lead := dqd.oneBodyResonantLeadEP ψ
  dot := dqd.oneBodyResonantDotEP ψ

@[simp, grind =]
theorem oneBodyResonantWavefunctionEP_lead
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    (dqd.oneBodyResonantWavefunctionEP ψ).lead m x t = dqd.oneBodyResonantLeadEP ψ m x t :=
  rfl

@[simp, grind =]
theorem oneBodyResonantWavefunctionEP_dot
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) :
    (dqd.oneBodyResonantWavefunctionEP ψ).dot α t = dqd.oneBodyResonantDotEP ψ α t :=
  rfl

/-- At $t = 0$, the exceptional-point one-body resonant lead wavefunction vanishes identically on
$\mathbb{R}$. -/
@[simp]
theorem oneBodyResonantLeadEP_zero_time
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) (x : ℝ) :
    dqd.oneBodyResonantLeadEP ψ m x 0 = 0 := by
  rw [oneBodyResonantLeadEP, mul_assoc,
    ofReal_step_product_eq_zero (step_product_at_zero_time x), mul_zero]

/-- At $t = 0$, the exceptional-point one-body resonant dot amplitude satisfies
$e_\alpha(0) = \psi_\alpha$. -/
@[simp]
theorem oneBodyResonantDotEP_zero_time
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (α : Fin 2) :
    dqd.oneBodyResonantDotEP ψ α 0 = ψ α := by
  simp [oneBodyResonantDotEP]

/-- Initial conditions for the exceptional-point time-evolving one-body resonant state:
$g_m(x, 0) = 0$ for all $x \in \mathbb{R}$ and $e_\alpha(0) = \psi_\alpha$. -/
theorem oneBodyResonantWavefunctionEP_initial
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) :
    (∀ m : Fin 2, ∀ x : ℝ, (dqd.oneBodyResonantWavefunctionEP ψ).lead m x 0 = 0) ∧
      (∀ α : Fin 2, (dqd.oneBodyResonantWavefunctionEP ψ).dot α 0 = ψ α) :=
  ⟨fun m x ↦ dqd.oneBodyResonantLeadEP_zero_time ψ m x,
   fun α ↦ dqd.oneBodyResonantDotEP_zero_time ψ α⟩

private theorem oneBodyResonantLeadEP_eq_dot_retarded_of_lambda
    (dqd : DoubleQuantumDot) (lam : Fin 2 → ℂ) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    Complex.I *
        (∑ α : Fin 2, dqd.v m α *
          ((lam α * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α)) * ((t : ℂ) - x) - ψ α)) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * (x - t)) *
        heavisideZero (t - x) * heavisideHalf x =
      -Complex.I *
        (∑ α : Fin 2, dqd.v m α *
          (-((lam α * ψ α +
              Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                ψ (otherDot α)) * ((t - x : ℝ) : ℂ) - ψ α) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * ((t - x : ℝ) : ℂ)))) *
        heavisideZero (t - x) * heavisideHalf x := by
  have hexp :
      Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * ((t - x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * (x - t)) := by
    congr 1
    push_cast
    ring
  simp_rw [hexp, Complex.ofReal_sub, sum_fin2]
  ring

/-- Retarded lead-dot identity at an exceptional point $\eta = 0$:
$g_m(x, t) = -\mathrm{i} \bigl(\sum_\alpha v_{m\alpha} e_\alpha(t - x)\bigr)
\tilde{\theta}(t - x) \theta(x)$ for all $x, t \in \mathbb{R}$. -/
theorem oneBodyResonantLeadEP_eq_dot_retarded
    (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    dqd.oneBodyResonantLeadEP ψ m x t =
      -Complex.I * (∑ α : Fin 2, dqd.v m α * dqd.oneBodyResonantDotEP ψ α (t - x)) *
        heavisideZero (t - x) * heavisideHalf x := by
  have h := oneBodyResonantLeadEP_eq_dot_retarded_of_lambda dqd
    (fun α ↦ dqd.lambda α .pos) ψ m x t
  have hlam : ∀ α : Fin 2, dqd.lambda α .pos = dqd.lambdaZero α :=
    fun α ↦ dqd.lambda_eq_lambdaZero_of_eta_eq_zero α .pos hη
  simp_rw [hlam] at h
  exact h

private theorem oneBodyResonantDotEP_reduced_ode
    (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) (ψ : Fin 2 → ℂ) (u : ℝ) (α : Fin 2) :
    ∃ et : ℂ,
      HasDerivAt (dqd.oneBodyResonantDotEP ψ α) et u ∧
      Complex.I * et =
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * dqd.oneBodyResonantDotEP ψ α u +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            dqd.oneBodyResonantDotEP ψ (otherDot α) u := by
  set A : Fin 2 → ℂ := fun β ↦
    dqd.lambdaZero β * ψ β +
      Complex.I * (dqd.vPrimeDot β - Complex.I * dqd.gamma β (otherDot β)) * ψ (otherDot β)
  have hpre : HasDerivAt (fun τ : ℝ ↦ -(A α * (τ : ℂ) - ψ α)) (-A α) u := by
    have h1 : HasDerivAt (fun w : ℂ ↦ -(A α * w - ψ α)) (-A α) u := by
      have h0 := (((hasDerivAt_id (u : ℂ)).const_mul (A α)).sub_const (ψ α)).neg
      simpa [Pi.neg_def] using h0
    exact h1.comp_ofReal
  have hexp : HasDerivAt
      (fun τ : ℝ ↦ Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * τ))
      ((-Complex.I * dqd.oneBodyResEnergyZero) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u)) u := by
    have h1 : HasDerivAt (fun w : ℂ ↦ -Complex.I * dqd.oneBodyResEnergyZero * w)
        (-Complex.I * dqd.oneBodyResEnergyZero) u := by
      simpa using (hasDerivAt_id (u : ℂ)).const_mul (-Complex.I * dqd.oneBodyResEnergyZero)
    simpa [mul_comm] using h1.cexp.comp_ofReal
  have hprod : HasDerivAt (dqd.oneBodyResonantDotEP ψ α)
      ((-A α) * Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u) +
        (-(A α * (u : ℂ) - ψ α)) *
          ((-Complex.I * dqd.oneBodyResEnergyZero) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u))) u :=
    hpre.mul hexp
  refine ⟨_, hprod, ?_⟩
  have hE0 : dqd.oneBodyResEnergyZero =
      (dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α + Complex.I * dqd.lambdaZero α :=
    dqd.oneBodyResEnergyZero_eq_lambdaZero α
  have hlam_other : dqd.lambdaZero (otherDot α) = -dqd.lambdaZero α :=
    dqd.lambdaZero_otherDot α
  have hlam_sq : dqd.lambdaZero α ^ 2 =
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) :=
    dqd.lambdaZero_sq_of_eta_eq_zero α hη
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpoly :
      Complex.I *
          ((-A α) + (-(A α * (u : ℂ) - ψ α)) * (-Complex.I * dqd.oneBodyResEnergyZero)) =
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * (-(A α * (u : ℂ) - ψ α)) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            (-(A (otherDot α) * (u : ℂ) - ψ (otherDot α))) := by
    rw [hE0]
    simp only [A, otherDot_otherDot, hlam_other]
    set C0 : ℂ := dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)
    set C1 : ℂ := dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α
    set E0 : ℂ := (dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α + Complex.I * dqd.lambdaZero α
    have hlam_sq' : dqd.lambdaZero α ^ 2 = C0 * C1 := hlam_sq
    linear_combination
      (-Complex.I * (u : ℂ) * ψ α) * hlam_sq' +
        ((dqd.lambdaZero α * ψ α + Complex.I * C0 * ψ (otherDot α)) * (u : ℂ) - ψ α) *
          E0 * hI2 -
        (1 + dqd.lambdaZero α * (u : ℂ)) * C0 * ψ (otherDot α) * hI2
  change Complex.I *
      ((-A α) * Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u) +
        (-(A α * (u : ℂ) - ψ α)) *
          ((-Complex.I * dqd.oneBodyResEnergyZero) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u))) =
    ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) *
        (-(A α * (u : ℂ) - ψ α) * Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u)) +
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (-(A (otherDot α) * (u : ℂ) - ψ (otherDot α)) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u))
  calc
    Complex.I *
        ((-A α) * Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u) +
          (-(A α * (u : ℂ) - ψ α)) *
            ((-Complex.I * dqd.oneBodyResEnergyZero) *
              Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u)))
      = (Complex.I *
            ((-A α) + (-(A α * (u : ℂ) - ψ α)) * (-Complex.I * dqd.oneBodyResEnergyZero))) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u) := by
        ring
    _ = (((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * (-(A α * (u : ℂ) - ψ α)) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            (-(A (otherDot α) * (u : ℂ) - ψ (otherDot α)))) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u) := by
        rw [hpoly]
    _ = ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) *
          (-(A α * (u : ℂ) - ψ α) * Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u)) +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (-(A (otherDot α) * (u : ℂ) - ψ (otherDot α)) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * u)) := by
        ring

/-- At an exceptional point $\eta = 0$, `dqd.oneBodyResonantWavefunctionEP ψ` solves the
one-electron time-dependent Schrödinger equation. -/
theorem oneBodyResonantWavefunctionEP_isSol
    (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) (ψ : Fin 2 → ℂ) :
    IsOneElectronSchrodingerSol dqd (dqd.oneBodyResonantWavefunctionEP ψ) := by
  let H : Fin 2 → ℂ → ℂ := fun m w ↦
    Complex.I *
      (∑ α : Fin 2, dqd.v m α *
        ((dqd.lambdaZero α * ψ α +
          Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            ψ (otherDot α)) * (-w) - ψ α)) *
      Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * w)
  have hdiff : ∀ m : Fin 2, Differentiable ℂ (H m) := by
    intro m
    have hsum : Differentiable ℂ (fun w : ℂ ↦
        ∑ α : Fin 2, dqd.v m α *
          ((dqd.lambdaZero α * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α)) * (-w) - ψ α)) :=
      Differentiable.fun_sum fun α _ ↦
        ((differentiable_id.neg.const_mul _).sub_const _).const_mul _
    exact (hsum.const_mul Complex.I).mul
      ((differentiable_id.const_mul (Complex.I * dqd.oneBodyResEnergyZero)).cexp)
  have hg : ∀ m x t,
      (dqd.oneBodyResonantWavefunctionEP ψ).lead m x t =
        H m ((x : ℂ) - t) * heavisideZero (t - x) * heavisideHalf x := by
    intro m x t
    simp only [oneBodyResonantWavefunctionEP_lead, oneBodyResonantLeadEP, H]
    have hneg : -((x : ℂ) - t) = (t : ℂ) - x := by ring
    rw [hneg]
  exact isOneElectronSchrodingerSol_of_wavefront dqd (dqd.oneBodyResonantWavefunctionEP ψ)
    H hdiff hg
    (fun m x t ↦ dqd.oneBodyResonantLeadEP_eq_dot_retarded hη ψ m x t)
    (fun u α ↦ dqd.oneBodyResonantDotEP_reduced_ode hη ψ u α)

/-! ### Causal compact support, $L^2$-normalizability, and probability conservation -/

/-- Causal compact support on $[0, t)$ for $\eta \neq 0$: $g_m(x, t) = 0$ whenever
$x \notin [0, t)$. -/
theorem oneBodyResonantLead_eq_zero_of_notMem_Ico
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) {x t : ℝ}
    (hx : x ∉ Set.Ico 0 t) :
    dqd.oneBodyResonantLead ψ m x t = 0 := by
  rw [oneBodyResonantLead, mul_assoc,
    ofReal_step_product_eq_zero (step_product_eq_zero_of_notMem_Ico hx), mul_zero]

/-- Causal support away from $(0, t)$ for $\eta \neq 0$: $g_m(x, t) = 0$ for all $x \notin (0, t)$
with $x \neq 0$ (while at the junction $x = 0$, $\theta(0) = 1/2$ supplies the midpoint value
$g_m(0, t) = \frac{1}{2} g_m(0+, t)$). -/
theorem oneBodyResonantLead_eq_zero_of_notMem_Ioo
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) {x t : ℝ}
    (hx : x ∉ Set.Ioo 0 t) (hx0 : x ≠ 0) :
    dqd.oneBodyResonantLead ψ m x t = 0 := by
  rw [oneBodyResonantLead, mul_assoc,
    ofReal_step_product_eq_zero (step_product_eq_zero_of_notMem_Ioo hx hx0), mul_zero]

/-- Causal compact support on $[0, t)$ at an exceptional point $\eta = 0$: $g_m(x, t) = 0$
whenever $x \notin [0, t)$. -/
theorem oneBodyResonantLeadEP_eq_zero_of_notMem_Ico
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) {x t : ℝ}
    (hx : x ∉ Set.Ico 0 t) :
    dqd.oneBodyResonantLeadEP ψ m x t = 0 := by
  rw [oneBodyResonantLeadEP, mul_assoc,
    ofReal_step_product_eq_zero (step_product_eq_zero_of_notMem_Ico hx), mul_zero]

/-- Causal support away from $(0, t)$ at an exceptional point $\eta = 0$: $g_m(x, t) = 0$ for all
$x \notin (0, t)$ with $x \neq 0$. -/
theorem oneBodyResonantLeadEP_eq_zero_of_notMem_Ioo
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) {x t : ℝ}
    (hx : x ∉ Set.Ioo 0 t) (hx0 : x ≠ 0) :
    dqd.oneBodyResonantLeadEP ψ m x t = 0 := by
  rw [oneBodyResonantLeadEP, mul_assoc,
    ofReal_step_product_eq_zero (step_product_eq_zero_of_notMem_Ioo hx hx0), mul_zero]

/-- For $\eta \neq 0$, `dqd.oneBodyResonantWavefunction ψ` is $L^2$-normalizable at every time
$t \in \mathbb{R}$. -/
theorem oneBodyResonantWavefunction_isNormalizableAt
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (t : ℝ) :
    (dqd.oneBodyResonantWavefunction ψ).IsNormalizableAt t := by
  intro m
  let F : ℝ → ℂ := fun x ↦
    ∑ α : Fin 2, ∑ s : BranchSign,
      dqd.couplingY m α s.flip * ψ (otherDot α) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t))
  have hF : Continuous F := by
    have hterm : ∀ α : Fin 2, ∀ s : BranchSign, Continuous (fun x : ℝ ↦
        dqd.couplingY m α s.flip * ψ (otherDot α) *
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t))) :=
      fun α s ↦ continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)))
    have hF_eq : F = fun x : ℝ ↦
        ((dqd.couplingY m 0 BranchSign.pos.flip * ψ (otherDot 0) *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy .pos * (x - t))) +
          (dqd.couplingY m 0 BranchSign.neg.flip * ψ (otherDot 0) *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy .neg * (x - t)))) +
        ((dqd.couplingY m 1 BranchSign.pos.flip * ψ (otherDot 1) *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy .pos * (x - t))) +
          (dqd.couplingY m 1 BranchSign.neg.flip * ψ (otherDot 1) *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy .neg * (x - t)))) := by
      ext x
      simp only [F, sum_fin2, sum_branchSign]
    rw [hF_eq]
    exact ((hterm 0 .pos).add (hterm 0 .neg)).add ((hterm 1 .pos).add (hterm 1 .neg))
  exact normSq_chiral_wavefront_integrable F hF
    (fun x ↦ (dqd.oneBodyResonantWavefunction ψ).lead m x t) t (fun x ↦ rfl)

/-- At an exceptional point $\eta = 0$, `dqd.oneBodyResonantWavefunctionEP ψ` is
$L^2$-normalizable at every time $t \in \mathbb{R}$. -/
theorem oneBodyResonantWavefunctionEP_isNormalizableAt
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (t : ℝ) :
    (dqd.oneBodyResonantWavefunctionEP ψ).IsNormalizableAt t := by
  intro m
  let F : ℝ → ℂ := fun x ↦
    Complex.I *
      (∑ α : Fin 2, dqd.v m α *
        ((dqd.lambdaZero α * ψ α +
          Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            ψ (otherDot α)) * ((t : ℂ) - x) - ψ α)) *
      Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * (x - t))
  have hF : Continuous F := by
    have hterm : ∀ α : Fin 2, Continuous (fun x : ℝ ↦
        dqd.v m α *
          ((dqd.lambdaZero α * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α)) * ((t : ℂ) - x) - ψ α)) :=
      fun α ↦ continuous_const.mul
        ((continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)).sub
          continuous_const)
    have hpoly : Continuous (fun x : ℝ ↦
        Complex.I * ∑ α : Fin 2, dqd.v m α *
          ((dqd.lambdaZero α * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α)) * ((t : ℂ) - x) - ψ α)) := by
      simp_rw [sum_fin2]
      exact continuous_const.mul ((hterm 0).add (hterm 1))
    exact hpoly.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)))
  exact normSq_chiral_wavefront_integrable F hF
    (fun x ↦ (dqd.oneBodyResonantWavefunctionEP ψ).lead m x t) t (fun x ↦ rfl)

/-- Exact unitarity / total probability conservation for the time-evolving one-body resonant state
with $\eta \neq 0$: for all $t \ge 0$,
$\sum_m \int_{\mathbb{R}} |g_m(x, t)|^2\,dx + \sum_\alpha |e_\alpha(t)|^2 =
|\psi_0|^2 + |\psi_1|^2$. -/
theorem oneBodyResonantWavefunction_totalProb
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (ψ : Fin 2 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (dqd.oneBodyResonantWavefunction ψ).totalProb t =
      Complex.normSq (ψ 0) + Complex.normSq (ψ 1) := by
  have hcons := totalProb_conservation_of_retarded_and_ode dqd
    (dqd.oneBodyResonantWavefunction ψ)
    (fun m x τ ↦ dqd.oneBodyResonantLead_eq_dot_retarded hη ψ m x τ)
    (fun u α ↦ dqd.oneBodyResonantDot_reduced_ode ψ u α)
    ht
  simpa [dqd.oneBodyResonantDot_zero_time hη ψ 0, dqd.oneBodyResonantDot_zero_time hη ψ 1]
    using hcons

/-- Exact unitarity / total probability conservation at an exceptional point $\eta = 0$: for all
$t \ge 0$, $\sum_m \int_{\mathbb{R}} |g_m(x, t)|^2\,dx + \sum_\alpha |e_\alpha(t)|^2 =
|\psi_0|^2 + |\psi_1|^2$. -/
theorem oneBodyResonantWavefunctionEP_totalProb
    (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) (ψ : Fin 2 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (dqd.oneBodyResonantWavefunctionEP ψ).totalProb t =
      Complex.normSq (ψ 0) + Complex.normSq (ψ 1) := by
  have hcons := totalProb_conservation_of_retarded_and_ode dqd
    (dqd.oneBodyResonantWavefunctionEP ψ)
    (fun m x τ ↦ dqd.oneBodyResonantLeadEP_eq_dot_retarded hη ψ m x τ)
    (fun u α ↦ dqd.oneBodyResonantDotEP_reduced_ode hη ψ u α)
    ht
  simpa [dqd.oneBodyResonantDotEP_zero_time ψ 0, dqd.oneBodyResonantDotEP_zero_time ψ 1]
    using hcons

end DoubleQuantumDot

/-! ### Parallel-coupled double quantum-dot unitarity benchmarks -/

/-- Non-degenerate parallel-coupled DQD benchmark ($v = 1$, $\epsilon = 1/2$, $U' = 1$, $\eta \neq
0$): the time-evolving one-body resonant state solves the time-dependent Schrödinger equation, is
$L^2$-normalizable at all times, and conserves total probability $1$ for any normalized initial
dot state $|\psi_0|^2 + |\psi_1|^2 = 1$. -/
theorem parallelDQD_oneBodyResonant_unitary
    (ψ : Fin 2 → ℂ) (hnorm : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1) :
    let dqd := parallelDQD 1 (1 / 2) 1
    IsOneElectronSchrodingerSol dqd (dqd.oneBodyResonantWavefunction ψ) ∧
      (∀ t : ℝ, (dqd.oneBodyResonantWavefunction ψ).IsNormalizableAt t) ∧
      (∀ t : ℝ, 0 ≤ t → (dqd.oneBodyResonantWavefunction ψ).totalProb t = 1) := by
  intro dqd
  have hη : dqd.eta ≠ 0 := by
    intro h
    have heq := (parallelDQD_eta_eq_zero_iff 1 (1 / 2) 1).mp h
    norm_num at heq
  refine ⟨dqd.oneBodyResonantWavefunction_isSol hη ψ,
    fun t ↦ dqd.oneBodyResonantWavefunction_isNormalizableAt ψ t,
    fun t ht ↦ ?_⟩
  rw [dqd.oneBodyResonantWavefunction_totalProb hη ψ ht, hnorm]

/-- Exceptional-point parallel-coupled DQD benchmark ($v = 1$, $\epsilon = 1$, $U' = 0$, $\eta =
0$): the exceptional-point time-evolving one-body resonant state solves the time-dependent
Schrödinger equation, is $L^2$-normalizable at all times, and conserves total probability $1$ for
any normalized initial dot state $|\psi_0|^2 + |\psi_1|^2 = 1$. -/
theorem parallelDQD_oneBodyResonantEP_unitary
    (ψ : Fin 2 → ℂ) (hnorm : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1) :
    let dqd := parallelDQD 1 1 0
    IsOneElectronSchrodingerSol dqd (dqd.oneBodyResonantWavefunctionEP ψ) ∧
      (∀ t : ℝ, (dqd.oneBodyResonantWavefunctionEP ψ).IsNormalizableAt t) ∧
      (∀ t : ℝ, 0 ≤ t → (dqd.oneBodyResonantWavefunctionEP ψ).totalProb t = 1) := by
  intro dqd
  have hη : dqd.eta = 0 := (parallelDQD_eta_eq_zero_iff 1 1 0).mpr (by norm_num)
  refine ⟨dqd.oneBodyResonantWavefunctionEP_isSol hη ψ,
    fun t ↦ dqd.oneBodyResonantWavefunctionEP_isNormalizableAt ψ t,
    fun t ht ↦ ?_⟩
  rw [dqd.oneBodyResonantWavefunctionEP_totalProb hη ψ ht, hnorm]

end Papers.arxiv_2403_10251
