module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Potts, "Aggregation-diffusion
   in heterogeneous environments", arXiv:2409.10147 (v1), https://arxiv.org/abs/2409.10147v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2409_10147.EnergyDissipation
public import Papers.arxiv_2409_10147.SingleClump
public import Papers.arxiv_2409_10147.SteadyStates

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compiling Counterexamples for Source Discrepancies in `arXiv:2409.10147v1`

Provides explicit counterexamples on genuine carriers satisfying all standing model assumptions
($\gamma > 0$, $m > 0$, $\sigma > 0$, $n \ge 1$, smooth compactly supported profiles and Fourier
series) demonstrating the four typographical discrepancies in Jonathan R. Potts,
"Aggregation-diffusion in heterogeneous environments" (`arXiv:2409.10147v1`):

- `erratum_laplaceEnergy_printed_dissipation_ne`: Section 3 (`eq:energy`, line 300), where
  $E_1^{\mathrm{print}}[u]$ has $(1 - \gamma) u$ instead of $u$, violating the dissipation
  identity (`eq:energy_change`) along a smooth, compactly supported, non-negative test family.
- `erratum_fourthOrderParticularSol_coeff_ne` and `erratum_fourthOrderParticularSol_const_mode_ne`:
  Section 3, Proposition 2 (`thm:ss2`), where Equation (`eq:up4`, line 265) prints $\alpha_n$,
  $\beta_n$ in place of $a_n, b_n$ and line 285 prints $\alpha_0 = (c - a_0)/(\gamma - 1)$ with the
  wrong sign on $c$.
- `erratum_laplaceConv_cos_printed_ne` and `erratum_laplaceConv_sin_printed_ne`: Appendix A
  (`eq:kmcos2`, `eq:kmsin2`, lines 608–610), where the right-hand sides are printed with argument
  $n \pi x$ instead of $x \pi / r_1$.
- `erratum_laplaceSingularSol_printed_ode_ne` and `erratum_fourthOrderSingularSol_printed_ode_ne`:
  Appendix C (`eq:aggdiff_ss_app2`, line 679 and `eq:adfo2_ssz2_app`, line 696), where the
  $c x^2$ term omits the factor $1 / 2$.

## Source correspondence

- `adh_potts.tex`, Section 3 (`sec:ssem`, lines 265, 285, 300):
  Proposition 2 (`thm:ss2`), Equations (`eq:up4`), (`eq:energy`), and (`eq:energy_change`).
- Appendix A (`sec:AppA`, lines 608–610): Equations (`eq:kmcos2`) and (`eq:kmsin2`).
- Appendix C (`sec:AppC`, lines 679, 696): Equations (`eq:aggdiff_ss_app2`) and
  (`eq:adfo2_ssz2_app`).
-/

namespace Papers.arxiv_2409_10147

open MeasureTheory Set

public section

/-! ### Elementary Derivative and Integrability Helpers -/

private lemma iteratedDeriv_two_const_mul_cos (K ω x : ℝ) :
    iteratedDeriv 2 (fun z ↦ K * Real.cos (ω * z)) x = -ω ^ 2 * K * Real.cos (ω * x) := by
  have hd1 : ∀ y, HasDerivAt (fun z ↦ K * Real.cos (ω * z)) (-K * ω * Real.sin (ω * y)) y := by
    intro y
    have hlin : HasDerivAt (fun z ↦ ω * z) ω y := by
      simpa using (hasDerivAt_id y).const_mul ω
    have hc := ((Real.hasDerivAt_cos (ω * y)).comp y hlin).const_mul K
    have hval : K * (-Real.sin (ω * y) * ω) = -K * ω * Real.sin (ω * y) := by ring
    rwa [hval] at hc
  have hd2 : HasDerivAt (fun y ↦ -K * ω * Real.sin (ω * y)) (-ω ^ 2 * K * Real.cos (ω * x)) x := by
    have hlin : HasDerivAt (fun z ↦ ω * z) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hs := ((Real.hasDerivAt_sin (ω * x)).comp x hlin).const_mul (-K * ω)
    have hval : -K * ω * (Real.cos (ω * x) * ω) = -ω ^ 2 * K * Real.cos (ω * x) := by ring
    rwa [hval] at hs
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun z ↦ K * Real.cos (ω * z)) = fun y ↦ -K * ω * Real.sin (ω * y) :=
    funext fun y ↦ (hd1 y).deriv
  rw [heq]
  exact hd2.deriv

private lemma iteratedDeriv_two_const_mul_sq (K x : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ K * z ^ 2) x = 2 * K := by
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ K * z ^ 2) (2 * K * y) y := by
    intro y
    convert (hasDerivAt_pow 2 y).const_mul K using 1
    ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * K * y) (2 * K) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * K)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun z : ℝ ↦ K * z ^ 2) = fun y : ℝ ↦ 2 * K * y :=
    funext fun y ↦ (hd1 y).deriv
  rw [heq]
  exact hd2.deriv

private lemma nonlocalConv_const_mul (K u : ℝ → ℝ) (c x : ℝ) :
    nonlocalConv K (fun y ↦ c * u y) x = c * nonlocalConv K u x := by
  rw [nonlocalConv_eq_integral, nonlocalConv_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  ring

private lemma laplaceEnergy_zero_potential_scale (γ m c : ℝ) (φ : ℝ → ℝ) :
    laplaceEnergy γ m (fun _ ↦ 0) (fun x ↦ c * φ x) =
      c ^ 2 * laplaceEnergy γ m (fun _ ↦ 0) φ := by
  rw [laplaceEnergy_def, laplaceEnergy_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc : nonlocalConv (laplaceKernel m) (fun y ↦ c * φ y) x =
      c * nonlocalConv (laplaceKernel m) φ x :=
    nonlocalConv_const_mul (laplaceKernel m) φ c x
  dsimp only
  rw [hc]
  ring

private lemma laplaceEnergyPrinted_zero_potential_scale (γ m c : ℝ) (φ : ℝ → ℝ) :
    laplaceEnergyPrinted γ m (fun _ ↦ 0) (fun x ↦ c * φ x) =
      c ^ 2 * laplaceEnergyPrinted γ m (fun _ ↦ 0) φ := by
  rw [laplaceEnergyPrinted_def, laplaceEnergyPrinted_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc : nonlocalConv (laplaceKernel m) (fun y ↦ c * φ y) x =
      c * nonlocalConv (laplaceKernel m) φ x :=
    nonlocalConv_const_mul (laplaceKernel m) φ c x
  dsimp only
  rw [hc]
  ring

private lemma deriv_one_add_sq_mul (C : ℝ) :
    deriv (fun s : ℝ ↦ (1 + s) ^ 2 * C) 0 = 2 * C := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2 * C) (2 * C) 0 := by
    convert (hd1.pow 2).mul_const C using 1
    norm_num
  exact hd2.deriv

private lemma integrable_mul_nonlocalConv_laplace_of_compact {m : ℝ} (hm : 0 < m)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x ↦ φ x * nonlocalConv (laplaceKernel m) φ x) := by
  obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  rw [show (fun x ↦ φ x * nonlocalConv (laplaceKernel m) φ x) =
      fun x ↦ nonlocalConv (laplaceKernel m) φ x * φ x from funext fun x ↦ mul_comm _ _]
  refine hφ_int.bdd_mul (c := max M 0) ?_ (ae_of_all _ fun x ↦ ?_)
  · rw [show nonlocalConv (laplaceKernel m) φ =
        fun x ↦ ∫ z, laplaceKernel m z * φ (x + z) from
      funext fun x ↦ nonlocalConv_eq_integral_add (laplaceKernel_neg m) φ x]
    refine (continuous_of_dominated
      (bound := fun z ↦ laplaceKernel m z * max M 0)
      (fun x ↦ (integrable_laplaceKernel m).aestronglyMeasurable.mul
        (hφ_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun z ↦ ?_)
      ((integrable_laplaceKernel m).mul_const (max M 0))
      (ae_of_all _ fun z ↦
        continuous_const.mul
          (hφ_cont.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
    dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceKernel_nonneg m z)]
    exact mul_le_mul_of_nonneg_left ((hM (x + z)).trans (le_max_left M 0))
      (laplaceKernel_nonneg m z)
  · rw [nonlocalConv_eq_integral_add (laplaceKernel_neg m) φ x]
    calc ‖∫ z, laplaceKernel m z * φ (x + z)‖
        ≤ ∫ z, ‖laplaceKernel m z * φ (x + z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, laplaceKernel m z * max M 0 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_laplaceKernel m).mul_const (max M 0)) (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceKernel_nonneg m z)]
          exact mul_le_mul_of_nonneg_left ((hM (x + z)).trans (le_max_left M 0))
            (laplaceKernel_nonneg m z)
      _ = (∫ z, laplaceKernel m z) * max M 0 := integral_mul_const _ _
      _ = max M 0 := by rw [integral_laplaceKernel hm, one_mul]

private lemma fourthOrderParticularSol_single_cos (γ sigma C x : ℝ) :
    fourthOrderParticularSol γ sigma 0 (fun n ↦ if n = 1 then C else 0) (fun _ ↦ 0) x =
      (2 / (2 * (1 - γ) + γ * sigma ^ 2 * Real.pi ^ 2)) * C * Real.cos (Real.pi * x) := by
  rw [fourthOrderParticularSol_def, zero_add, tsum_eq_single 0]
  · simp only [Nat.cast_zero, zero_add, one_pow, mul_one, ↓reduceIte, zero_mul, add_zero]
    ring
  · intro n hn
    simp [hn]

private lemma fourierLandscape_single_cos_zero (C : ℝ) :
    fourierLandscape 0 (fun n ↦ if n = 1 then C else 0) (fun _ ↦ 0) 0 = C := by
  rw [fourierLandscape_def, zero_add, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

private lemma fourierLandscape_zero_eq :
    fourierLandscape 0 (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext x
  simp [fourierLandscape_def]

private lemma singularAntiderivB_zero_eq :
    singularAntiderivB 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext x
  simp [singularAntiderivB_def]

private lemma pi_sq_div_four_bounds :
    Real.pi / 2 < Real.pi ^ 2 / 4 ∧ Real.pi ^ 2 / 4 < Real.pi + Real.pi / 2 := by
  have hgt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt : Real.pi < 4 := Real.pi_lt_four
  constructor <;> nlinarith

/-! ### Counterexample 1: Printed Laplace Energy Functional (`eq:energy`) -/

/-- Counterexample for Section 3 (`eq:energy`): with $\gamma = 2 > 0$, $m = 1 > 0$, $A \equiv 0$,
and the smooth compactly supported non-negative test family $u(x, t) = (1 + t)\varphi(x)$ built from
a smooth bump function $\varphi \in C_c^\infty(\mathbb{R})$, the time derivative of the printed
energy functional `laplaceEnergyPrinted` differs from the time derivative of the corrected energy
functional `laplaceEnergy` (which satisfies `eq:energy_change`) by
$-2\gamma \int_{-\infty}^\infty \varphi(x)^2\,\mathrm{d}x < 0$. -/
theorem erratum_laplaceEnergy_printed_dissipation_ne :
    let b : ContDiffBump (0 : ℝ) :=
      { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
    let φ : ℝ → ℝ := (b : ℝ → ℝ)
    let u : ℝ → ℝ → ℝ := fun x s ↦ (1 + s) * φ x
    deriv (fun s ↦ laplaceEnergyPrinted 2 1 (fun _ ↦ 0) (fun x ↦ u x s)) 0 ≠
      deriv (fun s ↦ laplaceEnergy 2 1 (fun _ ↦ 0) (fun x ↦ u x s)) 0 := by
  intro b φ u
  have h1 : deriv (fun s ↦ laplaceEnergyPrinted 2 1 (fun _ ↦ 0) (fun x ↦ u x s)) 0 =
      2 * laplaceEnergyPrinted 2 1 (fun _ ↦ 0) φ := by
    have hfun : (fun s ↦ laplaceEnergyPrinted 2 1 (fun _ ↦ 0) (fun x ↦ u x s)) =
        fun s ↦ (1 + s) ^ 2 * laplaceEnergyPrinted 2 1 (fun _ ↦ 0) φ :=
      funext fun s ↦ laplaceEnergyPrinted_zero_potential_scale 2 1 (1 + s) φ
    rw [hfun, deriv_one_add_sq_mul]
  have h2 : deriv (fun s ↦ laplaceEnergy 2 1 (fun _ ↦ 0) (fun x ↦ u x s)) 0 =
      2 * laplaceEnergy 2 1 (fun _ ↦ 0) φ := by
    have hfun : (fun s ↦ laplaceEnergy 2 1 (fun _ ↦ 0) (fun x ↦ u x s)) =
        fun s ↦ (1 + s) ^ 2 * laplaceEnergy 2 1 (fun _ ↦ 0) φ :=
      funext fun s ↦ laplaceEnergy_zero_potential_scale 2 1 (1 + s) φ
    rw [hfun, deriv_one_add_sq_mul]
  have hsupp_sq : HasCompactSupport (fun x ↦ φ x ^ 2) :=
    b.hasCompactSupport.comp_left (zero_pow two_ne_zero)
  have hdiff := laplaceEnergyPrinted_sub_laplaceEnergy (γ := 2) (m := 1)
    (A := fun _ ↦ 0) (u := φ)
    ((b.continuous.pow 2).integrable_of_hasCompactSupport hsupp_sq)
    (by simp)
    (integrable_mul_nonlocalConv_laplace_of_compact (by norm_num) b.continuous b.hasCompactSupport)
  have h0 : φ 0 = 1 :=
    b.one_of_mem_closedBall (x := 0) (by norm_num)
  have hint_pos : 0 < ∫ x, φ x ^ 2 :=
    (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := 0) hsupp_sq (fun x ↦ sq_nonneg _) (by simp [h0])
  rw [h1, h2]
  linarith

/-! ### Counterexample 2: Fourth-Order Particular Solution (`eq:up4` and $\alpha_0$) -/

/-- Counterexample for Section 3, Proposition 2 (`eq:up4`): for $\gamma = 2 > 0$, $\sigma = 1 > 0$,
$a_0 = 0$, $a_1 = 1$ ($a_n = 0$ for $n \ge 2$), and $b_n = 0$, substituting the solution mode
amplitude $\alpha_1$ in place of the landscape Fourier coefficient $a_1$ inside
`fourthOrderParticularSol` violates the steady-state ODE (`eq:adfo_ssz2`) at $x = 0$, whereas
using $a_1$ satisfies it. -/
theorem erratum_fourthOrderParticularSol_coeff_ne :
    let a : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    let b : ℕ → ℝ := fun _ ↦ 0
    let aPrinted : ℕ → ℝ := fun n ↦ if n = 1 then singleClumpFourthOrderModeCoeff 1 1 2 1 else 0
    (1 - (2 : ℝ)) * fourthOrderParticularSol 2 1 0 aPrinted b 0 -
        (2 * 1 ^ 2 / 2) * iteratedDeriv 2 (fourthOrderParticularSol 2 1 0 aPrinted b) 0 ≠
      fourierLandscape 0 a b 0 ∧
    (1 - (2 : ℝ)) * fourthOrderParticularSol 2 1 0 a b 0 -
        (2 * 1 ^ 2 / 2) * iteratedDeriv 2 (fourthOrderParticularSol 2 1 0 a b) 0 =
      fourierLandscape 0 a b 0 := by
  intro a b aPrinted
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sub : Real.pi ^ 2 - 1 ≠ 0 := by nlinarith
  have hu_corr : fourthOrderParticularSol 2 1 0 a b =
      fun x ↦ (2 / (2 * (1 - (2 : ℝ)) + 2 * 1 ^ 2 * Real.pi ^ 2)) * 1 * Real.cos (Real.pi * x) :=
    funext fun x ↦ fourthOrderParticularSol_single_cos 2 1 1 x
  have hu_print : fourthOrderParticularSol 2 1 0 aPrinted b =
      fun x ↦ (2 / (2 * (1 - (2 : ℝ)) + 2 * 1 ^ 2 * Real.pi ^ 2)) *
        singleClumpFourthOrderModeCoeff 1 1 2 1 * Real.cos (Real.pi * x) :=
    funext fun x ↦
      fourthOrderParticularSol_single_cos 2 1 (singleClumpFourthOrderModeCoeff 1 1 2 1) x
  have hA0 : fourierLandscape 0 a b 0 = 1 := fourierLandscape_single_cos_zero 1
  rw [hu_print, hu_corr, iteratedDeriv_two_const_mul_cos, iteratedDeriv_two_const_mul_cos,
    singleClumpFourthOrderModeCoeff_def, hA0]
  simp only [mul_zero, Real.cos_zero, mul_one, Nat.cast_one, one_pow]
  refine ⟨?_, ?_⟩
  · intro heq
    have hval : (1 - (2 : ℝ)) * ((2 / (2 * (1 - 2) + 2 * Real.pi ^ 2)) *
        (2 / (2 * (1 - 2) + 2 * Real.pi ^ 2))) -
        (2 / 2) * (-Real.pi ^ 2 * ((2 / (2 * (1 - 2) + 2 * Real.pi ^ 2)) *
        (2 / (2 * (1 - 2) + 2 * Real.pi ^ 2)))) =
        (Real.pi ^ 2 - 1)⁻¹ := by
      have hsq_eq : (2 * (1 - (2 : ℝ)) + 2 * Real.pi ^ 2) ^ 2 = 4 * (Real.pi ^ 2 - 1) ^ 2 := by
        ring
      calc (1 - (2 : ℝ)) * ((2 / (2 * (1 - 2) + 2 * Real.pi ^ 2)) *
            (2 / (2 * (1 - 2) + 2 * Real.pi ^ 2))) -
            (2 / 2) * (-Real.pi ^ 2 * ((2 / (2 * (1 - 2) + 2 * Real.pi ^ 2)) *
            (2 / (2 * (1 - 2) + 2 * Real.pi ^ 2))))
          = (4 * (Real.pi ^ 2 - 1)) / ((2 * (1 - 2) + 2 * Real.pi ^ 2) ^ 2) := by
              rw [div_mul_div_comm, ← sq]
              ring
        _ = (4 * (Real.pi ^ 2 - 1)) / (4 * (Real.pi ^ 2 - 1) ^ 2) := by rw [hsq_eq]
        _ = (Real.pi ^ 2 - 1)⁻¹ := by
            refine (div_eq_iff (by nlinarith : 4 * (Real.pi ^ 2 - 1) ^ 2 ≠ 0)).mpr ?_
            calc 4 * (Real.pi ^ 2 - 1)
                = 4 * ((Real.pi ^ 2 - 1)⁻¹ * (Real.pi ^ 2 - 1)) * (Real.pi ^ 2 - 1) := by
                    rw [inv_mul_cancel₀ hpi_sub]; ring
              _ = (Real.pi ^ 2 - 1)⁻¹ * (4 * (Real.pi ^ 2 - 1) ^ 2) := by ring
    rw [hval] at heq
    have hinv : (Real.pi ^ 2 - 1) * (Real.pi ^ 2 - 1)⁻¹ = (Real.pi ^ 2 - 1) * 1 :=
      congrArg (fun z ↦ (Real.pi ^ 2 - 1) * z) heq
    rw [mul_inv_cancel₀ hpi_sub, mul_one] at hinv
    nlinarith
  · calc (1 - (2 : ℝ)) * (2 / (2 * (1 - 2) + 2 * Real.pi ^ 2)) -
          (2 / 2) * (-Real.pi ^ 2 * (2 / (2 * (1 - 2) + 2 * Real.pi ^ 2)))
        = (2 * (Real.pi ^ 2 - 1)) / (2 * (Real.pi ^ 2 - 1)) := by ring
      _ = 1 := div_self (by nlinarith)

/-- Counterexample for Section 3, Proposition 2 (constant mode $\alpha_0$): for $\gamma = 2 > 0$,
$c = 1$, and $a_0 = 0$, the printed expression $\alpha_0 = (c - a_0)/(\gamma - 1) = 1$ gives
$(1 - \gamma)\alpha_0 - a_0 = -1 \ne c$. -/
theorem erratum_fourthOrderParticularSol_const_mode_ne :
    (1 - (2 : ℝ)) * (((1 : ℝ) - 0) / (2 - 1)) - 0 ≠ 1 := by
  norm_num

/-! ### Counterexample 3: Laplace Convolution of Scale-$r_1$ Modes (`eq:kmcos2`, `eq:kmsin2`) -/

/-- Counterexample for Appendix A (`eq:kmcos2`): for $m = 1 > 0$, $\gamma = 5 > 1$ (so
$r_1 = \pi / 2$), $n = 1$, and $x = \pi / 4$, the Laplace convolution
$(K_m \ast \cos(\cdot\,\pi / r_1))(x)$ evaluates to $0$, whereas the printed right-hand side
$\gamma^{-1} \cos(n \pi x) = \frac{1}{5} \cos(\pi^2 / 4)$ is strictly negative. -/
theorem erratum_laplaceConv_cos_printed_ne :
    nonlocalConv (laplaceKernel 1)
      (fun y ↦ Real.cos (y * Real.pi / Real.sqrt (Real.pi ^ 2 / (1 ^ 2 * (5 - 1)))))
      (Real.pi / 4) ≠
    (5 : ℝ)⁻¹ * Real.cos (1 * Real.pi * (Real.pi / 4)) := by
  have hconv := laplaceConv_cos_div_r1 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)
    (Real.pi / 4)
  dsimp only at hconv
  have hr₁ : Real.sqrt (Real.pi ^ 2 / (1 ^ 2 * ((5 : ℝ) - 1))) = Real.pi / 2 := by
    have hsq : Real.pi ^ 2 / (1 ^ 2 * ((5 : ℝ) - 1)) = (Real.pi / 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq Real.pi_div_two_pos.le]
  have harg : (Real.pi / 4) * Real.pi / Real.sqrt (Real.pi ^ 2 / (1 ^ 2 * ((5 : ℝ) - 1))) =
      Real.pi / 2 := by
    rw [hr₁]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hconv, harg, Real.cos_pi_div_two, mul_zero]
  have hprint_arg : (1 : ℝ) * Real.pi * (Real.pi / 4) = Real.pi ^ 2 / 4 := by ring
  obtain ⟨hlo, hhi⟩ := pi_sq_div_four_bounds
  have hcos_neg : Real.cos (Real.pi ^ 2 / 4) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hlo hhi
  rw [hprint_arg]
  linarith

/-- Counterexample for Appendix A (`eq:kmsin2`): for $m = 1 > 0$, $\gamma = 5 > 1$ (so
$r_1 = \pi / 2$), $n = 1$, and $x = \pi / 4$, the Laplace convolution
$(K_m \ast \sin(\cdot\,\pi / r_1))(x)$ evaluates to $\frac{1}{5}$, whereas the printed
right-hand side $\gamma^{-1} \sin(n \pi x) = \frac{1}{5} \sin(\pi^2 / 4)$ is strictly less
than $\frac{1}{5}$. -/
theorem erratum_laplaceConv_sin_printed_ne :
    nonlocalConv (laplaceKernel 1)
      (fun y ↦ Real.sin (y * Real.pi / Real.sqrt (Real.pi ^ 2 / (1 ^ 2 * (5 - 1)))))
      (Real.pi / 4) ≠
    (5 : ℝ)⁻¹ * Real.sin (1 * Real.pi * (Real.pi / 4)) := by
  have hconv := laplaceConv_sin_div_r1 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)
    (Real.pi / 4)
  dsimp only at hconv
  have hr₁ : Real.sqrt (Real.pi ^ 2 / (1 ^ 2 * ((5 : ℝ) - 1))) = Real.pi / 2 := by
    have hsq : Real.pi ^ 2 / (1 ^ 2 * ((5 : ℝ) - 1)) = (Real.pi / 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq Real.pi_div_two_pos.le]
  have harg : (Real.pi / 4) * Real.pi / Real.sqrt (Real.pi ^ 2 / (1 ^ 2 * ((5 : ℝ) - 1))) =
      Real.pi / 2 := by
    rw [hr₁]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hconv, harg, Real.sin_pi_div_two, mul_one]
  have hprint_arg : (1 : ℝ) * Real.pi * (Real.pi / 4) = Real.pi ^ 2 / 4 := by ring
  obtain ⟨hlo, hhi⟩ := pi_sq_div_four_bounds
  have hcos_ne : Real.cos (Real.pi ^ 2 / 4) ≠ 0 :=
    (Real.cos_neg_of_pi_div_two_lt_of_lt hlo hhi).ne
  have hsin_ne : Real.sin (Real.pi ^ 2 / 4) ≠ 1 := by
    intro hsin1
    have hid := Real.cos_sq_add_sin_sq (Real.pi ^ 2 / 4)
    rw [hsin1] at hid
    apply hcos_ne
    nlinarith
  rw [hprint_arg]
  intro heq
  apply hsin_ne
  linarith

/-! ### Counterexample 4: Singular Steady-State Profiles at $\gamma = 1$ (Appendix C) -/

/-- Counterexample for Appendix C (`eq:aggdiff_ss_app2`): for $m = 1 > 0$, $c = 1$,
$P = Q = a_0 = 0$, $a_n = b_n = 0$, omitting the factor $1 / 2$ on $m^2 c x^2$ yields
$u_\ast^{\mathrm{print}}(x) = -x^2$ with second derivative $-2 \ne -1$ at $x = 0$, violating
Equation (`eq:aggdiff_ss_app`). -/
theorem erratum_laplaceSingularSol_printed_ode_ne :
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun _ ↦ 0
    let uPrinted : ℝ → ℝ := fun x ↦
      fourierLandscape 0 a b x - 1 ^ 2 * 1 * x ^ 2 - 1 ^ 2 * singularAntiderivB 0 0 0 a b x
    iteratedDeriv 2 uPrinted 0 ≠
      iteratedDeriv 2 (fourierLandscape 0 a b) 0 - 1 ^ 2 * 1 -
        1 ^ 2 * fourierLandscape 0 a b 0 := by
  intro a b uPrinted
  have hu_eq : uPrinted = fun x : ℝ ↦ (-1 : ℝ) * x ^ 2 := by
    ext x
    dsimp only [uPrinted, a, b]
    rw [fourierLandscape_zero_eq, singularAntiderivB_zero_eq]
    ring
  rw [hu_eq, iteratedDeriv_two_const_mul_sq]
  have hA_eq : fourierLandscape 0 a b = fun _ : ℝ ↦ 0 := fourierLandscape_zero_eq
  rw [hA_eq]
  have hd0 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by
    simp
  rw [hd0]
  norm_num

/-- Counterexample for Appendix C (`eq:adfo2_ssz2_app`): for $\sigma = 1 > 0$, $c = 1$,
$P = Q = a_0 = 0$, $a_n = b_n = 0$, omitting the factor $1 / 2$ on $c x^2$ yields
$u_\ast^{\mathrm{print}}(x) = -2 x^2$ with second derivative $-4 \ne -2$ at $x = 0$, violating
Equation (`eq:adfo_ssz2_app`). -/
theorem erratum_fourthOrderSingularSol_printed_ode_ne :
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun _ ↦ 0
    let uPrinted : ℝ → ℝ := fun x ↦
      -(2 / 1 ^ 2) * (1 * x ^ 2 + singularAntiderivB 0 0 0 a b x)
    iteratedDeriv 2 uPrinted 0 ≠
      -(2 / 1 ^ 2) * (1 + fourierLandscape 0 a b 0) := by
  intro a b uPrinted
  have hu_eq : uPrinted = fun x : ℝ ↦ (-2 : ℝ) * x ^ 2 := by
    ext x
    dsimp only [uPrinted, a, b]
    rw [singularAntiderivB_zero_eq]
    ring
  rw [hu_eq, iteratedDeriv_two_const_mul_sq]
  have hA0 : fourierLandscape 0 a b 0 = 0 := by
    rw [fourierLandscape_zero_eq]
  rw [hA0]
  norm_num

end

end Papers.arxiv_2409_10147
