module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v1),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2403_02785.ModelAssumptions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Monotone Operator and Minty Weak Solutions for the Price-Formation MFG

This module formalizes the opening part of Section 7 (`\label{monotonicity}`, lines 1040–1116) of
`arXiv:2403.02785v1`, proved in Lean under standard Lean axioms:

1. **Continuous monotone operator $\mathcal{A}$ and admissible test domain $D_+^b$
   (`continuousHJResidual`, `continuousFPResidual`, `continuousBalResidual`,
   `IsSmoothCompactTestTriple`, `spacetimeDensityMeasure`, `continuousWeakPairing`,
   `IsContinuousWeakMFGSolution`)**: defines the continuous PDE-balance operator $\mathcal{A}$, the
   smooth compactly supported test space $D_+^b$, and the Minty variational weak solution predicate
   `\eqref{eq:weak_solution}`.
2. **Continuous monotonicity and classical-to-weak implication (`continuousMFG_monotone`,
   `isContinuousWeakMFGSolution_of_classical`)**: proves continuous monotonicity
   `\eqref{eq:monotonicity}` via spacetime integration by parts and convex Bregman nonnegativity,
   and shows that every classical smooth compactly supported solution is a continuous Minty weak
   solution.

## Main declarations

* `Papers.arxiv_2403_02785.continuousHJResidual`,
  `Papers.arxiv_2403_02785.continuousFPResidual`,
  `Papers.arxiv_2403_02785.continuousBalResidual`: components of $\mathcal{A}$.
* `Papers.arxiv_2403_02785.IsSmoothCompactTestTriple`,
  `Papers.arxiv_2403_02785.spacetimeDensityMeasure`,
  `Papers.arxiv_2403_02785.continuousWeakPairing`,
  `Papers.arxiv_2403_02785.IsContinuousWeakMFGSolution`: admissible test domain $D_+^b$,
  spacetime density measure, Minty pairing, and continuous Minty weak solutions.
* `Papers.arxiv_2403_02785.continuousMFG_monotone`,
  `Papers.arxiv_2403_02785.isContinuousWeakMFGSolution_of_classical`: continuous monotonicity and
  classical-to-weak implication.

## Source correspondence

* Section `\label{monotonicity}`, equations `\eqref{eq:monotonicity}` and
  `\eqref{eq:weak_solution}` (lines 1046–1116): `continuousHJResidual`, `continuousFPResidual`,
  `continuousBalResidual`, `IsSmoothCompactTestTriple`, `spacetimeDensityMeasure`,
  `continuousWeakPairing`, `continuousMFG_monotone`, `IsContinuousWeakMFGSolution`,
  `isContinuousWeakMFGSolution_of_classical`.

## Formalization Notes

None in this module (discrete monotonicity boundary-term erratum is in
`Papers.arxiv_2403_02785.DiscreteMonotonicity`).
-/

@[expose] public section

namespace Papers.arxiv_2403_02785

open MeasureTheory
open scoped ENNReal

/-! ### Section 1: Continuous Monotone Operator `𝒜` and Minty Weak Solutions -/

/-- First (Hamilton–Jacobi) component $u_t(x, t) - H(x, \varpi(t) + u_x(x, t))$ of $\mathcal{A}$. -/
noncomputable def continuousHJResidual (H : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - H x (ϖ t + deriv (fun y ↦ u y t) x)

theorem continuousHJResidual_def (H : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) (x t : ℝ) :
    continuousHJResidual H u ϖ x t =
      deriv (fun s ↦ u x s) t - H x (ϖ t + deriv (fun y ↦ u y t) x) := rfl

@[simp, grind =] theorem continuousHJResidual_apply (H : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
    (x t : ℝ) :
    continuousHJResidual H u ϖ x t =
      deriv (fun s ↦ u x s) t - H x (ϖ t + deriv (fun y ↦ u y t) x) := rfl

/-- Second (Fokker–Planck / transport) component
$m_t(x, t) - \partial_x (D_p H(x, \varpi(t) + u_x(x, t)) m(x, t))$ of $\mathcal{A}$. -/
noncomputable def continuousFPResidual (H : ℝ → ℝ → ℝ) (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  deriv (fun s ↦ m x s) t -
    deriv (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u z t) y) * m y t) x

theorem continuousFPResidual_def (H : ℝ → ℝ → ℝ) (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) (x t : ℝ) :
    continuousFPResidual H m u ϖ x t =
      deriv (fun s ↦ m x s) t -
        deriv (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u z t) y) * m y t) x := rfl

@[simp, grind =] theorem continuousFPResidual_apply (H : ℝ → ℝ → ℝ) (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
    (x t : ℝ) :
    continuousFPResidual H m u ϖ x t =
      deriv (fun s ↦ m x s) t -
        deriv (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u z t) y) * m y t) x := rfl

/-- Third (market-clearing balance) component
$\int_{\mathbb{R}} D_p H(x, \varpi(t) + u_x(x, t)) m(x, t) \, \mathrm{d}x + Q(t)$ of $\mathcal{A}$.
-/
noncomputable def continuousBalResidual (H : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (m u : ℝ → ℝ → ℝ)
    (ϖ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x : ℝ, deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t) + Q t

theorem continuousBalResidual_def (H : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
    (t : ℝ) :
    continuousBalResidual H Q m u ϖ t =
      (∫ x : ℝ, deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t) + Q t := rfl

@[simp, grind =] theorem continuousBalResidual_apply (H : ℝ → ℝ → ℝ) (Q : ℝ → ℝ)
    (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) (t : ℝ) :
    continuousBalResidual H Q m u ϖ t =
      (∫ x : ℝ, deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t) + Q t := rfl

/-- Smooth compactly supported admissible test triple `(m, u, ϖ) ∈ D_+^b` on `ℝ × [0, T]`:
`m` and `u` are jointly $C^2$, `ϖ` is $C^1$, `m(·, 0) = mBar`, `u(·, T) = uBar`, `m ≥ 0` on
`[0, T]`, and `m(x, t) = 0` for `|x| > R`. -/
def IsSmoothCompactTestTriple (mBar uBar : ℝ → ℝ) (T R : ℝ) (m u : ℝ → ℝ → ℝ)
    (ϖ : ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < R ∧
  ContDiff ℝ 2 (Function.uncurry m) ∧
  ContDiff ℝ 2 (Function.uncurry u) ∧
  ContDiff ℝ 1 ϖ ∧
  (∀ x : ℝ, m x 0 = mBar x) ∧
  (∀ x : ℝ, u x T = uBar x) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, 0 ≤ m x t) ∧
  (∀ t : ℝ, ∀ x : ℝ, R < |x| → m x t = 0)

theorem isSmoothCompactTestTriple_def (mBar uBar : ℝ → ℝ) (T R : ℝ) (m u : ℝ → ℝ → ℝ)
    (ϖ : ℝ → ℝ) :
    IsSmoothCompactTestTriple mBar uBar T R m u ϖ ↔
      0 < T ∧ 0 < R ∧
      ContDiff ℝ 2 (Function.uncurry m) ∧
      ContDiff ℝ 2 (Function.uncurry u) ∧
      ContDiff ℝ 1 ϖ ∧
      (∀ x : ℝ, m x 0 = mBar x) ∧
      (∀ x : ℝ, u x T = uBar x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, 0 ≤ m x t) ∧
      (∀ t : ℝ, ∀ x : ℝ, R < |x| → m x t = 0) := Iff.rfl

/-- Spacetime measure `m(x, t) dx dt` on `ℝ × [0, T]` associated with a nonnegative density `m`. -/
noncomputable def spacetimeDensityMeasure (T : ℝ) (m : ℝ → ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.univ ×ˢ Set.Ioc 0 T)).withDensity fun z ↦ ENNReal.ofReal (m z.1 z.2)

theorem spacetimeDensityMeasure_def (T : ℝ) (m : ℝ → ℝ → ℝ) :
    spacetimeDensityMeasure T m =
      (volume.restrict (Set.univ ×ˢ Set.Ioc 0 T)).withDensity
        fun z ↦ ENNReal.ofReal (m z.1 z.2) := rfl

/-- Continuous Minty variational pairing $\langle \mathcal{A}[\tilde{w}], \tilde{w} - w \rangle$
against a spacetime measure `μ : Measure (ℝ × ℝ)` and functions `u : ℝ → ℝ → ℝ`, `ϖ : ℝ → ℝ`. -/
noncomputable def continuousWeakPairing (H : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (T : ℝ)
    (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
    (mT uT : ℝ → ℝ → ℝ) (ϖT : ℝ → ℝ) : ℝ :=
  ((∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H uT ϖT x t * mT x t) -
      ∫ z : ℝ × ℝ, continuousHJResidual H uT ϖT z.1 z.2 ∂μ) +
    (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H mT uT ϖT x t * (uT x t - u x t)) +
    (∫ t in (0 : ℝ)..T, continuousBalResidual H Q mT uT ϖT t * (ϖT t - ϖ t))

theorem continuousWeakPairing_def (H : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (T : ℝ)
    (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
    (mT uT : ℝ → ℝ → ℝ) (ϖT : ℝ → ℝ) :
    continuousWeakPairing H Q T μ u ϖ mT uT ϖT =
      ((∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H uT ϖT x t * mT x t) -
          ∫ z : ℝ × ℝ, continuousHJResidual H uT ϖT z.1 z.2 ∂μ) +
        (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H mT uT ϖT x t * (uT x t - u x t)) +
        (∫ t in (0 : ℝ)..T, continuousBalResidual H Q mT uT ϖT t * (ϖT t - ϖ t)) := rfl

/-- Continuous Minty weak solution `(μ, u, ϖ)` to the price-formation MFG system. -/
def IsContinuousWeakMFGSolution (H : ℝ → ℝ → ℝ) (Q mBar uBar : ℝ → ℝ) (T R : ℝ)
    (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < R ∧
  IsFiniteMeasure μ ∧
  μ ((Set.Icc (-R) R ×ˢ Set.Icc 0 T)ᶜ) = 0 ∧
  Measurable (Function.uncurry u) ∧
  (∀ K : ℝ, 0 ≤ K → ∃ M_u : ℝ, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T, |u x t| ≤ M_u) ∧
  Measurable ϖ ∧
  (∃ M_ϖ : ℝ, ∀ t ∈ Set.Icc 0 T, |ϖ t| ≤ M_ϖ) ∧
  ∀ (R_T : ℝ) (mT uT : ℝ → ℝ → ℝ) (ϖT : ℝ → ℝ),
    IsSmoothCompactTestTriple mBar uBar T R_T mT uT ϖT →
    0 ≤ continuousWeakPairing H Q T μ u ϖ mT uT ϖT

theorem isContinuousWeakMFGSolution_def (H : ℝ → ℝ → ℝ) (Q mBar uBar : ℝ → ℝ) (T R : ℝ)
    (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) :
    IsContinuousWeakMFGSolution H Q mBar uBar T R μ u ϖ ↔
      0 < T ∧ 0 < R ∧
      IsFiniteMeasure μ ∧
      μ ((Set.Icc (-R) R ×ˢ Set.Icc 0 T)ᶜ) = 0 ∧
      Measurable (Function.uncurry u) ∧
      (∀ K : ℝ, 0 ≤ K → ∃ M_u : ℝ, ∀ x ∈ Set.Icc (-K) K, ∀ t ∈ Set.Icc 0 T, |u x t| ≤ M_u) ∧
      Measurable ϖ ∧
      (∃ M_ϖ : ℝ, ∀ t ∈ Set.Icc 0 T, |ϖ t| ≤ M_ϖ) ∧
      ∀ (R_T : ℝ) (mT uT : ℝ → ℝ → ℝ) (ϖT : ℝ → ℝ),
        IsSmoothCompactTestTriple mBar uBar T R_T mT uT ϖT →
        0 ≤ continuousWeakPairing H Q T μ u ϖ mT uT ϖT := Iff.rfl

private theorem integral_real_eq_intervalIntegral_of_support {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf_supp : ∀ x : ℝ, B < |x| → f x = 0) :
    (∫ x : ℝ, f x) = ∫ x in (-B - 1)..(B + 1), f x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf_supp x ?_).symm
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hle | hgt
  · rw [abs_of_neg (by linarith)]; linarith
  · exact (by linarith : B < x).trans_le (le_abs_self x)

private theorem continuousFPResidual_eq_zero_of_gt {H : ℝ → ℝ → ℝ} {R : ℝ}
    {m u : ℝ → ℝ → ℝ} {ϖ : ℝ → ℝ} (hm_supp : ∀ t : ℝ, ∀ x : ℝ, R < |x| → m x t = 0)
    (t x : ℝ) (hx : R < |x|) :
    continuousFPResidual H m u ϖ x t = 0 := by
  rw [continuousFPResidual_apply]
  have hmt : (fun s ↦ m x s) = fun _ ↦ 0 := funext fun s ↦ hm_supp s x hx
  have hfx : Filter.EventuallyEq (nhds x)
      (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u z t) y) * m y t) (fun _ ↦ 0) := by
    have hop : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hop.mem_nhds hx] with y hy
    rw [hm_supp t y hy, mul_zero]
  rw [hmt, deriv_const, hfx.deriv_eq, deriv_const, sub_self]

private theorem integral_spacetimeDensityMeasure_eq {T R : ℝ} {m : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hR : 0 < R) (hm_cont : Continuous (Function.uncurry m))
    (hm_nn : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, 0 ≤ m x t)
    (hm_supp : ∀ t : ℝ, ∀ x : ℝ, R < |x| → m x t = 0)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) :
    (∫ z : ℝ × ℝ, g z ∂spacetimeDensityMeasure T m) =
      ∫ t in (0 : ℝ)..T, ∫ x : ℝ, g (x, t) * m x t := by
  rw [spacetimeDensityMeasure_def]
  let K : Set (ℝ × ℝ) := Set.Ioc (-R - 1) (R + 1) ×ˢ Set.Ioc 0 T
  have hK_meas : MeasurableSet K := measurableSet_Ioc.prod measurableSet_Ioc
  have hsub : K ⊆ Set.univ ×ˢ Set.Ioc 0 T := Set.prod_mono (Set.subset_univ _) le_rfl
  have hae_nn : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Set.Ioc 0 T), 0 ≤ m z.1 z.2 := by
    rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)]
    exact Filter.Eventually.of_forall fun z hz ↦ hm_nn z.2 (Set.Ioc_subset_Icc_self hz.2) z.1
  have hmeas_m : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (m z.1 z.2)) :=
    (ENNReal.continuous_ofReal.comp hm_cont).measurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_m.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Set.Ioc 0 T),
      (ENNReal.ofReal (m z.1 z.2)).toReal • g z = g z * m z.1 z.2 :=
    hae_nn.mono fun z hz ↦ by rw [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_comm]
  rw [integral_congr_ae hcongr]
  have hcompl : ∀ z ∈ (Set.univ ×ˢ Set.Ioc 0 T) \ K, g z * m z.1 z.2 = 0 := by
    intro z ⟨hz_u, hz_nK⟩
    have hx_out : R < |z.1| := by
      simp only [K, Set.mem_prod, hz_u.2, and_true, Set.mem_Ioc, not_and_or, not_lt,
        not_le] at hz_nK
      rcases hz_nK with hle | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · exact (by linarith : R < z.1).trans_le (le_abs_self _)
    rw [hm_supp z.2 z.1 hx_out, mul_zero]
  have hrest : (∫ z in Set.univ ×ˢ Set.Ioc 0 T, g z * m z.1 z.2) =
      ∫ z in K, g z * m z.1 z.2 := by
    rw [← Measure.restrict_inter_add_sdiff (Set.univ ×ˢ Set.Ioc 0 T) hK_meas,
      Set.inter_eq_self_of_subset_right hsub]
    have hz_diff : (∫ z, g z * m z.1 z.2 ∂volume.restrict ((Set.univ ×ˢ Set.Ioc 0 T) \ K)) = 0 := by
      have hae0 : ∀ᵐ z ∂volume.restrict ((Set.univ ×ˢ Set.Ioc 0 T) \ K),
          g z * m z.1 z.2 = 0 := by
        rw [ae_restrict_iff' ((MeasurableSet.univ.prod measurableSet_Ioc).diff hK_meas)]
        exact Filter.Eventually.of_forall hcompl
      rw [integral_congr_ae hae0, integral_zero]
    have hint_K : IntegrableOn (fun z : ℝ × ℝ ↦ g z * m z.1 z.2) K :=
      ((hg_cont.mul hm_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hint_diff : IntegrableOn (fun z : ℝ × ℝ ↦ g z * m z.1 z.2)
        ((Set.univ ×ˢ Set.Ioc 0 T) \ K) :=
      (integrableOn_zero (s := (Set.univ ×ˢ Set.Ioc 0 T) \ K)).congr_fun
        (fun z hz ↦ (hcompl z hz).symm)
        ((MeasurableSet.univ.prod measurableSet_Ioc).diff hK_meas)
    rw [integral_add_measure hint_K hint_diff, hz_diff, add_zero]
  rw [hrest]
  have hint_prod : IntegrableOn (fun z : ℝ × ℝ ↦ g z * m z.1 z.2) K volume :=
    ((hg_cont.mul hm_cont).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hint_prod ⊢
  rw [setIntegral_prod _ hint_prod]
  have hswap : (∫ x in Set.Ioc (-R - 1) (R + 1), ∫ t in Set.Ioc 0 T, g (x, t) * m x t) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-R - 1)..(R + 1), g (x, t) * m x t := by
    simp_rw [← intervalIntegral.integral_of_le hT.le,
      ← intervalIntegral.integral_of_le (by linarith : -R - 1 ≤ R + 1)]
    exact intervalIntegral_intervalIntegral_swap (by
      have hc : Continuous (Function.uncurry fun x t : ℝ ↦ g (x, t) * m x t) :=
        (hg_cont.comp (continuous_fst.prodMk continuous_snd)).mul hm_cont
      exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  rw [hswap]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact (integral_real_eq_intervalIntegral_of_support hR.le fun x hx ↦ by
    rw [hm_supp t x hx, mul_zero]).symm

private theorem partial_x_contDiff {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (Function.uncurry w)) :
    ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun y ↦ w y t) x) := by
  have heq : (Function.uncurry fun x t ↦ deriv (fun y ↦ w y t) x) =
      fun z : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) z (1, 0) := by
    ext z
    have hd : HasFDerivAt (Function.uncurry w) (fderiv ℝ (Function.uncurry w) z) z :=
      ((hw.of_le (by norm_cast)).differentiable (by decide) z).hasFDerivAt
    have hline : HasDerivAt (fun y : ℝ ↦ (y, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (hd.comp_hasDerivAt z.1 hline).deriv
  rw [heq]
  exact (hw.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

private theorem partial_t_contDiff {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (Function.uncurry w)) :
    ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun s ↦ w x s) t) := by
  have heq : (Function.uncurry fun x t ↦ deriv (fun s ↦ w x s) t) =
      fun z : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry w) z (0, 1) := by
    ext z
    have hd : HasFDerivAt (Function.uncurry w) (fderiv ℝ (Function.uncurry w) z) z :=
      ((hw.of_le (by norm_cast)).differentiable (by decide) z).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (z.1, s)) ((0 : ℝ), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hd.comp_hasDerivAt z.2 hline).deriv
  rw [heq]
  exact (hw.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

private theorem hasDerivAt_slice_x {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x t : ℝ) : HasDerivAt (fun y ↦ f y t) (deriv (fun y ↦ f y t) x) x := by
  have hd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, t)) (x, t) :=
    (hf.differentiable (by decide) (x, t)).hasFDerivAt
  have hline : HasDerivAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hcomp := hd.comp_hasDerivAt x hline
  change HasDerivAt (fun y ↦ f y t)
    (fderiv ℝ (Function.uncurry f) (x, t) ((1 : ℝ), (0 : ℝ))) x at hcomp
  rwa [hcomp.deriv]

private theorem hasDerivAt_slice_t {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x t : ℝ) : HasDerivAt (fun s ↦ f x s) (deriv (fun s ↦ f x s) t) t := by
  have hd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, t)) (x, t) :=
    (hf.differentiable (by decide) (x, t)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hcomp := hd.comp_hasDerivAt t hline
  change HasDerivAt (fun s ↦ f x s)
    (fderiv ℝ (Function.uncurry f) (x, t) ((0 : ℝ), (1 : ℝ))) t at hcomp
  rwa [hcomp.deriv]

private theorem continuous_hjResidual {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ θ C_H : ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hH : HasHamiltonianDerivBounds H θ C_H)
    (hV_c1 : ContDiff ℝ 1 V) {u : ℝ → ℝ → ℝ} {ϖ : ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) :
    Continuous (fun z : ℝ × ℝ ↦ continuousHJResidual H u ϖ z.1 z.2) := by
  have hH_split : ∀ x p : ℝ, H x p = H 0 p - V x + V 0 := fun x p ↦ by
    rw [hLeg.2.2 x p, hLeg.2.2 0 p, hLeg.1.legendreHamiltonian_eq V x p,
      hLeg.1.legendreHamiltonian_eq V 0 p]; ring
  have hcH : Continuous (fun z : ℝ × ℝ ↦ H z.1 (ϖ z.2 + deriv (fun y ↦ u y z.2) z.1)) := by
    have heq : (fun z : ℝ × ℝ ↦ H z.1 (ϖ z.2 + deriv (fun y ↦ u y z.2) z.1)) =
        fun z : ℝ × ℝ ↦ H 0 (ϖ z.2 + deriv (fun y ↦ u y z.2) z.1) - V z.1 + V 0 :=
      funext fun z ↦ hH_split z.1 _
    rw [heq]
    exact (((hH.2.2.1 0).continuous.comp
      ((hϖ.continuous.comp continuous_snd).add (partial_x_contDiff hu).continuous)).sub
      (hV_c1.continuous.comp continuous_fst)).add continuous_const
  exact (partial_t_contDiff hu).continuous.sub hcH

private theorem continuous_intervalIntegral_of_swap {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun t : ℝ ↦ ∫ x in a..b, F x t) := by
  have hF' : Continuous (fun p : ℝ × ℝ ↦ F p.2 p.1) := hF.comp continuous_swap
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
    isCompact_uIcc).exists_bound_of_continuousOn hF'.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval
    (x₀ := t₀) (bound := fun _ ↦ M) ?_ ?_ (intervalIntegrable_const) ?_
  · exact Filter.Eventually.of_forall fun t ↦
      (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    exact Filter.Eventually.of_forall fun x hx ↦
      hM (t, x) ⟨ht, Set.uIoc_subset_uIcc hx⟩
  · exact Filter.Eventually.of_forall fun x _ ↦
      (hF'.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- **Continuous Monotonicity** (`\eqref{eq:monotonicity}`): for any two smooth compactly supported
triples `(m₁, u₁, ϖ₁)` and `(m₂, u₂, ϖ₂)` in $D_+^b$ and locally integrable supply `Q`, the
continuous operator $\mathcal{A}$ satisfies
$\langle \mathcal{A}[w_2] - \mathcal{A}[w_1], w_2 - w_1 \rangle \ge 0$. -/
theorem continuousMFG_monotone {l₀ V Q mBar uBar : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ θ C_H T R₁ R₂ : ℝ} {m₁ u₁ m₂ u₂ : ℝ → ℝ → ℝ} {ϖ₁ ϖ₂ : ℝ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H)
    (hV_c1 : ContDiff ℝ 1 V)
    (hQ_int : IntervalIntegrable Q volume 0 T)
    (hw₁ : IsSmoothCompactTestTriple mBar uBar T R₁ m₁ u₁ ϖ₁)
    (hw₂ : IsSmoothCompactTestTriple mBar uBar T R₂ m₂ u₂ ϖ₂) :
    0 ≤ continuousWeakPairing H Q T (spacetimeDensityMeasure T m₁) u₁ ϖ₁ m₂ u₂ ϖ₂ +
        continuousWeakPairing H Q T (spacetimeDensityMeasure T m₂) u₂ ϖ₂ m₁ u₁ ϖ₁ := by
  have hT : 0 < T := hw₁.1
  let B : ℝ := max R₁ R₂ + 1
  have hB0 : 0 < B := by have := hw₁.2.1; positivity
  let A : ℝ := B + 1
  have hm₁_B : ∀ t x, B < |x| → m₁ x t = 0 := fun t x hx ↦
    hw₁.2.2.2.2.2.2.2.2 t x ((le_max_left R₁ R₂).trans_lt (by linarith))
  have hm₂_B : ∀ t x, B < |x| → m₂ x t = 0 := fun t x hx ↦
    hw₂.2.2.2.2.2.2.2.2 t x ((le_max_right R₁ R₂).trans_lt (by linarith))
  have hA_eq : ∀ {f : ℝ → ℝ}, (∀ x, B < |x| → f x = 0) →
      (∫ x : ℝ, f x) = ∫ x in (-A)..A, f x := fun hf ↦ by
    dsimp only [A]
    simpa [show -B - 1 = -(B + 1) by ring] using
      integral_real_eq_intervalIntegral_of_support hB0.le hf
  have hm₁_cont := hw₁.2.2.1.continuous
  have hm₂_cont := hw₂.2.2.1.continuous
  have hu₁_cont := hw₁.2.2.2.1.continuous
  have hu₂_cont := hw₂.2.2.2.1.continuous
  have hc_hj₁ := continuous_hjResidual hLeg hH hV_c1 hw₁.2.2.2.1 hw₁.2.2.2.2.1
  have hc_hj₂ := continuous_hjResidual hLeg hH hV_c1 hw₂.2.2.2.1 hw₂.2.2.2.2.1
  rw [continuousWeakPairing_def, continuousWeakPairing_def,
    integral_spacetimeDensityMeasure_eq hT hB0 hm₁_cont hw₁.2.2.2.2.2.2.2.1 hm₁_B hc_hj₂,
    integral_spacetimeDensityMeasure_eq hT hB0 hm₂_cont hw₂.2.2.2.2.2.2.2.1 hm₂_B hc_hj₁]
  dsimp only
  let flux₁ : ℝ → ℝ → ℝ := fun x t ↦ deriv (H 0) (ϖ₁ t + deriv (fun z ↦ u₁ z t) x) * m₁ x t
  let flux₂ : ℝ → ℝ → ℝ := fun x t ↦ deriv (H 0) (ϖ₂ t + deriv (fun z ↦ u₂ z t) x) * m₂ x t
  have hdp_c1 : ContDiff ℝ 1 (deriv (H 0)) :=
    (contDiff_succ_iff_deriv (n := (2 : ℕ))).mp ((hH.2.2.1 0).of_le (by norm_cast)) |>.2.2.of_le
      (by norm_cast)
  have hflux₁_c1 : ContDiff ℝ 1 (Function.uncurry flux₁) :=
    (hdp_c1.comp ((hw₁.2.2.2.2.1.comp contDiff_snd).add (partial_x_contDiff hw₁.2.2.2.1))).mul
      (hw₁.2.2.1.of_le (by norm_cast))
  have hflux₂_c1 : ContDiff ℝ 1 (Function.uncurry flux₂) :=
    (hdp_c1.comp ((hw₂.2.2.2.2.1.comp contDiff_snd).add (partial_x_contDiff hw₂.2.2.2.1))).mul
      (hw₂.2.2.1.of_le (by norm_cast))
  have hfp_eq₁ : ∀ x t, continuousFPResidual H m₁ u₁ ϖ₁ x t =
      deriv (fun s ↦ m₁ x s) t - deriv (fun y ↦ flux₁ y t) x := fun x t ↦ by
    rw [continuousFPResidual_apply]; congr 1
    exact Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [flux₁]; rw [hLeg.deriv_p_indep_x y 0])
  have hfp_eq₂ : ∀ x t, continuousFPResidual H m₂ u₂ ϖ₂ x t =
      deriv (fun s ↦ m₂ x s) t - deriv (fun y ↦ flux₂ y t) x := fun x t ↦ by
    rw [continuousFPResidual_apply]; congr 1
    exact Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [flux₂]; rw [hLeg.deriv_p_indep_x y 0])
  have hc_fp₁ : Continuous (Function.uncurry fun x t ↦ continuousFPResidual H m₁ u₁ ϖ₁ x t) := by
    have heq : (Function.uncurry fun x t ↦ continuousFPResidual H m₁ u₁ ϖ₁ x t) =
        fun z : ℝ × ℝ ↦ deriv (fun s ↦ m₁ z.1 s) z.2 -
          fderiv ℝ (Function.uncurry flux₁) z (1, 0) := by
      ext z; rw [Function.uncurry_apply_pair, hfp_eq₁]; congr 1
      have hd := (hflux₁_c1.differentiable (by decide) z).hasFDerivAt
      have hl : HasDerivAt (fun y : ℝ ↦ (y, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
        (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
      exact (hd.comp_hasDerivAt z.1 hl).deriv
    rw [heq]
    exact (partial_t_contDiff hw₁.2.2.1).continuous.sub
      ((hflux₁_c1.continuous_fderiv (by decide)).clm_apply continuous_const)
  have hc_fp₂ : Continuous (Function.uncurry fun x t ↦ continuousFPResidual H m₂ u₂ ϖ₂ x t) := by
    have heq : (Function.uncurry fun x t ↦ continuousFPResidual H m₂ u₂ ϖ₂ x t) =
        fun z : ℝ × ℝ ↦ deriv (fun s ↦ m₂ z.1 s) z.2 -
          fderiv ℝ (Function.uncurry flux₂) z (1, 0) := by
      ext z; rw [Function.uncurry_apply_pair, hfp_eq₂]; congr 1
      have hd := (hflux₂_c1.differentiable (by decide) z).hasFDerivAt
      have hl : HasDerivAt (fun y : ℝ ↦ (y, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
        (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
      exact (hd.comp_hasDerivAt z.1 hl).deriv
    rw [heq]
    exact (partial_t_contDiff hw₂.2.2.1).continuous.sub
      ((hflux₂_c1.continuous_fderiv (by decide)).clm_apply continuous_const)
  have hspatial_ibp : ∀ t : ℝ,
      (∫ x : ℝ, continuousFPResidual H m₂ u₂ ϖ₂ x t * (u₂ x t - u₁ x t)) +
        (∫ x : ℝ, continuousFPResidual H m₁ u₁ ϖ₁ x t * (u₁ x t - u₂ x t)) =
      (∫ x in (-A)..A, (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) *
        (u₂ x t - u₁ x t)) +
      (∫ x in (-A)..A, (flux₂ x t - flux₁ x t) *
        (deriv (fun z ↦ u₂ z t) x - deriv (fun z ↦ u₁ z t) x)) := fun t ↦ by
    rw [hA_eq (fun x hx ↦ by rw [continuousFPResidual_eq_zero_of_gt hm₂_B t x hx, zero_mul]),
      hA_eq (fun x hx ↦ by rw [continuousFPResidual_eq_zero_of_gt hm₁_B t x hx, zero_mul])]
    have hint_fp₂ : IntervalIntegrable
        (fun x ↦ continuousFPResidual H m₂ u₂ ϖ₂ x t * (u₂ x t - u₁ x t)) volume (-A) A :=
      ((hc_fp₂.comp (continuous_id.prodMk continuous_const)).mul
        ((hu₂_cont.comp (continuous_id.prodMk continuous_const)).sub
          (hu₁_cont.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have hint_fp₁ : IntervalIntegrable
        (fun x ↦ continuousFPResidual H m₁ u₁ ϖ₁ x t * (u₁ x t - u₂ x t)) volume (-A) A :=
      ((hc_fp₁.comp (continuous_id.prodMk continuous_const)).mul
        ((hu₁_cont.comp (continuous_id.prodMk continuous_const)).sub
          (hu₂_cont.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hint_fp₂ hint_fp₁]
    simp_rw [show ∀ x : ℝ,
        continuousFPResidual H m₂ u₂ ϖ₂ x t * (u₂ x t - u₁ x t) +
          continuousFPResidual H m₁ u₁ ϖ₁ x t * (u₁ x t - u₂ x t) =
        (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t) -
          (u₂ x t - u₁ x t) * (deriv (fun y ↦ flux₂ y t) x - deriv (fun y ↦ flux₁ y t) x) from
      fun x ↦ by rw [hfp_eq₂, hfp_eq₁]; ring]
    have hfx_cont : ∀ (fl : ℝ → ℝ → ℝ), ContDiff ℝ 1 (Function.uncurry fl) →
        Continuous (fun x ↦ deriv (fun y ↦ fl y t) x) := fun fl hfl ↦ by
      have heq : (fun x ↦ deriv (fun y ↦ fl y t) x) =
          fun x ↦ fderiv ℝ (Function.uncurry fl) (x, t) (1, 0) := by
        ext x
        have hd := (hfl.differentiable (by decide) (x, t)).hasFDerivAt
        have hl : HasDerivAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
        exact (hd.comp_hasDerivAt x hl).deriv
      rw [heq]
      exact ((hfl.continuous_fderiv (by decide)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    have hint_mt : IntervalIntegrable
        (fun x ↦ (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t))
        volume (-A) A :=
      ((((partial_t_contDiff hw₂.2.2.1).continuous.comp (continuous_id.prodMk continuous_const)).sub
        ((partial_t_contDiff hw₁.2.2.1).continuous.comp
          (continuous_id.prodMk continuous_const))).mul
        ((hu₂_cont.comp (continuous_id.prodMk continuous_const)).sub
          (hu₁_cont.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have hint_flx : IntervalIntegrable
        (fun x ↦ (u₂ x t - u₁ x t) * (deriv (fun y ↦ flux₂ y t) x - deriv (fun y ↦ flux₁ y t) x))
        volume (-A) A :=
      (((hu₂_cont.comp (continuous_id.prodMk continuous_const)).sub
        (hu₁_cont.comp (continuous_id.prodMk continuous_const))).mul
        ((hfx_cont flux₂ hflux₂_c1).sub (hfx_cont flux₁ hflux₁_c1))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint_mt hint_flx]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -A) (b := A)
      (u := fun x ↦ u₂ x t - u₁ x t)
      (u' := fun x ↦ deriv (fun z ↦ u₂ z t) x - deriv (fun z ↦ u₁ z t) x)
      (v := fun x ↦ flux₂ x t - flux₁ x t)
      (v' := fun x ↦ deriv (fun y ↦ flux₂ y t) x - deriv (fun y ↦ flux₁ y t) x)
      (fun x _ ↦ (hasDerivAt_slice_x (hw₂.2.2.2.1.of_le (by norm_cast)) x t).sub
        (hasDerivAt_slice_x (hw₁.2.2.2.1.of_le (by norm_cast)) x t))
      (fun x _ ↦ (hasDerivAt_slice_x hflux₂_c1 x t).sub (hasDerivAt_slice_x hflux₁_c1 x t))
      ((((partial_x_contDiff hw₂.2.2.2.1).continuous.comp
          (continuous_id.prodMk continuous_const)).sub
        ((partial_x_contDiff hw₁.2.2.2.1).continuous.comp
          (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
      (((hfx_cont flux₂ hflux₂_c1).sub (hfx_cont flux₁ hflux₁_c1)).intervalIntegrable _ _)
    have hfl_end : ∀ x : ℝ, B < |x| → flux₂ x t - flux₁ x t = 0 := fun x hx ↦ by
      dsimp only [flux₁, flux₂]; rw [hm₁_B t x hx, hm₂_B t x hx, mul_zero, mul_zero, sub_self]
    have hfl_A : flux₂ A t - flux₁ A t = 0 :=
      hfl_end A (by dsimp [A]; rw [abs_of_pos (by positivity)]; linarith)
    have hfl_nA : flux₂ (-A) t - flux₁ (-A) t = 0 :=
      hfl_end (-A) (by dsimp [A]; rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    rw [hibp, hfl_A, hfl_nA, mul_zero, mul_zero, sub_self, zero_sub, sub_neg_eq_add]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have htime_zero : (∫ t in (0 : ℝ)..T, ∫ x in (-A)..A,
      ((deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) +
        (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t))) = 0 := by
    have hc_prod : Continuous (Function.uncurry fun t x : ℝ ↦
        (deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) +
          (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t)) :=
      ((((partial_t_contDiff hw₂.2.2.2.1).continuous.comp continuous_swap).sub
        ((partial_t_contDiff hw₁.2.2.2.1).continuous.comp continuous_swap)).mul
        ((hm₂_cont.comp continuous_swap).sub (hm₁_cont.comp continuous_swap))).add
        ((((partial_t_contDiff hw₂.2.2.1).continuous.comp continuous_swap).sub
          ((partial_t_contDiff hw₁.2.2.1).continuous.comp continuous_swap)).mul
          ((hu₂_cont.comp continuous_swap).sub (hu₁_cont.comp continuous_swap)))
    rw [intervalIntegral_intervalIntegral_swap
      ((hc_prod.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]
    suffices hx0 : ∀ x : ℝ, (∫ t in (0 : ℝ)..T,
        ((deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) +
          (u₂ x t - u₁ x t) * (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t))) = 0 by
      have hcongr : ∀ x ∈ Set.uIcc (-A) A,
          (∫ t in (0 : ℝ)..T,
            ((deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) +
              (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t))) = 0 :=
        fun x _ ↦ by
          simpa only [mul_comm (deriv (fun s ↦ m₂ x s) _ - deriv (fun s ↦ m₁ x s) _)] using hx0 x
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    intro x
    rw [intervalIntegral.integral_deriv_mul_eq_sub
      (u := fun s ↦ u₂ x s - u₁ x s)
      (u' := fun s ↦ deriv (fun r ↦ u₂ x r) s - deriv (fun r ↦ u₁ x r) s)
      (v := fun s ↦ m₂ x s - m₁ x s)
      (v' := fun s ↦ deriv (fun r ↦ m₂ x r) s - deriv (fun r ↦ m₁ x r) s)
      (fun s _ ↦ (hasDerivAt_slice_t (hw₂.2.2.2.1.of_le (by norm_cast)) x s).sub
        (hasDerivAt_slice_t (hw₁.2.2.2.1.of_le (by norm_cast)) x s))
      (fun s _ ↦ (hasDerivAt_slice_t (hw₂.2.2.1.of_le (by norm_cast)) x s).sub
        (hasDerivAt_slice_t (hw₁.2.2.1.of_le (by norm_cast)) x s))
      ((((partial_t_contDiff hw₂.2.2.2.1).continuous.comp
          (continuous_const.prodMk continuous_id)).sub
        ((partial_t_contDiff hw₁.2.2.2.1).continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      ((((partial_t_contDiff hw₂.2.2.1).continuous.comp (continuous_const.prodMk continuous_id)).sub
        ((partial_t_contDiff hw₁.2.2.1).continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)]
    rw [hw₂.2.2.2.2.2.2.1 x, hw₁.2.2.2.2.2.2.1 x, hw₂.2.2.2.2.2.1 x, hw₁.2.2.2.2.2.1 x]
    ring
  have hij_i : ∀ (u m : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry u) → ContDiff ℝ 1 ϖ →
      ContDiff ℝ 2 (Function.uncurry m) → (∀ t x, B < |x| → m x t = 0) →
      IntervalIntegrable (fun t ↦ ∫ x : ℝ, continuousHJResidual H u ϖ x t * m x t)
        volume 0 T := fun u m ϖ hu hϖ hm hmb ↦ by
    have heq_i : (fun t ↦ ∫ x : ℝ, continuousHJResidual H u ϖ x t * m x t) =
        fun t ↦ ∫ x in (-A)..A, continuousHJResidual H u ϖ x t * m x t :=
      funext fun t ↦ hA_eq fun x hx ↦ by rw [hmb t x hx, mul_zero]
    rw [heq_i]
    have hc := continuous_intervalIntegral_of_swap (a := -A) (b := A)
      (F := fun x t ↦ continuousHJResidual H u ϖ x t * m x t)
      ((continuous_hjResidual hLeg hH hV_c1 hu hϖ).mul hm.continuous)
    exact hc.intervalIntegrable 0 T
  have hfp_i : ∀ (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) (du : ℝ → ℝ → ℝ),
      Continuous (Function.uncurry fun x t ↦ continuousFPResidual H m u ϖ x t) →
      Continuous (Function.uncurry du) → (∀ t x, B < |x| → m x t = 0) →
      IntervalIntegrable (fun t ↦ ∫ x : ℝ, continuousFPResidual H m u ϖ x t * du x t)
        volume 0 T := fun m u ϖ du hcf hcdu hmb ↦ by
    have heq_i : (fun t ↦ ∫ x : ℝ, continuousFPResidual H m u ϖ x t * du x t) =
        fun t ↦ ∫ x in (-A)..A, continuousFPResidual H m u ϖ x t * du x t :=
      funext fun t ↦ hA_eq fun x hx ↦ by
        rw [continuousFPResidual_eq_zero_of_gt hmb t x hx, zero_mul]
    rw [heq_i]
    exact (continuous_intervalIntegral_of_swap (a := -A) (b := A)
      (F := fun x t ↦ continuousFPResidual H m u ϖ x t * du x t)
      (hcf.mul hcdu)).intervalIntegrable 0 T
  have hbal_i : ∀ (m u : ℝ → ℝ → ℝ) (ϖ dϖ : ℝ → ℝ) (fl : ℝ → ℝ → ℝ),
      ContDiff ℝ 1 (Function.uncurry fl) →
      (∀ x t, deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t = fl x t) →
      (∀ t x, B < |x| → m x t = 0) → ContDiff ℝ 1 dϖ →
      IntervalIntegrable (fun t ↦ continuousBalResidual H Q m u ϖ t * dϖ t) volume 0 T := by
    intro m u ϖ dϖ fl hfl_c hfl_eq hmb hdϖ_c
    have heq_i : (fun t ↦ continuousBalResidual H Q m u ϖ t * dϖ t) =
        fun t ↦ (∫ x in (-A)..A, fl x t) * dϖ t + Q t * dϖ t := by
      ext t; rw [continuousBalResidual_apply, hA_eq fun x hx ↦ by rw [hmb t x hx, mul_zero]]
      simp_rw [hfl_eq]; ring
    rw [heq_i]
    have hc_fl : Continuous (fun t ↦ (∫ x in (-A)..A, fl x t) * dϖ t) :=
      (continuous_intervalIntegral_of_swap (a := -A) (b := A) hfl_c.continuous).mul
        hdϖ_c.continuous
    exact (hc_fl.intervalIntegrable 0 T).add
      (hQ_int.mul_continuousOn hdϖ_c.continuous.continuousOn)
  have hj₂₂ := hij_i u₂ m₂ ϖ₂ hw₂.2.2.2.1 hw₂.2.2.2.2.1 hw₂.2.2.1 hm₂_B
  have hj₂₁ := hij_i u₂ m₁ ϖ₂ hw₂.2.2.2.1 hw₂.2.2.2.2.1 hw₁.2.2.1 hm₁_B
  have hj₁₁ := hij_i u₁ m₁ ϖ₁ hw₁.2.2.2.1 hw₁.2.2.2.2.1 hw₁.2.2.1 hm₁_B
  have hj₁₂ := hij_i u₁ m₂ ϖ₁ hw₁.2.2.2.1 hw₁.2.2.2.2.1 hw₂.2.2.1 hm₂_B
  have hfp₂_int := hfp_i m₂ u₂ ϖ₂ (fun x t ↦ u₂ x t - u₁ x t) hc_fp₂ (hu₂_cont.sub hu₁_cont) hm₂_B
  have hfp₁_int := hfp_i m₁ u₁ ϖ₁ (fun x t ↦ u₁ x t - u₂ x t) hc_fp₁ (hu₁_cont.sub hu₂_cont) hm₁_B
  have hbal₂_int := hbal_i m₂ u₂ ϖ₂ (fun t ↦ ϖ₂ t - ϖ₁ t) flux₂ hflux₂_c1
    (fun x t ↦ by dsimp only [flux₂]; rw [hLeg.deriv_p_indep_x x 0]) hm₂_B
    (hw₂.2.2.2.2.1.sub hw₁.2.2.2.2.1)
  have hbal₁_int := hbal_i m₁ u₁ ϖ₁ (fun t ↦ ϖ₁ t - ϖ₂ t) flux₁ hflux₁_c1
    (fun x t ↦ by dsimp only [flux₁]; rw [hLeg.deriv_p_indep_x x 0]) hm₁_B
    (hw₁.2.2.2.2.1.sub hw₂.2.2.2.2.1)
  have hcomb_eq :
      (((∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₂ x t) -
          ∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₁ x t) +
        (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m₂ u₂ ϖ₂ x t * (u₂ x t - u₁ x t)) +
        (∫ t in (0 : ℝ)..T, continuousBalResidual H Q m₂ u₂ ϖ₂ t * (ϖ₂ t - ϖ₁ t))) +
      (((∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₁ x t) -
          ∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₂ x t) +
        (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m₁ u₁ ϖ₁ x t * (u₁ x t - u₂ x t)) +
        (∫ t in (0 : ℝ)..T, continuousBalResidual H Q m₁ u₁ ϖ₁ t * (ϖ₁ t - ϖ₂ t))) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-A)..A,
        ((m₁ x t * (H x (ϖ₂ t + deriv (fun y ↦ u₂ y t) x) -
            H x (ϖ₁ t + deriv (fun y ↦ u₁ y t) x) -
            deriv (H x) (ϖ₁ t + deriv (fun y ↦ u₁ y t) x) *
              ((ϖ₂ t + deriv (fun y ↦ u₂ y t) x) - (ϖ₁ t + deriv (fun y ↦ u₁ y t) x)))) +
          (m₂ x t * (H x (ϖ₁ t + deriv (fun y ↦ u₁ y t) x) -
            H x (ϖ₂ t + deriv (fun y ↦ u₂ y t) x) -
            deriv (H x) (ϖ₂ t + deriv (fun y ↦ u₂ y t) x) *
              ((ϖ₁ t + deriv (fun y ↦ u₁ y t) x) - (ϖ₂ t + deriv (fun y ↦ u₂ y t) x))))) := by
    rw [← intervalIntegral.integral_sub hj₂₂ hj₂₁, ← intervalIntegral.integral_sub hj₁₁ hj₁₂,
      ← intervalIntegral.integral_add (hj₂₂.sub hj₂₁) hfp₂_int,
      ← intervalIntegral.integral_add ((hj₂₂.sub hj₂₁).add hfp₂_int) hbal₂_int,
      ← intervalIntegral.integral_add (hj₁₁.sub hj₁₂) hfp₁_int,
      ← intervalIntegral.integral_add ((hj₁₁.sub hj₁₂).add hfp₁_int) hbal₁_int,
      ← intervalIntegral.integral_add (((hj₂₂.sub hj₂₁).add hfp₂_int).add hbal₂_int)
        (((hj₁₁.sub hj₁₂).add hfp₁_int).add hbal₁_int)]
    have hsub_t0 :
        (∫ t in (0 : ℝ)..T,
          (((∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₂ x t) -
              ∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₁ x t) +
            (∫ x : ℝ, continuousFPResidual H m₂ u₂ ϖ₂ x t * (u₂ x t - u₁ x t)) +
            continuousBalResidual H Q m₂ u₂ ϖ₂ t * (ϖ₂ t - ϖ₁ t) +
            (((∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₁ x t) -
                ∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₂ x t) +
              (∫ x : ℝ, continuousFPResidual H m₁ u₁ ϖ₁ x t * (u₁ x t - u₂ x t)) +
              continuousBalResidual H Q m₁ u₁ ϖ₁ t * (ϖ₁ t - ϖ₂ t)))) =
        (∫ t in (0 : ℝ)..T,
          (((∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₂ x t) -
              ∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₁ x t) +
            (∫ x : ℝ, continuousFPResidual H m₂ u₂ ϖ₂ x t * (u₂ x t - u₁ x t)) +
            continuousBalResidual H Q m₂ u₂ ϖ₂ t * (ϖ₂ t - ϖ₁ t) +
            (((∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₁ x t) -
                ∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₂ x t) +
              (∫ x : ℝ, continuousFPResidual H m₁ u₁ ϖ₁ x t * (u₁ x t - u₂ x t)) +
              continuousBalResidual H Q m₁ u₁ ϖ₁ t * (ϖ₁ t - ϖ₂ t)))) -
          ∫ t in (0 : ℝ)..T, ∫ x in (-A)..A,
            ((deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) +
              (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t)) := by
      rw [htime_zero, sub_zero]
    rw [hsub_t0]
    have hint_time_ibp : IntervalIntegrable (fun t ↦ ∫ x in (-A)..A,
        ((deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) +
          (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t)))
        volume 0 T :=
      (continuous_intervalIntegral_of_swap (a := -A) (b := A)
        (F := fun x t ↦
          (deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) +
            (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t))
        (((((partial_t_contDiff hw₂.2.2.2.1).continuous.sub
          (partial_t_contDiff hw₁.2.2.2.1).continuous).mul (hm₂_cont.sub hm₁_cont))).add
          (((partial_t_contDiff hw₂.2.2.1).continuous.sub
            (partial_t_contDiff hw₁.2.2.1).continuous).mul
            (hu₂_cont.sub hu₁_cont)))).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_sub
      ((((hj₂₂.sub hj₂₁).add hfp₂_int).add hbal₂_int).add
        (((hj₁₁.sub hj₁₂).add hfp₁_int).add hbal₁_int)) hint_time_ibp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hhjt :
        ((∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₂ x t) -
            ∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₁ x t) +
          ((∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₁ x t) -
            ∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₂ x t) =
        ∫ x in (-A)..A, ((deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) *
            (m₂ x t - m₁ x t) -
          (H x (ϖ₂ t + deriv (fun y ↦ u₂ y t) x) - H x (ϖ₁ t + deriv (fun y ↦ u₁ y t) x)) *
            (m₂ x t - m₁ x t)) := by
      rw [hA_eq (fun x hx ↦ by rw [hm₂_B t x hx, mul_zero]),
        hA_eq (fun x hx ↦ by rw [hm₁_B t x hx, mul_zero]),
        hA_eq (fun x hx ↦ by rw [hm₁_B t x hx, mul_zero]),
        hA_eq (fun x hx ↦ by rw [hm₂_B t x hx, mul_zero])]
      have hi₂₂ : IntervalIntegrable (fun x ↦ continuousHJResidual H u₂ ϖ₂ x t * m₂ x t)
          volume (-A) A :=
        ((hc_hj₂.comp (continuous_id.prodMk continuous_const)).mul
          (hm₂_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
      have hi₂₁ : IntervalIntegrable (fun x ↦ continuousHJResidual H u₂ ϖ₂ x t * m₁ x t)
          volume (-A) A :=
        ((hc_hj₂.comp (continuous_id.prodMk continuous_const)).mul
          (hm₁_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
      have hi₁₁ : IntervalIntegrable (fun x ↦ continuousHJResidual H u₁ ϖ₁ x t * m₁ x t)
          volume (-A) A :=
        ((hc_hj₁.comp (continuous_id.prodMk continuous_const)).mul
          (hm₁_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
      have hi₁₂ : IntervalIntegrable (fun x ↦ continuousHJResidual H u₁ ϖ₁ x t * m₂ x t)
          volume (-A) A :=
        ((hc_hj₁.comp (continuous_id.prodMk continuous_const)).mul
          (hm₂_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi₂₂ hi₂₁, ← intervalIntegral.integral_sub hi₁₁ hi₁₂,
        ← intervalIntegral.integral_add (hi₂₂.sub hi₂₁) (hi₁₁.sub hi₁₂)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [continuousHJResidual_apply, continuousHJResidual_apply]; ring
    have hbal_t :
        continuousBalResidual H Q m₂ u₂ ϖ₂ t * (ϖ₂ t - ϖ₁ t) +
          continuousBalResidual H Q m₁ u₁ ϖ₁ t * (ϖ₁ t - ϖ₂ t) =
        ∫ x in (-A)..A, (flux₂ x t - flux₁ x t) * (ϖ₂ t - ϖ₁ t) := by
      rw [continuousBalResidual_apply, continuousBalResidual_apply,
        hA_eq (fun x hx ↦ by rw [hm₂_B t x hx, mul_zero]),
        hA_eq (fun x hx ↦ by rw [hm₁_B t x hx, mul_zero])]
      simp_rw [show ∀ x, deriv (H x) (ϖ₂ t + deriv (fun z ↦ u₂ z t) x) * m₂ x t = flux₂ x t from
          fun x ↦ by dsimp only [flux₂]; rw [hLeg.deriv_p_indep_x x 0],
        show ∀ x, deriv (H x) (ϖ₁ t + deriv (fun z ↦ u₁ z t) x) * m₁ x t = flux₁ x t from
          fun x ↦ by dsimp only [flux₁]; rw [hLeg.deriv_p_indep_x x 0]]
      have hi₂ : IntervalIntegrable (fun x ↦ flux₂ x t) volume (-A) A :=
        (hflux₂_c1.continuous.comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable (-A) A
      have hi₁ : IntervalIntegrable (fun x ↦ flux₁ x t) volume (-A) A :=
        (hflux₁_c1.continuous.comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable (-A) A
      have halg : ((∫ x in (-A)..A, flux₂ x t) + Q t) * (ϖ₂ t - ϖ₁ t) +
          ((∫ x in (-A)..A, flux₁ x t) + Q t) * (ϖ₁ t - ϖ₂ t) =
          ((∫ x in (-A)..A, flux₂ x t) - ∫ x in (-A)..A, flux₁ x t) * (ϖ₂ t - ϖ₁ t) := by ring
      rw [halg, ← intervalIntegral.integral_sub hi₂ hi₁,
        ← intervalIntegral.integral_mul_const (ϖ₂ t - ϖ₁ t) (fun x ↦ flux₂ x t - flux₁ x t)]
    have hreg :
        (((∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₂ x t) -
            ∫ x : ℝ, continuousHJResidual H u₂ ϖ₂ x t * m₁ x t) +
          (∫ x : ℝ, continuousFPResidual H m₂ u₂ ϖ₂ x t * (u₂ x t - u₁ x t)) +
          continuousBalResidual H Q m₂ u₂ ϖ₂ t * (ϖ₂ t - ϖ₁ t) +
          (((∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₁ x t) -
              ∫ x : ℝ, continuousHJResidual H u₁ ϖ₁ x t * m₂ x t) +
            (∫ x : ℝ, continuousFPResidual H m₁ u₁ ϖ₁ x t * (u₁ x t - u₂ x t)) +
            continuousBalResidual H Q m₁ u₁ ϖ₁ t * (ϖ₁ t - ϖ₂ t))) =
        (∫ x in (-A)..A, ((deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) *
            (m₂ x t - m₁ x t) -
          (H x (ϖ₂ t + deriv (fun y ↦ u₂ y t) x) - H x (ϖ₁ t + deriv (fun y ↦ u₁ y t) x)) *
            (m₂ x t - m₁ x t))) +
        ((∫ x in (-A)..A, (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) *
          (u₂ x t - u₁ x t)) +
        (∫ x in (-A)..A, (flux₂ x t - flux₁ x t) *
          (deriv (fun z ↦ u₂ z t) x - deriv (fun z ↦ u₁ z t) x))) +
        (∫ x in (-A)..A, (flux₂ x t - flux₁ x t) * (ϖ₂ t - ϖ₁ t)) := by
      linarith [hhjt, hspatial_ibp t, hbal_t]
    rw [hreg]
    have i1 : IntervalIntegrable (fun x ↦
        (deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) -
        (H x (ϖ₂ t + deriv (fun y ↦ u₂ y t) x) - H x (ϖ₁ t + deriv (fun y ↦ u₁ y t) x)) *
          (m₂ x t - m₁ x t)) volume (-A) A := by
      have hsub : ∀ x,
          (deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) -
          (H x (ϖ₂ t + deriv (fun y ↦ u₂ y t) x) - H x (ϖ₁ t + deriv (fun y ↦ u₁ y t) x)) *
            (m₂ x t - m₁ x t) =
          (continuousHJResidual H u₂ ϖ₂ x t - continuousHJResidual H u₁ ϖ₁ x t) *
            (m₂ x t - m₁ x t) := fun x ↦ by
        rw [continuousHJResidual_apply, continuousHJResidual_apply]; ring
      simp_rw [hsub]
      exact (((hc_hj₂.comp (continuous_id.prodMk continuous_const)).sub
        (hc_hj₁.comp (continuous_id.prodMk continuous_const))).mul
        ((hm₂_cont.comp (continuous_id.prodMk continuous_const)).sub
          (hm₁_cont.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x ↦
        (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t)) volume (-A) A :=
      ((((partial_t_contDiff hw₂.2.2.1).continuous.comp (continuous_id.prodMk continuous_const)).sub
        ((partial_t_contDiff hw₁.2.2.1).continuous.comp
          (continuous_id.prodMk continuous_const))).mul
        ((hu₂_cont.comp (continuous_id.prodMk continuous_const)).sub
          (hu₁_cont.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun x ↦
        (flux₂ x t - flux₁ x t) * (deriv (fun z ↦ u₂ z t) x - deriv (fun z ↦ u₁ z t) x))
        volume (-A) A :=
      (((hflux₂_c1.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (hflux₁_c1.continuous.comp (continuous_id.prodMk continuous_const))).mul
        (((partial_x_contDiff hw₂.2.2.2.1).continuous.comp
          (continuous_id.prodMk continuous_const)).sub
          ((partial_x_contDiff hw₁.2.2.2.1).continuous.comp
            (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun x ↦ (flux₂ x t - flux₁ x t) * (ϖ₂ t - ϖ₁ t))
        volume (-A) A :=
      (((hflux₂_c1.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (hflux₁_c1.continuous.comp (continuous_id.prodMk continuous_const))).mul
        continuous_const).intervalIntegrable _ _
    have i5 : IntervalIntegrable (fun x ↦
        (deriv (fun s ↦ u₂ x s) t - deriv (fun s ↦ u₁ x s) t) * (m₂ x t - m₁ x t) +
          (deriv (fun s ↦ m₂ x s) t - deriv (fun s ↦ m₁ x s) t) * (u₂ x t - u₁ x t))
        volume (-A) A :=
      ((((partial_t_contDiff hw₂.2.2.2.1).continuous.comp
          (continuous_id.prodMk continuous_const)).sub
        ((partial_t_contDiff hw₁.2.2.2.1).continuous.comp
          (continuous_id.prodMk continuous_const))).mul
        ((hm₂_cont.comp (continuous_id.prodMk continuous_const)).sub
          (hm₁_cont.comp (continuous_id.prodMk continuous_const)))).add
        ((((partial_t_contDiff hw₂.2.2.1).continuous.comp
            (continuous_id.prodMk continuous_const)).sub
          ((partial_t_contDiff hw₁.2.2.1).continuous.comp
            (continuous_id.prodMk continuous_const))).mul
          ((hu₂_cont.comp (continuous_id.prodMk continuous_const)).sub
            (hu₁_cont.comp (continuous_id.prodMk continuous_const)))) |>.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add i2 i3, ← intervalIntegral.integral_add i1 (i2.add i3),
      ← intervalIntegral.integral_add (i1.add (i2.add i3)) i4,
      ← intervalIntegral.integral_sub ((i1.add (i2.add i3)).add i4) i5]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [flux₁, flux₂]
    rw [← hLeg.deriv_p_indep_x x 0, ← hLeg.deriv_p_indep_x x 0]; ring
  rw [hcomb_eq]
  refine intervalIntegral.integral_nonneg hT.le fun t ht ↦
    intervalIntegral.integral_nonneg (by linarith : -A ≤ A) fun x _ ↦ ?_
  exact add_nonneg
    (mul_nonneg (hw₁.2.2.2.2.2.2.2.1 t ht x) (hLeg.bregman_nonneg x _ _))
    (mul_nonneg (hw₂.2.2.2.2.2.2.2.1 t ht x) (hLeg.bregman_nonneg x _ _))

/-- Every classical smooth compactly supported solution `(m, u, ϖ)` of the continuous MFG system
is a continuous Minty weak solution (`IsContinuousWeakMFGSolution`). -/
theorem isContinuousWeakMFGSolution_of_classical {l₀ V Q mBar uBar : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ θ C_H T R : ℝ} {m u : ℝ → ℝ → ℝ} {ϖ : ℝ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H)
    (hV_c1 : ContDiff ℝ 1 V)
    (hQ_int : IntervalIntegrable Q volume 0 T)
    (hw : IsSmoothCompactTestTriple mBar uBar T R m u ϖ)
    (hhj : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, continuousHJResidual H u ϖ x t = 0)
    (hfp : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, continuousFPResidual H m u ϖ x t = 0)
    (hbal : ∀ t ∈ Set.Icc 0 T, continuousBalResidual H Q m u ϖ t = 0) :
    IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ := by
  have hT := hw.1
  have hR := hw.2.1
  have hm_B : ∀ t x, R < |x| → m x t = 0 := hw.2.2.2.2.2.2.2.2
  have hm_cont := hw.2.2.1.continuous
  let K_box : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc 0 T
  have hsupp_st : spacetimeDensityMeasure T m K_boxᶜ = 0 := by
    rw [spacetimeDensityMeasure_def,
      withDensity_apply _ (isClosed_Icc.prod isClosed_Icc).measurableSet.compl]
    have hme : AEMeasurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (m z.1 z.2))
        ((volume.restrict (Set.univ ×ˢ Set.Ioc 0 T)).restrict K_boxᶜ) :=
      (ENNReal.continuous_ofReal.comp hm_cont).measurable.aemeasurable
    rw [setLIntegral_eq_zero_iff' (isClosed_Icc.prod isClosed_Icc).measurableSet.compl hme]
    rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun z hzu hz ↦ ?_
    have hz_x : R < |z.1| := by
      simp only [Set.mem_compl_iff, Set.mem_prod, Set.Ioc_subset_Icc_self hzu.2,
        and_true, Set.mem_Icc, not_and_or, not_le] at hz
      rcases hz with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · exact hgt.trans_le (le_abs_self _)
    simp [hm_B z.2 z.1 hz_x]
  have hfin : IsFiniteMeasure (spacetimeDensityMeasure T m) := by
    refine ⟨?_⟩
    have hK_meas : MeasurableSet K_box := (isClosed_Icc.prod isClosed_Icc).measurableSet
    rw [← measure_inter_add_sdiff Set.univ hK_meas, Set.univ_inter]
    have hdiff0 : spacetimeDensityMeasure T m (Set.univ \ K_box) = 0 := by
      rw [show Set.univ \ K_box = K_boxᶜ by ext z; simp]; exact hsupp_st
    rw [hdiff0, add_zero, spacetimeDensityMeasure_def, withDensity_apply _ hK_meas]
    obtain ⟨M_m, hM_m⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := K_box) hm_cont.continuousOn
    have hvol_lt : volume.restrict (Set.univ ×ˢ Set.Ioc 0 T) K_box < ∞ := by
      rw [Measure.restrict_apply hK_meas]
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    calc ∫⁻ z in K_box, ENNReal.ofReal (m z.1 z.2)
          ∂volume.restrict (Set.univ ×ˢ Set.Ioc 0 T)
        ≤ ∫⁻ _ in K_box, ENNReal.ofReal M_m ∂volume.restrict (Set.univ ×ˢ Set.Ioc 0 T) :=
          setLIntegral_mono' hK_meas fun z hz ↦
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM_m z hz))
      _ = ENNReal.ofReal M_m * volume.restrict (Set.univ ×ˢ Set.Ioc 0 T) K_box := by
          rw [setLIntegral_const]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
  refine ⟨hT, hR, hfin, hsupp_st, hw.2.2.2.1.continuous.measurable, fun K _ ↦ ?_,
    hw.2.2.2.2.1.continuous.measurable, ?_, fun R_T mT uT ϖT hwT ↦ ?_⟩
  · obtain ⟨M_u, hM_u⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Set.Icc (-K) K ×ˢ Set.Icc 0 T) hw.2.2.2.1.continuous.continuousOn
    exact ⟨M_u, fun x hx t ht ↦ hM_u (x, t) ⟨hx, ht⟩⟩
  · obtain ⟨M_ϖ, hM_ϖ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
      hw.2.2.2.2.1.continuous.continuousOn
    exact ⟨M_ϖ, fun t ht ↦ hM_ϖ t ht⟩
  · have hmon := continuousMFG_monotone hLeg hH hV_c1 hQ_int hw hwT
    have hw_pair_zero :
        continuousWeakPairing H Q T (spacetimeDensityMeasure T mT) uT ϖT m u ϖ = 0 := by
      rw [continuousWeakPairing_def]
      have hc_hj := continuous_hjResidual hLeg hH hV_c1 hw.2.2.2.1 hw.2.2.2.2.1
      rw [integral_spacetimeDensityMeasure_eq hT hwT.2.1 hwT.2.2.1.continuous
        hwT.2.2.2.2.2.2.2.1 hwT.2.2.2.2.2.2.2.2 hc_hj]
      dsimp only
      have ht1 : (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u ϖ x t * m x t) = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u ϖ x t * m x t =
            ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have h0 : ∀ x : ℝ, continuousHJResidual H u ϖ x t * m x t = 0 := fun x ↦ by
            rw [hhj t (Set.uIcc_of_le hT.le ▸ ht) x, zero_mul]
          simp_rw [h0, integral_zero]
        rw [hcongr, intervalIntegral.integral_zero]
      have ht2 : (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u ϖ x t * mT x t) = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u ϖ x t * mT x t =
            ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have h0 : ∀ x : ℝ, continuousHJResidual H u ϖ x t * mT x t = 0 := fun x ↦ by
            rw [hhj t (Set.uIcc_of_le hT.le ▸ ht) x, zero_mul]
          simp_rw [h0, integral_zero]
        rw [hcongr, intervalIntegral.integral_zero]
      have ht3 : (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t *
          (u x t - uT x t)) = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t *
              (u x t - uT x t) =
            ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have h0 : ∀ x : ℝ, continuousFPResidual H m u ϖ x t * (u x t - uT x t) = 0 := fun x ↦ by
            rw [hfp t (Set.uIcc_of_le hT.le ▸ ht) x, zero_mul]
          simp_rw [h0, integral_zero]
        rw [hcongr, intervalIntegral.integral_zero]
      have ht4 : (∫ t in (0 : ℝ)..T, continuousBalResidual H Q m u ϖ t * (ϖ t - ϖT t)) = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..T, continuousBalResidual H Q m u ϖ t * (ϖ t - ϖT t) =
            ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [hbal t (Set.uIcc_of_le hT.le ▸ ht), zero_mul]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [ht1, ht2, ht3, ht4]; ring
    linarith

end Papers.arxiv_2403_02785
