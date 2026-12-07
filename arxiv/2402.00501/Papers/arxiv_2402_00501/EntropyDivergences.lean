module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v2), https://arxiv.org/abs/2402.00501v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2402_00501.Theorem1Corollaries

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Entropy-Based $f$-Divergence Examples (Kullback–Leibler and Reverse KL)

This module formalizes Subsections III-D1–III-D2 of `arXiv:2402.00501v2`, deriving the closed-form
optimal Radon–Nikodym derivatives, canonical `InformationTheory.fDiv`/`klDiv` bridges, unique
minimizer theorems (real Bochner, unconditional `EReal` `fDiv`, and automatic nonnegative-risk
`EReal` and Lebesgue-integral `ermFDRObjectiveLIntegral` forms requiring only `0 < lam`,
`Measurable L`, and `∀ᵐ θ ∂Q, 0 ≤ L θ`), and continuous non-Dirac joint non-vacuity witnesses,
under standard Lean axioms. Section III-D3 (Jeffrey's divergence and the Eq. (14b) counterexample
and repair) lives in `Papers.arxiv_2402_00501.JeffreysDivergence`.

## Main declarations

- **Kullback–Leibler divergence** (Section III-D1): `klGen`, `klGenDeriv`, `klGenDerivInv`,
  `strictConvexOn_klGen_Ici`, `strictConvexOn_klGen_Ioi`, `hasDerivAt_klGen`, `deriv_klGen`,
  `ermFDROptimalDensity_klGenDerivInv`, `klPartitionFun`, `klOptimalBeta`, `klPartitionFun_pos`,
  `ermFDROptimalDensity_klOptimalBeta`, `integral_ermFDROptimalDensity_klOptimalBeta`,
  `ofReal_fDivergence_klGen_eq_klDiv`, `fDivergence_klGen_eq_toReal_klDiv`,
  `ermFDROptimalMeasure_kl_isUniqueMinimizer`, `ermFDROptimalMeasure_kl_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_klOptimalBeta_isUniqueMinimizer`,
  `ermFDROptimalMeasure_klOptimalBeta_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_klOptimalBeta_isUniqueMinimizer_of_nonneg`,
  `ermFDROptimalMeasure_klOptimalBeta_fDiv_isUniqueMinimizer_of_nonneg`,
  `ermFDROptimalMeasure_klOptimalBeta_lintegral_isUniqueMinimizer_of_nonneg`,
  `ermFDROptimalMeasure_kl_nonvacuity_continuous`.
- **Reverse relative entropy divergence** (Section III-D2): `revKlGen`, `revKlGenDeriv`,
  `revKlGenDerivInv`, `strictConvexOn_revKlGen_Ioi`, `hasDerivAt_revKlGen`, `deriv_revKlGen`,
  `ermFDROptimalDensity_revKlGenDerivInv`, `ermFDROptimalDensity_revKlGenDerivInv_pos_iff`,
  `fDivAtZero_revKlGen_eq_top`, `ofReal_fDivergence_revKlGen_eq_fDiv`,
  `fDivergence_revKlGen_eq_toReal_klDiv_symm`, `ofReal_fDivergence_revKlGen_eq_klDiv_symm`,
  `integrable_risk_revKl_optimalMeasure`,
  `ermFDROptimalMeasure_revKl_isUniqueMinimizer`,
  `ermFDROptimalMeasure_revKl_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_revKl_lintegral_isUniqueMinimizer`,
  `ermFDROptimalMeasure_revKl_lintegral_isUniqueMinimizer_of_integrable_risk`,
  `ermFDROptimalMeasure_revKl_nonvacuity_continuous`.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section III-D:
- Section III-D1 (`\label{SubSubKL}`, Eqs. (12a)–(12c) `\label{ExampleKL_f}`): `klGen`,
  `klGenDeriv`, `klGenDerivInv`, `hasDerivAt_klGen`,
  `ermFDROptimalDensity_klGenDerivInv`, `klPartitionFun`, `klOptimalBeta`,
  `ermFDROptimalDensity_klOptimalBeta`, `ofReal_fDivergence_klGen_eq_klDiv`,
  `fDivergence_klGen_eq_toReal_klDiv`, `ermFDROptimalMeasure_kl_isUniqueMinimizer`,
  `ermFDROptimalMeasure_kl_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_klOptimalBeta_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_klOptimalBeta_fDiv_isUniqueMinimizer_of_nonneg`,
  `ermFDROptimalMeasure_klOptimalBeta_lintegral_isUniqueMinimizer_of_nonneg`.
- Section III-D2 (`\label{SubSubReverse}`, Eqs. (13a)–(13b) `\label{ExampleRKL_f}`): `revKlGen`,
  `revKlGenDeriv`,
  `revKlGenDerivInv`, `hasDerivAt_revKlGen`, `ermFDROptimalDensity_revKlGenDerivInv`,
  `fDivergence_revKlGen_eq_toReal_klDiv_symm`, `ofReal_fDivergence_revKlGen_eq_klDiv_symm`,
  `integrable_risk_revKl_optimalMeasure`,
  `ermFDROptimalMeasure_revKl_isUniqueMinimizer`,
  `ermFDROptimalMeasure_revKl_fDiv_isUniqueMinimizer`,
  `ermFDROptimalMeasure_revKl_lintegral_isUniqueMinimizer`,
  `ermFDROptimalMeasure_revKl_lintegral_isUniqueMinimizer_of_integrable_risk`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

variable {M : Type*} [MeasurableSpace M]

private lemma ne_volume_restrict_Icc_of_strictAnti {a b : ℝ} (hab : a < b)
    {P : Measure ℝ} {r : ℝ → ℝ} (hr_anti : StrictAntiOn r (Set.Icc a b))
    (hrn : (fun θ ↦ (P.rnDeriv (volume.restrict (Set.Icc a b)) θ).toReal)
      =ᵐ[volume.restrict (Set.Icc a b)] r) :
    P ≠ volume.restrict (Set.Icc a b) := by
  intro heq
  set Q : Measure ℝ := volume.restrict (Set.Icc a b)
  have hrn_self : (fun θ ↦ (Q.rnDeriv Q θ).toReal) =ᵐ[Q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Q.rnDeriv_self] with θ hθ; simp [hθ]
  have hae_one : r =ᵐ[Q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hrn, hrn_self] with θ h1 h2; rw [← h1, heq, h2]
  have hex : ∀ c d : ℝ, c < d → Set.Icc c d ⊆ Set.Icc a b →
      ∃ θ ∈ Set.Icc c d, r θ = 1 := fun c d hcd hsub ↦ by
    have hne : volume.restrict (Set.Icc c d) ≠ 0 := fun h0 ↦ by
      have h1 : (volume.restrict (Set.Icc c d)) Set.univ = 0 := by rw [h0]; rfl
      rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1; linarith
    have : NeBot (ae (volume.restrict (Set.Icc c d))) :=
      Filter.NeBot.mk fun hbot ↦ hne (ae_eq_bot.mp hbot)
    obtain ⟨θ, h1, h2⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset hsub hae_one).and
        (ae_restrict_mem measurableSet_Icc)).exists
    exact ⟨θ, h2, h1⟩
  obtain ⟨θ₁, hθ₁, h1⟩ :=
    hex a ((2 * a + b) / 3) (by linarith) (Set.Icc_subset_Icc_right (by linarith))
  obtain ⟨θ₂, hθ₂, h2⟩ :=
    hex ((a + 2 * b) / 3) b (by linarith) (Set.Icc_subset_Icc_left (by linarith))
  have hlt_r := hr_anti ⟨hθ₁.1, hθ₁.2.trans (by linarith)⟩
    ⟨(by linarith : a ≤ (a + 2 * b) / 3).trans hθ₂.1, hθ₂.2⟩
    (lt_of_le_of_lt hθ₁.2 (lt_of_lt_of_le (by linarith) hθ₂.1))
  linarith

/-! ### Section III-D1: Kullback–Leibler Divergence -/

/-- Generator $f(x) = x \log x$ of the Kullback–Leibler divergence. -/
noncomputable def klGen (x : ℝ) : ℝ :=
  x * Real.log x

/-- Definitional formula for `klGen`. -/
theorem klGen_def : klGen = fun x : ℝ ↦ x * Real.log x := by rfl

/-- Evaluation of `klGen` at $x$. -/
@[simp, grind =]
theorem klGen_apply (x : ℝ) : klGen x = x * Real.log x := by rfl

/-- First derivative $\dot{f}(x) = 1 + \log x$ of the Kullback–Leibler generator on $(0, \infty)$.
-/
noncomputable def klGenDeriv (x : ℝ) : ℝ :=
  1 + Real.log x

/-- Definitional formula for `klGenDeriv`. -/
theorem klGenDeriv_def : klGenDeriv = fun x : ℝ ↦ 1 + Real.log x := by rfl

/-- Evaluation of `klGenDeriv` at $x$. -/
@[simp, grind =]
theorem klGenDeriv_apply (x : ℝ) : klGenDeriv x = 1 + Real.log x := by rfl

/-- Inverse derivative $\dot{f}^{-1}(u) = \exp(u - 1)$ of the Kullback–Leibler generator. -/
noncomputable def klGenDerivInv (u : ℝ) : ℝ :=
  Real.exp (u - 1)

/-- Definitional formula for `klGenDerivInv`. -/
theorem klGenDerivInv_def : klGenDerivInv = fun u : ℝ ↦ Real.exp (u - 1) := by rfl

/-- Evaluation of `klGenDerivInv` at $u$. -/
@[simp, grind =]
theorem klGenDerivInv_apply (u : ℝ) : klGenDerivInv u = Real.exp (u - 1) := by rfl

/-- At $x = 0$, the Kullback–Leibler generator evaluates to $0$. -/
theorem klGen_zero : klGen 0 = 0 := by
  simp [klGen]

/-- Normalization of the Kullback–Leibler generator at $x = 1$: $f(1) = 0$. -/
theorem klGen_one : klGen 1 = 0 := by
  simp [klGen]

/-- Right-continuity of `klGen` at $0$. -/
theorem tendsto_klGen_nhdsWithin_zero : Tendsto klGen (𝓝[>] 0) (𝓝 (klGen 0)) := by
  rw [klGen_def]
  exact (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- For every $x > 0$, `klGen` has derivative `klGenDeriv x = 1 + log x` at $x$. -/
theorem hasDerivAt_klGen {x : ℝ} (hx : 0 < x) : HasDerivAt klGen (klGenDeriv x) x := by
  rw [klGen_def, klGenDeriv_apply, add_comm]
  exact Real.hasDerivAt_mul_log hx.ne'

/-- Derivative formula $\dot{f}(x) = 1 + \log x$ for the Kullback–Leibler generator on
$(0, \infty)$. -/
theorem deriv_klGen {x : ℝ} (hx : 0 < x) : deriv klGen x = klGenDeriv x :=
  (hasDerivAt_klGen hx).deriv

/-- The Kullback–Leibler generator $f(x) = x \log x$ is strictly convex on $[0, \infty)$. -/
theorem strictConvexOn_klGen_Ici : StrictConvexOn ℝ (Set.Ici 0) klGen := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) ?_ ?_
  · rw [klGen_def]
    exact Real.continuous_mul_log.continuousOn
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [deriv_klGen hx, deriv_klGen hy, klGenDeriv_apply, klGenDeriv_apply]
    linarith [Real.log_lt_log hx hxy]

/-- The Kullback–Leibler generator $f(x) = x \log x$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_klGen_Ioi : StrictConvexOn ℝ (Set.Ioi 0) klGen :=
  strictConvexOn_klGen_Ici.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- The inverse derivative $\dot{f}^{-1}(u) = \exp(u - 1)$ of the Kullback–Leibler generator is
strictly increasing on $\mathbb{R}$. -/
theorem strictMono_klGenDerivInv : StrictMono klGenDerivInv :=
  fun _ _ h ↦ Real.exp_lt_exp.mpr (sub_lt_sub_right h 1)

/-- The inverse derivative $\dot{f}^{-1}(u) = \exp(u - 1)$ is strictly positive for all
$u \in \mathbb{R}$. -/
theorem klGenDerivInv_pos (u : ℝ) : 0 < klGenDerivInv u :=
  Real.exp_pos (u - 1)

/-- Right-inverse identity $\dot{f}(\dot{f}^{-1}(u)) = u$ for the Kullback–Leibler generator. -/
theorem klGenDeriv_klGenDerivInv (u : ℝ) : klGenDeriv (klGenDerivInv u) = u := by
  simp [klGenDeriv, klGenDerivInv]

/-- Left-inverse identity $\dot{f}^{-1}(\dot{f}(x)) = x$ for $x > 0$. -/
theorem klGenDerivInv_klGenDeriv {x : ℝ} (hx : 0 < x) : klGenDerivInv (klGenDeriv x) = x := by
  simp [klGenDerivInv, klGenDeriv, Real.exp_log hx]

omit [MeasurableSpace M] in
/-- Closed-form optimal Radon–Nikodym density for Kullback–Leibler ERM-$f$DR regularization in terms
of the multiplier $\beta$:
$\dot{f}^{-1}(-(\beta + L(\theta))/\lambda) = \exp(-(\beta + \lambda + L(\theta))/\lambda)$ for
$\lambda > 0$. -/
theorem ermFDROptimalDensity_klGenDerivInv (L : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (beta : ℝ) (θ : M) :
    ermFDROptimalDensity L klGenDerivInv lam beta θ =
      Real.exp (-(beta + lam + L θ) / lam) := by
  rw [ermFDROptimalDensity_apply, klGenDerivInv_apply]
  congr 1
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]
  ring

/-- Gibbs partition function $\int \exp(-\frac{1}{\lambda} L(\nu))\,\mathrm{d}Q(\nu)$ for
Kullback–Leibler ERM-$f$DR regularization. -/
noncomputable def klPartitionFun (Q : Measure M) (L : M → ℝ) (lam : ℝ) : ℝ :=
  ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q

/-- Definitional formula for `klPartitionFun`. -/
theorem klPartitionFun_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    klPartitionFun Q L lam = ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q := by rfl

/-- Evaluation of `klPartitionFun`. -/
@[simp, grind =]
theorem klPartitionFun_apply (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    klPartitionFun Q L lam = ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q := by rfl

/-- Closed-form normalizing multiplier
$\beta = -\lambda + \lambda \log \int \exp(-\frac{1}{\lambda} L(\nu))\,\mathrm{d}Q(\nu)$ for
Kullback–Leibler ERM-$f$DR regularization. -/
noncomputable def klOptimalBeta (Q : Measure M) (L : M → ℝ) (lam : ℝ) : ℝ :=
  -lam + lam * Real.log (klPartitionFun Q L lam)

/-- Definitional formula for `klOptimalBeta`. -/
theorem klOptimalBeta_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    klOptimalBeta Q L lam = -lam + lam * Real.log (klPartitionFun Q L lam) := by rfl

/-- Evaluation of `klOptimalBeta`. -/
@[simp, grind =]
theorem klOptimalBeta_apply (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    klOptimalBeta Q L lam = -lam + lam * Real.log (klPartitionFun Q L lam) := by rfl

/-- For any probability measure $Q$ and any $Q$-integrable Gibbs weight
$\nu \mapsto \exp(-\frac{1}{\lambda} L(\nu))$, the partition function `klPartitionFun Q L lam` is
strictly positive. -/
theorem klPartitionFun_pos {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ}
    (hint : Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q) :
    0 < klPartitionFun Q L lam := by
  rw [klPartitionFun_apply]
  have hnonneg : 0 ≤ᵐ[Q] fun ν ↦ Real.exp (-(1 / lam) * L ν) :=
    Filter.Eventually.of_forall fun ν ↦ (Real.exp_pos _).le
  have hle : 0 ≤ ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q := integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hae_zero : (fun ν ↦ Real.exp (-(1 / lam) * L ν)) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp heq.symm
  have hfalse : ∀ᵐ ν ∂Q, False := hae_zero.mono fun ν h0 ↦ (Real.exp_pos _).ne' h0
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  exact IsProbabilityMeasure.ne_zero Q hfalse

/-- Explicit normalized Gibbs-density representation for Kullback–Leibler ERM-$f$DR regularization:
at $\beta = \mathrm{klOptimalBeta}(Q, L, \lambda)$, the optimal Radon–Nikodym density equals
$\frac{\exp(-\frac{1}{\lambda} L(\theta))}{\int \exp(-\frac{1}{\lambda} L(\nu))\,\mathrm{d}Q(\nu)}$.
-/
theorem ermFDROptimalDensity_klOptimalBeta {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q) (θ : M) :
    ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) θ =
      Real.exp (-(1 / lam) * L θ) / ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q := by
  have hZ : 0 < klPartitionFun Q L lam := klPartitionFun_pos hint
  rw [ermFDROptimalDensity_klGenDerivInv L hlam, klOptimalBeta_apply, ← klPartitionFun_apply]
  have harg : -((-lam + lam * Real.log (klPartitionFun Q L lam)) + lam + L θ) / lam =
      -(1 / lam) * L θ - Real.log (klPartitionFun Q L lam) := by
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
    ring
  rw [harg, Real.exp_sub, Real.exp_log hZ]

/-- At $\beta = \mathrm{klOptimalBeta}(Q, L, \lambda)$, the optimal Kullback–Leibler Radon–Nikodym
density integrates to $1$ with respect to $Q$. -/
theorem integral_ermFDROptimalDensity_klOptimalBeta {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q) :
    ∫ θ, ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) θ ∂Q = 1 := by
  have hZ : 0 < klPartitionFun Q L lam := klPartitionFun_pos hint
  have hcongr : (fun θ ↦ ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) θ) =
      fun θ ↦ Real.exp (-(1 / lam) * L θ) / klPartitionFun Q L lam := by
    ext θ
    exact ermFDROptimalDensity_klOptimalBeta hlam hint θ
  rw [hcongr, integral_div]
  exact div_self hZ.ne'

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence klGen P Q` and `InformationTheory.klDiv P Q`
assuming only $P \ll Q$ and $Q$-integrability of `klGen ∘ rnDeriv`. -/
theorem ofReal_fDivergence_klGen_eq_klDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun θ ↦ klGen (P.rnDeriv Q θ).toReal) Q) :
    ENNReal.ofReal (fDivergence klGen P Q) = InformationTheory.klDiv P Q := by
  rw [ofReal_fDivergence_eq_fDiv_of_tendsto_zero hPQ strictConvexOn_klGen_Ioi.convexOn klGen_one
    tendsto_klGen_nhdsWithin_zero hint, klGen_def, InformationTheory.fDiv_mul_log]

/-- Exact bridge between `fDivergence klGen P Q` and `(InformationTheory.klDiv P Q).toReal`
assuming only $P \ll Q$ and $Q$-integrability of `klGen ∘ rnDeriv`. -/
theorem fDivergence_klGen_eq_toReal_klDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hint : Integrable (fun θ ↦ klGen (P.rnDeriv Q θ).toReal) Q) :
    fDivergence klGen P Q = (InformationTheory.klDiv P Q).toReal := by
  rw [fDivergence_eq_toReal_fDiv_of_tendsto_zero hPQ strictConvexOn_klGen_Ioi.convexOn klGen_one
    tendsto_klGen_nhdsWithin_zero hint, klGen_def, InformationTheory.fDiv_mul_log]

private lemma kl_density_meas_pos_deriv {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (hL_meas : Measurable L) :
    Measurable (ermFDROptimalDensity L klGenDerivInv lam beta) ∧
      (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L klGenDerivInv lam beta θ) ∧
      (∀ᵐ θ ∂Q,
        klGenDeriv (ermFDROptimalDensity L klGenDerivInv lam beta θ) = -(beta + L θ) / lam) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ermFDROptimalDensity_def, klGenDerivInv_def]
    fun_prop
  · exact Filter.Eventually.of_forall fun _ ↦ by
      rw [ermFDROptimalDensity_apply]; exact klGenDerivInv_pos _
  · exact Filter.Eventually.of_forall fun _ ↦ by
      rw [ermFDROptimalDensity_apply]; exact klGenDeriv_klGenDerivInv _

/-- **Unique global minimizer for Kullback–Leibler ERM-$f$DR regularization**: for any normalizing
multiplier $\beta \in \mathbb{R}$, the Gibbs measure
$P_{Q, \boldsymbol{z}}^{(\mathrm{KL}, \lambda)}$ with Radon–Nikodym derivative
$\exp(-(\beta + \lambda + L(\theta))/\lambda)$ is the unique minimizer of the KL-regularized
empirical risk objective over $\triangle_Q(\mathcal{M})$. -/
theorem ermFDROptimalMeasure_kl_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hr_int : Integrable (ermFDROptimalDensity L klGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L klGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L klGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ klGen ((ermFDROptimalMeasure Q L klGenDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L klGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L klGenDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (-(beta + lam + L θ) / lam)) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable L P → Integrable (fun θ ↦ klGen (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L klGen Q lam (ermFDROptimalMeasure Q L klGenDerivInv lam beta) ≤
          ermFDRObjective L klGen Q lam P ∧
        (ermFDRObjective L klGen Q lam P =
          ermFDRObjective L klGen Q lam (ermFDROptimalMeasure Q L klGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L klGenDerivInv lam beta)) := by
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := kl_density_meas_pos_deriv (Q := Q) (lam := lam)
    (beta := beta) hL_meas
  obtain ⟨hmem, hrn, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer hlam strictConvexOn_klGen_Ici
    (fun _ hx ↦ hasDerivAt_klGen hx) hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  refine ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦
    ermFDROptimalDensity_klGenDerivInv L hlam beta θ), hmin⟩

private lemma kl_fDiv_min_of_integral_eq_one {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hr_int : Integrable (ermFDROptimalDensity L klGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L klGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L klGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ klGen ((ermFDROptimalMeasure Q L klGenDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L klGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L klGenDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L klGenDerivInv lam beta) ∧
      ermFDRObjectiveFDiv L klGen Q lam (ermFDROptimalMeasure Q L klGenDerivInv lam beta) =
        (ermFDRObjective L klGen Q lam
          (ermFDROptimalMeasure Q L klGenDerivInv lam beta) : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L klGen Q lam (ermFDROptimalMeasure Q L klGenDerivInv lam beta) ≤
          ermFDRObjectiveFDiv L klGen Q lam P ∧
        (ermFDRObjectiveFDiv L klGen Q lam P =
          ermFDRObjectiveFDiv L klGen Q lam (ermFDROptimalMeasure Q L klGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L klGenDerivInv lam beta)) := by
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := kl_density_meas_pos_deriv (Q := Q) (lam := lam)
    (beta := beta) hL_meas
  obtain ⟨hmem, hobj_eq, hmin⟩ := ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam
    strictConvexOn_klGen_Ici klGen_one tendsto_klGen_nhdsWithin_zero
    (fun _ hx ↦ hasDerivAt_klGen hx) hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  exact ⟨hmem, toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le),
    hobj_eq, hmin⟩

/-- **Unconditional `EReal` unique minimizer for Kullback–Leibler ERM-$f$DR regularization**:
$P_{Q, \boldsymbol{z}}^{(\mathrm{KL}, \lambda)}$ uniquely minimizes `ermFDRObjectiveFDiv` over
**all** $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`, without assuming
$Q$-integrability of `klGen ∘ rnDeriv` for competing $P$. -/
theorem ermFDROptimalMeasure_kl_fDiv_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hr_int : Integrable (ermFDROptimalDensity L klGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L klGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L klGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ klGen ((ermFDROptimalMeasure Q L klGenDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    let Pstar := ermFDROptimalMeasure Q L klGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (-(beta + lam + L θ) / lam)) ∧
      ermFDRObjectiveFDiv L klGen Q lam Pstar = (ermFDRObjective L klGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L klGen Q lam Pstar ≤ ermFDRObjectiveFDiv L klGen Q lam P ∧
        (ermFDRObjectiveFDiv L klGen Q lam P = ermFDRObjectiveFDiv L klGen Q lam Pstar ↔
          P = Pstar)) := by
  obtain ⟨hmem, hrn, hobj_eq, hmin⟩ :=
    kl_fDiv_min_of_integral_eq_one hlam hL_meas hr_int hr_norm hLPstar hfPstar
  exact ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦
    ermFDROptimalDensity_klGenDerivInv L hlam beta θ), hobj_eq, hmin⟩

/-- **Unique global minimizer for Kullback–Leibler ERM-$f$DR regularization with explicit partition
function**: at $\beta = \mathrm{klOptimalBeta}(Q, L, \lambda)$, the Gibbs measure with density
$\frac{\exp(-\frac{1}{\lambda} L(\theta))}{\int \exp(-\frac{1}{\lambda} L(\nu))\,\mathrm{d}Q(\nu)}$
is the unique minimizer of the KL-regularized empirical risk objective over
$\triangle_Q(\mathcal{M})$. -/
theorem ermFDROptimalMeasure_klOptimalBeta_isUniqueMinimizer
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hgibbs_int : Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q)
    (hLPstar : Integrable L
      (ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)))
    (hfPstar : Integrable
      (fun θ ↦ klGen ((ermFDROptimalMeasure Q L klGenDerivInv lam
        (klOptimalBeta Q L lam)).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam) ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L klGenDerivInv lam
          (klOptimalBeta Q L lam)).rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (-(1 / lam) * L θ) / ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable L P → Integrable (fun θ ↦ klGen (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L klGen Q lam
          (ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)) ≤
          ermFDRObjective L klGen Q lam P ∧
        (ermFDRObjective L klGen Q lam P =
          ermFDRObjective L klGen Q lam
            (ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)) ↔
          P = ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam))) := by
  have hr_norm := integral_ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int
  have hr_int : Integrable (ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam)) Q :=
    integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  obtain ⟨hmem, hrn, hmin⟩ := ermFDROptimalMeasure_kl_isUniqueMinimizer hlam hL_meas hr_int hr_norm
    hLPstar hfPstar
  refine ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦ ?_), hmin⟩
  dsimp; rw [← ermFDROptimalDensity_klGenDerivInv L hlam (klOptimalBeta Q L lam) θ,
    ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int θ]

/-- **Unconditional `EReal` unique minimizer for KL regularization with explicit partition
function**: over all $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`. -/
theorem ermFDROptimalMeasure_klOptimalBeta_fDiv_isUniqueMinimizer
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hgibbs_int : Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q)
    (hLPstar : Integrable L
      (ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)))
    (hfPstar : Integrable
      (fun θ ↦ klGen ((ermFDROptimalMeasure Q L klGenDerivInv lam
        (klOptimalBeta Q L lam)).rnDeriv Q θ).toReal) Q) :
    let Pstar := ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (-(1 / lam) * L θ) / ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q) ∧
      ermFDRObjectiveFDiv L klGen Q lam Pstar =
        (ermFDRObjective L klGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L klGen Q lam Pstar ≤ ermFDRObjectiveFDiv L klGen Q lam P ∧
        (ermFDRObjectiveFDiv L klGen Q lam P =
          ermFDRObjectiveFDiv L klGen Q lam Pstar ↔ P = Pstar)) := by
  have hr_norm := integral_ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  obtain ⟨hmem, hrn, hobj_eq, hmin⟩ :=
    kl_fDiv_min_of_integral_eq_one hlam hL_meas hr_int hr_norm hLPstar hfPstar
  exact ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦
    ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int θ), hobj_eq, hmin⟩

private lemma klOptimalBeta_auto_integrability {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) :
    let beta := klOptimalBeta Q L lam
    let Pstar := ermFDROptimalMeasure Q L klGenDerivInv lam beta
    Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q ∧
      Measurable (ermFDROptimalDensity L klGenDerivInv lam beta) ∧
      Integrable (ermFDROptimalDensity L klGenDerivInv lam beta) Q ∧
      (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L klGenDerivInv lam beta θ) ∧
      ∫ θ, ermFDROptimalDensity L klGenDerivInv lam beta θ ∂Q = 1 ∧
      (∀ᵐ θ ∂Q, klGenDeriv (ermFDROptimalDensity L klGenDerivInv lam beta θ) =
        -(beta + L θ) / lam) ∧
      Integrable L Pstar ∧
      Integrable (fun θ ↦ klGen (Pstar.rnDeriv Q θ).toReal) Q := by
  intro beta Pstar
  have hgibbs_int : Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hL_nonneg] with ν hν
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr hlam.le)) hν
  have hZ_pos : 0 < klPartitionFun Q L lam := klPartitionFun_pos hgibbs_int
  have hr_eq : ermFDROptimalDensity L klGenDerivInv lam beta =
      fun θ ↦ Real.exp (-(1 / lam) * L θ) / klPartitionFun Q L lam :=
    funext fun θ ↦ ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int θ
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ :=
    kl_density_meas_pos_deriv (Q := Q) (lam := lam) (beta := beta) hL_meas
  have hr_norm := integral_ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  have hPstar_prob : IsProbabilityMeasure Pstar :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int (hr_pos.mono fun _ h ↦ h.le) hr_norm
  have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le)
  have hyexp : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-y) ≤ 1 := fun y _ ↦ by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos y)]
    linarith [Real.add_one_le_exp y]
  have hLPstar : Integrable L Pstar := by
    have hLr_int :
        Integrable (fun θ ↦ ermFDROptimalDensity L klGenDerivInv lam beta θ * L θ) Q := by
      refine (integrable_const (lam / klPartitionFun Q L lam)).mono'
        (hr_meas.mul hL_meas).aestronglyMeasurable ?_
      filter_upwards [hL_nonneg] with θ hL0
      have hy : 0 ≤ (1 / lam) * L θ := mul_nonneg (one_div_nonneg.mpr hlam.le) hL0
      rw [Real.norm_of_nonneg (by rw [hr_eq]; positivity), hr_eq,
        show Real.exp (-(1 / lam) * L θ) / klPartitionFun Q L lam * L θ =
          (lam / klPartitionFun Q L lam) * ((1 / lam) * L θ * Real.exp (-((1 / lam) * L θ))) by
            field_simp [hlam.ne', hZ_pos.ne']]
      simpa using mul_le_mul_of_nonneg_left (hyexp _ hy) (div_nonneg hlam.le hZ_pos.le)
    exact (integrable_rnDeriv_smul_iff
      (ermFDROptimalMeasure_absolutelyContinuous Q L klGenDerivInv lam beta)).mp
      (hLr_int.congr (hrn.mono fun θ hθ ↦ by dsimp only [Pstar] at hθ ⊢; rw [smul_eq_mul, hθ]))
  have hfPstar : Integrable (fun θ ↦ klGen (Pstar.rnDeriv Q θ).toReal) Q := by
    have hf_meas : Measurable (fun θ ↦ klGen (ermFDROptimalDensity L klGenDerivInv lam beta θ)) :=
      by rw [klGen_def]; exact Real.continuous_mul_log.measurable.comp hr_meas
    refine ((integrable_const ((1 + |Real.log (klPartitionFun Q L lam)|) /
        klPartitionFun Q L lam)).mono' hf_meas.aestronglyMeasurable ?_).congr
      (hrn.mono fun θ hθ ↦ by dsimp only [Pstar] at hθ ⊢; rw [hθ])
    filter_upwards [hL_nonneg] with θ hL0
    set y : ℝ := (1 / lam) * L θ
    have hy : 0 ≤ y := mul_nonneg (one_div_nonneg.mpr hlam.le) hL0
    have hr_val : ermFDROptimalDensity L klGenDerivInv lam beta θ =
        Real.exp (-y) / klPartitionFun Q L lam := by
      rw [hr_eq]
      dsimp only
      rw [show -(1 / lam) * L θ = -y by dsimp [y]; ring]
    rw [Real.norm_eq_abs, klGen_apply, hr_val,
      Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp,
      show Real.exp (-y) / klPartitionFun Q L lam * (-y - Real.log (klPartitionFun Q L lam)) =
        (-(y * Real.exp (-y)) - Real.exp (-y) * Real.log (klPartitionFun Q L lam)) /
          klPartitionFun Q L lam by ring, abs_div, abs_of_pos hZ_pos]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    calc |-(y * Real.exp (-y)) - Real.exp (-y) * Real.log (klPartitionFun Q L lam)|
        ≤ |-(y * Real.exp (-y))| + |Real.exp (-y) * Real.log (klPartitionFun Q L lam)| :=
          abs_sub _ _
      _ = y * Real.exp (-y) + Real.exp (-y) * |Real.log (klPartitionFun Q L lam)| := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg hy (Real.exp_pos _).le),
            abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 + |Real.log (klPartitionFun Q L lam)| := by
          nlinarith [hyexp y hy, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy),
            abs_nonneg (Real.log (klPartitionFun Q L lam))]
  exact ⟨hgibbs_int, hr_meas, hr_int, hr_pos, hr_norm, hfDeriv_eq, hLPstar, hfPstar⟩

/-- **Nonnegative-risk unique global minimizer for KL ERM-$f$DR regularization**: assuming only
$\lambda > 0$, `Measurable L`, and `∀ᵐ θ ∂Q, 0 ≤ L θ`, the partition-function integrability,
$P^\star$-integrability of $L$, and $Q$-integrability of `klGen ∘ rnDeriv` hold automatically. -/
theorem ermFDROptimalMeasure_klOptimalBeta_isUniqueMinimizer_of_nonneg
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) :
    ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam) ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L klGenDerivInv lam
          (klOptimalBeta Q L lam)).rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (-(1 / lam) * L θ) / ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable L P → Integrable (fun θ ↦ klGen (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L klGen Q lam
          (ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)) ≤
          ermFDRObjective L klGen Q lam P ∧
        (ermFDRObjective L klGen Q lam P =
          ermFDRObjective L klGen Q lam
            (ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)) ↔
          P = ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam))) := by
  obtain ⟨hgibbs_int, _, _, _, _, _, hLPstar, hfPstar⟩ :=
    klOptimalBeta_auto_integrability hlam hL_meas hL_nonneg
  exact ermFDROptimalMeasure_klOptimalBeta_isUniqueMinimizer hlam hL_meas hgibbs_int hLPstar hfPstar

/-- **Nonnegative-risk unconditional `EReal` unique minimizer for KL ERM-$f$DR regularization**:
assuming only $\lambda > 0$, `Measurable L`, and `∀ᵐ θ ∂Q, 0 ≤ L θ`, the Gibbs measure
$P^\star$ uniquely minimizes `ermFDRObjectiveFDiv` over all $P \in \triangle_Q(\mathcal{M})$ with
`Integrable L P`. -/
theorem ermFDROptimalMeasure_klOptimalBeta_fDiv_isUniqueMinimizer_of_nonneg
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) :
    let Pstar := ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (-(1 / lam) * L θ) / ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q) ∧
      ermFDRObjectiveFDiv L klGen Q lam Pstar = (ermFDRObjective L klGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L klGen Q lam Pstar ≤ ermFDRObjectiveFDiv L klGen Q lam P ∧
        (ermFDRObjectiveFDiv L klGen Q lam P = ermFDRObjectiveFDiv L klGen Q lam Pstar ↔
          P = Pstar)) := by
  obtain ⟨hgibbs_int, _, _, _, _, _, hLPstar, hfPstar⟩ :=
    klOptimalBeta_auto_integrability hlam hL_meas hL_nonneg
  exact ermFDROptimalMeasure_klOptimalBeta_fDiv_isUniqueMinimizer hlam hL_meas hgibbs_int hLPstar
    hfPstar

/-- **Nonnegative-risk unconditional Lebesgue-integral unique minimizer for KL regularization**:
assuming only $\lambda > 0$, `Measurable L`, and `∀ᵐ θ ∂Q, 0 ≤ L θ`, the Gibbs measure
$P^\star$ uniquely minimizes `ermFDRObjectiveLIntegral` over **all**
$P \in \triangle_Q(\mathcal{M})$ with zero `Integrable L P` assumption. -/
theorem ermFDROptimalMeasure_klOptimalBeta_lintegral_isUniqueMinimizer_of_nonneg
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) :
    let Pstar := ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (-(1 / lam) * L θ) / ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q) ∧
      ermFDRObjectiveLIntegral L klGen Q lam Pstar =
        (ermFDRObjective L klGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L klGen Q lam Pstar ≤ ermFDRObjectiveLIntegral L klGen Q lam P ∧
        (ermFDRObjectiveLIntegral L klGen Q lam P =
          ermFDRObjectiveLIntegral L klGen Q lam Pstar ↔ P = Pstar)) := by
  intro Pstar
  obtain ⟨hgibbs_int, hr_meas, _, hr_pos, hr_norm, hfDeriv_eq, _, _⟩ :=
    klOptimalBeta_auto_integrability hlam hL_meas hL_nonneg
  obtain ⟨hmem, hobj_eq, hmin⟩ := ermFDROptimalMeasure_lintegral_isUniqueMinimizer hlam
    strictConvexOn_klGen_Ici klGen_one tendsto_klGen_nhdsWithin_zero
    (fun _ hx ↦ hasDerivAt_klGen hx) hL_meas hL_nonneg hr_meas hr_pos hr_norm hfDeriv_eq
  have hrn := (toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
    (hr_pos.mono fun _ h ↦ h.le)).trans (Filter.Eventually.of_forall fun θ ↦
      ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int θ)
  exact ⟨hmem, hrn, hobj_eq, hmin⟩

/-- **Continuous joint non-vacuity witness for KL ERM-$f$DR regularization**: on $[0, 1]$ with
$Q = \mathrm{vol}|_{[0,1]}$, $L(\theta) = \theta^2$, and $\lambda = 1$, the Gibbs optimal measure
$P^\star \neq Q$ strictly beats $Q$ and uniquely minimizes `ermFDRObjectiveFDiv` over all
$P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`. -/
theorem ermFDROptimalMeasure_kl_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let h : ℝ → ℝ → ℝ := fun θ x ↦ x * θ
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ (y₁ - y₂) ^ 2
    let z : Fin 1 → ℝ × ℝ := fun _ ↦ (1, 0)
    let L : ℝ → ℝ := empiricalRisk h ℓ z
    let Pstar : Measure ℝ := ermFDROptimalMeasure Q L klGenDerivInv 1 (klOptimalBeta Q L 1)
    IsProbabilityMeasure Q ∧ Pstar ∈ acProbSimplex Q ∧ Pstar ≠ Q ∧
      ermFDRObjective L klGen Q 1 Pstar < ermFDRObjective L klGen Q 1 Q ∧
      ermFDRObjectiveFDiv L klGen Q 1 Pstar < ermFDRObjectiveFDiv L klGen Q 1 Q := by
  intro Q h ℓ z L Pstar
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  have hL : ∀ θ : ℝ, L θ = θ ^ 2 := fun θ ↦ by simp [L, h, ℓ, z, empiricalRisk_apply]
  have hL_meas : Measurable L := by rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]; fun_prop
  have hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ := Filter.Eventually.of_forall fun θ ↦ by rw [hL θ]; positivity
  obtain ⟨hgibbs_int, _, _, _, _, _, _, _⟩ :=
    klOptimalBeta_auto_integrability zero_lt_one hL_meas hL_nonneg
  obtain ⟨hmem, hrn_exp, hobj_eq, hmin⟩ :=
    ermFDROptimalMeasure_klOptimalBeta_fDiv_isUniqueMinimizer_of_nonneg zero_lt_one hL_meas
      hL_nonneg
  have hZ_pos : 0 < klPartitionFun Q L 1 := klPartitionFun_pos hgibbs_int
  have hr_anti : StrictAntiOn (fun θ : ℝ ↦ Real.exp (-(1 / 1) * L θ) / klPartitionFun Q L 1)
      (Set.Icc 0 1) := fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ by
    dsimp only; rw [hL θ₁, hL θ₂]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith [hθ₁.1, hθ₂.1])) hZ_pos
  have hne : Pstar ≠ Q := ne_volume_restrict_Icc_of_strictAnti zero_lt_one hr_anti hrn_exp
  have hLQ : Integrable L Q := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  obtain ⟨hQ_le, hQ_eq_iff⟩ := hmin Q (self_mem_acProbSimplex Q) hLQ
  have hlt_fDiv : ermFDRObjectiveFDiv L klGen Q 1 Pstar < ermFDRObjectiveFDiv L klGen Q 1 Q :=
    lt_of_le_of_ne hQ_le fun heq ↦ hne (hQ_eq_iff.mp heq.symm).symm
  have hQ_eq : ermFDRObjectiveFDiv L klGen Q 1 Q = (ermFDRObjective L klGen Q 1 Q : EReal) := by
    rw [ermFDRObjectiveFDiv_self klGen_one, ermFDRObjective_self klGen_one]
  exact ⟨hQ_prob, hmem, hne, by rwa [hobj_eq, hQ_eq, EReal.coe_lt_coe_iff] at hlt_fDiv, hlt_fDiv⟩

/-! ### Section III-D2: Reverse Relative Entropy Divergence -/

/-- Generator $f(x) = -\log x$ of the reverse relative entropy divergence. -/
noncomputable def revKlGen (x : ℝ) : ℝ :=
  -Real.log x

/-- Definitional formula for `revKlGen`. -/
theorem revKlGen_def : revKlGen = fun x : ℝ ↦ -Real.log x := by rfl

/-- Evaluation of `revKlGen` at $x$. -/
@[simp, grind =]
theorem revKlGen_apply (x : ℝ) : revKlGen x = -Real.log x := by rfl

/-- First derivative $\dot{f}(x) = -\frac{1}{x}$ of the reverse relative entropy generator on
$(0, \infty)$. -/
noncomputable def revKlGenDeriv (x : ℝ) : ℝ :=
  -(1 / x)

/-- Definitional formula for `revKlGenDeriv`. -/
theorem revKlGenDeriv_def : revKlGenDeriv = fun x : ℝ ↦ -(1 / x) := by rfl

/-- Evaluation of `revKlGenDeriv` at $x$. -/
@[simp, grind =]
theorem revKlGenDeriv_apply (x : ℝ) : revKlGenDeriv x = -(1 / x) := by rfl

/-- Inverse derivative $\dot{f}^{-1}(u) = -\frac{1}{u}$ of the reverse relative entropy generator
on $(-\infty, 0)$. -/
noncomputable def revKlGenDerivInv (u : ℝ) : ℝ :=
  -(1 / u)

/-- Definitional formula for `revKlGenDerivInv`. -/
theorem revKlGenDerivInv_def : revKlGenDerivInv = fun u : ℝ ↦ -(1 / u) := by rfl

/-- Evaluation of `revKlGenDerivInv` at $u$. -/
@[simp, grind =]
theorem revKlGenDerivInv_apply (u : ℝ) : revKlGenDerivInv u = -(1 / u) := by rfl

/-- Normalization of the reverse relative entropy generator at $x = 1$: $f(1) = 0$. -/
theorem revKlGen_one : revKlGen 1 = 0 := by
  simp [revKlGen]

/-- The reverse relative entropy generator $f(x) = -\log x$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_revKlGen_Ioi : StrictConvexOn ℝ (Set.Ioi 0) revKlGen := by
  rw [revKlGen_def]
  exact strictConcaveOn_log_Ioi.neg

/-- Boundary divergence value at $0$: `InformationTheory.fDivAtZero revKlGen = ⊤`. -/
theorem fDivAtZero_revKlGen_eq_top : InformationTheory.fDivAtZero revKlGen = ⊤ := by
  rw [revKlGen_def]
  exact InformationTheory.exists_bool_fDiv_neg_log_eq_top.2.2.1

/-- For every $x > 0$, `revKlGen` has derivative `revKlGenDeriv x = -(1 / x)` at $x$. -/
theorem hasDerivAt_revKlGen {x : ℝ} (hx : 0 < x) :
    HasDerivAt revKlGen (revKlGenDeriv x) x := by
  rw [revKlGen_def, revKlGenDeriv_apply, one_div]
  exact (Real.hasDerivAt_log hx.ne').neg

/-- Derivative formula $\dot{f}(x) = -\frac{1}{x}$ for the reverse relative entropy generator on
$(0, \infty)$. -/
theorem deriv_revKlGen {x : ℝ} (hx : 0 < x) : deriv revKlGen x = revKlGenDeriv x :=
  (hasDerivAt_revKlGen hx).deriv

/-- The inverse derivative $\dot{f}^{-1}(u) = -\frac{1}{u}$ is strictly increasing on
$(-\infty, 0)$. -/
theorem strictMonoOn_revKlGenDerivInv : StrictMonoOn revKlGenDerivInv (Set.Iio 0) := by
  intro u _ v hv huv
  rw [mem_Iio] at hv
  rw [revKlGenDerivInv_apply, revKlGenDerivInv_apply,
    show -(1 / u) = 1 / (-u) by ring, show -(1 / v) = 1 / (-v) by ring]
  exact one_div_lt_one_div_of_lt (neg_pos.mpr hv) (neg_lt_neg huv)

/-- Positivity characterization for `revKlGenDerivInv`: $\dot{f}^{-1}(u) > 0 \iff u < 0$. -/
theorem revKlGenDerivInv_pos_iff {u : ℝ} : 0 < revKlGenDerivInv u ↔ u < 0 := by
  rw [revKlGenDerivInv_apply, one_div, neg_pos, inv_lt_zero]

/-- Right-inverse identity $\dot{f}(\dot{f}^{-1}(u)) = u$ for $u < 0$. -/
theorem revKlGenDeriv_revKlGenDerivInv {u : ℝ} (hu : u < 0) :
    revKlGenDeriv (revKlGenDerivInv u) = u := by
  rw [revKlGenDeriv_apply, revKlGenDerivInv_apply]
  field_simp [hu.ne]

/-- Left-inverse identity $\dot{f}^{-1}(\dot{f}(x)) = x$ for $x > 0$. -/
theorem revKlGenDerivInv_revKlGenDeriv {x : ℝ} (hx : 0 < x) :
    revKlGenDerivInv (revKlGenDeriv x) = x := by
  rw [revKlGenDerivInv_apply, revKlGenDeriv_apply]
  field_simp [hx.ne']

omit [MeasurableSpace M] in
/-- Closed-form optimal Radon–Nikodym density for reverse relative entropy ERM-$f$DR regularization:
$\dot{f}^{-1}(-(\beta + L(\theta))/\lambda) = \frac{\lambda}{\beta + L(\theta)}$ for $\lambda > 0$.
-/
theorem ermFDROptimalDensity_revKlGenDerivInv (L : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (beta : ℝ) (θ : M) :
    ermFDROptimalDensity L revKlGenDerivInv lam beta θ = lam / (beta + L θ) := by
  rw [ermFDROptimalDensity_apply, revKlGenDerivInv_apply]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]

omit [MeasurableSpace M] in
/-- For $\lambda > 0$, the reverse relative entropy optimal density at $\theta$ is strictly positive
if and only if $\beta + L(\theta) > 0$. -/
theorem ermFDROptimalDensity_revKlGenDerivInv_pos_iff (L : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (beta : ℝ) (θ : M) :
    0 < ermFDROptimalDensity L revKlGenDerivInv lam beta θ ↔ 0 < beta + L θ := by
  rw [ermFDROptimalDensity_revKlGenDerivInv L hlam]
  exact ⟨fun h ↦ (div_pos_iff_of_pos_left hlam).mp h, fun h ↦ div_pos hlam h⟩

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence revKlGen P Q` and
`InformationTheory.fDiv revKlGen P Q`. -/
theorem ofReal_fDivergence_revKlGen_eq_fDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hpos : ∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal)
    (hint : Integrable (fun θ ↦ revKlGen (P.rnDeriv Q θ).toReal) Q) :
    ENNReal.ofReal (fDivergence revKlGen P Q) = InformationTheory.fDiv revKlGen P Q :=
  ofReal_fDivergence_eq_fDiv hPQ strictConvexOn_revKlGen_Ioi.convexOn revKlGen_one hpos hint

/-- Exact real bridge between `fDivergence revKlGen P Q` and
`(InformationTheory.klDiv Q P).toReal` for mutually absolutely continuous probability measures:
the reverse relative entropy $D_{-\log}(P \| Q)$ equals the relative entropy of $Q$ with respect to
$P$. -/
theorem fDivergence_revKlGen_eq_toReal_klDiv_symm {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    fDivergence revKlGen P Q = (InformationTheory.klDiv Q P).toReal := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq hQP (by simp), fDivergence_apply]
  refine integral_congr_ae ?_
  filter_upwards [hQP (Measure.inv_rnDeriv' hPQ)] with θ hinv
  rw [revKlGen_apply, llr]
  have htoReal : (Q.rnDeriv P θ).toReal = ((P.rnDeriv Q θ).toReal)⁻¹ := by
    rw [← hinv, Pi.inv_apply, ENNReal.toReal_inv, inv_inv]
  rw [htoReal, Real.log_inv]

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence revKlGen P Q` and
`InformationTheory.klDiv Q P` for mutually absolutely continuous probability measures with
$Q$-integrable log-likelihood ratio `llr Q P`. -/
theorem ofReal_fDivergence_revKlGen_eq_klDiv_symm {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hint_llr : Integrable (llr Q P) Q) :
    ENNReal.ofReal (fDivergence revKlGen P Q) = InformationTheory.klDiv Q P := by
  rw [fDivergence_revKlGen_eq_toReal_klDiv_symm hPQ hQP,
    ENNReal.ofReal_toReal (InformationTheory.klDiv_ne_top hQP hint_llr)]

private lemma revKl_density_meas_pos_deriv {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hL_meas : Measurable L) (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + L θ) :
    Measurable (ermFDROptimalDensity L revKlGenDerivInv lam beta) ∧
      (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L revKlGenDerivInv lam beta θ) ∧
      (∀ᵐ θ ∂Q,
        revKlGenDeriv (ermFDROptimalDensity L revKlGenDerivInv lam beta θ) =
          -(beta + L θ) / lam) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ermFDROptimalDensity_def, revKlGenDerivInv_def]; fun_prop
  · exact hdenom_pos.mono fun θ hθ ↦
      (ermFDROptimalDensity_revKlGenDerivInv_pos_iff L hlam beta θ).mpr hθ
  · filter_upwards [hdenom_pos] with θ hθ
    rw [ermFDROptimalDensity_apply]
    exact revKlGenDeriv_revKlGenDerivInv (div_neg_of_neg_of_pos (neg_neg_of_pos hθ) hlam)

/-- **Automatic risk integrability for reverse relative entropy ERM-$f$DR regularization**:
since $r^\star(\theta) = \frac{\lambda}{\beta + L(\theta)}$ satisfies
$L(\theta) r^\star(\theta) = \lambda - \beta r^\star(\theta)$ whenever $\beta + L(\theta) > 0$,
$Q$-integrability of $r^\star$ automatically implies $P^\star$-integrability of $L$ with no
a priori boundedness or integrability assumption on $L$. -/
theorem integrable_risk_revKl_optimalMeasure {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hr_int : Integrable (ermFDROptimalDensity L revKlGenDerivInv lam beta) Q) :
    Integrable L (ermFDROptimalMeasure Q L revKlGenDerivInv lam beta) := by
  set Pstar := ermFDROptimalMeasure Q L revKlGenDerivInv lam beta
  set rstar := ermFDROptimalDensity L revKlGenDerivInv lam beta
  obtain ⟨hr_meas, hr_pos, _⟩ := revKl_density_meas_pos_deriv hlam hL_meas hdenom_pos
  have hPstar_ac := ermFDROptimalMeasure_absolutelyContinuous Q L revKlGenDerivInv lam beta
  have hPstar_sf : SigmaFinite Pstar := by
    dsimp only [Pstar]; rw [ermFDROptimalMeasure_def]; infer_instance
  have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le)
  have hLr_int : Integrable (fun θ ↦ rstar θ * L θ) Q := by
    refine ((integrable_const lam).sub (hr_int.const_mul beta)).congr ?_
    filter_upwards [hdenom_pos] with θ hden
    dsimp only [Pi.sub_apply, rstar]
    rw [ermFDROptimalDensity_revKlGenDerivInv L hlam beta θ]
    field_simp [hden.ne']
    ring
  refine (integrable_rnDeriv_smul_iff hPstar_ac).mp (hLr_int.congr ?_)
  filter_upwards [hrn] with θ hθ
  dsimp only [Pstar, rstar] at hθ ⊢
  rw [smul_eq_mul, hθ]

/-- **Unique global minimizer for reverse relative entropy ERM-$f$DR regularization**: when
$\beta + L(\theta) > 0$ $Q$-almost everywhere and the density
$\frac{\lambda}{\beta + L(\theta)}$ integrates to $1$, the optimal measure
$P_{Q, \boldsymbol{z}}^{(\mathrm{rKL}, \lambda)}$ is the unique minimizer of the reverse-KL
ERM-$f$DR objective over all $P \in \triangle_Q(\mathcal{M})$ with $Q$-almost everywhere positive
Radon–Nikodym derivative. -/
theorem ermFDROptimalMeasure_revKl_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hr_int : Integrable (ermFDROptimalDensity L revKlGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L revKlGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L revKlGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ revKlGen ((ermFDROptimalMeasure Q L revKlGenDerivInv lam beta).rnDeriv Q θ).toReal)
      Q) :
    ermFDROptimalMeasure Q L revKlGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L revKlGenDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ lam / (beta + L θ)) ∧
      (∀ P ∈ acProbSimplex Q,
        (∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal) →
        Integrable L P → Integrable (fun θ ↦ revKlGen (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L revKlGen Q lam (ermFDROptimalMeasure Q L revKlGenDerivInv lam beta) ≤
          ermFDRObjective L revKlGen Q lam P ∧
        (ermFDRObjective L revKlGen Q lam P =
          ermFDRObjective L revKlGen Q lam (ermFDROptimalMeasure Q L revKlGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L revKlGenDerivInv lam beta)) := by
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := revKl_density_meas_pos_deriv hlam hL_meas hdenom_pos
  obtain ⟨hmem, hrn, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer_Ioi hlam
    strictConvexOn_revKlGen_Ioi (fun _ hx ↦ hasDerivAt_revKlGen hx) hr_meas hr_int hr_pos hr_norm
    hfDeriv_eq hLPstar hfPstar
  refine ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦
    ermFDROptimalDensity_revKlGenDerivInv L hlam beta θ), hmin⟩

/-- **Unconditional `EReal` unique minimizer for reverse relative entropy ERM-$f$DR
regularization**: $P_{Q, \boldsymbol{z}}^{(\mathrm{rKL}, \lambda)}$ uniquely minimizes
`ermFDRObjectiveFDiv` over **all** $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`,
automatically handling competing measures with vanishing Radon–Nikodym derivative (where
`InformationTheory.fDiv revKlGen P Q = ⊤`) or non-integrable `-log`. -/
theorem ermFDROptimalMeasure_revKl_fDiv_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hr_int : Integrable (ermFDROptimalDensity L revKlGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L revKlGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L revKlGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ revKlGen ((ermFDROptimalMeasure Q L revKlGenDerivInv lam beta).rnDeriv Q θ).toReal)
      Q) :
    let Pstar := ermFDROptimalMeasure Q L revKlGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] fun θ ↦ lam / (beta + L θ)) ∧
      ermFDRObjectiveFDiv L revKlGen Q lam Pstar =
        (ermFDRObjective L revKlGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L revKlGen Q lam Pstar ≤ ermFDRObjectiveFDiv L revKlGen Q lam P ∧
        (ermFDRObjectiveFDiv L revKlGen Q lam P = ermFDRObjectiveFDiv L revKlGen Q lam Pstar ↔
          P = Pstar)) := by
  intro Pstar
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := revKl_density_meas_pos_deriv hlam hL_meas hdenom_pos
  obtain ⟨hmem, hobj_eq, hmin⟩ := ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top
    hlam strictConvexOn_revKlGen_Ioi revKlGen_one fDivAtZero_revKlGen_eq_top
    (fun _ hx ↦ hasDerivAt_revKlGen hx) hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  have hrn := (toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
    (hr_pos.mono fun _ h ↦ h.le)).trans (Filter.Eventually.of_forall fun θ ↦
      ermFDROptimalDensity_revKlGenDerivInv L hlam beta θ)
  exact ⟨hmem, hrn, hobj_eq, hmin⟩

/-- **Unconditional Lebesgue-integral unique minimizer for reverse relative entropy ERM-$f$DR
regularization**: for any measurable $Q$-almost everywhere nonnegative empirical risk $L$ with
$\beta + L(\theta) > 0$ $Q$-a.e., $\int r^\star\,\mathrm{d}Q = 1$, and
`revKlGen ∘ rnDeriv` $Q$-integrable, $P_{Q, \boldsymbol{z}}^{(\mathrm{rKL}, \lambda)}$ uniquely
minimizes `ermFDRObjectiveLIntegral` over **all** $P \in \triangle_Q(\mathcal{M})$ with zero
`Integrable L P`, `Integrable L Pstar`, or `Integrable rstar Q` hypotheses. -/
theorem ermFDROptimalMeasure_revKl_lintegral_isUniqueMinimizer
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L revKlGenDerivInv lam beta θ ∂Q = 1)
    (hfPstar : Integrable
      (fun θ ↦ revKlGen ((ermFDROptimalMeasure Q L revKlGenDerivInv lam beta).rnDeriv Q θ).toReal)
      Q) :
    let Pstar := ermFDROptimalMeasure Q L revKlGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] fun θ ↦ lam / (beta + L θ)) ∧
      ermFDRObjectiveLIntegral L revKlGen Q lam Pstar =
        (ermFDRObjective L revKlGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L revKlGen Q lam Pstar ≤
          ermFDRObjectiveLIntegral L revKlGen Q lam P ∧
        (ermFDRObjectiveLIntegral L revKlGen Q lam P =
          ermFDRObjectiveLIntegral L revKlGen Q lam Pstar ↔ P = Pstar)) := by
  intro Pstar
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  have hLPstar := integrable_risk_revKl_optimalMeasure hlam hL_meas hdenom_pos hr_int
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := revKl_density_meas_pos_deriv hlam hL_meas hdenom_pos
  obtain ⟨hmem, hobj_eq, hmin⟩ :=
    ermFDROptimalMeasure_lintegral_isUniqueMinimizer_of_fDivAtZero_eq_top hlam
      strictConvexOn_revKlGen_Ioi revKlGen_one fDivAtZero_revKlGen_eq_top
      (fun _ hx ↦ hasDerivAt_revKlGen hx) hL_meas hL_nonneg hr_meas hr_pos hr_norm
      hfDeriv_eq hLPstar hfPstar
  have hrn := (toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
    (hr_pos.mono fun _ h ↦ h.le)).trans (Filter.Eventually.of_forall fun θ ↦
      ermFDROptimalDensity_revKlGenDerivInv L hlam beta θ)
  exact ⟨hmem, hrn, hobj_eq, hmin⟩

/-- **Unconditional Lebesgue-integral unique minimizer for reverse relative entropy ERM-$f$DR
under $Q$-integrable nonnegative empirical risk**: assumes only $\lambda > 0$, measurability and
$Q$-a.e. nonnegativity and integrability of $L$, $\beta + L(\theta) > 0$ $Q$-a.e., and
$\int r^\star\,\mathrm{d}Q = 1$, deriving `hfPstar` automatically via
`integrable_risk_and_gen_optimalMeasure_of_integrable_risk`. -/
theorem ermFDROptimalMeasure_revKl_lintegral_isUniqueMinimizer_of_integrable_risk
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) (hLQ : Integrable L Q)
    (hdenom_pos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L revKlGenDerivInv lam beta θ ∂Q = 1) :
    let Pstar := ermFDROptimalMeasure Q L revKlGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q] fun θ ↦ lam / (beta + L θ)) ∧
      ermFDRObjectiveLIntegral L revKlGen Q lam Pstar =
        (ermFDRObjective L revKlGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L revKlGen Q lam Pstar ≤
          ermFDRObjectiveLIntegral L revKlGen Q lam P ∧
        (ermFDRObjectiveLIntegral L revKlGen Q lam P =
          ermFDRObjectiveLIntegral L revKlGen Q lam Pstar ↔
          P = Pstar)) := by
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := revKl_density_meas_pos_deriv hlam hL_meas hdenom_pos
  obtain ⟨_, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_integrable_risk hlam
    strictConvexOn_revKlGen_Ioi.convexOn revKlGen_one (fun _ hx ↦ hasDerivAt_revKlGen hx)
    hL_nonneg hLQ hr_meas hr_int hr_pos hfDeriv_eq
  exact ermFDROptimalMeasure_revKl_lintegral_isUniqueMinimizer hlam hL_meas hL_nonneg hdenom_pos
    hr_norm hfPstar

/-- **Continuous joint non-vacuity witness for Reverse-KL ERM-$f$DR regularization**: on $[1, 2]$
with $Q = \mathrm{vol}|_{[1,2]}$, $L(\theta) = \theta^2$, $\lambda = 2$, and $\beta = 0$, the
optimal density $r^\star(\theta) = 2/\theta^2$ integrates to $1$, yields $P^\star \neq Q$, and
unconditionally minimizes `ermFDRObjectiveFDiv` over all $P \in \triangle_Q(\mathcal{M})$ with
`Integrable L P`. -/
theorem ermFDROptimalMeasure_revKl_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
    let h : ℝ → ℝ → ℝ := fun θ x ↦ x * θ
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ (y₁ - y₂) ^ 2
    let z : Fin 1 → ℝ × ℝ := fun _ ↦ (1, 0)
    let L : ℝ → ℝ := empiricalRisk h ℓ z
    let Pstar : Measure ℝ := ermFDROptimalMeasure Q L revKlGenDerivInv 2 0
    IsProbabilityMeasure Q ∧ Pstar ∈ acProbSimplex Q ∧ Pstar ≠ Q ∧
      ermFDRObjective L revKlGen Q 2 Pstar < ermFDRObjective L revKlGen Q 2 Q ∧
      ermFDRObjectiveFDiv L revKlGen Q 2 Pstar < ermFDRObjectiveFDiv L revKlGen Q 2 Q := by
  intro Q h ℓ z L Pstar
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]; norm_num⟩
  have hL : ∀ θ : ℝ, L θ = θ ^ 2 := fun θ ↦ by simp [L, h, ℓ, z, empiricalRisk_apply]
  have hL_meas : Measurable L := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]; fun_prop
  have hdenom_pos : ∀ᵐ θ ∂Q, 0 < (0 : ℝ) + L θ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [zero_add, hL θ]; exact sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hθ.1)
  have hr_eq : ermFDROptimalDensity L revKlGenDerivInv 2 0 = fun θ ↦ 2 / θ ^ 2 := by
    ext θ; rw [ermFDROptimalDensity_revKlGenDerivInv L (by norm_num), hL θ, zero_add]
  have hr_cont : ContinuousOn (fun θ : ℝ ↦ 2 / θ ^ 2) (Set.Icc 1 2) :=
    continuousOn_const.div (continuousOn_pow 2) fun θ hθ ↦
      (pow_pos (lt_of_lt_of_le zero_lt_one hθ.1) 2).ne'
  have hr_int : Integrable (ermFDROptimalDensity L revKlGenDerivInv 2 0) Q := by
    rw [hr_eq]; exact hr_cont.integrableOn_Icc
  have hr_norm : ∫ θ, ermFDROptimalDensity L revKlGenDerivInv 2 0 θ ∂Q = 1 := by
    rw [hr_eq]
    change (∫ θ in Set.Icc (1 : ℝ) 2, 2 / θ ^ 2) = 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ -2 / t) (2 / x ^ 2) x := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx.1).ne'
      convert (hasDerivAt_inv hx0).const_mul (-2 : ℝ) using 1 <;> [ext t; skip] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hr_cont.intervalIntegrable_of_Icc (by norm_num))]
    norm_num
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ :=
    revKl_density_meas_pos_deriv (by norm_num : (0 : ℝ) < 2) hL_meas hdenom_pos
  have hLQ : Integrable L Q := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ := Filter.Eventually.of_forall fun θ ↦ by rw [hL θ]; positivity
  obtain ⟨hLPstar, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_integrable_risk
    (by norm_num) strictConvexOn_revKlGen_Ioi.convexOn revKlGen_one
    (fun _ hx ↦ hasDerivAt_revKlGen hx) hL_nonneg hLQ hr_meas hr_int hr_pos hfDeriv_eq
  obtain ⟨hmem, hrn_eq, hobj_eq, hmin⟩ := ermFDROptimalMeasure_revKl_fDiv_isUniqueMinimizer
    (by norm_num) hL_meas hdenom_pos hr_int hr_norm hLPstar hfPstar
  have hr_anti : StrictAntiOn (fun θ : ℝ ↦ 2 / (0 + L θ)) (Set.Icc 1 2) :=
    fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ by
      dsimp only; rw [zero_add, zero_add, hL θ₁, hL θ₂]
      exact div_lt_div_of_pos_left two_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hθ₁.1))
        (sq_lt_sq' (by linarith [hθ₁.1, hθ₂.1]) hlt)
  have hne : Pstar ≠ Q := ne_volume_restrict_Icc_of_strictAnti (by norm_num) hr_anti hrn_eq
  obtain ⟨hQ_le, hQ_eq_iff⟩ := hmin Q (self_mem_acProbSimplex Q) hLQ
  have hlt_fDiv : ermFDRObjectiveFDiv L revKlGen Q 2 Pstar <
      ermFDRObjectiveFDiv L revKlGen Q 2 Q :=
    lt_of_le_of_ne hQ_le fun heq ↦ hne (hQ_eq_iff.mp heq.symm).symm
  have hQ_eq : ermFDRObjectiveFDiv L revKlGen Q 2 Q =
      (ermFDRObjective L revKlGen Q 2 Q : EReal) := by
    rw [ermFDRObjectiveFDiv_self revKlGen_one, ermFDRObjective_self revKlGen_one]
  exact ⟨hQ_prob, hmem, hne, by rwa [hobj_eq, hQ_eq, EReal.coe_lt_coe_iff] at hlt_fDiv, hlt_fDiv⟩

end Papers.arxiv_2402_00501
