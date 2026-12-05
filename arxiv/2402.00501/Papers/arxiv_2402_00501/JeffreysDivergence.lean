module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v1), https://arxiv.org/abs/2402.00501v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2402_00501.EntropyDivergences

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Jeffrey's Divergence Example and Eq. (14b) Discrepancy Analysis

This module formalizes Subsection III-D3 of `arXiv:2402.00501v1`: Jeffrey's divergence generator
$f(x) = x \log x - \log x$, its Lambert-$W$ inverse derivative via the principal branch
`Real.lambertW`, canonical `InformationTheory.fDiv`/`jeffreysDiv` bridges, unique minimizer
theorems (including automatic density and empirical-risk integrability for nonnegative losses), a
concrete counterexample refuting the printed product in Eq. (14b) with
its repaired difference formula, and a continuous non-Dirac joint non-vacuity witness on $[0, 1]$,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_00501.jeffreysGen`, `Papers.arxiv_2402_00501.jeffreysGenDeriv`,
  `Papers.arxiv_2402_00501.jeffreysGenDerivInv`: generator, first derivative, and exact
  principal-branch Lambert-$W$ inverse derivative.
- `Papers.arxiv_2402_00501.strictConvexOn_jeffreysGen_Ioi`,
  `Papers.arxiv_2402_00501.fDivAtZero_jeffreysGen_eq_top`,
  `Papers.arxiv_2402_00501.hasDerivAt_jeffreysGen`, `Papers.arxiv_2402_00501.deriv_jeffreysGen`,
  `Papers.arxiv_2402_00501.jeffreysGenDerivInv_eq_inv_lambertW`,
  `Papers.arxiv_2402_00501.jeffreysGenDeriv_jeffreysGenDerivInv`,
  `Papers.arxiv_2402_00501.jeffreysGenDerivInv_jeffreysGenDeriv`,
  `Papers.arxiv_2402_00501.strictMono_jeffreysGenDerivInv`: analytic properties of
  `jeffreysGen` and `jeffreysGenDerivInv`.
- `Papers.arxiv_2402_00501.ermFDROptimalDensity_jeffreysGenDerivInv`,
  `Papers.arxiv_2402_00501.ermFDROptimalDensity_jeffreysGenDerivInv_eq_inv_lambertW`: repaired
  closed-form optimal Radon–Nikodym density.
- `Papers.arxiv_2402_00501.ofReal_fDivergence_jeffreysGen_eq_fDiv`,
  `Papers.arxiv_2402_00501.fDivergence_jeffreysGen_eq_toReal_jeffreysDiv`,
  `Papers.arxiv_2402_00501.ofReal_fDivergence_jeffreysGen_eq_jeffreysDiv`: canonical
  `InformationTheory.fDiv` and `InformationTheory.jeffreysDiv` consistency bridges.
- `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jeffreys_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer_of_nonneg`:
  unique global optimality theorems (both general and nonnegative-risk automatic-integrability
  forms).
- `Papers.arxiv_2402_00501.jeffreysPrintedDensity`,
  `Papers.arxiv_2402_00501.jeffreysPrintedDensity_counterexample`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_jeffreys_nonvacuity_continuous`: Eq. (14b)
  counterexample and continuous joint non-vacuity witness on $[0, 1]$.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section III-D3
(Eqs. (14a)–(14b) `\label{Eq_f_Jeff_s2}`).

## Formalization Notes

See `Papers/arxiv_2402_00501/README.md` for Section III-D3 (Equation (14b)): the compiled
product inside the outer exponential is repaired to a
difference (`ermFDROptimalDensity_jeffreysGenDerivInv`), and a concrete counterexample to the
printed expression is formalized in `jeffreysPrintedDensity_counterexample`.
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
    filter_upwards [hrn, hrn_self] with θ h1 h2
    rw [← h1, heq, h2]
  set m₁ : ℝ := (2 * a + b) / 3
  set m₂ : ℝ := (a + 2 * b) / 3
  have ham₁ : a < m₁ := by dsimp [m₁]; linarith
  have hm₁₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hm₂b : m₂ < b := by dsimp [m₂]; linarith
  have hae₁ : ∀ᵐ θ ∂(volume.restrict (Set.Icc a m₁)), r θ = 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc_right (hm₁₂.trans hm₂b).le) hae_one
  have hae₂ : ∀ᵐ θ ∂(volume.restrict (Set.Icc m₂ b)), r θ = 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc_left (ham₁.trans hm₁₂).le) hae_one
  have hne₁ : volume.restrict (Set.Icc a m₁) ≠ 0 := by
    intro h0
    have h1 : (volume.restrict (Set.Icc a m₁)) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1
    linarith
  have hne₂ : volume.restrict (Set.Icc m₂ b) ≠ 0 := by
    intro h0
    have h1 : (volume.restrict (Set.Icc m₂ b)) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1
    linarith
  have hnb₁ : NeBot (ae (volume.restrict (Set.Icc a m₁))) :=
    Filter.NeBot.mk fun hbot ↦ hne₁ (ae_eq_bot.mp hbot)
  have hnb₂ : NeBot (ae (volume.restrict (Set.Icc m₂ b))) :=
    Filter.NeBot.mk fun hbot ↦ hne₂ (ae_eq_bot.mp hbot)
  obtain ⟨θ₁, hθ₁_eq, hθ₁_mem⟩ := (hae₁.and (ae_restrict_mem measurableSet_Icc)).exists
  obtain ⟨θ₂, hθ₂_eq, hθ₂_mem⟩ := (hae₂.and (ae_restrict_mem measurableSet_Icc)).exists
  have hIcc₁ : θ₁ ∈ Set.Icc a b :=
    ⟨hθ₁_mem.1, hθ₁_mem.2.trans (hm₁₂.trans hm₂b).le⟩
  have hIcc₂ : θ₂ ∈ Set.Icc a b :=
    ⟨(ham₁.trans hm₁₂).le.trans hθ₂_mem.1, hθ₂_mem.2⟩
  have hlt₁₂ : θ₁ < θ₂ := lt_of_le_of_lt hθ₁_mem.2 (lt_of_lt_of_le hm₁₂ hθ₂_mem.1)
  have hlt_r := hr_anti hIcc₁ hIcc₂ hlt₁₂
  linarith

/-! ### Section III-D3: Jeffrey's Divergence and Lambert-$W$ Discrepancy Analysis -/

/-- Generator $f(x) = x \log x - \log x$ of Jeffrey's divergence. -/
noncomputable def jeffreysGen (x : ℝ) : ℝ :=
  x * Real.log x - Real.log x

/-- Definitional formula for `jeffreysGen`. -/
theorem jeffreysGen_def : jeffreysGen = fun x : ℝ ↦ x * Real.log x - Real.log x := by rfl

/-- Evaluation of `jeffreysGen` at $x$. -/
@[simp, grind =]
theorem jeffreysGen_apply (x : ℝ) : jeffreysGen x = x * Real.log x - Real.log x := by rfl

/-- First derivative $\dot{f}(x) = \log x + 1 - x^{-1}$ of Jeffrey's divergence generator on
$(0, \infty)$. -/
noncomputable def jeffreysGenDeriv (x : ℝ) : ℝ :=
  Real.log x + 1 - x⁻¹

/-- Definitional formula for `jeffreysGenDeriv`. -/
theorem jeffreysGenDeriv_def : jeffreysGenDeriv = fun x : ℝ ↦ Real.log x + 1 - x⁻¹ := by rfl

/-- Evaluation of `jeffreysGenDeriv` at $x$. -/
@[simp, grind =]
theorem jeffreysGenDeriv_apply (x : ℝ) : jeffreysGenDeriv x = Real.log x + 1 - x⁻¹ := by rfl

/-- Exact inverse derivative $\dot{f}^{-1}(u) = \exp(W_0(\exp(1 - u)) + u - 1)$ of Jeffrey's
divergence generator via the principal branch `Real.lambertW` ($W_0$). -/
noncomputable def jeffreysGenDerivInv (u : ℝ) : ℝ :=
  Real.exp (Real.lambertW (Real.exp (1 - u)) + u - 1)

/-- Definitional formula for `jeffreysGenDerivInv`. -/
theorem jeffreysGenDerivInv_def :
    jeffreysGenDerivInv = fun u : ℝ ↦ Real.exp (Real.lambertW (Real.exp (1 - u)) + u - 1) := by
  rfl

/-- Evaluation of `jeffreysGenDerivInv` at $u$. -/
@[simp, grind =]
theorem jeffreysGenDerivInv_apply (u : ℝ) :
    jeffreysGenDerivInv u = Real.exp (Real.lambertW (Real.exp (1 - u)) + u - 1) := by rfl

/-- Normalization of Jeffrey's divergence generator at $x = 1$: $f(1) = 0$. -/
theorem jeffreysGen_one : jeffreysGen 1 = 0 := by
  simp [jeffreysGen]

/-- Decomposition of `jeffreysGen` as the sum of the Kullback–Leibler and reverse relative entropy
generators: $x \log x - \log x = \mathrm{klGen}(x) + \mathrm{revKlGen}(x)$. -/
theorem jeffreysGen_eq_klGen_add_revKlGen (x : ℝ) :
    jeffreysGen x = klGen x + revKlGen x := by
  rw [jeffreysGen_apply, klGen_apply, revKlGen_apply]
  ring

/-- Jeffrey's divergence generator $f(x) = x \log x - \log x$ is strictly convex on $(0, \infty)$.
-/
theorem strictConvexOn_jeffreysGen_Ioi : StrictConvexOn ℝ (Set.Ioi 0) jeffreysGen := by
  have heq : jeffreysGen = klGen + revKlGen := funext jeffreysGen_eq_klGen_add_revKlGen
  rw [heq]
  exact strictConvexOn_klGen_Ioi.add strictConvexOn_revKlGen_Ioi

/-- Boundary divergence value at $0$: `InformationTheory.fDivAtZero jeffreysGen = ⊤`. -/
theorem fDivAtZero_jeffreysGen_eq_top : InformationTheory.fDivAtZero jeffreysGen = ⊤ := by
  have h1 := InformationTheory.tendsto_fDivAtZero strictConvexOn_jeffreysGen_Ioi.convexOn
  have hkl : Tendsto (fun t : ℝ ↦ (klGen t : EReal)) (𝓝[>] 0) (𝓝 (0 : EReal)) := by
    have ht := (continuous_coe_real_ereal.continuousAt (x := klGen 0)).tendsto.comp
      tendsto_klGen_nhdsWithin_zero
    simpa only [Function.comp_def, klGen_zero, EReal.coe_zero] using ht
  have hrkl : Tendsto (fun t : ℝ ↦ (revKlGen t : EReal)) (𝓝[>] 0) (𝓝 (⊤ : EReal)) := by
    simpa only [fDivAtZero_revKlGen_eq_top] using
      InformationTheory.tendsto_fDivAtZero strictConvexOn_revKlGen_Ioi.convexOn
  have hadd : Tendsto (fun t : ℝ ↦ (klGen t : EReal) + (revKlGen t : EReal))
      (𝓝[>] 0) (𝓝 ((0 : EReal) + ⊤)) :=
    (EReal.continuousAt_add (Or.inl (by simp)) (Or.inl EReal.zero_ne_bot)).tendsto.comp
      (hkl.prodMk_nhds hrkl)
  have hadd_top : Tendsto (fun t : ℝ ↦ (klGen t : EReal) + (revKlGen t : EReal))
      (𝓝[>] 0) (𝓝 (⊤ : EReal)) := by
    simpa only [zero_add] using hadd
  have htop : Tendsto (fun t : ℝ ↦ (jeffreysGen t : EReal)) (𝓝[>] 0) (𝓝 ⊤) := by
    refine hadd_top.congr fun t ↦ ?_
    rw [← EReal.coe_add, jeffreysGen_eq_klGen_add_revKlGen]
  exact tendsto_nhds_unique h1 htop

/-- For every $x > 0$, `jeffreysGen` has derivative `jeffreysGenDeriv x = log x + 1 - x⁻¹` at $x$.
-/
theorem hasDerivAt_jeffreysGen {x : ℝ} (hx : 0 < x) :
    HasDerivAt jeffreysGen (jeffreysGenDeriv x) x := by
  rw [jeffreysGen_def, jeffreysGenDeriv_apply]
  exact (Real.hasDerivAt_mul_log hx.ne').sub (Real.hasDerivAt_log hx.ne')

/-- Derivative formula $\dot{f}(x) = \log x + 1 - x^{-1}$ for Jeffrey's divergence generator on
$(0, \infty)$. -/
theorem deriv_jeffreysGen {x : ℝ} (hx : 0 < x) : deriv jeffreysGen x = jeffreysGenDeriv x :=
  (hasDerivAt_jeffreysGen hx).deriv

/-- Equivalent reciprocal representation of the inverse derivative of Jeffrey's generator:
$\dot{f}^{-1}(u) = (W_0(\exp(1 - u)))^{-1}$ for all $u \in \mathbb{R}$. -/
theorem jeffreysGenDerivInv_eq_inv_lambertW (u : ℝ) :
    jeffreysGenDerivInv u = (Real.lambertW (Real.exp (1 - u)))⁻¹ := by
  rw [jeffreysGenDerivInv_apply]
  have hexp_pos : 0 < Real.exp (1 - u) := Real.exp_pos (1 - u)
  have hexp_ge : -Real.exp (-1) ≤ Real.exp (1 - u) :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hexp_pos.le
  have hW_pos : 0 < Real.lambertW (Real.exp (1 - u)) := Real.lambertW_pos hexp_pos
  have hsplit : Real.lambertW (Real.exp (1 - u)) + u - 1 =
      Real.lambertW (Real.exp (1 - u)) - (1 - u) := by ring
  rw [hsplit, Real.exp_sub, Real.exp_lambertW hexp_ge hW_pos.ne',
    div_div_cancel_left₀ hexp_pos.ne']

/-- The inverse derivative `jeffreysGenDerivInv u` is strictly positive for all $u \in \mathbb{R}$.
-/
theorem jeffreysGenDerivInv_pos (u : ℝ) : 0 < jeffreysGenDerivInv u :=
  Real.exp_pos _

/-- Continuity of `jeffreysGenDerivInv` on $\mathbb{R}$. -/
theorem continuous_jeffreysGenDerivInv : Continuous jeffreysGenDerivInv := by
  have hW_cont : Continuous (fun u : ℝ ↦ Real.lambertW (Real.exp (1 - u))) :=
    Real.continuousOn_lambertW.comp_continuous (by fun_prop) fun u ↦
      (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos (1 - u)).le
  rw [jeffreysGenDerivInv_def]
  exact Real.continuous_exp.comp ((hW_cont.add continuous_id).sub continuous_const)

/-- Right-inverse identity $\dot{f}(\dot{f}^{-1}(u)) = u$ for Jeffrey's divergence generator across
all $u \in \mathbb{R}$. -/
theorem jeffreysGenDeriv_jeffreysGenDerivInv (u : ℝ) :
    jeffreysGenDeriv (jeffreysGenDerivInv u) = u := by
  have hinv : (jeffreysGenDerivInv u)⁻¹ = Real.lambertW (Real.exp (1 - u)) := by
    rw [jeffreysGenDerivInv_eq_inv_lambertW, inv_inv]
  have hlog : Real.log (jeffreysGenDerivInv u) =
      Real.lambertW (Real.exp (1 - u)) + u - 1 := by
    rw [jeffreysGenDerivInv_apply, Real.log_exp]
  rw [jeffreysGenDeriv_apply, hlog, hinv]
  ring

/-- Left-inverse identity $\dot{f}^{-1}(\dot{f}(x)) = x$ for Jeffrey's divergence generator on
$(0, \infty)$. -/
theorem jeffreysGenDerivInv_jeffreysGenDeriv {x : ℝ} (hx : 0 < x) :
    jeffreysGenDerivInv (jeffreysGenDeriv x) = x := by
  rw [jeffreysGenDerivInv_eq_inv_lambertW, jeffreysGenDeriv_apply]
  have harg : 1 - (Real.log x + 1 - x⁻¹) = x⁻¹ - Real.log x := by ring
  have hexp : Real.exp (x⁻¹ - Real.log x) = x⁻¹ * Real.exp x⁻¹ := by
    rw [Real.exp_sub, Real.exp_log hx, div_eq_inv_mul]
  have hxinv_ge : (-1 : ℝ) ≤ x⁻¹ := by
    linarith [inv_pos.mpr hx]
  rw [harg, hexp, Real.lambertW_mul_exp_self hxinv_ge, inv_inv]

/-- The inverse derivative `jeffreysGenDerivInv` of Jeffrey's divergence generator is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_jeffreysGenDerivInv : StrictMono jeffreysGenDerivInv := by
  intro u v huv
  rw [jeffreysGenDerivInv_eq_inv_lambertW, jeffreysGenDerivInv_eq_inv_lambertW]
  have hexp_lt : Real.exp (1 - v) < Real.exp (1 - u) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hge_v : -Real.exp (-1) ≤ Real.exp (1 - v) :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos (1 - v)).le
  have hge_u : -Real.exp (-1) ≤ Real.exp (1 - u) :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos (1 - u)).le
  have hW_lt : Real.lambertW (Real.exp (1 - v)) < Real.lambertW (Real.exp (1 - u)) :=
    Real.lambertW_strictMonoOn hge_v hge_u hexp_lt
  exact inv_strictAnti₀ (Real.lambertW_pos (Real.exp_pos (1 - v))) hW_lt

omit [MeasurableSpace M] in
/-- **Repaired closed-form optimal Radon–Nikodym density for Jeffrey's divergence ERM-$f$DR
regularization**: for $\lambda > 0$,
$\dot{f}^{-1}(-(\beta + L(\theta))/\lambda) =
\exp(W_0(\exp(\frac{\beta + \lambda + L(\theta)}{\lambda})) -
\frac{\beta + \lambda + L(\theta)}{\lambda})$. -/
theorem ermFDROptimalDensity_jeffreysGenDerivInv (L : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (beta : ℝ) (θ : M) :
    ermFDROptimalDensity L jeffreysGenDerivInv lam beta θ =
      Real.exp (Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) -
        (beta + lam + L θ) / lam) := by
  rw [ermFDROptimalDensity_apply, jeffreysGenDerivInv_apply]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have h1 : 1 - -(beta + L θ) / lam = (beta + lam + L θ) / lam := by
    field_simp [hlam_ne]; ring
  have h2 : Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) + -(beta + L θ) / lam - 1 =
      Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) - (beta + lam + L θ) / lam := by
    field_simp [hlam_ne]; ring
  rw [h1, h2]

omit [MeasurableSpace M] in
/-- Equivalent reciprocal Lambert-$W$ formula for the optimal Radon–Nikodym density of Jeffrey's
divergence ERM-$f$DR regularization: for $\lambda > 0$,
$\dot{f}^{-1}(-(\beta + L(\theta))/\lambda) =
(W_0(\exp(\frac{\beta + \lambda + L(\theta)}{\lambda})))^{-1}$. -/
theorem ermFDROptimalDensity_jeffreysGenDerivInv_eq_inv_lambertW (L : M → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (beta : ℝ) (θ : M) :
    ermFDROptimalDensity L jeffreysGenDerivInv lam beta θ =
      (Real.lambertW (Real.exp ((beta + lam + L θ) / lam)))⁻¹ := by
  rw [ermFDROptimalDensity_apply, jeffreysGenDerivInv_eq_inv_lambertW]
  congr 3
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]; ring

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence jeffreysGen P Q` and
`InformationTheory.fDiv jeffreysGen P Q`. -/
theorem ofReal_fDivergence_jeffreysGen_eq_fDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hpos : ∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal)
    (hint : Integrable (fun θ ↦ jeffreysGen (P.rnDeriv Q θ).toReal) Q) :
    ENNReal.ofReal (fDivergence jeffreysGen P Q) = InformationTheory.fDiv jeffreysGen P Q :=
  ofReal_fDivergence_eq_fDiv hPQ strictConvexOn_jeffreysGen_Ioi.convexOn jeffreysGen_one hpos hint

/-- Exact real bridge between `fDivergence jeffreysGen P Q` and
`(InformationTheory.jeffreysDiv P Q).toReal` for mutually absolutely continuous probability
measures with integrable log-likelihood ratios. -/
theorem fDivergence_jeffreysGen_eq_toReal_jeffreysDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (h₁ : Integrable (llr P Q) P) (h₂ : Integrable (llr Q P) Q) :
    fDivergence jeffreysGen P Q = (InformationTheory.jeffreysDiv P Q).toReal := by
  rw [InformationTheory.toReal_jeffreysDiv_of_ac hPQ hQP h₁ h₂, fDivergence_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [jeffreysGen_apply]
  ring

/-- Exact `ℝ≥0∞`-valued bridge between `fDivergence jeffreysGen P Q` and
`InformationTheory.jeffreysDiv P Q` for mutually absolutely continuous probability measures with
integrable log-likelihood ratios. -/
theorem ofReal_fDivergence_jeffreysGen_eq_jeffreysDiv {P Q : Measure M}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (h₁ : Integrable (llr P Q) P) (h₂ : Integrable (llr Q P) Q) :
    ENNReal.ofReal (fDivergence jeffreysGen P Q) = InformationTheory.jeffreysDiv P Q := by
  rw [fDivergence_jeffreysGen_eq_toReal_jeffreysDiv hPQ hQP h₁ h₂,
    ENNReal.ofReal_toReal (InformationTheory.jeffreysDiv_ne_top hPQ hQP h₁ h₂)]

private lemma jeffreys_density_meas_pos_deriv {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (hL_meas : Measurable L) :
    Measurable (ermFDROptimalDensity L jeffreysGenDerivInv lam beta) ∧
      (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L jeffreysGenDerivInv lam beta θ) ∧
      (∀ᵐ θ ∂Q,
        jeffreysGenDeriv (ermFDROptimalDensity L jeffreysGenDerivInv lam beta θ) =
          -(beta + L θ) / lam) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ermFDROptimalDensity_def]
    exact continuous_jeffreysGenDerivInv.measurable.comp
      ((measurable_const.add hL_meas).neg.div_const lam)
  · exact Filter.Eventually.of_forall fun _ ↦ by
      rw [ermFDROptimalDensity_apply]; exact jeffreysGenDerivInv_pos _
  · exact Filter.Eventually.of_forall fun _ ↦ by
      rw [ermFDROptimalDensity_apply]; exact jeffreysGenDeriv_jeffreysGenDerivInv _

/-- **Unique global minimizer for Jeffrey's divergence ERM-$f$DR regularization**: when the repaired
Lambert-$W$ optimal density integrates to $1$ under $Q$, the optimal measure
$P_{Q, \boldsymbol{z}}^{(\mathrm{Jeff}, \lambda)}$ has Radon–Nikodym derivative
$\exp(W_0(\exp(\frac{\beta + \lambda + L(\theta)}{\lambda})) -
\frac{\beta + \lambda + L(\theta)}{\lambda})$ $Q$-almost everywhere and is the unique minimizer of
the Jeffrey's ERM-$f$DR objective over all $P \in \triangle_Q(\mathcal{M})$ with $Q$-almost
everywhere positive Radon–Nikodym derivative. -/
theorem ermFDROptimalMeasure_jeffreys_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam)
    (hL_meas : Measurable L)
    (hr_int : Integrable (ermFDROptimalDensity L jeffreysGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L jeffreysGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ jeffreysGen
        ((ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta ∈ acProbSimplex Q ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) -
          (beta + lam + L θ) / lam)) ∧
      (∀ P ∈ acProbSimplex Q,
        (∀ᵐ θ ∂Q, 0 < (P.rnDeriv Q θ).toReal) →
        Integrable L P → Integrable (fun θ ↦ jeffreysGen (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L jeffreysGen Q lam
          (ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta) ≤
          ermFDRObjective L jeffreysGen Q lam P ∧
        (ermFDRObjective L jeffreysGen Q lam P =
          ermFDRObjective L jeffreysGen Q lam
            (ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta)) := by
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := jeffreys_density_meas_pos_deriv (Q := Q) (lam := lam)
    (beta := beta) hL_meas
  obtain ⟨hmem, hrn, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer_Ioi hlam
    strictConvexOn_jeffreysGen_Ioi (fun _ hx ↦ hasDerivAt_jeffreysGen hx) hr_meas hr_int hr_pos
    hr_norm hfDeriv_eq hLPstar hfPstar
  refine ⟨hmem, hrn.trans (Filter.Eventually.of_forall fun θ ↦
    ermFDROptimalDensity_jeffreysGenDerivInv L hlam beta θ), hmin⟩

/-- **Unconditional `EReal` unique minimizer for Jeffrey's divergence ERM-$f$DR regularization**:
$P_{Q, \boldsymbol{z}}^{(\mathrm{Jeff}, \lambda)}$ uniquely minimizes `ermFDRObjectiveFDiv` over
**all** $P \in \triangle_Q(\mathcal{M})$ with `Integrable L P`, without assuming
$\frac{\mathrm{d}P}{\mathrm{d}Q} > 0$ $Q$-a.e. or $Q$-integrability of `jeffreysGen ∘ rnDeriv`.
-/
theorem ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hr_int : Integrable (ermFDROptimalDensity L jeffreysGenDerivInv lam beta) Q)
    (hr_norm : ∫ θ, ermFDROptimalDensity L jeffreysGenDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ jeffreysGen
        ((ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    let Pstar := ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) -
          (beta + lam + L θ) / lam)) ∧
      ermFDRObjectiveFDiv L jeffreysGen Q lam Pstar =
        (ermFDRObjective L jeffreysGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L jeffreysGen Q lam Pstar ≤ ermFDRObjectiveFDiv L jeffreysGen Q lam P ∧
        (ermFDRObjectiveFDiv L jeffreysGen Q lam P =
          ermFDRObjectiveFDiv L jeffreysGen Q lam Pstar ↔ P = Pstar)) := by
  intro Pstar
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := jeffreys_density_meas_pos_deriv (Q := Q) (lam := lam)
    (beta := beta) hL_meas
  obtain ⟨hmem, hobj_eq, hmin⟩ := ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top
    hlam strictConvexOn_jeffreysGen_Ioi jeffreysGen_one fDivAtZero_jeffreysGen_eq_top
    (fun _ hx ↦ hasDerivAt_jeffreysGen hx) hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  have hrn := (toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
    (hr_pos.mono fun _ h ↦ h.le)).trans (Filter.Eventually.of_forall fun θ ↦
      ermFDROptimalDensity_jeffreysGenDerivInv L hlam beta θ)
  exact ⟨hmem, hrn, hobj_eq, hmin⟩

/-- **Unconditional `EReal` unique minimizer for Jeffrey's divergence under nonnegative risk**:
when $L$ is measurable and $Q$-almost everywhere nonnegative, both $Q$-integrability of the optimal
density and $P^\star$-integrability of $L$ hold automatically (since
$0 < r^\star(\theta) \le W_0(\exp((\beta + \lambda)/\lambda))^{-1}$ and
$\lambda(1 - r^\star \log r^\star) \le 2\lambda$), eliminating `hr_int` and `hLPstar`. -/
theorem ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer_of_nonneg
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L jeffreysGenDerivInv lam beta θ ∂Q = 1)
    (hfPstar : Integrable
      (fun θ ↦ jeffreysGen
        ((ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    let Pstar := ermFDROptimalMeasure Q L jeffreysGenDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ Real.exp (Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) -
          (beta + lam + L θ) / lam)) ∧
      ermFDRObjectiveFDiv L jeffreysGen Q lam Pstar =
        (ermFDRObjective L jeffreysGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L jeffreysGen Q lam Pstar ≤ ermFDRObjectiveFDiv L jeffreysGen Q lam P ∧
        (ermFDRObjectiveFDiv L jeffreysGen Q lam P =
          ermFDRObjectiveFDiv L jeffreysGen Q lam Pstar ↔ P = Pstar)) := by
  intro Pstar
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  obtain ⟨hr_meas, hr_pos, hfDeriv_eq⟩ := jeffreys_density_meas_pos_deriv (Q := Q) (lam := lam)
    (beta := beta) hL_meas
  have hPstar_prob : IsProbabilityMeasure Pstar :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int (hr_pos.mono fun _ h ↦ h.le) hr_norm
  have hPstar_ac : Pstar ≪ Q :=
    ermFDROptimalMeasure_absolutelyContinuous Q L jeffreysGenDerivInv lam beta
  have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le)
  set rstar := ermFDROptimalDensity L jeffreysGenDerivInv lam beta
  set C : ℝ := (Real.lambertW (Real.exp ((beta + lam) / lam)))⁻¹
  have hW0_pos : 0 < Real.lambertW (Real.exp ((beta + lam) / lam)) :=
    Real.lambertW_pos (Real.exp_pos _)
  have hr_le_C : ∀ᵐ θ ∂Q, rstar θ ≤ C := by
    filter_upwards [hL_nonneg] with θ hL0
    have harg_le : (beta + lam) / lam ≤ (beta + lam + L θ) / lam :=
      div_le_div_of_nonneg_right (by linarith) hlam.le
    have hexp_le : Real.exp ((beta + lam) / lam) ≤ Real.exp ((beta + lam + L θ) / lam) :=
      Real.exp_le_exp.mpr harg_le
    have hge0 : -Real.exp (-1) ≤ Real.exp ((beta + lam) / lam) :=
      (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos _).le
    have hgeθ : -Real.exp (-1) ≤ Real.exp ((beta + lam + L θ) / lam) := hge0.trans hexp_le
    have hW_le : Real.lambertW (Real.exp ((beta + lam) / lam)) ≤
        Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) :=
      Real.lambertW_monoOn hge0 hgeθ hexp_le
    dsimp only [rstar, C]
    rw [ermFDROptimalDensity_jeffreysGenDerivInv_eq_inv_lambertW L hlam beta θ]
    exact inv_anti₀ hW0_pos hW_le
  have hLr_bound : ∀ᵐ θ ∂Q, ‖rstar θ * L θ‖ ≤ 2 * lam + |beta + lam| * C := by
    filter_upwards [hL_nonneg, hr_pos, hfDeriv_eq, hr_le_C] with θ hL0 hr0 hfd hrC
    have hmul_nn : 0 ≤ rstar θ * L θ := mul_nonneg hr0.le hL0
    rw [Real.norm_of_nonneg hmul_nn]
    rw [jeffreysGenDeriv_apply] at hfd
    have hlog_inv : Real.log (rstar θ)⁻¹ ≤ (rstar θ)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    rw [Real.log_inv] at hlog_inv
    have hrlog : -rstar θ * Real.log (rstar θ) ≤ 1 := by
      have h1 : rstar θ * (-Real.log (rstar θ)) ≤ rstar θ * ((rstar θ)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hlog_inv hr0.le
      have h2 : rstar θ * ((rstar θ)⁻¹ - 1) = 1 - rstar θ := by
        field_simp [hr0.ne']
      linarith
    have hLr_eq : rstar θ * L θ =
        lam * (1 - rstar θ * Real.log (rstar θ)) - (beta + lam) * rstar θ := by
      have h1 : lam * (Real.log (rstar θ) + 1 - (rstar θ)⁻¹) = -(beta + L θ) := by
        rw [hfd]; field_simp [hlam.ne']
      have h2 : rstar θ * (lam * (Real.log (rstar θ) + 1 - (rstar θ)⁻¹)) =
          rstar θ * -(beta + L θ) := congrArg (rstar θ * ·) h1
      have h3 : rstar θ * (lam * (Real.log (rstar θ) + 1 - (rstar θ)⁻¹)) =
          lam * (rstar θ * Real.log (rstar θ)) + lam * rstar θ - lam := by
        field_simp [hr0.ne']
      rw [h3] at h2
      linarith [show rstar θ * -(beta + L θ) = -beta * rstar θ - rstar θ * L θ by ring,
        show (beta + lam) * rstar θ = beta * rstar θ + lam * rstar θ by ring,
        show lam * (1 - rstar θ * Real.log (rstar θ)) =
          lam - lam * (rstar θ * Real.log (rstar θ)) by ring]
    have hterm1 : lam * (1 - rstar θ * Real.log (rstar θ)) ≤ 2 * lam := by
      nlinarith
    have hterm2 : -(beta + lam) * rstar θ ≤ |beta + lam| * C := by
      calc -(beta + lam) * rstar θ ≤ |beta + lam| * rstar θ :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) hr0.le
        _ ≤ |beta + lam| * C := mul_le_mul_of_nonneg_left hrC (abs_nonneg _)
    linarith
  have hLr_int : Integrable (fun θ ↦ rstar θ * L θ) Q :=
    (integrable_const (2 * lam + |beta + lam| * C)).mono'
      (hr_meas.mul hL_meas).aestronglyMeasurable hLr_bound
  have hLPstar : Integrable L Pstar := by
    refine (integrable_rnDeriv_smul_iff hPstar_ac).mp (hLr_int.congr ?_)
    filter_upwards [hrn] with θ hθ
    dsimp only [Pstar, rstar] at hθ ⊢
    rw [smul_eq_mul, hθ]
  exact ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer hlam hL_meas hr_int hr_norm hLPstar
    hfPstar

omit [MeasurableSpace M] in
/-- The literal printed formula
$\exp(W_0(\exp(\frac{\beta + \lambda + L(\theta)}{\lambda}))
\frac{\beta + \lambda + L(\theta)}{\lambda})$ from the compiled text of Section III-D3 (with a
product in the exponent instead of a difference). -/
noncomputable def jeffreysPrintedDensity (L : M → ℝ) (lam beta : ℝ) (θ : M) : ℝ :=
  Real.exp (Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) *
    ((beta + lam + L θ) / lam))

omit [MeasurableSpace M] in
/-- Definitional formula for `jeffreysPrintedDensity`. -/
theorem jeffreysPrintedDensity_def (L : M → ℝ) (lam beta : ℝ) :
    jeffreysPrintedDensity L lam beta =
      fun θ ↦ Real.exp (Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) *
        ((beta + lam + L θ) / lam)) := by rfl

omit [MeasurableSpace M] in
/-- Evaluation of `jeffreysPrintedDensity` at $\theta$. -/
@[simp, grind =]
theorem jeffreysPrintedDensity_apply (L : M → ℝ) (lam beta : ℝ) (θ : M) :
    jeffreysPrintedDensity L lam beta θ =
      Real.exp (Real.lambertW (Real.exp ((beta + lam + L θ) / lam)) *
        ((beta + lam + L θ) / lam)) := by rfl

/-- **Counterexample to the printed product formula for Jeffrey's divergence optimal density**:
on the model space $\mathcal{M} = \mathbb{R}$ equipped with any reference probability measure $Q$
(e.g. $Q = \delta_0$), linear hypothesis map $h(\theta, x) = x \theta$, squared-error loss
$\ell(y_1, y_2) = (y_1 - y_2)^2$, dataset $\boldsymbol{z} = ((0, 0))$ (so
$\mathsf{L}_{\boldsymbol{z}}(\theta) = 0$ for all $\theta$), and regularization parameter
$\lambda = 1$, the unique normalizing multiplier is $\beta = 0 \in \mathcal{B}$, for which:
1. The true optimal density evaluates identically to $1$ and integrates to $1$ under $Q$.
2. The printed product formula `jeffreysPrintedDensity` evaluates identically to $e \neq 1$.
3. The printed density violates the first-order stationarity equation
   $\dot{f}(r(\theta)) = -(\beta + \mathsf{L}_{\boldsymbol{z}}(\theta))/\lambda$ and integrates to
   $e \neq 1$ under $Q$. -/
theorem jeffreysPrintedDensity_counterexample (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    let h : ℝ → ℝ → ℝ := fun θ x ↦ x * θ
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ (y₁ - y₂) ^ 2
    let z : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 0)
    let L : ℝ → ℝ := empiricalRisk h ℓ z
    (∀ θ : ℝ, L θ = 0) ∧
      (0 : ℝ) ∈ validBetaSet Q L jeffreysGenDerivInv 1 ∧
      (∀ θ : ℝ, ermFDROptimalDensity L jeffreysGenDerivInv 1 0 θ = 1) ∧
      ∫ θ, ermFDROptimalDensity L jeffreysGenDerivInv 1 0 θ ∂Q = 1 ∧
      (∀ θ : ℝ, jeffreysPrintedDensity L 1 0 θ = Real.exp 1) ∧
      (∀ θ : ℝ, jeffreysPrintedDensity L 1 0 θ ≠
        ermFDROptimalDensity L jeffreysGenDerivInv 1 0 θ) ∧
      (∀ θ : ℝ,
        jeffreysGenDeriv (jeffreysPrintedDensity L 1 0 θ) ≠ -(0 + L θ) / 1) ∧
      ∫ θ, jeffreysPrintedDensity L 1 0 θ ∂Q = Real.exp 1 ∧
      ∫ θ, jeffreysPrintedDensity L 1 0 θ ∂Q ≠ 1 := by
  dsimp only
  have hL : ∀ θ : ℝ, empiricalRisk (fun θ x : ℝ ↦ x * θ) (fun y₁ y₂ : ℝ ↦ (y₁ - y₂) ^ 2)
      (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) θ = 0 := by
    intro θ; simp [empiricalRisk_apply]
  have htrue : ∀ θ : ℝ, ermFDROptimalDensity
      (empiricalRisk (fun θ x : ℝ ↦ x * θ) (fun y₁ y₂ : ℝ ↦ (y₁ - y₂) ^ 2)
        (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))))
      jeffreysGenDerivInv 1 0 θ = 1 := by
    intro θ; rw [ermFDROptimalDensity_jeffreysGenDerivInv _ zero_lt_one, hL θ]
    norm_num [Real.lambertW_exp_one]
  have hprint : ∀ θ : ℝ, jeffreysPrintedDensity
      (empiricalRisk (fun θ x : ℝ ↦ x * θ) (fun y₁ y₂ : ℝ ↦ (y₁ - y₂) ^ 2)
        (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))))
      1 0 θ = Real.exp 1 := by
    intro θ; rw [jeffreysPrintedDensity_apply, hL θ]; norm_num [Real.lambertW_exp_one]
  have hexp_ne_one : Real.exp 1 ≠ 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  refine ⟨hL, ?_, htrue, ?_, hprint, ?_, ?_, ?_, ?_⟩
  · rw [mem_validBetaSet_iff]; intro θ _; exact jeffreysGenDerivInv_pos _
  · simp_rw [htrue]; simp [Measure.real]
  · intro θ; rw [hprint θ, htrue θ]; exact hexp_ne_one
  · intro θ
    rw [hprint θ, hL θ, jeffreysGenDeriv_apply, Real.log_exp]
    have hinv_lt : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)
    linarith
  · simp_rw [hprint]; simp [Measure.real]
  · simp_rw [hprint]; simp [Measure.real, hexp_ne_one]

/-- **Continuous joint non-vacuity witness for Jeffrey's ERM-$f$DR regularization**: on $[0, 1]$
with $Q = \mathrm{vol}|_{[0,1]}$, $L(\theta) = \theta^2$, and $\lambda = 1$, there exists a
normalizing multiplier $\beta \in [-3, 2]$ whose optimal measure $P^\star \neq Q$ strictly beats
$Q$ and uniquely minimizes `ermFDRObjectiveFDiv` over all $P \in \triangle_Q(\mathcal{M})$ with
`Integrable L P`. -/
theorem ermFDROptimalMeasure_jeffreys_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let h : ℝ → ℝ → ℝ := fun θ x ↦ x * θ
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ (y₁ - y₂) ^ 2
    let z : Fin 1 → ℝ × ℝ := fun _ ↦ (1, 0)
    let L : ℝ → ℝ := empiricalRisk h ℓ z
    ∃ beta : ℝ,
      let Pstar : Measure ℝ := ermFDROptimalMeasure Q L jeffreysGenDerivInv 1 beta
      IsProbabilityMeasure Q ∧ beta ∈ validBetaSet Q L jeffreysGenDerivInv 1 ∧
        Pstar ∈ acProbSimplex Q ∧ Pstar ≠ Q ∧
        ermFDRObjective L jeffreysGen Q 1 Pstar < ermFDRObjective L jeffreysGen Q 1 Q ∧
        ermFDRObjectiveFDiv L jeffreysGen Q 1 Pstar <
          ermFDRObjectiveFDiv L jeffreysGen Q 1 Q := by
  intro Q h ℓ z L
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  have hL : ∀ θ : ℝ, L θ = θ ^ 2 := fun θ ↦ by simp [L, h, ℓ, z, empiricalRisk_apply]
  have hL_meas : Measurable L := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]; fun_prop
  have hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ :=
    Filter.Eventually.of_forall fun θ ↦ by rw [hL θ]; positivity
  set Φ : ℝ → ℝ := fun t ↦ ∫ θ, ermFDROptimalDensity L jeffreysGenDerivInv 1 t θ ∂Q
  have hΦ_int : ∀ t : ℝ, Integrable (ermFDROptimalDensity L jeffreysGenDerivInv 1 t) Q := by
    intro t
    have hcont : Continuous (ermFDROptimalDensity L jeffreysGenDerivInv 1 t) := by
      rw [show ermFDROptimalDensity L jeffreysGenDerivInv 1 t =
          fun θ ↦ jeffreysGenDerivInv (-(t + θ ^ 2) / 1) from
        funext fun θ ↦ by rw [ermFDROptimalDensity_apply, hL θ]]
      exact continuous_jeffreysGenDerivInv.comp (by fun_prop)
    exact hcont.continuousOn.integrableOn_Icc
  have hΦ_cont : ContinuousOn Φ (Set.Icc (-3 : ℝ) 2) := by
    set K := Set.Icc (-3 : ℝ) 3
    have huc := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc : IsCompact K).uniformContinuousOn_of_continuous
        continuous_jeffreysGenDerivInv.continuousOn)
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun s' hs' hdist ↦ ?_⟩
    have hmem_K : ∀ t ∈ Set.Icc (-3 : ℝ) 2, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        -(t + L θ) / 1 ∈ K := fun t ht θ hθ ↦ by
      rw [hL θ]
      refine ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2, hθ.1, hθ.2]
    have hpt_le : ∀ᵐ θ ∂Q,
        ‖ermFDROptimalDensity L jeffreysGenDerivInv 1 s' θ -
          ermFDROptimalDensity L jeffreysGenDerivInv 1 s θ‖ ≤ ε / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      have hd : dist (-(s' + L θ) / 1) (-(s + L θ) / 1) < δ := by
        rw [Real.dist_eq] at hdist ⊢
        rwa [show -(s' + L θ) / 1 - -(s + L θ) / 1 = -(s' - s) by ring, abs_neg]
      have hlt := hδ _ (hmem_K s' hs' θ hθ) _ (hmem_K s hs θ hθ) hd
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
      rw [ermFDROptimalDensity_apply, ermFDROptimalDensity_apply]
      exact hlt.le
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    dsimp [Φ]
    rw [← integral_sub (hΦ_int s') (hΦ_int s)]
    calc ‖∫ θ, (ermFDROptimalDensity L jeffreysGenDerivInv 1 s' θ -
            ermFDROptimalDensity L jeffreysGenDerivInv 1 s θ) ∂Q‖
        ≤ ∫ θ, ‖ermFDROptimalDensity L jeffreysGenDerivInv 1 s' θ -
            ermFDROptimalDensity L jeffreysGenDerivInv 1 s θ‖ ∂Q :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (ε / 2) ∂Q :=
          integral_mono_ae ((hΦ_int s').sub (hΦ_int s)).norm (integrable_const _) hpt_le
      _ = ε / 2 := by simp [Measure.real]
      _ < ε := half_lt_self hε
  have hΦ_neg3 : 1 ≤ Φ (-3) := by
    have hpt : ∀ᵐ θ ∂Q, (1 : ℝ) ≤ ermFDROptimalDensity L jeffreysGenDerivInv 1 (-3) θ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      have h2_lt : jeffreysGenDeriv 2 < 2 := by
        rw [jeffreysGenDeriv_apply]
        linarith [Real.log_two_lt_d9]
      have hle_u : jeffreysGenDeriv 2 ≤ -((-3 : ℝ) + L θ) / 1 := by
        rw [hL θ]
        nlinarith [hθ.1, hθ.2, h2_lt]
      have h1_le : (1 : ℝ) ≤ 2 := by norm_num
      have h2_eq : (2 : ℝ) = jeffreysGenDerivInv (jeffreysGenDeriv 2) :=
        (jeffreysGenDerivInv_jeffreysGenDeriv zero_lt_two).symm
      rw [ermFDROptimalDensity_apply]
      exact h1_le.trans (h2_eq ▸ strictMono_jeffreysGenDerivInv.monotone hle_u)
    calc (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂Q := by simp [Measure.real]
      _ ≤ Φ (-3) := integral_mono_ae (integrable_const 1) (hΦ_int (-3)) hpt
  have hΦ_2 : Φ 2 ≤ 1 := by
    have hpt : ∀ᵐ θ ∂Q, ermFDROptimalDensity L jeffreysGenDerivInv 1 2 θ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      have hhalf_gt : -2 < jeffreysGenDeriv (1 / 2) := by
        rw [jeffreysGenDeriv_apply, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, inv_inv]
        linarith [Real.log_two_lt_d9]
      have hle_u : -((2 : ℝ) + L θ) / 1 ≤ jeffreysGenDeriv (1 / 2) := by
        rw [hL θ]
        nlinarith [hθ.1, hθ.2, hhalf_gt]
      have hhalf_eq : jeffreysGenDerivInv (jeffreysGenDeriv (1 / 2)) = (1 / 2 : ℝ) :=
        jeffreysGenDerivInv_jeffreysGenDeriv (by norm_num)
      have hinv_le : jeffreysGenDerivInv (jeffreysGenDeriv (1 / 2)) ≤ 1 := by
        rw [hhalf_eq]
        norm_num
      rw [ermFDROptimalDensity_apply]
      exact (strictMono_jeffreysGenDerivInv.monotone hle_u).trans hinv_le
    calc Φ 2 ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
        integral_mono_ae (hΦ_int 2) (integrable_const 1) hpt
      _ = 1 := by simp [Measure.real]
  obtain ⟨beta, _, hr_norm⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ 2) hΦ_cont ⟨hΦ_2, hΦ_neg3⟩
  refine ⟨beta, ?_⟩
  intro Pstar
  have hbeta : beta ∈ validBetaSet Q L jeffreysGenDerivInv 1 := by
    rw [mem_validBetaSet_iff]
    intro _ _
    exact jeffreysGenDerivInv_pos _
  have hr_cont : Continuous (ermFDROptimalDensity L jeffreysGenDerivInv 1 beta) := by
    rw [show ermFDROptimalDensity L jeffreysGenDerivInv 1 beta =
        fun θ ↦ jeffreysGenDerivInv (-(beta + θ ^ 2) / 1) from
      funext fun θ ↦ by rw [ermFDROptimalDensity_apply, hL θ]]
    exact continuous_jeffreysGenDerivInv.comp (by fun_prop)
  have hr_meas : Measurable (ermFDROptimalDensity L jeffreysGenDerivInv 1 beta) :=
    hr_cont.measurable
  have hr_pos : ∀ θ : ℝ, 0 < ermFDROptimalDensity L jeffreysGenDerivInv 1 beta θ := fun θ ↦ by
    rw [ermFDROptimalDensity_apply]
    exact jeffreysGenDerivInv_pos _
  have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
    (Filter.Eventually.of_forall fun θ ↦ (hr_pos θ).le)
  have hfPstar : Integrable (fun θ ↦ jeffreysGen (Pstar.rnDeriv Q θ).toReal) Q := by
    have hae : (fun θ ↦ jeffreysGen (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ jeffreysGen (ermFDROptimalDensity L jeffreysGenDerivInv 1 beta θ) := by
      filter_upwards [hrn] with θ hθ
      dsimp only [Pstar] at *
      rw [hθ]
    have hcont_f : Continuous
        (fun θ : ℝ ↦ jeffreysGen (ermFDROptimalDensity L jeffreysGenDerivInv 1 beta θ)) := by
      rw [jeffreysGen_def]
      exact (Real.continuous_mul_log.comp hr_cont).sub
        (hr_cont.log fun θ ↦ (hr_pos θ).ne')
    exact hcont_f.continuousOn.integrableOn_Icc.congr_fun_ae hae.symm
  obtain ⟨hmem, _, hobj_eq, hmin⟩ := ermFDROptimalMeasure_jeffreys_fDiv_isUniqueMinimizer_of_nonneg
    zero_lt_one hL_meas hL_nonneg hr_norm hfPstar
  have hr_anti :
      StrictAntiOn (ermFDROptimalDensity L jeffreysGenDerivInv 1 beta) (Set.Icc 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    rw [ermFDROptimalDensity_apply, ermFDROptimalDensity_apply, hL θ₁, hL θ₂]
    refine strictMono_jeffreysGenDerivInv ?_
    nlinarith [hθ₁.1, hθ₂.1]
  have hne : Pstar ≠ Q := ne_volume_restrict_Icc_of_strictAnti zero_lt_one hr_anti hrn
  have hLQ : Integrable L Q := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  obtain ⟨hQ_le, hQ_eq_iff⟩ := hmin Q (self_mem_acProbSimplex Q) hLQ
  have hlt_fDiv : ermFDRObjectiveFDiv L jeffreysGen Q 1 Pstar <
      ermFDRObjectiveFDiv L jeffreysGen Q 1 Q :=
    lt_of_le_of_ne hQ_le fun heq ↦ hne (hQ_eq_iff.mp heq.symm).symm
  have hQ_eq : ermFDRObjectiveFDiv L jeffreysGen Q 1 Q =
      (ermFDRObjective L jeffreysGen Q 1 Q : EReal) := by
    rw [ermFDRObjectiveFDiv_self jeffreysGen_one, ermFDRObjective_self jeffreysGen_one]
  have hlt_real :
      ermFDRObjective L jeffreysGen Q 1 Pstar < ermFDRObjective L jeffreysGen Q 1 Q := by
    rw [hobj_eq, hQ_eq, EReal.coe_lt_coe_iff] at hlt_fDiv
    exact hlt_fDiv
  exact ⟨hQ_prob, hbeta, hmem, hne, hlt_real, hlt_fDiv⟩

end Papers.arxiv_2402_00501
