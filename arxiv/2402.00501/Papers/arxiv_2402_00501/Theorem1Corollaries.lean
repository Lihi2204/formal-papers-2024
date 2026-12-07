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

public import Papers.arxiv_2402_00501.OptimalMeasure

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Theorem 1 Formulations, Lebesgue-Integral Optimality, and Corollary 1

This module continues Section III-C of `arXiv:2402.00501v2` (Theorem 1 `\label{Theo_f_ERMRadNik}`
and Corollary 1 `\label{coro_mutuallyAbsCont}`): topological-support formulations on hereditarily
Lindelöf spaces, automatic risk and $f$-divergence integrability for `Set.Ici 0` generators
without assuming `Integrable L Q`, unconditional global optimality over **all**
$P \in \triangle_Q(\mathcal{M})$ via `ermFDRObjectiveLIntegral`, a counterexample and Case-1
repaired integrability-guarded formulations for `Set.Ioi 0` generators with $f(0^+) = +\infty$
(`InformationTheory.fDivAtZero f = ⊤`), mutual absolute continuity ($P^\star \ll Q$ and
$Q \ll P^\star$), topological support equality ($\mathrm{supp}\,P^\star = \mathrm{supp}\,Q$), and
continuous joint non-vacuity witnesses on $[0, 1]$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_00501.theo_f_ERMRadNik_on_support`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_on_support`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_on_support_of_fDivAtZero_eq_top`:
  topological-support formulations of Theorem 1 in real Bochner and extended-real `EReal` forms.
- `Papers.arxiv_2402_00501.integrable_risk_and_gen_optimalMeasure_of_Ici`,
  `Papers.arxiv_2402_00501.integrable_risk_and_gen_optimalMeasure_of_integrable_risk`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_fDiv_of_integrable_risk_of_fDivAtZero_eq_top`:
  automatic $P^\star$-integrability of $L$ and $Q$-integrability of
  $f \circ \frac{\mathrm{d}P^\star}{\mathrm{d}Q}$ (unconditionally for `Set.Ici 0` generators
  without `Integrable L Q`, and under `Integrable L Q` for `Set.Ioi 0` generators).
- `Papers.arxiv_2402_00501.ermFDROptimalMeasure_lintegral_isUniqueMinimizer`,
  `Papers.arxiv_2402_00501.ermFDROptimalMeasure_lintegral_isUniqueMinimizer_of_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_on_support`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_on_support_of_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_lintegral_of_integrable_risk_of_fDivAtZero_eq_top`:
  unique optimality over all $P \in \triangle_Q(\mathcal{M})$ with zero `Integrable L P`
  hypothesis for measurable $Q$-a.e. nonnegative empirical risks.
- `Papers.arxiv_2402_00501.theo_f_ERMRadNik_Ioi_counterexample`:
  concrete counterexample showing that when $f$ is strictly convex only on $(0, \infty)$ with
  $f(0^+) = +\infty$ (`fDivAtZero f = ⊤`), the literal hypotheses of Theorem 1 do not guarantee
  finiteness or uniqueness over $\triangle_Q(\mathcal{M})$.
- `Papers.arxiv_2402_00501.coro_mutuallyAbsCont`,
  `Papers.arxiv_2402_00501.coro_mutuallyAbsCont_on_support`,
  `Papers.arxiv_2402_00501.support_ermFDROptimalMeasure_eq`,
  `Papers.arxiv_2402_00501.support_ermFDROptimalMeasure_eq_on_support`: Corollary 1 mutual
  absolute continuity and topological support preservation.
- `Papers.arxiv_2402_00501.ermFDROptimalMeasure_nonvacuity_continuous`,
  `Papers.arxiv_2402_00501.theo_f_ERMRadNik_nonvacuity_continuous`: continuous joint non-vacuity
  witnesses on $[0, 1]$ with Lebesgue reference measure.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section III-C
(Theorem 1 `\label{Theo_f_ERMRadNik}`, Eqs. `\label{EqDefSetB}`–`\label{EqGenpdffDv}`, Corollary 1
`\label{coro_mutuallyAbsCont}`).

## Formalization Notes

When $f : (0, \infty) \to \mathbb{R}$ satisfies $f(0^+) = +\infty$
(`InformationTheory.fDivAtZero f = ⊤`), Theorem 1 (`\label{Theo_f_ERMRadNik}`,
`ISIT_2024a__Arxiv_V2.tex:370-393`) requires an integrability condition such as
`Integrable L Pstar` and `Integrable (f ∘ rnDeriv Pstar Q) Q` (or `Integrable L Q`); see
`Papers.arxiv_2402_00501.theo_f_ERMRadNik_Ioi_counterexample` and
`Papers/arxiv_2402_00501/README.md`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

variable {M : Type*} [MeasurableSpace M]

/-! ### Topological-Support Formulations of Theorem 1 -/

private lemma optimalDensity_pos_and_deriv_ae [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} {L : M → ℝ} {fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam) :
    (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      (∀ᵐ θ ∂Q,
        fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam) := by
  refine ⟨ermFDROptimalDensity_pos_ae_of_mem_validBetaSet hbeta, ?_⟩
  filter_upwards [Q.support_mem_ae] with θ hθ
  rw [ermFDROptimalDensity_apply]; exact hinv θ hθ

private lemma support_tuple_of_minimizer [TopologicalSpace M] [HereditarilyLindelofSpace M]
    (Q : Measure M) [SigmaFinite Q] {L : M → ℝ} {f : ℝ → ℝ} {fDeriv fDerivInv : ℝ → ℝ}
    {lam beta : ℝ} {ObjVal : EReal} {P : Prop}
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hmin_fn : (∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) →
      (∀ᵐ θ ∂Q,
        fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam) →
      ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
        ObjVal = (ermFDRObjective L f Q lam
          (ermFDROptimalMeasure Q L fDerivInv lam beta) : EReal) ∧ P) :
    let Pstar := ermFDROptimalMeasure Q L fDerivInv lam beta
    Pstar ∈ acProbSimplex Q ∧
      (∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧ P := by
  obtain ⟨hr_pos, hfDeriv_eq⟩ := optimalDensity_pos_and_deriv_ae hinv hbeta
  obtain ⟨hmem, _, hP⟩ := hmin_fn hr_pos hfDeriv_eq
  exact ⟨hmem,
    fun θ hθ ↦ by rw [ermFDROptimalDensity_apply]; exact mem_validBetaSet_iff.mp hbeta θ hθ,
    toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le), hP⟩

private lemma convexOn_supporting_line_of_hasDerivAt {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ S f) {x y f' : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hderiv : HasDerivAt f f' x) :
    f x + f' * (y - x) ≤ f y := by
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hsl := hf.slope_le_of_hasDerivAt hy hx hlt hderiv
    rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp
  · have hsl := hf.le_slope_of_hasDerivAt hx hy hgt hderiv
    rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

/-- **Automatic risk and $f$-divergence integrability for `Set.Ici 0` generators without
assuming `Integrable L Q`**: whenever $f : [0, \infty) \to \mathbb{R}$ is convex on $[0, \infty)$
with $f(1) = 0$, $L$ is $Q$-a.e. nonnegative, and $r^\star$ is measurable, $Q$-a.e. positive,
integrates to $1$, and solves $\dot{f}(r^\star(\theta)) = -(\beta + L(\theta)) / \lambda$
$Q$-a.e., both `Integrable L Pstar` and `Integrable (fun θ ↦ f (Pstar.rnDeriv Q θ).toReal) Q`
follow automatically via the supporting line of $f$ at $r^\star(\theta)$ evaluated at $0$, even
when `¬ Integrable L Q`. -/
theorem integrable_risk_and_gen_optimalMeasure_of_Ici
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam) :
    Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta) ∧
      Integrable
        (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q := by
  set Pstar := ermFDROptimalMeasure Q L fDerivInv lam beta
  set rstar := ermFDROptimalDensity L fDerivInv lam beta
  set a := InformationTheory.fDivSubgrad f
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  have hPstar_ac := ermFDROptimalMeasure_absolutelyContinuous Q L fDerivInv lam beta
  have hPstar_sf : SigmaFinite Pstar := by
    dsimp only [Pstar]; rw [ermFDROptimalMeasure_def]; infer_instance
  have hrstar_ae := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le)
  have hf_cvx_Ioi : ConvexOn ℝ (Set.Ioi 0) f :=
    hf_cvx.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  set g : M → ℝ := fun θ ↦ lam * f 0 - (beta + lam * a) * rstar θ + lam * a
  have hg_int : Integrable g Q :=
    ((integrable_const (lam * f 0)).sub (hr_int.const_mul (beta + lam * a))).add
      (integrable_const (lam * a))
  have hbound : ∀ᵐ θ ∂Q,
      0 ≤ L θ * rstar θ ∧ 0 ≤ lam * (f (rstar θ) - a * (rstar θ - 1)) ∧
        L θ * rstar θ + lam * (f (rstar θ) - a * (rstar θ - 1)) ≤ g θ := by
    filter_upwards [hL_nonneg, hr_pos, hfDeriv_eq] with θ hL0 hpos hfd
    have hsup := convexOn_supporting_line_of_hasDerivAt hf_cvx hpos.le (Set.mem_Ici.mpr le_rfl)
      (hderiv _ hpos)
    rw [hfd] at hsup
    have hmul : lam * (f (rstar θ) + (-(beta + L θ) / lam) * (0 - rstar θ)) ≤ lam * f 0 :=
      mul_le_mul_of_nonneg_left hsup hlam.le
    have hid : lam * (f (rstar θ) + (-(beta + L θ) / lam) * (0 - rstar θ)) =
        lam * f (rstar θ) + (beta + L θ) * rstar θ := by field_simp [hlam.ne']; ring
    refine ⟨mul_nonneg hL0 hpos.le,
      mul_nonneg hlam.le (sub_nonneg.mpr (InformationTheory.fDivSubgrad_spec hf_cvx_Ioi hf1 hpos)),
      ?_⟩
    dsimp only [g]; linarith
  have hLrstar_int : Integrable (fun θ ↦ L θ * rstar θ) Q := by
    refine hg_int.mono' (hL_meas.aestronglyMeasurable.mul hr_meas.aestronglyMeasurable) ?_
    filter_upwards [hbound] with θ ⟨h1, _, h3⟩
    rw [Real.norm_of_nonneg h1]; linarith
  have hLPstar : Integrable L Pstar := by
    refine (integrable_rnDeriv_smul_iff hPstar_ac).mp (hLrstar_int.congr ?_)
    filter_upwards [hrstar_ae] with θ hθ
    dsimp at hθ ⊢; rw [hθ, mul_comm]
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf_cvx_Ioi.continuousOn_interior
  let f_pos : ℝ → ℝ := fun x ↦ if 0 < x then f x else 0
  have hf_pos_meas : Measurable f_pos :=
    hf_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hf_rstar_meas : AEStronglyMeasurable (fun θ ↦ f (rstar θ)) Q := by
    refine (hf_pos_meas.comp hr_meas).aestronglyMeasurable.congr ?_
    filter_upwards [hr_pos] with θ hpos
    dsimp only [Function.comp_def, f_pos]; split_ifs; rfl
  have hsh_int : Integrable (fun θ ↦ lam * (f (rstar θ) - a * (rstar θ - 1))) Q := by
    refine hg_int.mono' ((hf_rstar_meas.sub
      ((hr_meas.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul a)).const_mul lam) ?_
    filter_upwards [hbound] with θ ⟨_, h2, h3⟩
    rw [Real.norm_of_nonneg h2]; linarith
  have hsub_int : Integrable (fun θ ↦ f (rstar θ) - a * (rstar θ - 1)) Q :=
    (hsh_int.const_mul lam⁻¹).congr (Filter.Eventually.of_forall fun θ ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul])
  have hf_rstar_int : Integrable (fun θ ↦ f (rstar θ)) Q :=
    (hsub_int.add ((hr_int.sub (integrable_const (1 : ℝ))).const_mul a)).congr
      (Filter.Eventually.of_forall fun θ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  exact ⟨hLPstar, hf_rstar_int.congr (hrstar_ae.mono fun θ hθ ↦ by dsimp at hθ ⊢; rw [hθ])⟩

/-- **Automatic risk and $f$-divergence integrability for the optimal measure**: whenever $L$ is
$Q$-almost everywhere nonnegative and $Q$-integrable, and the optimal density $r^\star$ is
measurable, $Q$-integrable, $Q$-almost everywhere positive, and solves
$\dot{f}(r^\star(\theta)) = -(\beta + L(\theta)) / \lambda$ $Q$-almost everywhere, both
`Integrable L Pstar` and `Integrable (fun θ ↦ f ((Pstar.rnDeriv Q θ).toReal)) Q` follow
automatically via convexity of $f$ at $1$. -/
theorem integrable_risk_and_gen_optimalMeasure_of_integrable_risk
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) (hLQ : Integrable L Q)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam beta) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam) :
    Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta) ∧
      Integrable
        (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q := by
  set Pstar := ermFDROptimalMeasure Q L fDerivInv lam beta
  set rstar := ermFDROptimalDensity L fDerivInv lam beta
  set a := InformationTheory.fDivSubgrad f
  have hPstar_ac := ermFDROptimalMeasure_absolutelyContinuous Q L fDerivInv lam beta
  have hPstar_sf : SigmaFinite Pstar := by
    dsimp only [Pstar]; rw [ermFDROptimalMeasure_def]; infer_instance
  have hrstar_ae := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hr_pos.mono fun _ h ↦ h.le)
  set g : M → ℝ := fun θ ↦ L θ + (beta + lam * a) * (1 - rstar θ)
  have hg_int : Integrable g Q :=
    hLQ.add (((integrable_const (1 : ℝ)).sub hr_int).const_mul (beta + lam * a))
  have hbound : ∀ᵐ θ ∂Q,
      0 ≤ L θ * rstar θ ∧ 0 ≤ lam * (f (rstar θ) - a * (rstar θ - 1)) ∧
        L θ * rstar θ + lam * (f (rstar θ) - a * (rstar θ - 1)) ≤ g θ := by
    filter_upwards [hL_nonneg, hr_pos, hfDeriv_eq] with θ hL0 hpos hfd
    have hsup := convexOn_supporting_line_of_hasDerivAt hf_cvx hpos
      (Set.mem_Ioi.mpr zero_lt_one) (hderiv _ hpos)
    rw [hf1, hfd] at hsup
    have hmul : lam * (f (rstar θ) + (-(beta + L θ) / lam) * (1 - rstar θ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam.le hsup
    have hid : lam * (f (rstar θ) + (-(beta + L θ) / lam) * (1 - rstar θ)) =
        lam * f (rstar θ) - (beta + L θ) * (1 - rstar θ) := by field_simp [hlam.ne']; ring
    refine ⟨mul_nonneg hL0 hpos.le,
      mul_nonneg hlam.le (sub_nonneg.mpr (InformationTheory.fDivSubgrad_spec hf_cvx hf1 hpos)), ?_⟩
    dsimp only [g]; linarith
  have hLrstar_int : Integrable (fun θ ↦ L θ * rstar θ) Q := by
    refine hg_int.mono' (hLQ.aestronglyMeasurable.mul hr_meas.aestronglyMeasurable) ?_
    filter_upwards [hbound] with θ ⟨h1, _, h3⟩
    rw [Real.norm_of_nonneg h1]; linarith
  have hLPstar : Integrable L Pstar := by
    refine (integrable_rnDeriv_smul_iff hPstar_ac).mp (hLrstar_int.congr ?_)
    filter_upwards [hrstar_ae] with θ hθ
    dsimp at hθ ⊢; rw [hθ, mul_comm]
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf_cvx.continuousOn_interior
  let f_pos : ℝ → ℝ := fun x ↦ if 0 < x then f x else 0
  have hf_pos_meas : Measurable f_pos :=
    hf_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hf_rstar_meas : AEStronglyMeasurable (fun θ ↦ f (rstar θ)) Q := by
    refine (hf_pos_meas.comp hr_meas).aestronglyMeasurable.congr ?_
    filter_upwards [hr_pos] with θ hpos
    dsimp only [Function.comp_def, f_pos]; split_ifs; rfl
  have hsh_int : Integrable (fun θ ↦ lam * (f (rstar θ) - a * (rstar θ - 1))) Q := by
    refine hg_int.mono' ((hf_rstar_meas.sub
      ((hr_meas.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul a)).const_mul lam) ?_
    filter_upwards [hbound] with θ ⟨_, h2, h3⟩
    rw [Real.norm_of_nonneg h2]; linarith
  have hsub_int : Integrable (fun θ ↦ f (rstar θ) - a * (rstar θ - 1)) Q :=
    (hsh_int.const_mul lam⁻¹).congr (Filter.Eventually.of_forall fun θ ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul])
  have hf_rstar_int : Integrable (fun θ ↦ f (rstar θ)) Q :=
    (hsub_int.add ((hr_int.sub (integrable_const (1 : ℝ))).const_mul a)).congr
      (Filter.Eventually.of_forall fun θ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  exact ⟨hLPstar, hf_rstar_int.congr (hrstar_ae.mono fun θ hθ ↦ by dsimp at hθ ⊢; rw [hθ])⟩

/-- **Topological-support formulation of the ERM-$f$DR solution** for `Set.Ici 0` generators:
derives `hr_int`, `hLPstar`, and `hfPstar` automatically from `hL_meas`, `hL_nonneg`, `hf1`,
`hf_strict`, and `hr_norm` without requiring `Integrable L Q`. -/
theorem theo_f_ERMRadNik_on_support [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      (∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable L P → Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjective L f Q lam P ∧
        (ermFDRObjective L f Q lam P =
          ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) := by
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  obtain ⟨hr_pos, hfDeriv_eq⟩ := optimalDensity_pos_and_deriv_ae hinv hbeta
  obtain ⟨hLPstar, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_Ici hlam
    hf_strict.convexOn hf1 hderiv hL_meas hL_nonneg hr_meas hr_pos hr_norm hfDeriv_eq
  obtain ⟨hmem, hrn, hmin⟩ := ermFDROptimalMeasure_isUniqueMinimizer hlam hf_strict hderiv
    hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  exact ⟨hmem,
    fun θ hθ ↦ by rw [ermFDROptimalDensity_apply]; exact mem_validBetaSet_iff.mp hbeta θ hθ,
    hrn, hmin⟩

/-- **Extended-real `EReal` topological-support formulation for right-continuous `Set.Ici 0`
generators**: derives `hr_int`, `hLPstar`, and `hfPstar` automatically without `Integrable L Q`. -/
theorem theo_f_ERMRadNik_fDiv_on_support [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      (∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjectiveFDiv L f Q lam P ∧
        (ermFDRObjectiveFDiv L f Q lam P =
          ermFDRObjectiveFDiv L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) :=
  support_tuple_of_minimizer Q hinv hbeta hr_meas fun hr_pos hfDeriv_eq ↦
    let hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
    let ⟨hLPstar, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_Ici hlam
      hf_strict.convexOn hf1 hderiv hL_meas hL_nonneg hr_meas hr_pos hr_norm hfDeriv_eq
    ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam hf_strict hf1 hcont0 hderiv hr_meas hr_int
      hr_pos hr_norm hfDeriv_eq hLPstar hfPstar

/-- **Case-1 repaired `EReal` topological-support formulation for boundary-infinite generators
(`fDivAtZero f = ⊤`)**: requires `hLPstar` and `hfPstar` (since literal hypotheses without
integrability fail when $f(0^+) = +\infty$; see `theo_f_ERMRadNik_Ioi_counterexample`), while
deriving `hr_int` automatically from `hr_norm`. -/
theorem theo_f_ERMRadNik_fDiv_on_support_of_fDivAtZero_eq_top
    [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf0 : InformationTheory.fDivAtZero f = ⊤)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      (∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjectiveFDiv L f Q lam P ∧
        (ermFDRObjectiveFDiv L f Q lam P =
          ermFDRObjectiveFDiv L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) :=
  support_tuple_of_minimizer Q hinv hbeta hr_meas fun hr_pos hfDeriv_eq ↦
    ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top hlam hf_strict hf1 hf0 hderiv
      hr_meas (integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm)
      hr_pos hr_norm hfDeriv_eq hLPstar hfPstar

/-- **Case-1 repaired topological-support ERM-$f$DR optimality for boundary-infinite generators
(`fDivAtZero f = ⊤`) under $Q$-integrable nonnegative empirical risk**: derives `hr_int`,
`hLPstar`, and `hfPstar` automatically from `hL_nonneg` and `hLQ`. -/
theorem theo_f_ERMRadNik_fDiv_of_integrable_risk_of_fDivAtZero_eq_top
    [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf0 : InformationTheory.fDivAtZero f = ⊤)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) (hLQ : Integrable L Q) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      (∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjectiveFDiv L f Q lam P ∧
        (ermFDRObjectiveFDiv L f Q lam P =
          ermFDRObjectiveFDiv L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) := by
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  obtain ⟨hr_pos, hfDeriv_eq⟩ := optimalDensity_pos_and_deriv_ae hinv hbeta
  obtain ⟨hLPstar, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_integrable_risk hlam
    hf_strict.convexOn hf1 hderiv hL_nonneg hLQ hr_meas hr_int hr_pos hfDeriv_eq
  exact theo_f_ERMRadNik_fDiv_on_support_of_fDivAtZero_eq_top hlam hf_strict hf1 hf0 hderiv hinv
    hbeta hr_meas hr_norm hLPstar hfPstar

/-! ### Unconditional Lebesgue-Integral Optimality over All `acProbSimplex Q` -/

private lemma lintegral_isUniqueMinimizer_of_fDiv {Q Pstar : Measure M}
    {L : M → ℝ} {f : ℝ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hLPstar : Integrable L Pstar)
    (hfDiv_min : Pstar ∈ acProbSimplex Q ∧
      ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
        (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar))) :
    Pstar ∈ acProbSimplex Q ∧
      ermFDRObjectiveLIntegral L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L f Q lam Pstar ≤ ermFDRObjectiveLIntegral L f Q lam P ∧
        (ermFDRObjectiveLIntegral L f Q lam P = ermFDRObjectiveLIntegral L f Q lam Pstar ↔
          P = Pstar)) := by
  obtain ⟨hPstar_mem, hPstar_fDiv_eq, hmin⟩ := hfDiv_min
  obtain ⟨_, hPstar_ac⟩ := mem_acProbSimplex_iff.mp hPstar_mem
  have hPstar_lint_eq :
      ermFDRObjectiveLIntegral L f Q lam Pstar = ermFDRObjectiveFDiv L f Q lam Pstar :=
    ermFDRObjectiveLIntegral_eq_fDiv f lam hLPstar (hPstar_ac.ae_le hL_nonneg)
  have hPstar_eq :
      ermFDRObjectiveLIntegral L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) :=
    hPstar_lint_eq.trans hPstar_fDiv_eq
  refine ⟨hPstar_mem, hPstar_eq, fun P hP ↦ ?_⟩
  obtain ⟨_, hPQ⟩ := mem_acProbSimplex_iff.mp hP
  have hLP_nonneg : ∀ᵐ θ ∂P, 0 ≤ L θ := hPQ.ae_le hL_nonneg
  by_cases hLP : Integrable L P
  · rw [ermFDRObjectiveLIntegral_eq_fDiv f lam hLP hLP_nonneg, hPstar_lint_eq]
    exact hmin P hP hLP
  · have hP_top : ermFDRObjectiveLIntegral L f Q lam P = ⊤ :=
      ermFDRObjectiveLIntegral_eq_top_of_not_integrable f hlam.le hL_meas hLP_nonneg hLP
    rw [hP_top, hPstar_eq]
    refine ⟨le_top, ⟨fun htop ↦ absurd htop.symm (EReal.coe_ne_top _), fun hEq ↦ ?_⟩⟩
    subst hEq
    exact absurd hP_top (hPstar_eq ▸ EReal.coe_ne_top _)

/-- **Unconditional Lebesgue-integral unique minimizer for right-continuous `Set.Ici 0`
generators**: for any measurable $Q$-a.e. nonnegative risk $L$,
$P^\star = P_{Q, \boldsymbol{z}}^{(f, \lambda)}$ uniquely minimizes `ermFDRObjectiveLIntegral`
over **all** $P \in \triangle_Q(\mathcal{M})$ without assuming `Integrable L Q`, `Integrable L P`,
`Integrable L Pstar`, `Integrable (f ∘ rnDeriv Pstar Q) Q`, or `Integrable rstar Q`. -/
theorem ermFDROptimalMeasure_lintegral_isUniqueMinimizer
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) =
        (ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjectiveLIntegral L f Q lam P ∧
        (ermFDRObjectiveLIntegral L f Q lam P =
          ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) :=
  let hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  let ⟨hLPstar, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_Ici hlam
    hf_strict.convexOn hf1 hderiv hL_meas hL_nonneg hr_meas hr_pos hr_norm hfDeriv_eq
  lintegral_isUniqueMinimizer_of_fDiv hlam hL_meas hL_nonneg hLPstar
    (ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam hf_strict hf1 hcont0 hderiv hr_meas hr_int
      hr_pos hr_norm hfDeriv_eq hLPstar hfPstar)

/-- **Case-1 repaired Lebesgue-integral unique minimizer for boundary-infinite generators**:
for any measurable $Q$-a.e. nonnegative risk $L$ and $f$ with `InformationTheory.fDivAtZero f = ⊤`,
assuming `hLPstar` and `hfPstar` (required in the $f(0^+) = +\infty$ regime; see
`theo_f_ERMRadNik_Ioi_counterexample`), $P^\star = P_{Q, \boldsymbol{z}}^{(f, \lambda)}$ uniquely
minimizes `ermFDRObjectiveLIntegral` over **all** $P \in \triangle_Q(\mathcal{M})$ without
assuming `Integrable L P` or `hr_int`. -/
theorem ermFDROptimalMeasure_lintegral_isUniqueMinimizer_of_fDivAtZero_eq_top
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf0 : InformationTheory.fDivAtZero f = ⊤)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam beta θ) = -(beta + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) =
        (ermFDRObjective L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) : EReal) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjectiveLIntegral L f Q lam P ∧
        (ermFDRObjectiveLIntegral L f Q lam P =
          ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) :=
  lintegral_isUniqueMinimizer_of_fDiv hlam hL_meas hL_nonneg hLPstar
    (ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top hlam hf_strict hf1 hf0 hderiv
      hr_meas (integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm)
      hr_pos hr_norm hfDeriv_eq hLPstar hfPstar)

/-- **Faithful topological-support Lebesgue-integral formulation for right-continuous `Set.Ici 0`
generators**: combines `validBetaSet` with unconditional `ermFDRObjectiveLIntegral` optimality over
**all** $P \in \triangle_Q(\mathcal{M})$ with zero `Integrable L Q`, `Integrable L P`,
`Integrable L Pstar`, `Integrable (f ∘ rnDeriv Pstar Q) Q`, or `Integrable rstar Q` hypotheses. -/
theorem theo_f_ERMRadNik_lintegral_on_support
    [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      (∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjectiveLIntegral L f Q lam P ∧
        (ermFDRObjectiveLIntegral L f Q lam P =
          ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) :=
  support_tuple_of_minimizer Q hinv hbeta hr_meas fun hr_pos hfDeriv_eq ↦
    ermFDROptimalMeasure_lintegral_isUniqueMinimizer hlam hf_strict hf1 hcont0 hderiv
      hL_meas hL_nonneg hr_meas hr_pos hr_norm hfDeriv_eq

/-- **Case-1 repaired topological-support Lebesgue-integral formulation for boundary-infinite
generators**: combines `validBetaSet` and `InformationTheory.fDivAtZero f = ⊤` with unconditional
`ermFDRObjectiveLIntegral` optimality over **all** $P \in \triangle_Q(\mathcal{M})$ without
`Integrable L P` or `hr_int`, while requiring `hLPstar` and `hfPstar`. -/
theorem theo_f_ERMRadNik_lintegral_on_support_of_fDivAtZero_eq_top
    [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf0 : InformationTheory.fDivAtZero f = ⊤)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ)
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam beta))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) Q) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      (∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjectiveLIntegral L f Q lam P ∧
        (ermFDRObjectiveLIntegral L f Q lam P =
          ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) :=
  support_tuple_of_minimizer Q hinv hbeta hr_meas fun hr_pos hfDeriv_eq ↦
    ermFDROptimalMeasure_lintegral_isUniqueMinimizer_of_fDivAtZero_eq_top hlam hf_strict hf1 hf0
      hderiv hL_meas hL_nonneg hr_meas hr_pos hr_norm hfDeriv_eq hLPstar hfPstar

/-- **Case-1 repaired topological-support Lebesgue-integral formulation for boundary-infinite
generators under $Q$-integrable nonnegative risk**: derives `hr_int`, `hLPstar`, and `hfPstar`
from `hLQ`, while proving optimality over **all** $P \in \triangle_Q(\mathcal{M})$ without
`Integrable L P`. -/
theorem theo_f_ERMRadNik_lintegral_of_integrable_risk_of_fDivAtZero_eq_top
    [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hlam : 0 < lam) (hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf0 : InformationTheory.fDivAtZero f = ⊤)
    (hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hL_meas : Measurable L) (hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ) (hLQ : Integrable L Q)
    (hinv : ∀ θ ∈ Q.support, fDeriv (fDerivInv (-(beta + L θ) / lam)) = -(beta + L θ) / lam)
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam beta θ ∂Q = 1) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ∈ acProbSimplex Q ∧
      (∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) ∧
      ((fun θ ↦ ((ermFDROptimalMeasure Q L fDerivInv lam beta).rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam beta) ∧
      (∀ P ∈ acProbSimplex Q,
        ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ≤
          ermFDRObjectiveLIntegral L f Q lam P ∧
        (ermFDRObjectiveLIntegral L f Q lam P =
          ermFDRObjectiveLIntegral L f Q lam (ermFDROptimalMeasure Q L fDerivInv lam beta) ↔
          P = ermFDROptimalMeasure Q L fDerivInv lam beta)) := by
  have hr_int := integrable_ermFDROptimalDensity_of_integral_eq_one hr_norm
  obtain ⟨hr_pos, hfDeriv_eq⟩ := optimalDensity_pos_and_deriv_ae hinv hbeta
  obtain ⟨hLPstar, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_integrable_risk hlam
    hf_strict.convexOn hf1 hderiv hL_nonneg hLQ hr_meas hr_int hr_pos hfDeriv_eq
  exact theo_f_ERMRadNik_lintegral_on_support_of_fDivAtZero_eq_top hlam hf_strict hf1 hf0 hderiv
    hL_meas hL_nonneg hinv hbeta hr_meas hr_norm hLPstar hfPstar

/-- **Counterexample to unqualified uniqueness/finiteness in Theorem 1 (`Theo_f_ERMRadNik`) when
$f(0^+) = +\infty$ (`fDivAtZero f = ⊤`)**: on $Q = \sum_{n \ge 0} 2^{-(n+1)} \delta_n$ with
$L(\theta) = A \exp(2^\theta)$ ($A = \sum_{n \ge 0} 2^{-(n+1)} e^{-2^n}$), $f(x) = -\log x$,
$\lambda = 1$, and $\beta = 0$, every literal hypothesis of Theorem 1 holds
(`0 ∈ validBetaSet Q L fDerivInv 1`, $\int r^\star\,\mathrm{d}Q = 1$, $L \ge 0$), yet
$P^\star \neq Q$ while both attain `ermFDRObjectiveLIntegral = ⊤`. Thus an integrability condition
such as `hLPstar`/`hfPstar` or `Integrable L Q` is genuinely needed when `fDivAtZero f = ⊤`. -/
theorem theo_f_ERMRadNik_Ioi_counterexample :
    let Q : Measure ℝ :=
      Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (n : ℝ)
    let geoA : ℝ := ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-(2 : ℝ) ^ n)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * Real.sqrt (geoA * Real.exp ((2 : ℝ) ^ θ)))
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (1, 0))
    let f : ℝ → ℝ := fun x ↦ -Real.log x
    let fDeriv : ℝ → ℝ := fun x ↦ -(1 / x)
    let fDerivInv : ℝ → ℝ := fun u ↦ -(1 / u)
    let Pstar : Measure ℝ := ermFDROptimalMeasure Q L fDerivInv 1 0
    IsProbabilityMeasure Q ∧
      StrictConvexOn ℝ (Set.Ioi 0) f ∧
      f 1 = 0 ∧
      InformationTheory.fDivAtZero f = ⊤ ∧
      (∀ x > 0, HasDerivAt f (fDeriv x) x) ∧
      Measurable L ∧
      (∀ θ, 0 ≤ L θ) ∧
      (0 : ℝ) ∈ validBetaSet Q L fDerivInv 1 ∧
      (∀ θ, fDeriv (fDerivInv (-(0 + L θ) / 1)) = -(0 + L θ) / 1) ∧
      Measurable (ermFDROptimalDensity L fDerivInv 1 0) ∧
      ∫ θ, ermFDROptimalDensity L fDerivInv 1 0 θ ∂Q = 1 ∧
      Pstar ∈ acProbSimplex Q ∧
      Pstar ≠ Q ∧
      ermFDRObjectiveLIntegral L f Q 1 Pstar = ⊤ ∧
      ermFDRObjectiveLIntegral L f Q 1 Q = ⊤ := by
  intro Q geoA L f fDeriv fDerivInv Pstar
  have h_half_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun n ↦ ?_
    ring
  have hgeoA_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (-(2 : ℝ) ^ n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
      h_half_sum
  have hgeoA_pos : 0 < geoA := by
    have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (0 + 1) * Real.exp (-(2 : ℝ) ^ 0) := by positivity
    exact h0.trans_le (hgeoA_sum.le_tsum 0 fun _ _ ↦ by positivity)
  have hgeoA_lt : geoA < Real.exp (-1) := by
    have hsplit : geoA = (1 / 2 : ℝ) * Real.exp (-1) +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 1)) := by
      dsimp only [geoA]
      rw [hgeoA_sum.tsum_eq_zero_add]
      norm_num
    have htail_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 1))) :=
      (summable_nat_add_iff 1).mpr hgeoA_sum
    have hgeom2_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-2)) :=
      ((summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ 2)).congr fun k ↦ by ring).mul_right _
    have htail_le :
        (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 1))) ≤
          (1 / 2 : ℝ) * Real.exp (-2) := by
      calc (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 1)))
          ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-2) := by
            refine htail_sum.tsum_le_tsum (fun k ↦ ?_) hgeom2_sum
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have h2k : (2 : ℕ) ≤ 2 ^ (k + 1) := by simpa using Nat.le_self_pow (by omega) 2
            have h2k' : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h2k
            linarith
        _ = (1 / 2 : ℝ) ^ 2 * Real.exp (-2) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
            rw [← tsum_mul_left]
            congr 1; ext k; ring
        _ = (1 / 2 : ℝ) * Real.exp (-2) := by
            rw [tsum_geometric_two]; ring
    have hexp_lt : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    dsimp only [Q]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    have heq : (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) =
        fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := funext fun n ↦ pow_succ' _ n
    rw [heq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      rw [one_div, ← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by simp)]
    rw [hsub]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f := strictConcaveOn_log_Ioi.neg
  have hf1 : f 1 = 0 := by simp [f]
  have hf0 : InformationTheory.fDivAtZero f = ⊤ :=
    InformationTheory.exists_bool_fDiv_neg_log_eq_top.2.2.1
  have hderiv : ∀ x > 0, HasDerivAt f (fDeriv x) x := fun x hx ↦ by
    dsimp only [f, fDeriv]
    rw [one_div]
    exact (Real.hasDerivAt_log hx.ne').neg
  have hL_eq : ∀ θ : ℝ, L θ = geoA * Real.exp ((2 : ℝ) ^ θ) := fun θ ↦ by
    simp only [L, empiricalRisk_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, sub_zero]
    exact Real.sq_sqrt (mul_nonneg hgeoA_pos.le (Real.exp_pos _).le)
  have hL_meas : Measurable L := by
    rw [show L = fun θ : ℝ ↦ geoA * Real.exp ((2 : ℝ) ^ θ) from funext hL_eq]
    fun_prop
  have hL_nonneg : ∀ θ : ℝ, 0 ≤ L θ := fun θ ↦ by
    rw [hL_eq θ]; exact mul_nonneg hgeoA_pos.le (Real.exp_pos _).le
  have hL_pos : ∀ θ : ℝ, 0 < L θ := fun θ ↦ by
    rw [hL_eq θ]; exact mul_pos hgeoA_pos (Real.exp_pos _)
  have hbeta : (0 : ℝ) ∈ validBetaSet Q L fDerivInv 1 := by
    rw [mem_validBetaSet_iff]
    intro θ _
    dsimp [fDerivInv]
    simp only [zero_add, div_one, div_neg, neg_neg, one_div, inv_pos]
    exact hL_pos θ
  have hinv : ∀ θ, fDeriv (fDerivInv (-(0 + L θ) / 1)) = -(0 + L θ) / 1 := fun θ ↦ by
    dsimp [fDeriv, fDerivInv]
    have hL0 : L θ ≠ 0 := (hL_pos θ).ne'
    field_simp [hL0]
  have hr_eq : ∀ θ : ℝ, ermFDROptimalDensity L fDerivInv 1 0 θ =
      geoA⁻¹ * Real.exp (-((2 : ℝ) ^ θ)) := fun θ ↦ by
    rw [ermFDROptimalDensity_apply, hL_eq θ]
    dsimp [fDerivInv]
    simp only [zero_add, div_one, div_neg, neg_neg, one_div, mul_inv, Real.exp_neg, mul_comm]
  have hr_meas : Measurable (ermFDROptimalDensity L fDerivInv 1 0) := by
    rw [show ermFDROptimalDensity L fDerivInv 1 0 =
      fun θ ↦ geoA⁻¹ * Real.exp (-((2 : ℝ) ^ θ)) from funext hr_eq]
    fun_prop
  have hdirac_fin : ∀ n : ℕ, ((1 / 2 : ℝ≥0∞) ^ (n + 1)) ≠ ⊤ := fun _ ↦
    ENNReal.pow_ne_top (by norm_num)
  have hdirac_toReal : ∀ n : ℕ, ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal = (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ by simp [ENNReal.toReal_pow]
  have hr_int : Integrable (ermFDROptimalDensity L fDerivInv 1 0) Q := by
    rw [show Q = Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (n : ℝ)
      from rfl]
    refine (integrable_sum_dirac_iff hdirac_fin).mpr ?_
    refine (hgeoA_sum.mul_left geoA⁻¹).congr fun n ↦ ?_
    rw [hdirac_toReal n, hr_eq (n : ℝ), Real.rpow_natCast, Real.norm_of_nonneg (by positivity)]
    ring
  have hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv 1 0 θ ∂Q = 1 := by
    rw [show Q = Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (n : ℝ)
      from rfl, integral_sum_dirac hdirac_fin]
    have heq : (fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal •
          ermFDROptimalDensity L fDerivInv 1 0 (n : ℝ)) =
        fun n : ℕ ↦ geoA⁻¹ * ((1 / 2 : ℝ) ^ (n + 1) * Real.exp (-(2 : ℝ) ^ n)) := by
      ext n
      rw [hdirac_toReal n, smul_eq_mul, hr_eq (n : ℝ), Real.rpow_natCast]
      ring
    rw [heq, tsum_mul_left]
    exact inv_mul_cancel₀ hgeoA_pos.ne'
  have hr_pos : ∀ θ, 0 < ermFDROptimalDensity L fDerivInv 1 0 θ := fun θ ↦ by
    rw [hr_eq θ]; positivity
  have hPstar_prob : IsProbabilityMeasure Pstar :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int
      (Filter.Eventually.of_forall fun θ ↦ (hr_pos θ).le) hr_norm
  have hPstar_ac : Pstar ≪ Q := ermFDROptimalMeasure_absolutelyContinuous Q L fDerivInv 1 0
  have hPstar_mem : Pstar ∈ acProbSimplex Q := mem_acProbSimplex_iff.mpr ⟨hPstar_prob, hPstar_ac⟩
  have hQ0 : Q {(0 : ℝ)} = 1 / 2 := by
    dsimp only [Q]
    rw [Measure.sum_apply _ (MeasurableSet.singleton 0)]
    simp only [smul_apply, smul_eq_mul]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  have hPstar0 : Pstar {(0 : ℝ)} = ENNReal.ofReal (geoA⁻¹ * Real.exp (-1)) * (1 / 2) := by
    dsimp only [Pstar]
    rw [ermFDROptimalMeasure_def, withDensity_apply _ (MeasurableSet.singleton 0),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, hQ0, hr_eq 0]
    norm_num [mul_comm]
  have hPstar_ne : Pstar ≠ Q := by
    intro heq
    have h0eq : Pstar {(0 : ℝ)} = Q {(0 : ℝ)} := congrArg (· {(0 : ℝ)}) heq
    rw [hPstar0, hQ0] at h0eq
    have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal (geoA⁻¹ * Real.exp (-1)) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      calc (1 : ℝ) = geoA⁻¹ * geoA := (inv_mul_cancel₀ hgeoA_pos.ne').symm
        _ < geoA⁻¹ * Real.exp (-1) := mul_lt_mul_of_pos_left hgeoA_lt (inv_pos.mpr hgeoA_pos)
    have hlt_m : (1 / 2 : ℝ≥0∞) < ENNReal.ofReal (geoA⁻¹ * Real.exp (-1)) * (1 / 2) := by
      calc (1 / 2 : ℝ≥0∞) = 1 * (1 / 2) := (one_mul _).symm
        _ < ENNReal.ofReal (geoA⁻¹ * Real.exp (-1)) * (1 / 2) :=
          ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) h1lt
    exact hlt_m.ne' h0eq
  have hQ_obj : ermFDRObjectiveLIntegral L f Q 1 Q = ⊤ := by
    rw [ermFDRObjectiveLIntegral_def]
    have hL_lint_top : (∫⁻ θ, ENNReal.ofReal (L θ) ∂Q) = ⊤ := by
      by_contra hne_top
      have hL_int : Integrable L Q := by
        refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
        have heq_enorm : (fun θ ↦ ‖L θ‖ₑ) = fun θ ↦ ENNReal.ofReal (L θ) := funext fun θ ↦
          Real.eNorm_of_nonneg (hL_nonneg θ)
        rw [HasFiniteIntegral, heq_enorm]
        exact lt_top_iff_ne_top.mpr hne_top
      rw [show Q = Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (n : ℝ)
        from rfl] at hL_int
      have hsum := (integrable_sum_dirac_iff hdirac_fin).mp hL_int
      have htend := hsum.tendsto_atTop_zero
      have hge : ∀ n : ℕ, (1 / 2 : ℝ) * geoA ≤
          ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal * ‖L (n : ℝ)‖ := fun n ↦ by
        rw [hdirac_toReal n, Real.norm_of_nonneg (hL_nonneg _), hL_eq (n : ℝ), Real.rpow_natCast]
        have hexp : (2 : ℝ) ^ n ≤ Real.exp ((2 : ℝ) ^ n) := by
          linarith [Real.add_one_le_exp ((2 : ℝ) ^ n)]
        calc (1 / 2 : ℝ) * geoA
            = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) * geoA := by
              rw [← mul_pow]; norm_num
          _ = (1 / 2 : ℝ) ^ (n + 1) * (geoA * (2 : ℝ) ^ n) := by
              rw [pow_succ']; ring
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) * (geoA * Real.exp ((2 : ℝ) ^ n)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hgeoA_pos.le)
                (by positivity)
      have hlim_ge : (1 / 2 : ℝ) * geoA ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hge)
      linarith
    dsimp only
    rw [hL_lint_top, EReal.coe_ennreal_top]
    exact EReal.top_add_of_ne_bot (by simp)
  have hPstar_obj : ermFDRObjectiveLIntegral L f Q 1 Pstar = ⊤ := by
    rw [ermFDRObjectiveLIntegral_def]
    have hfDiv_top : InformationTheory.fDiv f Pstar Q = ⊤ := by
      by_contra hfin
      have hrn_eq := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas
        (Filter.Eventually.of_forall fun θ ↦ (hr_pos θ).le)
      have hrn_pos : ∀ᵐ θ ∂Q, 0 < (Pstar.rnDeriv Q θ).toReal :=
        hrn_eq.mono fun θ hθ ↦ by dsimp only at hθ; rw [hθ]; exact hr_pos θ
      have hfPstar_int : Integrable (fun θ ↦ f (Pstar.rnDeriv Q θ).toReal) Q :=
        integrable_comp_rnDeriv_of_fDiv_ne_top hPstar_ac hf_strict.convexOn hf1
          (Or.inl hrn_pos) hfin
      have hfr_int : Integrable (fun θ ↦ f (ermFDROptimalDensity L fDerivInv 1 0 θ)) Q :=
        hfPstar_int.congr (hrn_eq.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ])
      rw [show Q = Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (n : ℝ)
        from rfl] at hfr_int
      have hsum := (integrable_sum_dirac_iff hdirac_fin).mp hfr_int
      have htend := hsum.tendsto_atTop_zero
      have hlog_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * |Real.log geoA|)
          atTop (𝓝 0) := by
        have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 * |Real.log geoA|)
        rw [zero_mul] at ht
        refine ht.congr fun n ↦ ?_
        rw [pow_succ']
        ring
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlog_tend (1 / 4) (by norm_num)
      have hge_N : ∀ n ≥ N, (1 / 4 : ℝ) ≤
          ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal * ‖f (ermFDROptimalDensity L fDerivInv 1 0 (n : ℝ))‖ :=
        fun n hn ↦ by
          have hNn := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
          rw [hdirac_toReal n, hr_eq (n : ℝ), Real.rpow_natCast]
          have hf_val : f (geoA⁻¹ * Real.exp (-(2 : ℝ) ^ n)) = Real.log geoA + (2 : ℝ) ^ n := by
            dsimp [f]
            rw [Real.log_mul (inv_ne_zero hgeoA_pos.ne') (Real.exp_pos _).ne',
              Real.log_inv, Real.log_exp]
            ring
          rw [hf_val, Real.norm_eq_abs]
          have htri : (2 : ℝ) ^ n - |Real.log geoA| ≤ |Real.log geoA + (2 : ℝ) ^ n| := by
            have := abs_add_le (Real.log geoA + (2 : ℝ) ^ n) (-Real.log geoA)
            simp only [add_neg_cancel_comm, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤
              2 ^ n)] at this
            linarith
          have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (n + 1))
          have hhalf : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n = 1 / 2 := by
            rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
          linarith
      have hlim_ge : (1 / 4 : ℝ) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.eventually_atTop.mpr ⟨N, hge_N⟩)
      norm_num at hlim_ge
    dsimp only
    rw [hfDiv_top, EReal.coe_ennreal_top, EReal.coe_one, one_mul]
    exact EReal.add_top_of_ne_bot (by simp)
  exact ⟨hQ_prob, hf_strict, hf1, hf0, hderiv, hL_meas, hL_nonneg, hbeta, hinv, hr_meas,
    hr_norm, hPstar_mem, hPstar_ne, hPstar_obj, hQ_obj⟩

/-! ### Corollary 1: Mutual Absolute Continuity and Support Preservation -/

/-- **Mutual absolute continuity of the ERM-$f$DR solution and the reference measure**: when the
optimal density is measurable and $Q$-almost everywhere strictly positive, $P^\star \ll Q$ and
$Q \ll P^\star$. -/
theorem coro_mutuallyAbsCont {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ≪ Q ∧
      Q ≪ ermFDROptimalMeasure Q L fDerivInv lam beta := by
  refine ⟨ermFDROptimalMeasure_absolutelyContinuous Q L fDerivInv lam beta, ?_⟩
  rw [ermFDROptimalMeasure_def]
  refine withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp hr_meas).aemeasurable ?_
  filter_upwards [hr_pos] with θ hpos
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- **Topological-support version of mutual absolute continuity**: on a hereditarily Lindelöf
space, for any $\beta \in \mathcal{B}$ (`validBetaSet`) with measurable optimal density, $P^\star$
and $Q$ are mutually absolutely continuous. -/
theorem coro_mutuallyAbsCont_on_support [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam) :
    ermFDROptimalMeasure Q L fDerivInv lam beta ≪ Q ∧
      Q ≪ ermFDROptimalMeasure Q L fDerivInv lam beta :=
  coro_mutuallyAbsCont hr_meas (ermFDROptimalDensity_pos_ae_of_mem_validBetaSet hbeta)

/-- **Support preservation under ERM-$f$DR regularization**: when the optimal density is measurable
and $Q$-almost everywhere strictly positive, $\mathrm{supp}\,P^\star = \mathrm{supp}\,Q$. -/
theorem support_ermFDROptimalMeasure_eq [TopologicalSpace M] {Q : Measure M}
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam beta θ) :
    (ermFDROptimalMeasure Q L fDerivInv lam beta).support = Q.support := by
  obtain ⟨h1, h2⟩ := coro_mutuallyAbsCont hr_meas hr_pos
  exact Set.Subset.antisymm h1.support_mono h2.support_mono

/-- **Support preservation on hereditarily Lindelöf spaces for $\beta \in \mathcal{B}$**:
$\mathrm{supp}\,P^\star = \mathrm{supp}\,Q$ whenever $\beta \in \mathcal{B}$ and the optimal
density is measurable. -/
theorem support_ermFDROptimalMeasure_eq_on_support [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M}
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {lam beta : ℝ}
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam beta))
    (hbeta : beta ∈ validBetaSet Q L fDerivInv lam) :
    (ermFDROptimalMeasure Q L fDerivInv lam beta).support = Q.support :=
  support_ermFDROptimalMeasure_eq hr_meas (ermFDROptimalDensity_pos_ae_of_mem_validBetaSet hbeta)

/-! ### Continuous Joint Non-Vacuity Witnesses -/

private lemma chiSq_continuous_witness_setup :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ) (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2)
      (fun _ : Fin 1 ↦ (1, 0))
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let fDeriv : ℝ → ℝ := fun x ↦ 2 * (x - 1)
    let fDerivInv : ℝ → ℝ := fun u ↦ 1 + u / 2
    let Pstar : Measure ℝ := ermFDROptimalMeasure Q L fDerivInv 1 (-1 / 3)
    IsProbabilityMeasure Q ∧
      StrictConvexOn ℝ (Set.Ici 0) f ∧
      (∀ x > 0, HasDerivAt f (fDeriv x) x) ∧
      (-1 / 3 : ℝ) ∈ validBetaSet Q L fDerivInv 1 ∧
      Measurable (ermFDROptimalDensity L fDerivInv 1 (-1 / 3)) ∧
      Integrable (ermFDROptimalDensity L fDerivInv 1 (-1 / 3)) Q ∧
      ∫ θ, ermFDROptimalDensity L fDerivInv 1 (-1 / 3) θ ∂Q = 1 ∧
      Integrable L Pstar ∧
      Integrable (fun θ ↦ f (Pstar.rnDeriv Q θ).toReal) Q ∧
      (∀ᵐ θ ∂Q,
        fDeriv (ermFDROptimalDensity L fDerivInv 1 (-1 / 3) θ) = -((-1 / 3 : ℝ) + L θ) / 1) ∧
      Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
      Integrable L Q ∧
      Pstar ≠ Q := by
  intro Q L f fDeriv fDerivInv Pstar
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  have hL : ∀ θ : ℝ, L θ = θ ^ 2 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have hr_eq : ∀ θ : ℝ, ermFDROptimalDensity L fDerivInv 1 (-1 / 3) θ = 7 / 6 - θ ^ 2 / 2 :=
    fun θ ↦ by rw [ermFDROptimalDensity_apply, hL θ]; dsimp [fDerivInv]; ring
  have hsupp : Q.support ⊆ Set.Icc (0 : ℝ) 1 :=
    (Measure.support_restrict_subset.trans Set.inter_subset_left).trans
      isClosed_Icc.closure_eq.subset
  have hbeta : (-1 / 3 : ℝ) ∈ validBetaSet Q L fDerivInv 1 := by
    rw [mem_validBetaSet_iff]; intro θ hθ
    have hIcc := hsupp hθ; have hdens := hr_eq θ; rw [ermFDROptimalDensity_apply] at hdens
    rw [hdens]; nlinarith [hIcc.1, hIcc.2]
  have hr_fun : ermFDROptimalDensity L fDerivInv 1 (-1 / 3) = fun θ ↦ 7 / 6 - θ ^ 2 / 2 :=
    funext hr_eq
  have hr_meas : Measurable (ermFDROptimalDensity L fDerivInv 1 (-1 / 3)) := by
    rw [hr_fun]; fun_prop
  have hr_int : Integrable (ermFDROptimalDensity L fDerivInv 1 (-1 / 3)) Q := by
    rw [hr_fun]; exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv 1 (-1 / 3) θ ∂Q = 1 := by
    rw [hr_fun]
    change (∫ θ in Set.Icc (0 : ℝ) 1, (7 / 6 - θ ^ 2 / 2)) = 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv_int : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ 7 / 6 * t - t ^ 3 / 6) (7 / 6 - x ^ 2 / 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 7 / 6 * t) (7 / 6) x := by
        simpa using (hasDerivAt_id x).const_mul (7 / 6 : ℝ)
      convert h1.sub ((hasDerivAt_pow 3 x).div_const 6) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_int
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]; norm_num
  have hderiv_all : ∀ x : ℝ, HasDerivAt f (fDeriv x) x := fun x ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    convert hsub.pow 2 using 1; dsimp [fDeriv]; ring
  have hf_strict : StrictConvexOn ℝ (Set.Ici 0) f := by
    have huniv : StrictConvexOn ℝ Set.univ f := by
      refine StrictMono.strictConvexOn_univ_of_deriv (by dsimp [f]; fun_prop) fun x y hxy ↦ ?_
      rw [(hderiv_all x).deriv, (hderiv_all y).deriv]; dsimp [fDeriv]; linarith
    exact huniv.subset (Set.subset_univ _) (convex_Ici 0)
  have hLQ : Integrable L Q := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv 1 (-1 / 3) θ) = -((-1 / 3 : ℝ) + L θ) / 1 :=
    Filter.Eventually.of_forall fun θ ↦ by rw [hr_eq θ, hL θ]; dsimp [fDeriv]; ring
  have hpos_ae := ermFDROptimalDensity_pos_ae_of_mem_validBetaSet hbeta
  obtain ⟨hLPstar, hfPstar⟩ := integrable_risk_and_gen_optimalMeasure_of_integrable_risk zero_lt_one
    (hf_strict.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) (by norm_num)
    (fun x _ ↦ hderiv_all x) (Filter.Eventually.of_forall fun θ ↦ by rw [hL θ]; positivity)
    hLQ hr_meas hr_int hpos_ae hfDeriv_eq
  have hf_cont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    ((Continuous.continuousAt (by dsimp [f]; fun_prop) (x := 0)).tendsto).mono_left
      nhdsWithin_le_nhds
  have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas (hpos_ae.mono fun _ h ↦ h.le)
  have hne : Pstar ≠ Q := by
    intro heq
    have hae_one : (fun θ ↦ (7 / 6 - θ ^ 2 / 2 : ℝ)) =ᵐ[Q] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hrn, Q.rnDeriv_self] with θ h1 h2
      dsimp only [Pstar] at heq; rw [← hr_eq θ, ← h1, heq, h2]; simp
    have hae_sub : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) (1 / 2))),
        (7 / 6 - θ ^ 2 / 2 : ℝ) = 1 :=
      ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right (by norm_num)) hae_one
    have hvol_ne : volume.restrict (Set.Icc (0 : ℝ) (1 / 2)) ≠ 0 := fun h0 ↦ by
      have h1 : (volume.restrict (Set.Icc (0 : ℝ) (1 / 2))) Set.univ = 0 := by rw [h0]; rfl
      rw [Measure.restrict_apply_univ, Real.volume_Icc] at h1; norm_num at h1
    have : NeBot (ae (volume.restrict (Set.Icc (0 : ℝ) (1 / 2)))) :=
      Filter.NeBot.mk fun hbot ↦ hvol_ne (ae_eq_bot.mp hbot)
    obtain ⟨θ, _, hθ_mem⟩ := (hae_sub.and (ae_restrict_mem measurableSet_Icc)).exists
    nlinarith [hθ_mem.1, hθ_mem.2]
  exact ⟨hQ_prob, hf_strict, fun x _ ↦ hderiv_all x, hbeta, hr_meas, hr_int, hr_norm,
    hLPstar, hfPstar, hfDeriv_eq, hf_cont0, hLQ, hne⟩

/-- **Continuous joint non-vacuity witness for optimal ERM-$f$DR measure**: on $[0, 1]$ equipped
with Lebesgue probability measure $Q = \mathrm{vol}|_{[0,1]}$, squared loss, $\chi^2$ generator
$f(x) = (x - 1)^2$, $\lambda = 1$, and $\beta = -1/3 \in \mathcal{B}$, $P^\star \neq Q$ strictly
beats $Q$ and uniquely minimizes both `ermFDRObjective` and `ermFDRObjectiveFDiv`. -/
theorem ermFDROptimalMeasure_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let h : ℝ → ℝ → ℝ := fun θ x ↦ x * θ
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ (y₁ - y₂) ^ 2
    let z : Fin 1 → ℝ × ℝ := fun _ ↦ (1, 0)
    let L : ℝ → ℝ := empiricalRisk h ℓ z
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let fDerivInv : ℝ → ℝ := fun u ↦ 1 + u / 2
    let Pstar : Measure ℝ := ermFDROptimalMeasure Q L fDerivInv 1 (-1 / 3)
    IsProbabilityMeasure Q ∧
      (-1 / 3 : ℝ) ∈ validBetaSet Q L fDerivInv 1 ∧
      Pstar ∈ acProbSimplex Q ∧
      Pstar ≠ Q ∧
      ermFDRObjective L f Q 1 Pstar < ermFDRObjective L f Q 1 Q ∧
      ermFDRObjectiveFDiv L f Q 1 Pstar < ermFDRObjectiveFDiv L f Q 1 Q ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q 1 Pstar ≤ ermFDRObjectiveFDiv L f Q 1 P ∧
        (ermFDRObjectiveFDiv L f Q 1 P = ermFDRObjectiveFDiv L f Q 1 Pstar ↔ P = Pstar)) := by
  intro Q h ℓ z L f fDerivInv Pstar
  obtain ⟨hQ_prob, hf_strict, hderiv, hbeta, hr_meas, hr_int, hr_norm,
    hLPstar, hfPstar, hfDeriv_eq, hf_cont0, hLQ, hne⟩ := chiSq_continuous_witness_setup
  obtain ⟨hmem, hobj_eq, hmin⟩ := ermFDROptimalMeasure_fDiv_isUniqueMinimizer zero_lt_one
    hf_strict (by norm_num) hf_cont0 hderiv hr_meas hr_int
    (ermFDROptimalDensity_pos_ae_of_mem_validBetaSet hbeta) hr_norm hfDeriv_eq hLPstar hfPstar
  obtain ⟨hQ_le, hQ_eq_iff⟩ := hmin Q (self_mem_acProbSimplex Q) hLQ
  have hlt_fDiv : ermFDRObjectiveFDiv L f Q 1 Pstar < ermFDRObjectiveFDiv L f Q 1 Q :=
    lt_of_le_of_ne hQ_le fun heq ↦ hne (hQ_eq_iff.mp heq.symm).symm
  have hQ_eq : ermFDRObjectiveFDiv L f Q 1 Q = (ermFDRObjective L f Q 1 Q : EReal) := by
    rw [ermFDRObjectiveFDiv_self (by norm_num), ermFDRObjective_self (by norm_num)]
  have hlt_real : ermFDRObjective L f Q 1 Pstar < ermFDRObjective L f Q 1 Q := by
    rw [hobj_eq, hQ_eq, EReal.coe_lt_coe_iff] at hlt_fDiv; exact hlt_fDiv
  exact ⟨hQ_prob, hbeta, hmem, hne, hlt_real, hlt_fDiv, hmin⟩

/-- **Continuous joint non-vacuity witness for topological-support optimality and Corollary 1**:
instantiating `theo_f_ERMRadNik_fDiv_on_support`, `coro_mutuallyAbsCont_on_support`, and
`support_ermFDROptimalMeasure_eq_on_support` on $[0, 1]$ with $\chi^2$ regularization. -/
theorem theo_f_ERMRadNik_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let h : ℝ → ℝ → ℝ := fun θ x ↦ x * θ
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ (y₁ - y₂) ^ 2
    let z : Fin 1 → ℝ × ℝ := fun _ ↦ (1, 0)
    let L : ℝ → ℝ := empiricalRisk h ℓ z
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let fDerivInv : ℝ → ℝ := fun u ↦ 1 + u / 2
    let Pstar : Measure ℝ := ermFDROptimalMeasure Q L fDerivInv 1 (-1 / 3)
    IsProbabilityMeasure Q ∧
      (-1 / 3 : ℝ) ∈ validBetaSet Q L fDerivInv 1 ∧
      Pstar ∈ acProbSimplex Q ∧
      (Pstar ≪ Q ∧ Q ≪ Pstar) ∧
      Pstar.support = Q.support ∧
      Pstar ≠ Q ∧
      ermFDRObjectiveFDiv L f Q 1 Pstar < ermFDRObjectiveFDiv L f Q 1 Q ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L f Q 1 Pstar ≤ ermFDRObjectiveFDiv L f Q 1 P ∧
        (ermFDRObjectiveFDiv L f Q 1 P = ermFDRObjectiveFDiv L f Q 1 Pstar ↔ P = Pstar)) := by
  intro Q h ℓ z L f fDerivInv Pstar
  obtain ⟨hQ_prob, hf_strict, hderiv, hbeta, hr_meas, _, hr_norm,
    _, _, _, hf_cont0, hLQ, hne⟩ := chiSq_continuous_witness_setup
  have hL_meas : Measurable L := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from
      funext fun θ ↦ by simp [L, h, ℓ, z, empiricalRisk_apply]]
    fun_prop
  have hL_nonneg : ∀ᵐ θ ∂Q, 0 ≤ L θ := Filter.Eventually.of_forall fun θ ↦ by
    have hLθ : L θ = θ ^ 2 := by simp [L, h, ℓ, z, empiricalRisk_apply]
    rw [hLθ]
    positivity
  obtain ⟨hmem, _, _, hmin⟩ := theo_f_ERMRadNik_fDiv_on_support (fDeriv := fun x ↦ 2 * (x - 1))
    zero_lt_one hf_strict (by norm_num) hf_cont0 hderiv hL_meas hL_nonneg
    (fun _ _ ↦ by ring) hbeta hr_meas hr_norm
  obtain ⟨hQ_le, hQ_eq_iff⟩ := hmin Q (self_mem_acProbSimplex Q) hLQ
  have hlt_fDiv : ermFDRObjectiveFDiv L f Q 1 Pstar < ermFDRObjectiveFDiv L f Q 1 Q :=
    lt_of_le_of_ne hQ_le fun heq ↦ hne (hQ_eq_iff.mp heq.symm).symm
  exact ⟨hQ_prob, hbeta, hmem, coro_mutuallyAbsCont_on_support hr_meas hbeta,
    support_ermFDROptimalMeasure_eq_on_support hr_meas hbeta, hne, hlt_fDiv, hmin⟩

end Papers.arxiv_2402_00501
