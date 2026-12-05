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

public import Papers.arxiv_2402_00501.NormalizationProperties

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Equivalence of $f$-Divergence Regularizations via Risk Transformation

This module formalizes Section V of `arXiv:2402.00501v1` (Theorem 2 `\label{Theo_ERMfDRType1To2}`,
Eqs. (29)–(32d), and Example 3 `\label{Ex4_Type2}` in `Example4Type_II.tex`), including the sign
repair in the risk transformation formula Eq. (31), normalization transfer, simultaneous unique
global optimality in both real Bochner and unconditional `EReal` (`InformationTheory.fDiv`) forms,
calibrated minimum-value equality, uncalibrated shift and printed-sign counterexamples, and a
continuous non-Dirac joint non-vacuity witness on $[0, 1]$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_00501.transformedRiskFun`,
  `Papers.arxiv_2402_00501.transformedRiskFun_neg_add_div_eq`,
  `Papers.arxiv_2402_00501.transformedRiskFun_density_eq`: repaired empirical-risk transformation
  $v(t) = -\lambda \dot{g}(\dot{f}^{-1}(-(N_{Q,\boldsymbol{z}}(\lambda) + t)/\lambda)) -
  N'_{Q,\boldsymbol{z}}(\lambda)$.
- `Papers.arxiv_2402_00501.isNormalizingBeta_transformedRiskFun`,
  `Papers.arxiv_2402_00501.mem_permissibleLambdaSet_transformedRiskFun`,
  `Papers.arxiv_2402_00501.isNormalizingBetaAE_transformedRiskFun`,
  `Papers.arxiv_2402_00501.mem_aePermissibleLambdaSet_transformedRiskFun`: transfer of normalizing
  multipliers and permissible regularization factors across $f$-divergences.
- `Papers.arxiv_2402_00501.IsSimultaneousFDivMinimizer`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_optimalMeasure_eq`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_equivalence`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_fDiv_equivalence`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_fDiv_equivalence_of_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_fDiv_equivalence_of_both_fDivAtZero_eq_top`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_minValue_eq`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_minValue_shift_counterexample`: Theorem 2
  equivalence of optimal measures, simultaneous unique global minimizers
  (`IsSimultaneousFDivMinimizer`), calibrated minimum objective equality, and uncalibrated
  objective shift counterexample.
- `Papers.arxiv_2402_00501.printedTransformedRiskFun`,
  `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_printedSign_counterexample`: counterexample to the
  printed $+\lambda$ sign in Eq. (31).
- `Papers.arxiv_2402_00501.example4TransformedRisk`,
  `Papers.arxiv_2402_00501.example4TransformedRisk_eq_transformedRiskFun`,
  `Papers.arxiv_2402_00501.example4_reverseKL_density_eq_kl_gibbs`,
  `Papers.arxiv_2402_00501.example4_equivalence_fDiv_isUniqueMinimizer`: Example 3 transforming
  KL regularization into Reverse-KL regularization with identical Gibbs optimal measure.
- `Papers.arxiv_2402_00501.theo_ERMfDRType1To2_nonvacuity_continuous`: continuous non-Dirac
  joint non-vacuity witness on $[0, 1]$ between KL and Reverse-KL regularization.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section V
(`\label{sec:equivalence}`, Theorem 2 `\label{Theo_ERMfDRType1To2}`, Eqs. (29)–(32d)) and
`Example4Type_II.tex` (Example 3 `\label{Ex4_Type2}`).

## Formalization Notes

See `Papers/arxiv_2402_00501/README.md` for details on the sign discrepancy in printed Eq. (31)
(`ISIT_2024a__Arxiv_V2.tex:837`) and the additive calibration of $N'_{Q,\boldsymbol{z}}$ in
Eq. (30).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

variable {M : Type*} [MeasurableSpace M]

/-! ### Section V-A: Empirical-Risk Transformation and Density Invariance -/

/-- Repaired empirical-risk transformation mapping a Type-I ERM-$f$DR problem with generator $f$
and multiplier $\mathrm{normF}$ to an equivalent ERM-$g$DR problem with generator $g$ and
multiplier $\mathrm{normG}$:
$$v(t) = -\lambda \dot{g}\!\left(\dot{f}^{-1}\!\left(-\frac{\mathrm{normF} + t}{\lambda}
\right)\right) - \mathrm{normG}.$$ -/
noncomputable def transformedRiskFun (gDeriv fDerivInv : ℝ → ℝ) (lam normF normG t : ℝ) : ℝ :=
  -lam * gDeriv (fDerivInv (-(normF + t) / lam)) - normG

omit [MeasurableSpace M] in
/-- Definitional formula for `transformedRiskFun`. -/
theorem transformedRiskFun_def (gDeriv fDerivInv : ℝ → ℝ) (lam normF normG : ℝ) :
    transformedRiskFun gDeriv fDerivInv lam normF normG =
      fun t ↦ -lam * gDeriv (fDerivInv (-(normF + t) / lam)) - normG := by rfl

omit [MeasurableSpace M] in
/-- Evaluation of `transformedRiskFun` at $t$. -/
@[simp, grind =]
theorem transformedRiskFun_apply (gDeriv fDerivInv : ℝ → ℝ) (lam normF normG t : ℝ) :
    transformedRiskFun gDeriv fDerivInv lam normF normG t =
      -lam * gDeriv (fDerivInv (-(normF + t) / lam)) - normG := by rfl

omit [MeasurableSpace M] in
/-- Key algebraic cancellation for `transformedRiskFun`: substituting $v(t)$ into
$-(\mathrm{normG} + v(t))/\lambda$ recovers $\dot{g}(\dot{f}^{-1}(-(\mathrm{normF} + t)/\lambda))$
for any $\lambda \neq 0$. -/
theorem transformedRiskFun_neg_add_div_eq (gDeriv fDerivInv : ℝ → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (normF normG t : ℝ) :
    -(normG + transformedRiskFun gDeriv fDerivInv lam normF normG t) / lam =
      gDeriv (fDerivInv (-(normF + t) / lam)) := by
  rw [transformedRiskFun_apply]
  field_simp [hlam]
  ring

omit [MeasurableSpace M] in
/-- Pointwise Radon–Nikodym density invariance under `transformedRiskFun`: whenever
$\dot{g}^{-1}(\dot{g}(r_f(\theta))) = r_f(\theta)$ and $\lambda \neq 0$, the optimal density for
the transformed risk $v \circ L$ and generator $g$ equals the original optimal density
$r_f(\theta) = \dot{f}^{-1}(-(\mathrm{normF} + L(\theta))/\lambda)$. -/
theorem transformedRiskFun_density_eq (L : M → ℝ) (gDeriv gDerivInv fDerivInv : ℝ → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (normF normG : ℝ) (θ : M)
    (hinv : gDerivInv (gDeriv (ermFDROptimalDensity L fDerivInv lam normF θ)) =
      ermFDROptimalDensity L fDerivInv lam normF θ) :
    ermFDROptimalDensity (fun ν ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L ν))
        gDerivInv lam normG θ =
      ermFDROptimalDensity L fDerivInv lam normF θ := by
  rw [ermFDROptimalDensity_apply, transformedRiskFun_neg_add_div_eq gDeriv fDerivInv hlam,
    ← ermFDROptimalDensity_apply L fDerivInv lam normF θ, hinv]

/-! ### Section V-B: Transfer of Normalizing Multipliers and Permissible Regularization Factors -/

/-- **Pointwise normalization transfer under `transformedRiskFun`**: on a hereditarily Lindelöf
space, if $\mathrm{normF}$ is a valid normalizing multiplier for $(Q, L, \dot{f}^{-1}, \lambda)$
with $\lambda > 0$ and $\dot{g}^{-1}(\dot{g}(x)) = x$ for all $x > 0$, then any $\mathrm{normG}$
is automatically a valid normalizing multiplier for
$(Q, v \circ L, \dot{g}^{-1}, \lambda)$. -/
theorem isNormalizingBeta_transformedRiskFun [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} {L : M → ℝ} {fDerivInv gDeriv gDerivInv : ℝ → ℝ}
    {lam normF normG : ℝ} (hlam : 0 < lam)
    (hnormF : IsNormalizingBeta Q L fDerivInv lam normF)
    (hinv : ∀ x > 0, gDerivInv (gDeriv x) = x) :
    IsNormalizingBeta Q
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
      gDerivInv lam normG := by
  have hvalid : ∀ θ ∈ Q.support, 0 < ermFDROptimalDensity L fDerivInv lam normF θ :=
    fun θ hθ ↦ by
      rw [ermFDROptimalDensity_apply]
      exact mem_validBetaSet_iff.mp hnormF.mem_validBetaSet θ hθ
  have hsupp_eq : ∀ θ ∈ Q.support,
      ermFDROptimalDensity (fun ν ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L ν))
          gDerivInv lam normG θ =
        ermFDROptimalDensity L fDerivInv lam normF θ := fun θ hθ ↦
    transformedRiskFun_density_eq L gDeriv gDerivInv fDerivInv hlam.ne' normF normG θ
      (hinv _ (hvalid θ hθ))
  have hae_eq :
      ermFDROptimalDensity (fun ν ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L ν))
          gDerivInv lam normG =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam normF := by
    filter_upwards [Q.support_mem_ae] with θ hθ
    exact hsupp_eq θ hθ
  refine isNormalizingBeta_iff.mpr ⟨mem_validBetaSet_iff.mpr fun θ hθ ↦ ?_,
    hnormF.integrable.congr hae_eq.symm, ?_⟩
  · rw [← ermFDROptimalDensity_apply
      (fun ν ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L ν)) gDerivInv lam normG θ,
      hsupp_eq θ hθ]
    exact hvalid θ hθ
  · rw [integral_congr_ae hae_eq, hnormF.integral_eq_one]

/-- **Transfer of permissible regularization factors**: if $\lambda \in \mathcal{A}(Q, L,
\dot{f}^{-1})$ and $\dot{g}^{-1}(\dot{g}(x)) = x$ for $x > 0$, then for any $\mathrm{normG}$
and $\mathrm{normF} = N_{Q,\boldsymbol{z}}(\lambda)$, we have
$\lambda \in \mathcal{A}(Q, v \circ L, \dot{g}^{-1})$. -/
theorem mem_permissibleLambdaSet_transformedRiskFun [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} {L : M → ℝ}
    {fDerivInv gDeriv gDerivInv : ℝ → ℝ} {lam normG : ℝ}
    (hlam : lam ∈ permissibleLambdaSet Q L fDerivInv)
    (hinv : ∀ x > 0, gDerivInv (gDeriv x) = x) :
    lam ∈ permissibleLambdaSet Q
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam
        (normalizationFun Q L fDerivInv lam) normG (L θ))
      gDerivInv := by
  have hpos := (mem_permissibleLambdaSet_iff.mp hlam).1
  exact mem_permissibleLambdaSet_iff.mpr
    ⟨hpos, normG, isNormalizingBeta_transformedRiskFun hpos (normalizationFun_spec hlam) hinv⟩

/-- **$Q$-almost everywhere normalization transfer under `transformedRiskFun`** (topology-free):
if $\mathrm{normF}$ satisfies `IsNormalizingBetaAE` at $\lambda > 0$ and $\dot{g}^{-1}(\dot{g}(x))
= x$ for all $x > 0$, then any $\mathrm{normG}$ satisfies `IsNormalizingBetaAE` for $v \circ L$
and $\dot{g}^{-1}$. -/
theorem isNormalizingBetaAE_transformedRiskFun {Q : Measure M} {L : M → ℝ}
    {fDerivInv gDeriv gDerivInv : ℝ → ℝ} {lam normF normG : ℝ} (hlam : 0 < lam)
    (hnormF : IsNormalizingBetaAE Q L fDerivInv lam normF)
    (hinv : ∀ x > 0, gDerivInv (gDeriv x) = x) :
    IsNormalizingBetaAE Q
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
      gDerivInv lam normG := by
  have hvalid : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ := by
    filter_upwards [mem_aeValidBetaSet_iff.mp hnormF.mem_aeValidBetaSet] with θ hθ
    rwa [ermFDROptimalDensity_apply]
  have hae_eq :
      ermFDROptimalDensity (fun ν ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L ν))
          gDerivInv lam normG =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam normF := by
    filter_upwards [hvalid] with θ hθ
    exact transformedRiskFun_density_eq L gDeriv gDerivInv fDerivInv hlam.ne' normF normG θ
      (hinv _ hθ)
  refine isNormalizingBetaAE_iff.mpr ⟨mem_aeValidBetaSet_iff.mpr ?_,
    hnormF.integrable.congr hae_eq.symm, ?_⟩
  · filter_upwards [hae_eq, hvalid] with θ heq hpos
    rw [← ermFDROptimalDensity_apply
      (fun ν ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L ν)) gDerivInv lam normG θ,
      heq]
    exact hpos
  · rw [integral_congr_ae hae_eq, hnormF.integral_eq_one]

/-- **Transfer of $Q$-a.e. permissible regularization factors** (topology-free): if
$\lambda \in \mathcal{A}_{\mathrm{a.e.}}(Q, L, \dot{f}^{-1})$ and $\dot{g}^{-1}(\dot{g}(x)) = x$
for $x > 0$, then $\lambda \in \mathcal{A}_{\mathrm{a.e.}}(Q, v \circ L, \dot{g}^{-1})$. -/
theorem mem_aePermissibleLambdaSet_transformedRiskFun {Q : Measure M} {L : M → ℝ}
    {fDerivInv gDeriv gDerivInv : ℝ → ℝ} {lam normG : ℝ}
    (hlam : lam ∈ aePermissibleLambdaSet Q L fDerivInv)
    (hinv : ∀ x > 0, gDerivInv (gDeriv x) = x) :
    lam ∈ aePermissibleLambdaSet Q
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam
        (aeNormalizationFun Q L fDerivInv lam) normG (L θ))
      gDerivInv := by
  have hpos := (mem_aePermissibleLambdaSet_iff.mp hlam).1
  exact mem_aePermissibleLambdaSet_iff.mpr
    ⟨hpos, normG,
      isNormalizingBetaAE_transformedRiskFun hpos (aeNormalizationFun_spec hlam) hinv⟩

/-! ### Section V-C: Theorem 2 — Equivalence of Optimal Measures, Minimizers, and Values -/

/-- Simultaneous `EReal` unique global optimality equivalence between the original ERM-$f$DR
problem `(L, f, Q, lam)` and the risk-transformed ERM-$g$DR problem `(v ∘ L, g, Q, lam)`. -/
def IsSimultaneousFDivMinimizer (Q : Measure M) (L : M → ℝ)
    (f fDerivInv g gDeriv gDerivInv : ℝ → ℝ) (lam normF normG : ℝ) : Prop :=
  let v : ℝ → ℝ := transformedRiskFun gDeriv fDerivInv lam normF normG
  let Pstar : Measure M := ermFDROptimalMeasure Q L fDerivInv lam normF
  ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) gDerivInv lam normG = Pstar ∧
    Pstar ∈ acProbSimplex Q ∧
    ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
    ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar =
      (ermFDRObjective (fun θ ↦ v (L θ)) g Q lam Pstar : EReal) ∧
    (∀ P ∈ acProbSimplex Q, Integrable L P →
      ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
      (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar)) ∧
    (∀ P ∈ acProbSimplex Q, Integrable (fun θ ↦ v (L θ)) P →
      ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar ≤
        ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam P ∧
      (ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam P =
        ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar ↔ P = Pstar))

/-- Definitional formula for `IsSimultaneousFDivMinimizer`. -/
theorem isSimultaneousFDivMinimizer_def (Q : Measure M) (L : M → ℝ)
    (f fDerivInv g gDeriv gDerivInv : ℝ → ℝ) (lam normF normG : ℝ) :
    IsSimultaneousFDivMinimizer Q L f fDerivInv g gDeriv gDerivInv lam normF normG =
      (let v : ℝ → ℝ := transformedRiskFun gDeriv fDerivInv lam normF normG
      let Pstar : Measure M := ermFDROptimalMeasure Q L fDerivInv lam normF
      ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) gDerivInv lam normG = Pstar ∧
        Pstar ∈ acProbSimplex Q ∧
        ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
        ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar =
          (ermFDRObjective (fun θ ↦ v (L θ)) g Q lam Pstar : EReal) ∧
        (∀ P ∈ acProbSimplex Q, Integrable L P →
          ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
          (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar)) ∧
        (∀ P ∈ acProbSimplex Q, Integrable (fun θ ↦ v (L θ)) P →
          ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar ≤
            ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam P ∧
          (ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam P =
            ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar ↔ P = Pstar))) := by
  rfl

/-- Characterization of `IsSimultaneousFDivMinimizer`. -/
@[simp, grind =]
theorem isSimultaneousFDivMinimizer_iff {Q : Measure M} {L : M → ℝ}
    {f fDerivInv g gDeriv gDerivInv : ℝ → ℝ} {lam normF normG : ℝ} :
    IsSimultaneousFDivMinimizer Q L f fDerivInv g gDeriv gDerivInv lam normF normG ↔
      (let v : ℝ → ℝ := transformedRiskFun gDeriv fDerivInv lam normF normG
      let Pstar : Measure M := ermFDROptimalMeasure Q L fDerivInv lam normF
      ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) gDerivInv lam normG = Pstar ∧
        Pstar ∈ acProbSimplex Q ∧
        ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
        ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar =
          (ermFDRObjective (fun θ ↦ v (L θ)) g Q lam Pstar : EReal) ∧
        (∀ P ∈ acProbSimplex Q, Integrable L P →
          ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
          (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar)) ∧
        (∀ P ∈ acProbSimplex Q, Integrable (fun θ ↦ v (L θ)) P →
          ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar ≤
            ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam P ∧
          (ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam P =
            ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam Pstar ↔ P = Pstar))) := by
  rfl

private lemma transformedRiskFun_density_ae_and_deriv {Q : Measure M} {L : M → ℝ}
    {fDerivInv gDeriv gDerivInv : ℝ → ℝ} {lam normF normG : ℝ} (hlam : 0 < lam)
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam normF) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam normF θ ∂Q = 1)
    (hg_inv : ∀ x > 0, gDerivInv (gDeriv x) = x) :
    let v : ℝ → ℝ := transformedRiskFun gDeriv fDerivInv lam normF normG
    let rG : M → ℝ := ermFDROptimalDensity (fun θ ↦ v (L θ)) gDerivInv lam normG
    (rG =ᵐ[Q] ermFDROptimalDensity L fDerivInv lam normF) ∧
      Integrable rG Q ∧
      (∀ᵐ θ ∂Q, 0 < rG θ) ∧
      (∫ θ, rG θ ∂Q = 1) ∧
      (∀ᵐ θ ∂Q, gDeriv (rG θ) = -(normG + v (L θ)) / lam) := by
  intro v rG
  have hae : rG =ᵐ[Q] ermFDROptimalDensity L fDerivInv lam normF := by
    filter_upwards [hr_pos] with θ hθ
    exact transformedRiskFun_density_eq L gDeriv gDerivInv fDerivInv hlam.ne' normF normG θ
      (hg_inv _ hθ)
  refine ⟨hae, hr_int.congr hae.symm, ?_, ?_, ?_⟩
  · filter_upwards [hae, hr_pos] with θ heq hpos; rwa [heq]
  · rw [integral_congr_ae hae, hr_norm]
  · filter_upwards [hae] with θ heq
    rw [heq, ermFDROptimalDensity_apply,
      transformedRiskFun_neg_add_div_eq gDeriv fDerivInv hlam.ne']

/-- **Theorem 2 (Optimal Measure Equality)**: when
$\dot{g}^{-1}(\dot{g}(x)) = x$ on $(0, \infty)$ and the Type-I optimal density is $Q$-a.e.
strictly positive, the optimal probability measure for $(v \circ L, g, \lambda)$ coincides with
the optimal probability measure $P^\star = P_{Q,\boldsymbol{z}}^{(f,\lambda)}$ for
$(L, f, \lambda)$. -/
theorem theo_ERMfDRType1To2_optimalMeasure_eq {Q : Measure M} {L : M → ℝ}
    {fDerivInv gDeriv gDerivInv : ℝ → ℝ} {lam normF normG : ℝ} (hlam : 0 < lam)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ)
    (hg_inv : ∀ x > 0, gDerivInv (gDeriv x) = x) :
    ermFDROptimalMeasure Q
        (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
        gDerivInv lam normG =
      ermFDROptimalMeasure Q L fDerivInv lam normF := by
  rw [ermFDROptimalMeasure_def, ermFDROptimalMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [hr_pos] with θ hθ
  rw [transformedRiskFun_density_eq L gDeriv gDerivInv fDerivInv hlam.ne' normF normG θ
    (hg_inv _ hθ)]

/-- **Theorem 2 (Real Bochner Simultaneous Unique Global Optimality)**: for strictly convex
differentiable generators $f, g$ on
$[0, \infty)$ and any $\mathrm{normG}$, the SAME probability measure
$P^\star = P_{Q,\boldsymbol{z}}^{(f,\lambda)}$ simultaneously achieves the unique global minimum
of BOTH the original objective `ermFDRObjective L f Q lam` and the transformed objective
`ermFDRObjective (v ∘ L) g Q lam`. -/
theorem theo_ERMfDRType1To2_equivalence {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv g gDeriv gDerivInv : ℝ → ℝ}
    {lam normF normG : ℝ} (hlam : 0 < lam)
    (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hf_deriv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hg_strict : StrictConvexOn ℝ (Set.Ici 0) g)
    (hg_deriv : ∀ x > 0, HasDerivAt g (gDeriv x) x)
    (hg_inv : ∀ x > 0, gDerivInv (gDeriv x) = x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam normF))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam normF) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam normF θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam normF θ) = -(normF + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam normF).rnDeriv Q θ).toReal) Q)
    (hrG_meas : Measurable
      (ermFDROptimalDensity
        (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
        gDerivInv lam normG))
    (hvLPstar : Integrable
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
      (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hgPstar : Integrable
      (fun θ ↦ g ((ermFDROptimalMeasure Q L fDerivInv lam normF).rnDeriv Q θ).toReal) Q) :
    let v : ℝ → ℝ := transformedRiskFun gDeriv fDerivInv lam normF normG
    let Pstar : Measure M := ermFDROptimalMeasure Q L fDerivInv lam normF
    ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) gDerivInv lam normG = Pstar ∧
      Pstar ∈ acProbSimplex Q ∧
      ((fun θ ↦ (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        ermFDROptimalDensity L fDerivInv lam normF) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable L P → Integrable (fun θ ↦ f (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective L f Q lam Pstar ≤ ermFDRObjective L f Q lam P ∧
        (ermFDRObjective L f Q lam P = ermFDRObjective L f Q lam Pstar ↔ P = Pstar)) ∧
      (∀ P ∈ acProbSimplex Q,
        Integrable (fun θ ↦ v (L θ)) P → Integrable (fun θ ↦ g (P.rnDeriv Q θ).toReal) Q →
        ermFDRObjective (fun θ ↦ v (L θ)) g Q lam Pstar ≤
          ermFDRObjective (fun θ ↦ v (L θ)) g Q lam P ∧
        (ermFDRObjective (fun θ ↦ v (L θ)) g Q lam P =
          ermFDRObjective (fun θ ↦ v (L θ)) g Q lam Pstar ↔ P = Pstar)) := by
  intro v Pstar
  have hP_eq : ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) gDerivInv lam normG = Pstar :=
    theo_ERMfDRType1To2_optimalMeasure_eq hlam hr_pos hg_inv
  obtain ⟨hmem, hrn, hminF⟩ := ermFDROptimalMeasure_isUniqueMinimizer hlam hf_strict hf_deriv
    hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar
  obtain ⟨_, hrG_int, hrG_pos, hrG_norm, hgDeriv_eq⟩ :=
    transformedRiskFun_density_ae_and_deriv (normG := normG) hlam hr_int hr_pos hr_norm hg_inv
  obtain ⟨_, _, hminG⟩ := ermFDROptimalMeasure_isUniqueMinimizer hlam hg_strict hg_deriv
    hrG_meas hrG_int hrG_pos hrG_norm hgDeriv_eq (hP_eq ▸ hvLPstar) (hP_eq ▸ hgPstar)
  rw [hP_eq] at hminG
  exact ⟨hP_eq, hmem, hrn, hminF, hminG⟩

private theorem theo_ERMfDRType1To2_fDiv_equivalence_aux {Q : Measure M}
    {L : M → ℝ} {f fDerivInv g gDeriv gDerivInv : ℝ → ℝ}
    {lam normF normG : ℝ} (hlam : 0 < lam)
    (hg_inv : ∀ x > 0, gDerivInv (gDeriv x) = x)
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam normF) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam normF θ ∂Q = 1)
    (hF :
      let Pstar : Measure M := ermFDROptimalMeasure Q L fDerivInv lam normF
      Pstar ∈ acProbSimplex Q ∧
        ermFDRObjectiveFDiv L f Q lam Pstar = (ermFDRObjective L f Q lam Pstar : EReal) ∧
        (∀ P ∈ acProbSimplex Q, Integrable L P →
          ermFDRObjectiveFDiv L f Q lam Pstar ≤ ermFDRObjectiveFDiv L f Q lam P ∧
          (ermFDRObjectiveFDiv L f Q lam P = ermFDRObjectiveFDiv L f Q lam Pstar ↔ P = Pstar)))
    (hG :
      let v : ℝ → ℝ := transformedRiskFun gDeriv fDerivInv lam normF normG
      let r : M → ℝ := ermFDROptimalDensity (fun θ ↦ v (L θ)) gDerivInv lam normG
      let PG : Measure M := ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) gDerivInv lam normG
      Integrable r Q → (∀ᵐ θ ∂Q, 0 < r θ) → (∫ θ, r θ ∂Q = 1) →
        (∀ᵐ θ ∂Q, gDeriv (r θ) = -(normG + v (L θ)) / lam) →
        PG ∈ acProbSimplex Q ∧
          ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam PG =
            (ermFDRObjective (fun θ ↦ v (L θ)) g Q lam PG : EReal) ∧
          (∀ P ∈ acProbSimplex Q, Integrable (fun θ ↦ v (L θ)) P →
            ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam PG ≤
              ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam P ∧
            (ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam P =
              ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) g Q lam PG ↔ P = PG))) :
    IsSimultaneousFDivMinimizer Q L f fDerivInv g gDeriv gDerivInv lam normF normG := by
  have hP_eq : ermFDROptimalMeasure Q
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ)) gDerivInv lam normG =
      ermFDROptimalMeasure Q L fDerivInv lam normF :=
    theo_ERMfDRType1To2_optimalMeasure_eq hlam hr_pos hg_inv
  obtain ⟨hmem, hobjF, hminF⟩ := hF
  obtain ⟨_, hrG_int, hrG_pos, hrG_norm, hgDeriv_eq⟩ :=
    transformedRiskFun_density_ae_and_deriv (normG := normG) hlam hr_int hr_pos hr_norm hg_inv
  obtain ⟨_, hobjG, hminG⟩ := hG hrG_int hrG_pos hrG_norm hgDeriv_eq
  rw [hP_eq] at hobjG hminG
  exact isSimultaneousFDivMinimizer_iff.mpr ⟨hP_eq, hmem, hobjF, hobjG, hminF, hminG⟩

/-- **Theorem 2 (Unconditional `EReal` Simultaneous Unique Global Optimality for Right-Continuous
Generators)**: for strictly convex right-continuous generators $f, g$ on $[0, \infty)$ with
$f(1) = g(1) = 0$, $P^\star = P_{Q,\boldsymbol{z}}^{(f,\lambda)}$ simultaneously uniquely minimizes
both `ermFDRObjectiveFDiv L f Q lam` and `ermFDRObjectiveFDiv (v ∘ L) g Q lam` over **all**
$P \in \triangle_Q(\mathcal{M})$ with integrable risk. -/
theorem theo_ERMfDRType1To2_fDiv_equivalence {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv g gDeriv gDerivInv : ℝ → ℝ}
    {lam normF normG : ℝ} (hlam : 0 < lam)
    (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf_cont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf_deriv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hg_strict : StrictConvexOn ℝ (Set.Ici 0) g)
    (hg1 : g 1 = 0) (hg_cont0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)))
    (hg_deriv : ∀ x > 0, HasDerivAt g (gDeriv x) x)
    (hg_inv : ∀ x > 0, gDerivInv (gDeriv x) = x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam normF))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam normF) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam normF θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam normF θ) = -(normF + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam normF).rnDeriv Q θ).toReal) Q)
    (hrG_meas : Measurable
      (ermFDROptimalDensity
        (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
        gDerivInv lam normG))
    (hvLPstar : Integrable
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
      (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hgPstar : Integrable
      (fun θ ↦ g ((ermFDROptimalMeasure Q L fDerivInv lam normF).rnDeriv Q θ).toReal) Q) :
    IsSimultaneousFDivMinimizer Q L f fDerivInv g gDeriv gDerivInv lam normF normG := by
  have hP_eq := theo_ERMfDRType1To2_optimalMeasure_eq
    (gDeriv := gDeriv) (normG := normG) hlam hr_pos hg_inv
  exact theo_ERMfDRType1To2_fDiv_equivalence_aux hlam hg_inv hr_int hr_pos hr_norm
    (ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam hf_strict hf1 hf_cont0 hf_deriv
      hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar)
    (fun hrG_int hrG_pos hrG_norm hgDeriv_eq ↦
      ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam hg_strict hg1 hg_cont0 hg_deriv
        hrG_meas hrG_int hrG_pos hrG_norm hgDeriv_eq (hP_eq ▸ hvLPstar) (hP_eq ▸ hgPstar))

/-- **Theorem 2 (Unconditional `EReal` Simultaneous Unique Global Optimality: Right-Continuous $f$
to Boundary-Infinite $g$ with `fDivAtZero g = ⊤`)**: covers transforming e.g. KL regularization
($f(x) = x\log x$) into Reverse-KL or Jeffrey's regularization (`fDivAtZero g = ⊤`) over **all**
$P \in \triangle_Q(\mathcal{M})$ with integrable risk. -/
theorem theo_ERMfDRType1To2_fDiv_equivalence_of_fDivAtZero_eq_top
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv g gDeriv gDerivInv : ℝ → ℝ}
    {lam normF normG : ℝ} (hlam : 0 < lam)
    (hf_strict : StrictConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf_cont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hf_deriv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hg_strict : StrictConvexOn ℝ (Set.Ioi 0) g)
    (hg1 : g 1 = 0) (hg0 : InformationTheory.fDivAtZero g = ⊤)
    (hg_deriv : ∀ x > 0, HasDerivAt g (gDeriv x) x)
    (hg_inv : ∀ x > 0, gDerivInv (gDeriv x) = x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam normF))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam normF) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam normF θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam normF θ) = -(normF + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam normF).rnDeriv Q θ).toReal) Q)
    (hrG_meas : Measurable
      (ermFDROptimalDensity
        (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
        gDerivInv lam normG))
    (hvLPstar : Integrable
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
      (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hgPstar : Integrable
      (fun θ ↦ g ((ermFDROptimalMeasure Q L fDerivInv lam normF).rnDeriv Q θ).toReal) Q) :
    IsSimultaneousFDivMinimizer Q L f fDerivInv g gDeriv gDerivInv lam normF normG := by
  have hP_eq := theo_ERMfDRType1To2_optimalMeasure_eq
    (gDeriv := gDeriv) (normG := normG) hlam hr_pos hg_inv
  exact theo_ERMfDRType1To2_fDiv_equivalence_aux hlam hg_inv hr_int hr_pos hr_norm
    (ermFDROptimalMeasure_fDiv_isUniqueMinimizer hlam hf_strict hf1 hf_cont0 hf_deriv
      hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar)
    (fun hrG_int hrG_pos hrG_norm hgDeriv_eq ↦
      ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top
        hlam hg_strict hg1 hg0 hg_deriv hrG_meas hrG_int hrG_pos hrG_norm hgDeriv_eq
        (hP_eq ▸ hvLPstar) (hP_eq ▸ hgPstar))

/-- **Theorem 2 (Unconditional `EReal` Simultaneous Unique Global Optimality: Both $f, g$
Boundary-Infinite with `fDivAtZero = ⊤`)**: symmetric variant covering transformations between two
boundary-infinite divergences such as Reverse KL and Jeffrey's divergence. -/
theorem theo_ERMfDRType1To2_fDiv_equivalence_of_both_fDivAtZero_eq_top
    {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {f fDeriv fDerivInv g gDeriv gDerivInv : ℝ → ℝ}
    {lam normF normG : ℝ} (hlam : 0 < lam)
    (hf_strict : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf0 : InformationTheory.fDivAtZero f = ⊤)
    (hf_deriv : ∀ x > 0, HasDerivAt f (fDeriv x) x)
    (hg_strict : StrictConvexOn ℝ (Set.Ioi 0) g)
    (hg1 : g 1 = 0) (hg0 : InformationTheory.fDivAtZero g = ⊤)
    (hg_deriv : ∀ x > 0, HasDerivAt g (gDeriv x) x)
    (hg_inv : ∀ x > 0, gDerivInv (gDeriv x) = x)
    (hr_meas : Measurable (ermFDROptimalDensity L fDerivInv lam normF))
    (hr_int : Integrable (ermFDROptimalDensity L fDerivInv lam normF) Q)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ)
    (hr_norm : ∫ θ, ermFDROptimalDensity L fDerivInv lam normF θ ∂Q = 1)
    (hfDeriv_eq : ∀ᵐ θ ∂Q,
      fDeriv (ermFDROptimalDensity L fDerivInv lam normF θ) = -(normF + L θ) / lam)
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hfPstar : Integrable
      (fun θ ↦ f ((ermFDROptimalMeasure Q L fDerivInv lam normF).rnDeriv Q θ).toReal) Q)
    (hrG_meas : Measurable
      (ermFDROptimalDensity
        (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
        gDerivInv lam normG))
    (hvLPstar : Integrable
      (fun θ ↦ transformedRiskFun gDeriv fDerivInv lam normF normG (L θ))
      (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hgPstar : Integrable
      (fun θ ↦ g ((ermFDROptimalMeasure Q L fDerivInv lam normF).rnDeriv Q θ).toReal) Q) :
    IsSimultaneousFDivMinimizer Q L f fDerivInv g gDeriv gDerivInv lam normF normG := by
  have hP_eq := theo_ERMfDRType1To2_optimalMeasure_eq
    (gDeriv := gDeriv) (normG := normG) hlam hr_pos hg_inv
  exact theo_ERMfDRType1To2_fDiv_equivalence_aux hlam hg_inv hr_int hr_pos hr_norm
    (ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top
      hlam hf_strict hf1 hf0 hf_deriv hr_meas hr_int hr_pos hr_norm hfDeriv_eq hLPstar hfPstar)
    (fun hrG_int hrG_pos hrG_norm hgDeriv_eq ↦
      ermFDROptimalMeasure_fDiv_isUniqueMinimizer_of_fDivAtZero_eq_top
        hlam hg_strict hg1 hg0 hg_deriv hrG_meas hrG_int hrG_pos hrG_norm hgDeriv_eq
        (hP_eq ▸ hvLPstar) (hP_eq ▸ hgPstar))

/-- **Calibrated Minimum Objective Value Equality (Eq. (30) `\label{EqDefHfromF2G}`)**:
because `normG` enters `transformedRiskFun` only as an additive constant `-normG`, the optimal
measures agree for every `normG`, while the minimum objective values in Eq. (30) coincide
precisely when `normG` is calibrated to
$$\int \left(-\lambda\dot{g}(r^\star(\theta)) - L(\theta)\right)\,\mathrm{d}P^\star(\theta) +
\lambda\left(D_g(P^\star \Vert Q) - D_f(P^\star \Vert Q)\right).$$ -/
theorem theo_ERMfDRType1To2_minValue_eq {Q : Measure M} {L : M → ℝ}
    {f g gDeriv gDerivInv fDerivInv : ℝ → ℝ} {lam normF : ℝ} (hlam : 0 < lam)
    (hg_inv : ∀ x > 0, gDerivInv (gDeriv x) = x)
    (hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L fDerivInv lam normF θ)
    (hPstar_prob : IsProbabilityMeasure (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hLPstar : Integrable L (ermFDROptimalMeasure Q L fDerivInv lam normF))
    (hgDerivPstar : Integrable
      (fun θ ↦ gDeriv (ermFDROptimalDensity L fDerivInv lam normF θ))
      (ermFDROptimalMeasure Q L fDerivInv lam normF)) :
    let Pstar : Measure M := ermFDROptimalMeasure Q L fDerivInv lam normF
    let normG : ℝ :=
      (∫ θ, (-lam * gDeriv (ermFDROptimalDensity L fDerivInv lam normF θ) - L θ) ∂Pstar) +
        lam * (fDivergence g Pstar Q - fDivergence f Pstar Q)
    let v : ℝ → ℝ := transformedRiskFun gDeriv fDerivInv lam normF normG
    ermFDRObjective (fun θ ↦ v (L θ)) g Q lam
        (ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) gDerivInv lam normG) =
      ermFDRObjective L f Q lam Pstar := by
  intro Pstar normG v
  have hP_eq : ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) gDerivInv lam normG = Pstar :=
    theo_ERMfDRType1To2_optimalMeasure_eq hlam hr_pos hg_inv
  rw [hP_eq, ermFDRObjective_apply, ermFDRObjective_apply, expectedEmpiricalRisk_apply,
    expectedEmpiricalRisk_apply]
  have h1 : Integrable
      (fun θ ↦ -lam * gDeriv (ermFDROptimalDensity L fDerivInv lam normF θ) - L θ) Pstar :=
    (hgDerivPstar.const_mul (-lam)).sub hLPstar
  have h2 : Integrable (fun θ ↦ L θ - normG) Pstar :=
    hLPstar.sub (integrable_const normG)
  have hcongr : (fun θ ↦ v (L θ)) =
      fun θ ↦ (-lam * gDeriv (ermFDROptimalDensity L fDerivInv lam normF θ) - L θ) +
        (L θ - normG) := by
    ext θ
    dsimp only [v]
    rw [transformedRiskFun_apply, ermFDROptimalDensity_apply]
    ring
  rw [hcongr, integral_add h1 h2, integral_sub hLPstar (integrable_const normG),
    integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, normG]
  ring

/-- **Counterexample to Uncalibrated Minimum-Value Equality in Eq. (30)**: on $\mathbb{R}$ with
Dirac reference measure $Q = \delta_0$, empirical risk
$L = \mathrm{empiricalRisk}\;(\theta, x \mapsto x \theta)\;(\hat{y}, y \mapsto (\hat{y} - y)^2)\;
((0, 0))$ ($L(\theta) = 0$), $\lambda = 1$, $f = g = \mathrm{klGen}$, genuine normalizing
multipliers $\mathrm{normF} = N_{Q, L}(1) = -1$ and $\mathrm{normG} = N_{Q, v \circ L}(1) = 0$,
the optimal probability measures both equal $\delta_0$ whereas the minimum objective values in
Eq. (30) are $0$ and $-1$. -/
theorem theo_ERMfDRType1To2_minValue_shift_counterexample :
    let Q : Measure ℝ := Measure.dirac (0 : ℝ)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (0, 0))
    let v : ℝ → ℝ := transformedRiskFun klGenDeriv klGenDerivInv 1 (-1) 0
    IsProbabilityMeasure Q ∧
      IsNormalizingBeta Q L klGenDerivInv 1 (-1) ∧
      normalizationFun Q L klGenDerivInv 1 = -1 ∧
      IsNormalizingBeta Q (fun θ ↦ v (L θ)) klGenDerivInv 1 0 ∧
      normalizationFun Q (fun θ ↦ v (L θ)) klGenDerivInv 1 = 0 ∧
      ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) klGenDerivInv 1 0 =
        ermFDROptimalMeasure Q L klGenDerivInv 1 (-1) ∧
      ermFDRObjective (fun θ ↦ v (L θ)) klGen Q 1
          (ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) klGenDerivInv 1 0) ≠
        ermFDRObjective L klGen Q 1
          (ermFDROptimalMeasure Q L klGenDerivInv 1 (-1)) := by
  intro Q L v
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hL_zero : ∀ θ : ℝ, L θ = 0 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have hrF : ∀ θ : ℝ, ermFDROptimalDensity L klGenDerivInv 1 (-1) θ = 1 := fun θ ↦ by
    simp [hL_zero θ, ermFDROptimalDensity_apply, klGenDerivInv_apply]
  have hrG : ∀ θ : ℝ,
      ermFDROptimalDensity (fun ν ↦ v (L ν)) klGenDerivInv 1 0 θ = 1 := fun θ ↦ by
    have hinv : klGenDerivInv
        (klGenDeriv (ermFDROptimalDensity L klGenDerivInv 1 (-1) θ)) =
          ermFDROptimalDensity L klGenDerivInv 1 (-1) θ := by
      rw [ermFDROptimalDensity_apply]
      exact klGenDerivInv_klGenDeriv (klGenDerivInv_pos _)
    rw [transformedRiskFun_density_eq L klGenDeriv klGenDerivInv klGenDerivInv one_ne_zero (-1) 0
      θ hinv, hrF θ]
  have hnormF_eq_fun : ermFDROptimalDensity L klGenDerivInv 1 (-1) = fun _ ↦ (1 : ℝ) :=
    funext hrF
  have hnormF : IsNormalizingBeta Q L klGenDerivInv 1 (-1) := by
    refine isNormalizingBeta_iff.mpr ⟨mem_validBetaSet_iff.mpr fun θ _ ↦ ?_, ?_, ?_⟩
    · rw [← ermFDROptimalDensity_apply L klGenDerivInv 1 (-1) θ, hrF θ]
      exact zero_lt_one
    · rw [hnormF_eq_fun]
      exact integrable_const 1
    · rw [hnormF_eq_fun]
      simp [Measure.real]
  have hnormF_eq : normalizationFun Q L klGenDerivInv 1 = -1 :=
    (normalizationFun_eq_iff strictMono_klGenDerivInv
      (mem_permissibleLambdaSet_iff.mpr ⟨zero_lt_one, -1, hnormF⟩)).mpr hnormF
  have hnormG_eq_fun :
      ermFDROptimalDensity (fun ν ↦ v (L ν)) klGenDerivInv 1 0 = fun _ ↦ (1 : ℝ) :=
    funext hrG
  have hnormG : IsNormalizingBeta Q (fun θ ↦ v (L θ)) klGenDerivInv 1 0 := by
    refine isNormalizingBeta_iff.mpr ⟨mem_validBetaSet_iff.mpr fun θ _ ↦ ?_, ?_, ?_⟩
    · rw [← ermFDROptimalDensity_apply (fun ν ↦ v (L ν)) klGenDerivInv 1 0 θ, hrG θ]
      exact zero_lt_one
    · rw [hnormG_eq_fun]
      exact integrable_const 1
    · rw [hnormG_eq_fun]
      simp [Measure.real]
  have hnormG_eq : normalizationFun Q (fun θ ↦ v (L θ)) klGenDerivInv 1 = 0 :=
    (normalizationFun_eq_iff strictMono_klGenDerivInv
      (mem_permissibleLambdaSet_iff.mpr ⟨zero_lt_one, 0, hnormG⟩)).mpr hnormG
  have hPstarF : ermFDROptimalMeasure Q L klGenDerivInv 1 (-1) = Q := by
    have h1 : (fun θ ↦ ENNReal.ofReal (ermFDROptimalDensity L klGenDerivInv 1 (-1) θ)) = 1 := by
      ext θ
      rw [hrF θ, ENNReal.ofReal_one]
      rfl
    rw [ermFDROptimalMeasure_def, h1, withDensity_one]
  have hPstarG : ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) klGenDerivInv 1 0 = Q := by
    have h1 : (fun θ ↦ ENNReal.ofReal
        (ermFDROptimalDensity (fun ν ↦ v (L ν)) klGenDerivInv 1 0 θ)) = 1 := by
      ext θ
      rw [hrG θ, ENNReal.ofReal_one]
      rfl
    rw [ermFDROptimalMeasure_def, h1, withDensity_one]
  refine ⟨hQ_prob, hnormF, hnormF_eq, hnormG, hnormG_eq, hPstarG.trans hPstarF.symm, ?_⟩
  rw [hPstarG, hPstarF, ermFDRObjective_self klGen_one, ermFDRObjective_self klGen_one]
  have hv0 : (fun θ ↦ v (L θ)) = fun _ ↦ (-1 : ℝ) := by
    ext θ
    simp [v, hL_zero θ, transformedRiskFun_apply, klGenDeriv_apply, klGenDerivInv_apply]
  rw [expectedEmpiricalRisk_apply, expectedEmpiricalRisk_apply, hv0]
  simp [Q, hL_zero]

/-! ### Section V-D: Sign Discrepancy in Printed Eq. (31) -/

/-- Literal printed expression in Eq. (31) (`ISIT_2024a__Arxiv_V2.tex:837`), which carries a
positive leading sign $+\lambda$ instead of $-\lambda$. -/
noncomputable def printedTransformedRiskFun
    (gDeriv fDerivInv : ℝ → ℝ) (lam normF normG t : ℝ) : ℝ :=
  lam * gDeriv (fDerivInv (-(normF + t) / lam)) - normG

omit [MeasurableSpace M] in
/-- Definitional formula for `printedTransformedRiskFun`. -/
theorem printedTransformedRiskFun_def (gDeriv fDerivInv : ℝ → ℝ) (lam normF normG : ℝ) :
    printedTransformedRiskFun gDeriv fDerivInv lam normF normG =
      fun t ↦ lam * gDeriv (fDerivInv (-(normF + t) / lam)) - normG := by rfl

omit [MeasurableSpace M] in
/-- Evaluation of `printedTransformedRiskFun` at $t$. -/
@[simp, grind =]
theorem printedTransformedRiskFun_apply (gDeriv fDerivInv : ℝ → ℝ) (lam normF normG t : ℝ) :
    printedTransformedRiskFun gDeriv fDerivInv lam normF normG t =
      lam * gDeriv (fDerivInv (-(normF + t) / lam)) - normG := by rfl

/-- **Counterexample to the printed $+\lambda$ sign in Eq. (31)**: on $[0, 1]$ with
$Q = \mathrm{vol}|_{[0,1]}$, empirical risk
$L = \mathrm{empiricalRisk}\;(\theta, x \mapsto x \theta)\;(\hat{y}, y \mapsto (\hat{y} - y)^2)\;
((1, 0))$ ($L(\theta) = \theta^2$), $\lambda = 1$, $f = \mathrm{klGen}$,
$g = \mathrm{revKlGen}$, and genuine normalizing multiplier
$\mathrm{normF} = \mathrm{klOptimalBeta}(Q, L, 1)$, for **every** choice of
$\mathrm{normG} \in \mathbb{R}$, the printed formula `printedTransformedRiskFun` produces an
everywhere-negative density $\dot{g}^{-1}(-(\mathrm{normG} + v_{\mathrm{print}}(L(\theta)))/1) < 0$,
so $\mathrm{normG} \notin \mathcal{B}$ and the resulting measure is the zero measure
$0 \neq P^\star$. -/
theorem theo_ERMfDRType1To2_printedSign_counterexample :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (1, 0))
    let normF : ℝ := klOptimalBeta Q L 1
    IsProbabilityMeasure Q ∧
      IsNormalizingBeta Q L klGenDerivInv 1 normF ∧
      ∀ normG : ℝ,
        let vPrint : ℝ → ℝ := printedTransformedRiskFun revKlGenDeriv klGenDerivInv 1 normF normG
        normG ∉ validBetaSet Q (fun θ ↦ vPrint (L θ)) revKlGenDerivInv 1 ∧
          ermFDROptimalMeasure Q (fun θ ↦ vPrint (L θ)) revKlGenDerivInv 1 normG = 0 ∧
          ermFDROptimalMeasure Q (fun θ ↦ vPrint (L θ)) revKlGenDerivInv 1 normG ≠
            ermFDROptimalMeasure Q L klGenDerivInv 1 normF := by
  intro Q L normF
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  have hL_sq : ∀ θ : ℝ, L θ = θ ^ 2 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have hL_meas : Measurable L := by
    rw [show L = fun θ : ℝ ↦ θ ^ 2 from funext hL_sq]
    fun_prop
  have hL_lb : ∀ᵐ θ ∂Q, (0 : ℝ) ≤ L θ :=
    Filter.Eventually.of_forall fun θ ↦ by rw [hL_sq θ]; exact sq_nonneg θ
  have hnorm : IsNormalizingBeta Q L klGenDerivInv 1 normF :=
    kl_isNormalizingBeta (Q := Q) hL_meas.aestronglyMeasurable hL_lb zero_lt_one
  refine ⟨hQ_prob, hnorm, fun normG ↦ ?_⟩
  intro vPrint
  have hneg : ∀ θ : ℝ,
      ermFDROptimalDensity (fun ν ↦ vPrint (L ν)) revKlGenDerivInv 1 normG θ < 0 := by
    intro θ
    dsimp only [vPrint]
    rw [ermFDROptimalDensity_apply, printedTransformedRiskFun_apply, revKlGenDeriv_apply,
      revKlGenDerivInv_apply]
    have harg : -(normG + (1 * -(1 / klGenDerivInv (-(normF + L θ) / 1)) - normG)) / 1 =
        1 / klGenDerivInv (-(normF + L θ) / 1) := by ring
    rw [harg]
    have hpos : 0 < 1 / klGenDerivInv (-(normF + L θ) / 1) :=
      one_div_pos.mpr (klGenDerivInv_pos _)
    linarith [one_div_pos.mpr hpos]
  have hnot_mem : normG ∉ validBetaSet Q (fun θ ↦ vPrint (L θ)) revKlGenDerivInv 1 := by
    rw [mem_validBetaSet_iff, not_forall]
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have h1 : Q Set.univ = 0 := by rw [h0]; rfl
      simp [Q] at h1
    have hsupp_ne : Q.support.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hQ_ne (Measure.support_eq_empty_iff.mp hempty)
    obtain ⟨θ₀, hθ₀⟩ := hsupp_ne
    refine ⟨θ₀, fun hmem ↦ ?_⟩
    have hlt := hneg θ₀
    rw [ermFDROptimalDensity_apply] at hlt
    exact (hmem hθ₀).not_gt hlt
  have hzero : ermFDROptimalMeasure Q (fun θ ↦ vPrint (L θ)) revKlGenDerivInv 1 normG = 0 := by
    rw [ermFDROptimalMeasure_def]
    have h0 : (fun θ ↦ ENNReal.ofReal
        (ermFDROptimalDensity (fun ν ↦ vPrint (L ν)) revKlGenDerivInv 1 normG θ)) = 0 := by
      ext θ
      exact ENNReal.ofReal_of_nonpos (hneg θ).le
    rw [h0, withDensity_zero]
  have hPstar_prob : IsProbabilityMeasure (ermFDROptimalMeasure Q L klGenDerivInv 1 normF) :=
    isProbabilityMeasure_ermFDROptimalMeasure hnorm.integrable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [ermFDROptimalDensity_apply]; exact (klGenDerivInv_pos _).le)
      hnorm.integral_eq_one
  refine ⟨hnot_mem, hzero, fun hEq ↦ ?_⟩
  rw [hzero] at hEq
  exact IsProbabilityMeasure.ne_zero _ hEq.symm

/-! ### Section V-E: Example 3 — KL to Reverse-KL Equivalence -/

/-- Transformed risk function in Example 3 (`Example4Type_II.tex`, Eq. `\label{Eq_V_example4}`):
$$v(t) = \lambda \exp\!\left(\frac{t}{\lambda} +
\log \int \exp\!\left(-\frac{1}{\lambda} L(\nu)\right)\mathrm{d}Q(\nu)\right) - \beta.$$ -/
noncomputable def example4TransformedRisk (Q : Measure M) (L : M → ℝ)
    (lam beta t : ℝ) : ℝ :=
  lam * Real.exp (t / lam + Real.log (klPartitionFun Q L lam)) - beta

/-- Definitional formula for `example4TransformedRisk`. -/
theorem example4TransformedRisk_def (Q : Measure M) (L : M → ℝ) (lam beta : ℝ) :
    example4TransformedRisk Q L lam beta =
      fun t ↦ lam * Real.exp (t / lam + Real.log (klPartitionFun Q L lam)) - beta := by rfl

/-- Evaluation of `example4TransformedRisk` at $t$. -/
@[simp, grind =]
theorem example4TransformedRisk_apply (Q : Measure M) (L : M → ℝ) (lam beta t : ℝ) :
    example4TransformedRisk Q L lam beta t =
      lam * Real.exp (t / lam + Real.log (klPartitionFun Q L lam)) - beta := by rfl

/-- `example4TransformedRisk` coincides with `transformedRiskFun` specialized to
$f = \mathrm{klGen}$, $g = \mathrm{revKlGen}$, $\mathrm{normF} = \mathrm{klOptimalBeta}(Q, L,
\lambda)$, and $\mathrm{normG} = \beta$. -/
theorem example4TransformedRisk_eq_transformedRiskFun (Q : Measure M) (L : M → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (beta t : ℝ) :
    example4TransformedRisk Q L lam beta t =
      transformedRiskFun revKlGenDeriv klGenDerivInv lam (klOptimalBeta Q L lam) beta t := by
  rw [example4TransformedRisk_apply, transformedRiskFun_apply, revKlGenDeriv_apply,
    klGenDerivInv_apply, klOptimalBeta_apply, one_div, ← Real.exp_neg]
  congr 1
  have harg : -(-(-lam + lam * Real.log (klPartitionFun Q L lam) + t) / lam - 1) =
      t / lam + Real.log (klPartitionFun Q L lam) := by
    field_simp [hlam]
    ring
  rw [harg]
  ring

/-- **Density identity in Example 3 (`Example4Type_II.tex`, Eq. (35))**: substituting
`example4TransformedRisk` into the Reverse-KL optimal density $\frac{\lambda}{v(L(\theta)) +
\beta}$ recovers the Type-I KL Gibbs density
$\frac{\exp(-\frac{1}{\lambda} L(\theta))}{\int \exp(-\frac{1}{\lambda} L(\nu))\,\mathrm{d}Q(\nu)}$.
-/
theorem example4_reverseKL_density_eq_kl_gibbs {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hgibbs_int : Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q)
    (beta : ℝ) (θ : M) :
    ermFDROptimalDensity (fun ν ↦ example4TransformedRisk Q L lam beta (L ν))
        revKlGenDerivInv lam beta θ =
      Real.exp (-(1 / lam) * L θ) / ∫ ν, Real.exp (-(1 / lam) * L ν) ∂Q := by
  have hfun : (fun ν ↦ example4TransformedRisk Q L lam beta (L ν)) =
      fun ν ↦ transformedRiskFun revKlGenDeriv klGenDerivInv lam
        (klOptimalBeta Q L lam) beta (L ν) :=
    funext fun ν ↦ example4TransformedRisk_eq_transformedRiskFun Q L hlam.ne' beta (L ν)
  have hinv : revKlGenDerivInv
      (revKlGenDeriv (ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) θ)) =
        ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) θ := by
    rw [ermFDROptimalDensity_apply]
    exact revKlGenDerivInv_revKlGenDeriv (klGenDerivInv_pos _)
  rw [hfun,
    transformedRiskFun_density_eq L revKlGenDeriv revKlGenDerivInv klGenDerivInv hlam.ne'
      (klOptimalBeta Q L lam) beta θ hinv,
    ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int θ]

/-- **Full Optimality Equivalence in Example 3**: for any $\beta \in
\mathbb{R}$, the Type-I KL Gibbs probability measure
$P^\star = P_{Q,\boldsymbol{z}}^{(\mathrm{KL},\lambda)}$ coincides with the Reverse-KL optimal
measure for `example4TransformedRisk Q L lam beta ∘ L` and simultaneously uniquely minimizes both
`ermFDRObjectiveFDiv L klGen Q lam` and
`ermFDRObjectiveFDiv (example4TransformedRisk Q L lam beta ∘ L) revKlGen Q lam` over **all**
$P \in \triangle_Q(\mathcal{M})$ with integrable risk. -/
theorem example4_equivalence_fDiv_isUniqueMinimizer {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hL_meas : Measurable L)
    (hgibbs_int : Integrable (fun ν ↦ Real.exp (-(1 / lam) * L ν)) Q)
    (hLPstar : Integrable L
      (ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)))
    (hfPstar : Integrable
      (fun θ ↦ klGen ((ermFDROptimalMeasure Q L klGenDerivInv lam
        (klOptimalBeta Q L lam)).rnDeriv Q θ).toReal) Q)
    (hvLPstar : Integrable
      (fun θ ↦ example4TransformedRisk Q L lam beta (L θ))
      (ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)))
    (hgPstar : Integrable
      (fun θ ↦ revKlGen ((ermFDROptimalMeasure Q L klGenDerivInv lam
        (klOptimalBeta Q L lam)).rnDeriv Q θ).toReal) Q) :
    let v : ℝ → ℝ := example4TransformedRisk Q L lam beta
    let Pstar : Measure M := ermFDROptimalMeasure Q L klGenDerivInv lam (klOptimalBeta Q L lam)
    ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) revKlGenDerivInv lam beta = Pstar ∧
      Pstar ∈ acProbSimplex Q ∧
      ermFDRObjectiveFDiv L klGen Q lam Pstar = (ermFDRObjective L klGen Q lam Pstar : EReal) ∧
      ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q lam Pstar =
        (ermFDRObjective (fun θ ↦ v (L θ)) revKlGen Q lam Pstar : EReal) ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L klGen Q lam Pstar ≤ ermFDRObjectiveFDiv L klGen Q lam P ∧
        (ermFDRObjectiveFDiv L klGen Q lam P = ermFDRObjectiveFDiv L klGen Q lam Pstar ↔
          P = Pstar)) ∧
      (∀ P ∈ acProbSimplex Q, Integrable (fun θ ↦ v (L θ)) P →
        ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q lam Pstar ≤
          ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q lam P ∧
        (ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q lam P =
          ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q lam Pstar ↔
          P = Pstar)) := by
  intro v Pstar
  have hfun : (fun θ ↦ v (L θ)) =
      fun θ ↦ transformedRiskFun revKlGenDeriv klGenDerivInv lam
        (klOptimalBeta Q L lam) beta (L θ) :=
    funext fun θ ↦ example4TransformedRisk_eq_transformedRiskFun Q L hlam.ne' beta (L θ)
  have hr_eq : ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) =
      fun θ ↦ Real.exp (-(1 / lam) * L θ) / klPartitionFun Q L lam := by
    ext θ; rw [ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int θ, klPartitionFun_apply]
  have hr_meas :
      Measurable (ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam)) := by
    rw [ermFDROptimalDensity_def, klGenDerivInv_def]; fun_prop
  have hr_int :
      Integrable (ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam)) Q := by
    rw [hr_eq]; exact hgibbs_int.div_const (klPartitionFun Q L lam)
  have hr_pos :
      ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) θ :=
    Filter.Eventually.of_forall fun _ ↦ by
      rw [ermFDROptimalDensity_apply]; exact klGenDerivInv_pos _
  have hr_norm :
      ∫ θ, ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) θ ∂Q = 1 :=
    integral_ermFDROptimalDensity_klOptimalBeta hlam hgibbs_int
  have hfDeriv_eq : ∀ᵐ θ ∂Q,
      klGenDeriv (ermFDROptimalDensity L klGenDerivInv lam (klOptimalBeta Q L lam) θ) =
        -(klOptimalBeta Q L lam + L θ) / lam :=
    Filter.Eventually.of_forall fun _ ↦ by
      rw [ermFDROptimalDensity_apply]; exact klGenDeriv_klGenDerivInv _
  have hrG_meas : Measurable
      (ermFDROptimalDensity
        (fun θ ↦ transformedRiskFun revKlGenDeriv klGenDerivInv lam
          (klOptimalBeta Q L lam) beta (L θ))
        revKlGenDerivInv lam beta) := by
    rw [ermFDROptimalDensity_def, revKlGenDerivInv_def, transformedRiskFun_def,
      revKlGenDeriv_def, klGenDerivInv_def]
    fun_prop
  have res := isSimultaneousFDivMinimizer_iff.mp
    (theo_ERMfDRType1To2_fDiv_equivalence_of_fDivAtZero_eq_top (normG := beta)
      hlam strictConvexOn_klGen_Ici klGen_one tendsto_klGen_nhdsWithin_zero
      (fun _ hx ↦ hasDerivAt_klGen hx) strictConvexOn_revKlGen_Ioi revKlGen_one
      fDivAtZero_revKlGen_eq_top (fun _ hx ↦ hasDerivAt_revKlGen hx)
      (fun _ hx ↦ revKlGenDerivInv_revKlGenDeriv hx) hr_meas hr_int hr_pos hr_norm
      hfDeriv_eq hLPstar hfPstar hrG_meas (hfun ▸ hvLPstar) hgPstar)
  simpa only [hfun] using res

/-! ### Section V-F: Continuous Non-Dirac Joint Non-Vacuity Witness -/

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
    rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1; linarith
  have hne₂ : volume.restrict (Set.Icc m₂ b) ≠ 0 := by
    intro h0
    have h1 : (volume.restrict (Set.Icc m₂ b)) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1; linarith
  have hnb₁ : NeBot (ae (volume.restrict (Set.Icc a m₁))) :=
    Filter.NeBot.mk fun hbot ↦ hne₁ (ae_eq_bot.mp hbot)
  have hnb₂ : NeBot (ae (volume.restrict (Set.Icc m₂ b))) :=
    Filter.NeBot.mk fun hbot ↦ hne₂ (ae_eq_bot.mp hbot)
  obtain ⟨θ₁, hθ₁_eq, hθ₁_mem⟩ := (hae₁.and (ae_restrict_mem measurableSet_Icc)).exists
  obtain ⟨θ₂, hθ₂_eq, hθ₂_mem⟩ := (hae₂.and (ae_restrict_mem measurableSet_Icc)).exists
  have hIcc₁ : θ₁ ∈ Set.Icc a b := ⟨hθ₁_mem.1, hθ₁_mem.2.trans (hm₁₂.trans hm₂b).le⟩
  have hIcc₂ : θ₂ ∈ Set.Icc a b := ⟨(ham₁.trans hm₁₂).le.trans hθ₂_mem.1, hθ₂_mem.2⟩
  have hlt₁₂ : θ₁ < θ₂ := lt_of_le_of_lt hθ₁_mem.2 (lt_of_lt_of_le hm₁₂ hθ₂_mem.1)
  have hlt_r := hr_anti hIcc₁ hIcc₂ hlt₁₂
  linarith

/-- **Continuous joint non-vacuity witness for Theorem 2**: on $[0, 1]$ equipped with
$Q = \mathrm{vol}|_{[0,1]}$, $L(\theta) = \theta^2$, $\lambda = 1$, $f = \mathrm{klGen}$,
$g = \mathrm{revKlGen}$, $\mathrm{normF} = \mathrm{klOptimalBeta}(Q, L, 1)$, and calibrated
$\mathrm{normG}$, the non-trivial Gibbs measure $P^\star \neq Q$ coincides with the Reverse-KL
optimal measure for $v \circ L$, strictly improves upon $Q$, simultaneously uniquely minimizes
both `ermFDRObjectiveFDiv` problems over all $P \in \triangle_Q(\mathcal{M})$ with integrable risk,
and achieves identical calibrated minimum objective values. -/
theorem theo_ERMfDRType1To2_nonvacuity_continuous :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let L : ℝ → ℝ := fun θ ↦ θ ^ 2
    let normF : ℝ := klOptimalBeta Q L 1
    let Pstar : Measure ℝ := ermFDROptimalMeasure Q L klGenDerivInv 1 normF
    let normG : ℝ :=
      (∫ θ, (-1 * revKlGenDeriv (ermFDROptimalDensity L klGenDerivInv 1 normF θ) - L θ) ∂Pstar) +
        1 * (fDivergence revKlGen Pstar Q - fDivergence klGen Pstar Q)
    let v : ℝ → ℝ := transformedRiskFun revKlGenDeriv klGenDerivInv 1 normF normG
    IsProbabilityMeasure Q ∧
      Pstar ∈ acProbSimplex Q ∧
      Pstar ≠ Q ∧
      ermFDRObjectiveFDiv L klGen Q 1 Pstar < ermFDRObjectiveFDiv L klGen Q 1 Q ∧
      ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) revKlGenDerivInv 1 normG = Pstar ∧
      (∀ P ∈ acProbSimplex Q, Integrable L P →
        ermFDRObjectiveFDiv L klGen Q 1 Pstar ≤ ermFDRObjectiveFDiv L klGen Q 1 P ∧
        (ermFDRObjectiveFDiv L klGen Q 1 P = ermFDRObjectiveFDiv L klGen Q 1 Pstar ↔
          P = Pstar)) ∧
      (∀ P ∈ acProbSimplex Q, Integrable (fun θ ↦ v (L θ)) P →
        ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q 1 Pstar ≤
          ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q 1 P ∧
        (ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q 1 P =
          ermFDRObjectiveFDiv (fun θ ↦ v (L θ)) revKlGen Q 1 Pstar ↔
          P = Pstar)) ∧
      ermFDRObjective (fun θ ↦ v (L θ)) revKlGen Q 1
          (ermFDROptimalMeasure Q (fun θ ↦ v (L θ)) revKlGenDerivInv 1 normG) =
        ermFDRObjective L klGen Q 1 Pstar := by
  intro Q L normF Pstar normG v
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  have hL_meas : Measurable L := by dsimp [L]; fun_prop
  have hgibbs_int : Integrable (fun ν ↦ Real.exp (-(1 / 1) * L ν)) Q := by
    rw [show (fun ν ↦ Real.exp (-(1 / 1) * L ν)) = fun ν ↦ Real.exp (-ν ^ 2) from
      funext fun ν ↦ by dsimp [L]; ring_nf]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hZ_pos : 0 < klPartitionFun Q L 1 := klPartitionFun_pos hgibbs_int
  have hPstar_ac : Pstar ≪ Q :=
    ermFDROptimalMeasure_absolutelyContinuous Q L klGenDerivInv 1 normF
  have hr_eq : ermFDROptimalDensity L klGenDerivInv 1 normF =
      fun θ ↦ Real.exp (-θ ^ 2) / klPartitionFun Q L 1 := by
    ext θ
    dsimp only [normF]
    rw [ermFDROptimalDensity_klOptimalBeta zero_lt_one hgibbs_int θ, ← klPartitionFun_apply]
    dsimp [L]
    simp only [one_div, inv_one, neg_mul, one_mul]
  have hr_meas : Measurable (ermFDROptimalDensity L klGenDerivInv 1 normF) := by
    rw [hr_eq]; fun_prop
  have hr_nn : ∀ᵐ θ ∂Q, 0 ≤ ermFDROptimalDensity L klGenDerivInv 1 normF θ :=
    Filter.Eventually.of_forall fun θ ↦ by rw [hr_eq]; positivity
  have hr_pos : ∀ᵐ θ ∂Q, 0 < ermFDROptimalDensity L klGenDerivInv 1 normF θ :=
    Filter.Eventually.of_forall fun θ ↦ by rw [hr_eq]; positivity
  have hr_int : Integrable (ermFDROptimalDensity L klGenDerivInv 1 normF) Q := by
    rw [hr_eq]; exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hr_norm : ∫ θ, ermFDROptimalDensity L klGenDerivInv 1 normF θ ∂Q = 1 :=
    integral_ermFDROptimalDensity_klOptimalBeta zero_lt_one hgibbs_int
  have hPstar_prob : IsProbabilityMeasure Pstar :=
    isProbabilityMeasure_ermFDROptimalMeasure hr_int hr_nn hr_norm
  have hrn := toReal_rnDeriv_ermFDROptimalMeasure_ae Q hr_meas hr_nn
  have hLPstar : Integrable L Pstar := by
    refine (integrable_rnDeriv_smul_iff hPstar_ac).mp ?_
    have hae : (fun θ ↦ (Pstar.rnDeriv Q θ).toReal • L θ) =ᵐ[Q]
        fun θ ↦ (Real.exp (-θ ^ 2) / klPartitionFun Q L 1) * θ ^ 2 := by
      filter_upwards [hrn] with θ hθ
      dsimp only [Pstar] at *; rw [smul_eq_mul, hθ, hr_eq]
    exact ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).congr_fun_ae hae.symm
  have hfPstar : Integrable (fun θ ↦ klGen (Pstar.rnDeriv Q θ).toReal) Q := by
    have hae : (fun θ ↦ klGen (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ klGen (Real.exp (-θ ^ 2) / klPartitionFun Q L 1) := by
      filter_upwards [hrn] with θ hθ
      dsimp only [Pstar] at *; rw [hθ, hr_eq]
    have hcont : Continuous (fun θ : ℝ ↦ klGen (Real.exp (-θ ^ 2) / klPartitionFun Q L 1)) := by
      rw [klGen_def]; exact Real.continuous_mul_log.comp (by fun_prop)
    exact (hcont.continuousOn.integrableOn_Icc).congr_fun_ae hae.symm
  have hgDeriv_eq_exp : ∀ θ : ℝ,
      revKlGenDeriv (ermFDROptimalDensity L klGenDerivInv 1 normF θ) =
        -(klPartitionFun Q L 1 * Real.exp (θ ^ 2)) := by
    intro θ
    rw [hr_eq, revKlGenDeriv_apply, one_div, inv_div, Real.exp_neg, div_inv_eq_mul, mul_comm]
  have hgDerivPstar : Integrable
      (fun θ ↦ revKlGenDeriv (ermFDROptimalDensity L klGenDerivInv 1 normF θ)) Pstar := by
    refine (integrable_rnDeriv_smul_iff hPstar_ac).mp ?_
    have hae : (fun θ ↦ (Pstar.rnDeriv Q θ).toReal •
          revKlGenDeriv (ermFDROptimalDensity L klGenDerivInv 1 normF θ)) =ᵐ[Q]
        fun θ ↦ (Real.exp (-θ ^ 2) / klPartitionFun Q L 1) *
          (-(klPartitionFun Q L 1 * Real.exp (θ ^ 2))) := by
      filter_upwards [hrn] with θ hθ
      dsimp only [Pstar] at *
      rw [smul_eq_mul, hθ, hgDeriv_eq_exp θ, hr_eq]
    exact ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).congr_fun_ae hae.symm
  have hvLPstar : Integrable (fun θ ↦ v (L θ)) Pstar := by
    have hcongr : (fun θ ↦ v (L θ)) =
        fun θ ↦ -1 * revKlGenDeriv (ermFDROptimalDensity L klGenDerivInv 1 normF θ) - normG := by
      ext θ
      dsimp only [v]
      rw [transformedRiskFun_apply, ermFDROptimalDensity_apply]
    rw [hcongr]
    exact (hgDerivPstar.const_mul (-1)).sub (integrable_const normG)
  have hgPstar : Integrable (fun θ ↦ revKlGen (Pstar.rnDeriv Q θ).toReal) Q := by
    have hae : (fun θ ↦ revKlGen (Pstar.rnDeriv Q θ).toReal) =ᵐ[Q]
        fun θ ↦ θ ^ 2 + Real.log (klPartitionFun Q L 1) := by
      filter_upwards [hrn] with θ hθ
      dsimp only [Pstar] at *
      rw [hθ, hr_eq, revKlGen_apply, Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
      ring
    exact ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).congr_fun_ae hae.symm
  have hrG_meas : Measurable
      (ermFDROptimalDensity (fun θ ↦ v (L θ)) revKlGenDerivInv 1 normG) := by
    rw [ermFDROptimalDensity_def, revKlGenDerivInv_def]
    dsimp only [v]
    rw [transformedRiskFun_def, revKlGenDeriv_def, klGenDerivInv_def]
    fun_prop
  have hfDeriv_eq : ∀ᵐ θ ∂Q,
      klGenDeriv (ermFDROptimalDensity L klGenDerivInv 1 normF θ) = -(normF + L θ) / 1 :=
    Filter.Eventually.of_forall fun _ ↦ by
      rw [ermFDROptimalDensity_apply]; exact klGenDeriv_klGenDerivInv _
  obtain ⟨hP_eq, hmem, _, _, hminF, hminG⟩ := isSimultaneousFDivMinimizer_iff.mp
    (theo_ERMfDRType1To2_fDiv_equivalence_of_fDivAtZero_eq_top (normG := normG)
      zero_lt_one strictConvexOn_klGen_Ici klGen_one tendsto_klGen_nhdsWithin_zero
      (fun _ hx ↦ hasDerivAt_klGen hx) strictConvexOn_revKlGen_Ioi revKlGen_one
      fDivAtZero_revKlGen_eq_top (fun _ hx ↦ hasDerivAt_revKlGen hx)
      (fun _ hx ↦ revKlGenDerivInv_revKlGenDeriv hx) hr_meas hr_int hr_pos hr_norm
      hfDeriv_eq hLPstar hfPstar hrG_meas hvLPstar hgPstar)
  have hr_anti : StrictAntiOn (fun θ : ℝ ↦ Real.exp (-θ ^ 2) / klPartitionFun Q L 1)
      (Set.Icc 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hZ_pos
    nlinarith [hθ₁.1, hθ₂.1]
  have hne : Pstar ≠ Q := by
    refine ne_volume_restrict_Icc_of_strictAnti zero_lt_one hr_anti ?_
    filter_upwards [hrn] with θ hθ
    dsimp only [Pstar] at *
    rw [hθ, hr_eq]
  have hLQ : Integrable L Q := (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  obtain ⟨hQ_le, hQ_eq_iff⟩ := hminF Q (self_mem_acProbSimplex Q) hLQ
  have hlt_fDiv : ermFDRObjectiveFDiv L klGen Q 1 Pstar < ermFDRObjectiveFDiv L klGen Q 1 Q :=
    lt_of_le_of_ne hQ_le fun heq ↦ hne (hQ_eq_iff.mp heq.symm).symm
  have hmin_eq := theo_ERMfDRType1To2_minValue_eq (f := klGen) (g := revKlGen) zero_lt_one
    (fun _ hx ↦ revKlGenDerivInv_revKlGenDeriv hx) hr_pos hPstar_prob hLPstar hgDerivPstar
  exact ⟨hQ_prob, hmem, hne, hlt_fDiv, hP_eq, hminF, hminG, hmin_eq⟩

end Papers.arxiv_2402_00501
