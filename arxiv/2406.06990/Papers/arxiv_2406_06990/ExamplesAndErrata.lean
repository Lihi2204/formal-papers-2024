module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Amin Zarrabian, Parastoo Sadeghi,
   "Privacy-Utility Tradeoff Based on $\alpha$-lift", arXiv:2406.06990 (v1),
   https://arxiv.org/abs/2406.06990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06990.Algorithm

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Concrete Full-Support Witness, Algorithm 1 Execution, and Source Discrepancy Counterexamples

Formalizes concrete intended-domain validation and verified counterexamples / sharp repairs for
Zarrabian and Sadeghi (*Privacy-Utility Tradeoff Based on $\alpha$-lift*, `arXiv:2406.06990v1`):

1. **Correlated full-support source witness (`exPSX : PMF (Fin 2 × Fin 2)`)**: satisfies
   full support (`exPSX_hX`, `exPSX_marginalS_ne_zero`), strict correlation
   $P_{SX} \ne P_S P_X^T$ (`V2.tex` line 187, `exPSX_correlated`), nontrivial gap
   $0 < \varepsilon < \varepsilon_2^{\max}$ (`exEps_pos`, `exEps_lt_epsMax`), joint satisfiability
   of `exists_maxLift_put_optimal`, `exists_alphaLift_put_optimal_extremePoints`, and finite
   Algorithm 1 execution (`exAlg1_private`, `exAlg1_mono`).
2. **Erratum 1 (`V2.tex` line 318)**: counterexamples on genuine full-support correlated sources
   showing that optimal $(\varepsilon, \alpha)$-lift private mechanisms need not satisfy
   $\ell_\alpha(P_{S|Y=y} \Vert P_S) = e^\varepsilon$ for all active outputs $y$, both in the
   nontrivial budget regime $0 < \varepsilon < \varepsilon_2^{\max}$
   (`erratum_V2_318_counterexample`, where no feasible mechanism achieves equality at every active
   $y$) and for $\varepsilon > \varepsilon_\alpha^{\max}$ (`erratum_V2_318_large_eps`), paired with
   the sharp extreme-point dichotomy repair (`erratum_V2_318_sharp_repair`).
3. **Erratum 2 (`V2.tex` line 251)**: counterexample on `exPSX` showing
   that the intermediate equality in Proposition 2's proof fails for arbitrary mechanisms such as
   the constant mechanism (`erratum_V2_251_counterexample`), paired with the valid `≤` inequality
   and noiseless attainment (`erratum_V2_251_sharp_repair`).

## Main declarations

- `Papers.arxiv_2406_06990.exPSX`, `exPSX_correlated`, `exEps`, `exEps_lt_epsMax`: $2 \times 2$
  correlated full-support joint distribution and nontrivial privacy budget witness.
- `Papers.arxiv_2406_06990.exAlg1_private`, `exAlg1_mono`: finite Algorithm 1 sanity execution
  on `exPSX`.
- `Papers.arxiv_2406_06990.erratum_V2_318_counterexample`, `erratum_V2_318_large_eps`,
  `erratum_V2_318_sharp_repair`: disproofs and sharp repair for `V2.tex` line 318.
- `Papers.arxiv_2406_06990.erratum_V2_251_counterexample`, `erratum_V2_251_sharp_repair`:
  disproof and sharp repair for `V2.tex` line 251.

## Source correspondence

- `V2.tex`, line 187 ($P_{SX} \ne P_S P_X^T$): `exPSX_correlated`.
- `V2.tex`, lines 240–255:
  `erratum_V2_251_counterexample`, `erratum_V2_251_sharp_repair`.
- `V2.tex`, lines 310–320: `erratum_V2_318_counterexample`,
  `erratum_V2_318_large_eps`, `erratum_V2_318_sharp_repair`.
- `V2.tex`, lines 332–389: `exAlg1_private`, `exAlg1_mono`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_06990

/-! ### Concrete $2 \times 2$ correlated full-support joint distribution `exPSX` -/

section ExampleSource

/-- Real-valued probability table on `Fin 2 × Fin 2` with entries $(1/4, 1/4; 1/8, 3/8)$. -/
def exPSXReal (p : Fin 2 × Fin 2) : ℝ :=
  if p.1 = 0 then (1 / 4 : ℝ)
  else if p.2 = 0 then (1 / 8 : ℝ)
  else (3 / 8 : ℝ)

private lemma exPSXReal_nonneg (p : Fin 2 × Fin 2) : 0 ≤ exPSXReal p := by
  fin_cases p <;> dsimp [exPSXReal] <;> norm_num

private lemma exPSXReal_pos (p : Fin 2 × Fin 2) : 0 < exPSXReal p := by
  fin_cases p <;> dsimp [exPSXReal] <;> norm_num

private lemma exPSXReal_sum : ∑ p : Fin 2 × Fin 2, exPSXReal p = 1 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [exPSXReal]
  norm_num

/-- Concrete $2 \times 2$ asymmetric correlated joint distribution `exPSX : PMF (Fin 2 × Fin 2)`
with matrix $[[1/4, 1/4], [1/8, 3/8]]$. -/
def exPSX : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (exPSXReal p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ exPSXReal_nonneg p, exPSXReal_sum,
      ENNReal.ofReal_one])

/-- Pointwise evaluation of `exPSX`. -/
@[simp, grind =]
theorem exPSX_apply (p : Fin 2 × Fin 2) : exPSX p = ENNReal.ofReal (exPSXReal p) := rfl

/-- Real-valued pointwise evaluation of `exPSX`. -/
theorem toReal_exPSX_apply (p : Fin 2 × Fin 2) : (exPSX p).toReal = exPSXReal p :=
  ENNReal.toReal_ofReal (exPSXReal_nonneg p)

/-- `exPSX` has full support on `Fin 2 × Fin 2`. -/
theorem exPSX_ne_zero (p : Fin 2 × Fin 2) : exPSX p ≠ 0 := by
  rw [exPSX_apply, ne_eq, ENNReal.ofReal_eq_zero]
  exact not_le.mpr (exPSXReal_pos p)

/-- Real-valued marginal $P_S$ of `exPSX` equals $(1/2, 1/2)$. -/
theorem toReal_marginalS_exPSX (s : Fin 2) : (marginalS exPSX s).toReal = 1 / 2 := by
  rw [toReal_marginalS_apply, Fin.sum_univ_two, toReal_exPSX_apply, toReal_exPSX_apply]
  fin_cases s <;> simp [exPSXReal] <;> norm_num

/-- Marginal $P_S$ of `exPSX` has full support. -/
theorem exPSX_marginalS_ne_zero (s : Fin 2) : marginalS exPSX s ≠ 0 := by
  intro h0
  have hr := toReal_marginalS_exPSX s
  rw [h0, ENNReal.toReal_zero] at hr
  norm_num at hr

/-- Real-valued marginal $P_X$ of `exPSX` equals $(3/8, 5/8)$. -/
theorem toReal_marginalX_exPSX (x : Fin 2) :
    (marginalX exPSX x).toReal = if x = 0 then 3 / 8 else 5 / 8 := by
  rw [toReal_marginalX_apply, Fin.sum_univ_two, toReal_exPSX_apply, toReal_exPSX_apply]
  fin_cases x <;> simp [exPSXReal] <;> norm_num

/-- Marginal $P_X$ of `exPSX` has full support (`exPSX_hX`). -/
theorem exPSX_hX (x : Fin 2) : marginalX exPSX x ≠ 0 := by
  intro h0
  have hr := toReal_marginalX_exPSX x
  rw [h0, ENNReal.toReal_zero] at hr
  fin_cases x <;> norm_num at hr

/-- `exPSX` satisfies the paper's standing correlation condition $P_{SX} \ne P_S P_X^T$
(`V2.tex`, line 187). -/
theorem exPSX_correlated :
    exPSX (0, 0) ≠ marginalS exPSX 0 * marginalX exPSX 0 := by
  intro heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, toReal_exPSX_apply, toReal_marginalS_exPSX,
    toReal_marginalX_exPSX] at hreal
  simp [exPSXReal] at hreal
  norm_num at hreal

/-- Pointwise lift ratios $l(s, x) = P_{S|X=x}(s) / P_S(s)$ for `exPSX`:
$l(\cdot, 0) = (4/3, 2/3)$ and $l(\cdot, 1) = (4/5, 6/5)$. -/
theorem liftRatio_condSGivenX_exPSX (s x : Fin 2) :
    liftRatio (condSGivenX exPSX exPSX_hX x) (marginalS exPSX) s =
      if x = 0 then (if s = 0 then 4 / 3 else 2 / 3)
      else (if s = 0 then 4 / 5 else 6 / 5) := by
  rw [liftRatio_def, toReal_condSGivenX_apply, toReal_exPSX_apply, toReal_marginalX_exPSX,
    toReal_marginalS_exPSX]
  fin_cases s <;> fin_cases x <;> simp [exPSXReal] <;> norm_num

private lemma alphaLift_two_eq_sqrt {q : PMF (Fin 2)} :
    alphaLift 2 q (marginalS exPSX) =
      Real.sqrt (∑ s : Fin 2, (marginalS exPSX s).toReal *
        (liftRatio q (marginalS exPSX) s) ^ 2) := by
  rw [alphaLift_eq_sum_rpow (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    exPSX_marginalS_ne_zero]
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo]
  simp only [Real.rpow_two]
  have h12 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [h12, ← Real.sqrt_eq_rpow]

/-- At `x = 0`, $\ell_2(P_{S|X=0} \Vert P_S) = \sqrt{10/9}$. -/
theorem alphaLift_two_condSGivenX_exPSX_zero :
    alphaLift 2 (condSGivenX exPSX exPSX_hX 0) (marginalS exPSX) = Real.sqrt (10 / 9) := by
  rw [alphaLift_two_eq_sqrt, Fin.sum_univ_two, toReal_marginalS_exPSX, toReal_marginalS_exPSX,
    liftRatio_condSGivenX_exPSX, liftRatio_condSGivenX_exPSX]
  norm_num

/-- At `x = 1`, $\ell_2(P_{S|X=1} \Vert P_S) = \sqrt{26/25}$. -/
theorem alphaLift_two_condSGivenX_exPSX_one :
    alphaLift 2 (condSGivenX exPSX exPSX_hX 1) (marginalS exPSX) = Real.sqrt (26 / 25) := by
  rw [alphaLift_two_eq_sqrt, Fin.sum_univ_two, toReal_marginalS_exPSX, toReal_marginalS_exPSX,
    liftRatio_condSGivenX_exPSX, liftRatio_condSGivenX_exPSX]
  norm_num

/-- At $\alpha = 2$, $\varepsilon_2^{\max}(\mathrm{exPSX}) = \log\sqrt{10/9} > 0$. -/
theorem epsMax_two_exPSX :
    epsMax exPSX exPSX_hX 2 = Real.log (Real.sqrt (10 / 9)) := by
  rw [epsMax_def]
  congr 1
  have h01 : alphaLift 2 (condSGivenX exPSX exPSX_hX 1) (marginalS exPSX) ≤
      alphaLift 2 (condSGivenX exPSX exPSX_hX 0) (marginalS exPSX) := by
    rw [alphaLift_two_condSGivenX_exPSX_zero, alphaLift_two_condSGivenX_exPSX_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun x : Fin 2 ↦ alphaLift 2 (condSGivenX exPSX exPSX_hX x) (marginalS exPSX)) =
      alphaLift 2 (condSGivenX exPSX exPSX_hX 0) (marginalS exPSX) := by
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_)
      (Finset.le_sup' (fun x : Fin 2 ↦ alphaLift 2 (condSGivenX exPSX exPSX_hX x)
        (marginalS exPSX)) (Finset.mem_univ 0))
    fin_cases x
    · exact le_rfl
    · exact h01
  rw [hsup, alphaLift_two_condSGivenX_exPSX_zero]

/-- Strictly intermediate privacy budget $\varepsilon = \log(103/100)$ with
$\sqrt{26/25} < e^{\varepsilon} < \sqrt{10/9}$. -/
def exEps : ℝ := Real.log (103 / 100)

/-- `0 < exEps`. -/
theorem exEps_pos : 0 < exEps := by
  rw [exEps]
  exact Real.log_pos (by norm_num)

/-- `Real.exp exEps = 103 / 100`. -/
theorem exp_exEps : Real.exp exEps = 103 / 100 := by
  rw [exEps]
  exact Real.exp_log (by norm_num)

/-- `exEps < epsMax exPSX exPSX_hX 2`. -/
theorem exEps_lt_epsMax : exEps < epsMax exPSX exPSX_hX 2 := by
  rw [← Real.exp_lt_exp, exp_exEps, epsMax_two_exPSX,
    Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- At vertex `x = 1`, $\ell_2(P_{S|X=1} \Vert P_S) < e^{\mathrm{exEps}}$. -/
theorem alphaLift_two_exPSX_one_lt_exp :
    alphaLift 2 (condSGivenX exPSX exPSX_hX 1) (marginalS exPSX) < Real.exp exEps := by
  rw [alphaLift_two_condSGivenX_exPSX_one, exp_exEps, Real.sqrt_lt' (by norm_num)]
  norm_num

end ExampleSource

/-! ### Joint non-vacuity and Algorithm 1 sanity witness on `exPSX` -/

section NonVacuityAndAlg1Witness

/-- Witness `exAlg1Alpha` for Algorithm 1 on `exPSX`: $(\infty, 2)$. -/
def exAlg1Alpha : ℕ → ℝ≥0∞
  | 1 => ⊤
  | _ => 2

/-- Witness `exAlg1Eps` for Algorithm 1 on `exPSX`: $(\mathrm{exEps}/2, \mathrm{exEps}, 1)$. -/
def exAlg1Eps : ℕ → ℝ
  | 1 => exEps / 2
  | 2 => exEps
  | _ => 1

/-- Every entry of `exAlg1Alpha` in `{1, 2}` exceeds `1`. -/
lemma exAlg1Alpha_gt1 : ∀ i, 1 ≤ i → i ≤ 2 → 1 < exAlg1Alpha i := by
  intro i hi1 hi2
  interval_cases i
  · simp [exAlg1Alpha]
  · simp [exAlg1Alpha]

/-- `exAlg1Alpha` is antitone on `{1, 2}`. -/
lemma exAlg1Alpha_anti : ∀ i, 1 ≤ i → i < 2 → exAlg1Alpha (i + 1) ≤ exAlg1Alpha i := by
  intro i hi1 hi2
  interval_cases i
  simp [exAlg1Alpha]

/-- `exAlg1Eps 1` is nonnegative. -/
lemma exAlg1Eps_nn : 0 ≤ exAlg1Eps 1 := by
  dsimp only [exAlg1Eps]
  exact div_nonneg exEps_pos.le (by norm_num)

/-- `exAlg1Eps` is monotone on `{1, 2}`. -/
lemma exAlg1Eps_mono : ∀ j, 1 ≤ j → j < 2 → exAlg1Eps j ≤ exAlg1Eps (j + 1) := by
  intro j hj1 hj2
  interval_cases j
  change exEps / 2 ≤ exEps
  linarith [exEps_pos]

/-- Joint non-vacuity check: Algorithm 1 executed on `exPSX` with `α = {∞, 2}`,
`ε = {exEps/2, exEps}`, `n = {2, 2}`, `δ = 1/100` produces positive-output $(\varepsilon_j,
\alpha_i)$-private mechanisms with monotone utility (`exAlg1_private` and `exAlg1_mono`). -/
theorem exAlg1_private (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    IsAlphaLiftPrivate exPSX (exAlg1Alpha i) (exAlg1Eps j)
      (alg1Mechanism exPSX exPSX_hX exAlg1Alpha exAlg1Eps (fun _ ↦ 2) (1 / 100) 2 2
        exAlg1Alpha_gt1 exAlg1Alpha_anti exAlg1Eps_nn exAlg1Eps_mono hi1 hi2 hj1 hj2) :=
  isAlphaLiftPrivate_alg1Mechanism exPSX exPSX_hX exAlg1Alpha exAlg1Eps (fun _ ↦ 2) (1 / 100)
    2 2 exAlg1Alpha_gt1 exAlg1Alpha_anti exAlg1Eps_nn exAlg1Eps_mono hi1 hi2 hj1 hj2

/-- Monotonicity check on `exPSX`: Algorithm 1 mutual information at `(1, 1)` is bounded above by
`(2, 2)`. -/
theorem exAlg1_mono :
    alg1MutualInfo exPSX exPSX_hX exAlg1Alpha exAlg1Eps (fun _ ↦ 2) (1 / 100) 2 2
        exAlg1Alpha_gt1 exAlg1Alpha_anti exAlg1Eps_nn exAlg1Eps_mono
        (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 2)
        (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 2) ≤
      alg1MutualInfo exPSX exPSX_hX exAlg1Alpha exAlg1Eps (fun _ ↦ 2) (1 / 100) 2 2
        exAlg1Alpha_gt1 exAlg1Alpha_anti exAlg1Eps_nn exAlg1Eps_mono
        (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 2)
        (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 2) := by
  rw [alg1MutualInfo_def, alg1MutualInfo_def]
  exact channelMutualInfoNat_alg1Mechanism_mono exPSX exPSX_hX exAlg1Alpha exAlg1Eps
    (fun _ ↦ 2) (1 / 100) 2 2 exAlg1Alpha_gt1 exAlg1Alpha_anti exAlg1Eps_nn exAlg1Eps_mono
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end NonVacuityAndAlg1Witness

/-! ### Source Discrepancy Counterexamples and Sharp Repairs -/

section ErrataCounterexamples

private lemma isProbDist_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    IsProbDist (Pi.single x (1 : ℝ)) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · by_cases hy : y = x
    · simp [hy]
    · simp [hy]
  · simp

private lemma toPMF_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (isProbDist_single x).toPMF = PMF.pure x := by
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' ((isProbDist_single x).toPMF.apply_ne_top y)
    ((PMF.pure x).apply_ne_top y), IsProbDist.toReal_toPMF_apply, PMF.pure_apply]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

private lemma alphaLiftOfVec_single_eq {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 0 < α) (x : X) :
    alphaLiftOfVec P_SX hX α (Pi.single x (1 : ℝ)) =
      alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX) := by
  rw [alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX hα (isProbDist_single x), toPMF_single,
    channelOutputPMF_def, PMF.pure_bind]

private lemma alphaLiftOfVec_two_exPSX_lt_of_le {v : Fin 2 → ℝ} (hv : IsProbDist v)
    (hv0 : v 0 ≤ 3 / 8) :
    alphaLiftOfVec exPSX exPSX_hX 2 v < Real.exp exEps := by
  let v1 : Fin 2 → ℝ := Pi.single 1 1
  let px : Fin 2 → ℝ := (marginalX exPSX).toProbDist
  let t : ℝ := v 0 / (3 / 8)
  have ht_nn : 0 ≤ t := div_nonneg (hv.nonneg 0) (by norm_num)
  have ht_le : t ≤ 1 := div_le_one_of_le₀ hv0 (by norm_num)
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
  have hv1_0 : v1 0 = 0 := Pi.single_eq_of_ne (by decide) _
  have hv1_1 : v1 1 = 1 := Pi.single_eq_same _ _
  have hpx_0 : px 0 = 3 / 8 := by
    dsimp only [px]
    rw [PMF.toProbDist_apply, toReal_marginalX_exPSX]
    simp
  have hpx_1 : px 1 = 5 / 8 := by
    dsimp only [px]
    rw [PMF.toProbDist_apply, toReal_marginalX_exPSX]
    simp
  have hv_comb : v = (1 - t) • v1 + t • px := by
    ext x
    have hv1 : v 0 + v 1 = 1 := by
      have h := hv.sum_eq_one
      rwa [Fin.sum_univ_two] at h
    fin_cases x
    · change v 0 = (1 - t) * v1 0 + t * px 0
      rw [hv1_0, hpx_0]
      dsimp only [t]
      ring
    · change v 1 = (1 - t) * v1 1 + t * px 1
      rw [hv1_1, hpx_1]
      dsimp only [t]
      linarith
  have hconv := (convexOn_alphaLiftOfVec exPSX exPSX_hX (by norm_num : (1 : ℝ≥0∞) ≤ 2)).2
    (Set.mem_univ v1) (Set.mem_univ px) h1t_nn ht_nn (sub_add_cancel 1 t)
  rw [← hv_comb, smul_eq_mul, smul_eq_mul] at hconv
  have hv1_lt : alphaLiftOfVec exPSX exPSX_hX 2 v1 < Real.exp exEps := by
    rw [alphaLiftOfVec_single_eq exPSX exPSX_hX (by norm_num : (0 : ℝ≥0∞) < 2) 1]
    exact alphaLift_two_exPSX_one_lt_exp
  have hpx_lt : alphaLiftOfVec exPSX exPSX_hX 2 px < Real.exp exEps := by
    have hfun : px = fun x : Fin 2 ↦ (marginalX exPSX x).toReal := funext fun x ↦
      PMF.toProbDist_apply (marginalX exPSX) x
    rw [hfun, alphaLiftOfVec_eq_alphaLift exPSX exPSX_hX (by norm_num : (0 : ℝ≥0∞) < 2),
      channelOutputPMF_marginalX_condSGivenX, alphaLift_self (by norm_num : (1 : ℝ≥0∞) < 2),
      exp_exEps]
    norm_num
  have hcomb_lt : (1 - t) * alphaLiftOfVec exPSX exPSX_hX 2 v1 +
      t * alphaLiftOfVec exPSX exPSX_hX 2 px < Real.exp exEps := by
    have h1 : (1 - t) * alphaLiftOfVec exPSX exPSX_hX 2 v1 +
        t * alphaLiftOfVec exPSX exPSX_hX 2 px <
        (1 - t) * Real.exp exEps + t * Real.exp exEps := by
      by_cases ht0 : t = 0
      · rw [ht0]
        simpa using hv1_lt
      · by_cases ht1 : t = 1
        · rw [ht1]
          simpa using hpx_lt
        · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
          have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_le ht1)
          exact add_lt_add (mul_lt_mul_of_pos_left hv1_lt h1t_pos)
            (mul_lt_mul_of_pos_left hpx_lt ht_pos)
    linarith
  exact hconv.trans_lt hcomb_lt

/-- **Counterexample to `V2.tex` line 318 (`0 < ε < ε_α^{max}` regime)**: on the correlated
full-support source `exPSX` with $\alpha = 2$ and $0 < \mathrm{exEps} < \varepsilon_2^{\max}$,
an optimal $(\mathrm{exEps}, 2)$-lift private mechanism `MOpt` exists, yet for EVERY
$(\mathrm{exEps}, 2)$-lift private mechanism `M` (in particular for `MOpt`), there exists an
active output $y \in \mathrm{supp}(P_Y)$ whose $\alpha$-lift is strictly smaller than
$e^{\mathrm{exEps}}$ (`alphaLift ... < Real.exp exEps`). -/
theorem erratum_V2_318_counterexample :
    (0 < exEps ∧ exEps < epsMax exPSX exPSX_hX 2) ∧
    (∃ (k : ℕ) (MOpt : DiscreteChannel (Fin 2) (Fin k)),
      0 < k ∧ k ≤ 3 ∧ IsAlphaLiftPrivate exPSX 2 exEps MOpt ∧
      (∀ {Y' : Type*} [Fintype Y'] (M' : DiscreteChannel (Fin 2) Y'),
        IsAlphaLiftPrivate exPSX 2 exEps M' →
          channelMutualInfoNat (marginalX exPSX) M' ≤
            channelMutualInfoNat (marginalX exPSX) MOpt)) ∧
    (∀ {Y : Type*} [Fintype Y] (M : DiscreteChannel (Fin 2) Y),
      IsAlphaLiftPrivate exPSX 2 exEps M →
      ∃ (y : Y) (hy : marginalY exPSX M y ≠ 0),
        alphaLift 2 (condSGivenY exPSX M y hy) (marginalS exPSX) < Real.exp exEps) := by
  refine ⟨⟨exEps_pos, exEps_lt_epsMax⟩, ?_, ?_⟩
  · obtain ⟨k, MOpt, hk, hk3, hpriv, _, hopt⟩ :=
      exists_alphaLift_put_optimal_extremePoints exPSX exPSX_hX (by norm_num : (1 : ℝ≥0∞) < 2)
        exEps_pos.le
    exact ⟨k, MOpt, hk, by simpa using hk3, hpriv, fun {Y'} _ M' hM' ↦ hopt M' hM'⟩
  · intro Y _ M hM
    classical
    by_contra hnone
    push Not at hnone
    have hall_eq : ∀ (y : Y) (hy : marginalY exPSX M y ≠ 0),
        alphaLift 2 (condSGivenY exPSX M y hy) (marginalS exPSX) = Real.exp exEps :=
      fun y hy ↦ le_antisymm (hM y hy) (hnone y hy)
    have hgt : ∀ (y : Y) (hy : marginalY exPSX M y ≠ 0),
        3 / 8 < (condXGivenY exPSX M y hy).toProbDist 0 := fun y hy ↦ by
      by_contra hle
      rw [not_lt] at hle
      have hlt := alphaLiftOfVec_two_exPSX_lt_of_le (condXGivenY exPSX M y hy).isProbDist_toProbDist
        hle
      rw [alphaLiftOfVec_eq_alphaLift_isProbDist exPSX exPSX_hX (by norm_num : (0 : ℝ≥0∞) < 2)
          (condXGivenY exPSX M y hy).isProbDist_toProbDist,
        PMF.toPMF_toProbDist, ← condSGivenY_eq_channelOutputPMF exPSX exPSX_hX M y hy,
        hall_eq y hy] at hlt
      exact lt_irrefl _ hlt
    let Y₀ := {y : Y // marginalY exPSX M y ≠ 0}
    have hne : Nonempty Y₀ := by
      obtain ⟨y₀, hy₀⟩ := (marginalY exPSX M).support_nonempty
      exact ⟨⟨y₀, (PMF.mem_support_iff _ _).mp hy₀⟩⟩
    have hsum_Y₀ : ∑ y : Y₀, (marginalY exPSX M y.1).toReal = 1 := by
      have hbij : (∑ y : Y₀, (marginalY exPSX M y.1).toReal) =
          ∑ y ∈ Finset.univ.filter (fun y : Y ↦ marginalY exPSX M y ≠ 0),
            (marginalY exPSX M y).toReal :=
        Finset.sum_bij (fun y _ ↦ y.1)
          (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ ↦ rfl
      rw [hbij, Finset.sum_filter]
      have hite :
          (∑ y : Y, if marginalY exPSX M y ≠ 0 then (marginalY exPSX M y).toReal else 0) =
            ∑ y : Y, (marginalY exPSX M y).toReal :=
        Finset.sum_congr rfl fun y _ ↦ by
          split_ifs with hy
          · rfl
          · rw [not_not.mp hy, ENNReal.toReal_zero]
      rw [hite, (marginalY exPSX M).sum_toReal_eq_one]
    have havg : ∑ y : Y₀, (marginalY exPSX M y.1).toReal *
        (condXGivenY exPSX M y.1 y.2).toProbDist 0 = 3 / 8 := by
      have hterm : ∀ y : Y₀, (marginalY exPSX M y.1).toReal *
          (condXGivenY exPSX M y.1 y.2).toProbDist 0 =
            (marginalX exPSX 0).toReal * (M 0 y.1).toReal := fun y ↦ by
        rw [PMF.toProbDist_apply, toReal_condXGivenY_apply]
        have hy_pos : 0 < (marginalY exPSX M y.1).toReal :=
          ENNReal.toReal_pos y.2 ((marginalY exPSX M).apply_ne_top y.1)
        field_simp [hy_pos.ne']
      simp_rw [hterm, ← Finset.mul_sum]
      have hsub : ∑ y : Y₀, (M 0 y.1).toReal = ∑ y : Y, (M 0 y).toReal := by
        have hbij : (∑ y : Y₀, (M 0 y.1).toReal) =
            ∑ y ∈ Finset.univ.filter (fun y : Y ↦ marginalY exPSX M y ≠ 0), (M 0 y).toReal :=
          Finset.sum_bij (fun y _ ↦ y.1)
            (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
            fun _ _ ↦ rfl
        rw [hbij, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hy0
        · rfl
        · have hy0' : marginalY exPSX M y = 0 := not_not.mp hy0
          have hle : marginalX exPSX 0 * M 0 y ≤ marginalY exPSX M y := by
            rw [marginalY_apply]
            exact Finset.single_le_sum (f := fun x' : Fin 2 ↦ marginalX exPSX x' * M x' y)
              (fun _ _ ↦ zero_le) (Finset.mem_univ 0)
          have hprod0 : marginalX exPSX 0 * M 0 y = 0 := le_antisymm (hle.trans_eq hy0') zero_le
          have hM0 : M 0 y = 0 := (mul_eq_zero.mp hprod0).resolve_left (exPSX_hX 0)
          rw [hM0, ENNReal.toReal_zero]
      rw [hsub, (M 0).sum_toReal_eq_one, mul_one, toReal_marginalX_exPSX]
      simp
    obtain ⟨y₀⟩ := hne
    have hy₀_pos : 0 < (marginalY exPSX M y₀.1).toReal :=
      ENNReal.toReal_pos y₀.2 ((marginalY exPSX M).apply_ne_top y₀.1)
    have hstrict : ∑ y : Y₀, (marginalY exPSX M y.1).toReal * (3 / 8 : ℝ) <
        ∑ y : Y₀, (marginalY exPSX M y.1).toReal *
          (condXGivenY exPSX M y.1 y.2).toProbDist 0 := by
      refine Finset.sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (hgt y.1 y.2).le
        ENNReal.toReal_nonneg) ⟨y₀, Finset.mem_univ y₀,
          mul_lt_mul_of_pos_left (hgt y₀.1 y₀.2) hy₀_pos⟩
    rw [← Finset.sum_mul, hsum_Y₀, one_mul, havg] at hstrict
    exact lt_irrefl _ hstrict

/-- **Counterexample to `V2.tex` line 318 (`ε > ε_α^{max}` regime)**: whenever
$\varepsilon > \varepsilon_\alpha^{\max}$, NO privacy mechanism at all reaches equality
$\ell_\alpha(P_{S|Y=y} \Vert P_S) = e^\varepsilon$ at any active output, while the noiseless
mechanism `PMF.pure` is optimal. -/
theorem erratum_V2_318_large_eps {S X Y : Type*} [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) {ε : ℝ}
    (hε : epsMax P_SX hX α < ε) (M : DiscreteChannel X Y) (y : Y) (hy : marginalY P_SX M y ≠ 0) :
    alphaLift α (condSGivenY P_SX M y hy) (marginalS P_SX) < Real.exp ε :=
  (alphaLift_condSGivenY_le_exp_epsMax P_SX hX hα M y hy).trans_lt (Real.exp_lt_exp.mpr hε)

/-- **Sharp repair for `V2.tex` line 318**: for every $\alpha \in (1, \infty]$ and
$\varepsilon \ge 0$, there exists an optimal finite $(\varepsilon, \alpha)$-lift private mechanism
`MOpt` with $\le |\mathcal{X}| + 1$ outputs whose active posteriors
`V = (condXGivenY ...).toProbDist` all satisfy the sharp extreme-point dichotomy: either
$\ell_\alpha(P_{S|X}\mathbf{V} \Vert P_S) = e^\varepsilon$ (`v ∈ alphaLiftExtremalSet`) or
$\mathbf{V} = \delta_x$ is a pure input vertex. -/
theorem erratum_V2_318_sharp_repair {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ (k : ℕ) (MOpt : DiscreteChannel X (Fin k)),
      0 < k ∧ k ≤ Fintype.card X + 1 ∧
      IsAlphaLiftPrivate P_SX α ε MOpt ∧
      (∀ (y : Fin k) (hy : marginalY P_SX MOpt y ≠ 0),
        (condXGivenY P_SX MOpt y hy).toProbDist ∈ alphaLiftExtremalSet P_SX hX α ε ∨
          ∃ x : X, (condXGivenY P_SX MOpt y hy).toProbDist = Pi.single x 1) ∧
      (∀ {Y' : Type*} [Fintype Y'] (M' : DiscreteChannel X Y'),
        IsAlphaLiftPrivate P_SX α ε M' →
          channelMutualInfoNat (marginalX P_SX) M' ≤
            channelMutualInfoNat (marginalX P_SX) MOpt) := by
  obtain ⟨k, MOpt, hk, hkx, hpriv, hext, hopt⟩ :=
    exists_alphaLift_put_optimal_extremePoints P_SX hX hα hε
  refine ⟨k, MOpt, hk, hkx, hpriv, fun y hy ↦ ?_, hopt⟩
  exact extremePoints_alphaLiftFeasibleSet_subset P_SX hX hα.le ε (hext y hy)

/-- Constant (zero-leakage) mechanism `MConst : Fin 2 → PMF Unit`. -/
def exMConst : DiscreteChannel (Fin 2) Unit := fun _ ↦ PMF.pure ()

/-- On the correlated full-support source `exPSX`, the intermediate proof step `\eqref{eq:maxapost}`
(`V2.tex` line 251) fails equality for `exMConst`: both the $\alpha$-lift itself ($1$) and the
Jensen-swapped RHS $(\sum_x P_{X|Y=()}(x) \sum_s P_S(s) l(s, x)^2)^{1/2} = \sqrt{16/15}$ are
strictly smaller than the claimed equal maximum $\sqrt{10/9} = e^{\varepsilon_2^{\max}}$. -/
theorem erratum_V2_251_counterexample :
    marginalY exPSX exMConst () ≠ 0 ∧
    (∀ (hy : marginalY exPSX exMConst () ≠ 0),
      alphaLift 2 (condSGivenY exPSX exMConst () hy) (marginalS exPSX) = 1 ∧
      (∑ x : Fin 2, (condXGivenY exPSX exMConst () hy x).toReal *
        ∑ s : Fin 2, (marginalS exPSX s).toReal *
          (liftRatio (condSGivenX exPSX exPSX_hX x) (marginalS exPSX) s) ^ 2) ^ (1 / 2 : ℝ) =
        Real.sqrt (16 / 15) ∧
      Real.sqrt (16 / 15) < Real.exp (epsMax exPSX exPSX_hX 2)) := by
  have hm_one : marginalY exPSX exMConst () = 1 := by
    rw [marginalY_apply, Fin.sum_univ_two]
    simp only [exMConst, PMF.pure_apply, ↓reduceIte, mul_one]
    have ht := (marginalX exPSX).tsum_coe
    rwa [tsum_fintype, Fin.sum_univ_two] at ht
  have hy_ne : marginalY exPSX exMConst () ≠ 0 := by
    rw [hm_one]
    exact one_ne_zero
  refine ⟨hy_ne, fun hy ↦ ?_⟩
  have hcondX : condXGivenY exPSX exMConst () hy = marginalX exPSX := by
    ext x
    rw [condXGivenY_apply, hm_one, inv_one, mul_one]
    simp [exMConst, PMF.pure_apply]
  have hcondS : condSGivenY exPSX exMConst () hy = marginalS exPSX := by
    rw [condSGivenY_eq_channelOutputPMF exPSX exPSX_hX, hcondX,
      channelOutputPMF_marginalX_condSGivenX]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcondS, alphaLift_self (by norm_num : (1 : ℝ≥0∞) < 2)]
  · have hsum : ∑ x : Fin 2, (condXGivenY exPSX exMConst () hy x).toReal *
        ∑ s : Fin 2, (marginalS exPSX s).toReal *
          (liftRatio (condSGivenX exPSX exPSX_hX x) (marginalS exPSX) s) ^ 2 = 16 / 15 := by
      simp_rw [hcondX, Fin.sum_univ_two, toReal_marginalX_exPSX, toReal_marginalS_exPSX,
        liftRatio_condSGivenX_exPSX]
      norm_num
    rw [hsum, ← Real.sqrt_eq_rpow]
  · rw [epsMax_two_exPSX, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Sharp repair for `V2.tex` line 251**: the valid relation for every
mechanism is `≤` (`alphaLift_condSGivenY_le_exp_epsMax`), and equality is attained by the noiseless
channel `PMF.pure` (`exists_condSGivenY_pure_eq_exp_epsMax`). -/
theorem erratum_V2_251_sharp_repair {S X Y : Type*} [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) (M : DiscreteChannel X Y) :
    (∀ (y : Y) (hy : marginalY P_SX M y ≠ 0),
      alphaLift α (condSGivenY P_SX M y hy) (marginalS P_SX) ≤ Real.exp (epsMax P_SX hX α)) ∧
    (∃ (y₀ : X) (hy₀ : marginalY P_SX PMF.pure y₀ ≠ 0),
      alphaLift α (condSGivenY P_SX PMF.pure y₀ hy₀) (marginalS P_SX) =
        Real.exp (epsMax P_SX hX α)) :=
  ⟨fun y hy ↦ alphaLift_condSGivenY_le_exp_epsMax P_SX hX hα M y hy,
    exists_condSGivenY_pure_eq_exp_epsMax P_SX hX hα⟩

end ErrataCounterexamples

end Papers.arxiv_2406_06990

end
