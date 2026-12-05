module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_02963.GaussianIntegrals
public import Papers.arxiv_2403_02963.RelayDistributions
public import Papers.arxiv_2403_02963.SystemModel
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Relations

/-!
# Closed-Form DF Relay SOPs (Repaired Eq. (49) and R-NDL)

This module formalizes the closed-form secrecy outage probability (SOP) derivations and dominance
properties of Section VI of `arXiv:2403.02963v1` (*"Opportunistic User Scheduling for Secure
RIS-aided Wireless Communications"*), building on `RelayDistributions`.

## Main declarations

- **Closed-form DF relay SOPs (`R-DL` repaired Eq. (49) and `R-NDL`)**:
  - `Papers.«arxiv-2403.02963».dfRelayDlClosedFormSop`,
    `Papers.«arxiv-2403.02963».dfRelayDl_sop_eq_closed_form`: exact closed-form SOP for `R-DL`,
    repairing both the missing direct-link factor
    $\left(1 - \frac{1}{1 - \lambda_{\text{SU}}/\lambda_{\text{SR}} -
    \lambda_{\text{SU}}/\lambda_{\text{RU}}^{(m)}}\right)$ and the denominator signs
    $+\frac{\rho}{\lambda_{\text{RU}}^{(m)}} + \frac{1}{\lambda_{\text{RE}}^{(l)}}$ in Eq. (49)
    (`\eqref{eq_sop_single_rel_integral}`).
  - `Papers.«arxiv-2403.02963».dfRelayNdlClosedFormSop`,
    `Papers.«arxiv-2403.02963».dfRelayNdl_sop_eq_closed_form`: closed-form `R-NDL` SOP.
  - `Papers.«arxiv-2403.02963».dfRelayNdl_prod_sop_eq_closed_form`,
    `Papers.«arxiv-2403.02963».dfRelayDl_prod_sop_eq_closed_form`,
    `Papers.«arxiv-2403.02963».dfRelayNdl_prod_secrecyRate_sop_eq_closed_form`,
    `Papers.«arxiv-2403.02963».dfRelayDl_prod_secrecyRate_sop_eq_closed_form`: product-measure
    Fubini/Tonelli bridges (`sop_prod_expMaxMeasure_eq_integral`) connecting the joint relay channel
    laws `(dfRelay*SnrMeasure ...).prod (expMaxMeasure lambdaRE L)` and the half-duplex secrecy-rate
    outage event `(1 / 2) * secrecyRate p.1 p.2 < Rth` directly to the closed-form relay SOPs.
  - `Papers.«arxiv-2403.02963».dfRelayDlSop_le_dfRelayNdlSop`,
    `Papers.«arxiv-2403.02963».tendsto_dfRelayDlClosedFormSop_nhdsWithin_zero`,
    `Papers.«arxiv-2403.02963».dfRelayNdlClosedFormSop_pos`,
    `Papers.«arxiv-2403.02963».dfRelayDlClosedFormSop_pos`: proof that `R-DL` outperforms `R-NDL`
    ($\mathcal{P}_{\text{out}}^{\text{R-DL}} \le \mathcal{P}_{\text{out}}^{\text{R-NDL}}$),
    converges to `R-NDL` as $\lambda_{\text{SU}} \to 0^+$, and that both relay SOPs remain
    strictly positive for every fixed parameter choice ($1 \le \rho$, $M, L \ge 1$).
- **Source erratum counterexample**:
  - `Papers.«arxiv-2403.02963».dfRelayUnrepairedClosedFormSop`,
    `Papers.«arxiv-2403.02963».dfRelayUnrepairedClosedFormSop_gt_one_and_ne_repaired`: explicit
    physical link geometry using `relayPathLoss` and `sopThreshold 2` where the literal Eq. (49)
    exceeds `1` (`> 1`), whereas the repaired `dfRelayDlClosedFormSop` lies strictly in `(0, 1)`.

## Source correspondence

- `\eqref{eq_sop_single_rel_integral}` (Eq. (49), repaired):
  `Papers.«arxiv-2403.02963».dfRelayDlClosedFormSop`,
  `Papers.«arxiv-2403.02963».dfRelayDl_sop_eq_closed_form`,
  `Papers.«arxiv-2403.02963».dfRelayDl_prod_sop_eq_closed_form`,
  `Papers.«arxiv-2403.02963».dfRelayNdlClosedFormSop`,
  `Papers.«arxiv-2403.02963».dfRelayNdl_sop_eq_closed_form`,
  `Papers.«arxiv-2403.02963».dfRelayNdl_prod_sop_eq_closed_form`.

## Formalization notes

- In Eq. (49) (`\eqref{eq_sop_single_rel_integral}`) of `arXiv:2403.02963v1`, the second-term
  denominator prints $\frac{\rho}{\lambda_{\text{SR}}} - \frac{\rho}{\lambda_{\text{RU}}^{(m)}} -
  \frac{1}{\lambda_{\text{RE}}^{(l)}}$ instead of $\frac{\rho}{\lambda_{\text{SR}}} +
  \frac{\rho}{\lambda_{\text{RU}}^{(m)}} + \frac{1}{\lambda_{\text{RE}}^{(l)}}$, and the first
  term omits the factor $\left(1 - \frac{1}{1 - \lambda_{\text{SU}}/\lambda_{\text{SR}} -
  \lambda_{\text{SU}}/\lambda_{\text{RU}}^{(m)}}\right)$ produced by integrating
  `\eqref{eq_cdf_gamma_SRD}` against `\eqref{eq_pdf_E}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2403_02963

/-! ### 1. Closed-Form DF Relay SOPs (Repaired Eq. (49) and R-NDL) -/

/-- Closed-form SOP for DF relay-aided scheduling with MRC direct link (`R-DL`), repairing Eq. (49)
(`\eqref{eq_sop_single_rel_integral}`) with both the direct-link pole-residue factor
$\left(1 - \frac{1}{1 - \lambda_{\text{SU}}/\lambda_{\text{SR}} -
\lambda_{\text{SU}}/\lambda_{\text{RU}}^{(m)}}\right)$ and the positive denominator signs
$+\frac{\rho}{\lambda_{\text{RU}}^{(m)}} + \frac{1}{\lambda_{\text{RE}}^{(l)}}$. -/
def dfRelayDlClosedFormSop (lambdaSU lambdaSR lambdaRU lambdaRE ρ : ℝ) (M L : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
    (M.choose m : ℝ) * (L.choose l : ℝ) *
      ((-1 : ℝ) ^ (m + l) / relayScaledLambda lambdaRE l) *
      ((1 - 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
        (Real.exp (-(ρ - 1) / lambdaSU) / (ρ / lambdaSU + 1 / relayScaledLambda lambdaRE l)) +
      Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
        ((1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m) *
          (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / relayScaledLambda lambdaRE l)))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayDlClosedFormSop`. -/
theorem dfRelayDlClosedFormSop_def (lambdaSU lambdaSR lambdaRU lambdaRE ρ : ℝ) (M L : ℕ) :
    dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ M L =
      1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
        (M.choose m : ℝ) * (L.choose l : ℝ) *
          ((-1 : ℝ) ^ (m + l) / relayScaledLambda lambdaRE l) *
          ((1 - 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
            (Real.exp (-(ρ - 1) / lambdaSU) / (ρ / lambdaSU + 1 / relayScaledLambda lambdaRE l)) +
          Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
            ((1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m) *
              (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m +
                1 / relayScaledLambda lambdaRE l))) := rfl

/-- Literal unrepaired Eq. (49) (`\eqref{eq_sop_single_rel_integral}`) printed in
`arXiv:2403.02963v1`. -/
def dfRelayUnrepairedClosedFormSop (lambdaSU lambdaSR lambdaRU lambdaRE ρ : ℝ) (M L : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
    (M.choose m : ℝ) * (L.choose l : ℝ) *
      ((-1 : ℝ) ^ (m + l) / relayScaledLambda lambdaRE l) *
      (Real.exp (-(ρ - 1) / lambdaSU) / (ρ / lambdaSU + 1 / relayScaledLambda lambdaRE l) +
        Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
          ((1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m) *
            (ρ / lambdaSR - ρ / relayScaledLambda lambdaRU m - 1 / relayScaledLambda lambdaRE l)))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayUnrepairedClosedFormSop`. -/
theorem dfRelayUnrepairedClosedFormSop_def
    (lambdaSU lambdaSR lambdaRU lambdaRE ρ : ℝ) (M L : ℕ) :
    dfRelayUnrepairedClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ M L =
      1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
        (M.choose m : ℝ) * (L.choose l : ℝ) *
          ((-1 : ℝ) ^ (m + l) / relayScaledLambda lambdaRE l) *
          (Real.exp (-(ρ - 1) / lambdaSU) / (ρ / lambdaSU + 1 / relayScaledLambda lambdaRE l) +
            Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
              ((1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m) *
                (ρ / lambdaSR - ρ / relayScaledLambda lambdaRU m -
                  1 / relayScaledLambda lambdaRE l))) := rfl

/-- Closed-form SOP for DF relay-aided scheduling without direct link (`R-NDL`). -/
def dfRelayNdlClosedFormSop (lambdaSR lambdaRU lambdaRE ρ : ℝ) (M L : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
    (M.choose m : ℝ) * (L.choose l : ℝ) *
      ((-1 : ℝ) ^ (m + l) / relayScaledLambda lambdaRE l) *
      (Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
        (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / relayScaledLambda lambdaRE l))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayNdlClosedFormSop`. -/
theorem dfRelayNdlClosedFormSop_def (lambdaSR lambdaRU lambdaRE ρ : ℝ) (M L : ℕ) :
    dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE ρ M L =
      1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
        (M.choose m : ℝ) * (L.choose l : ℝ) *
          ((-1 : ℝ) ^ (m + l) / relayScaledLambda lambdaRE l) *
          (Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
            (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m +
              1 / relayScaledLambda lambdaRE l)) := rfl

private lemma relay_exp_shifted_integral {a lam ρ : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hρ : 0 < ρ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * (ρ * x + ρ - 1)) * ((1 / lam) * Real.exp (-x / lam))) =
      Real.exp (-a * (ρ - 1)) / (lam * (a * ρ + 1 / lam)) := by
  have har : 0 < a * ρ := mul_pos ha hρ
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-a * (ρ * x + ρ - 1)) * ((1 / lam) * Real.exp (-x / lam))) =
      ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(a * ρ) * ((ρ - 1) / ρ + x)) * expDensity lam x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [expDensity_def]
    congr 2
    field_simp
    ring
  rw [hcongr, integral_Ioi_exp_mul_expDensity har hlam]
  field_simp

private lemma altSum_choose_one {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ)) = 1 := by
  have hico : Finset.Ico 1 K.succ = Finset.Icc 1 K := by ext k; simp
  have hbin : ((-1 : ℝ) + 1) ^ K = 1 +
      ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ k * (K.choose k : ℝ) := by
    rw [add_pow (-1 : ℝ) 1 K, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K), hico]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [neg_add_cancel, zero_pow (by omega : K ≠ 0)] at hbin
  have hsum :
      (∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ)) =
        -(∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ k * (K.choose k : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  linarith

private lemma sign_mul_sign_eq (m l : ℕ) :
    (-1 : ℝ) ^ (l + 1) * (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m + l) := by
  calc (-1 : ℝ) ^ (l + 1) * (-1 : ℝ) ^ (m + 1)
      = (-1 : ℝ) ^ (l + m + 2) := by rw [← pow_add]; congr 1; omega
    _ = (-1 : ℝ) ^ (m + l) * (-1 : ℝ) ^ 2 := by rw [← pow_add]; congr 1; omega
    _ = (-1 : ℝ) ^ (m + l) := by norm_num

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Exact SOP Integral Theorem for `R-NDL` Relaying**: integrating the `R-NDL` user SNR CDF
against `expMaxPdf lambdaRE L` equals `dfRelayNdlClosedFormSop`. -/
theorem dfRelayNdl_sop_eq_closed_form {lambdaSR lambdaRU lambdaRE ρ : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE) (hρ : 1 ≤ ρ)
    {M L : ℕ} (hL : 1 ≤ L) :
    (∫ x in Set.Ioi (0 : ℝ),
      dfRelayNdlSnrCdf lambdaSR lambdaRU M (ρ * x + ρ - 1) * expMaxPdf lambdaRE L x) =
      dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE ρ M L := by
  have hrho_pos : 0 < ρ := by linarith
  let termFn : ℕ → ℝ → ℝ := fun m x ↦
    (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
      Real.exp (-(ρ * x + ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))
  have hint_term : ∀ m ∈ Finset.Icc 1 M,
      IntegrableOn (fun x ↦ termFn m x * expMaxPdf lambdaRE L x) (Set.Ioi 0) volume := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hb_nn : 0 ≤ 1 / lambdaSR + 1 / relayScaledLambda lambdaRU m := add_nonneg
      (one_div_nonneg.mpr hSR.le) (one_div_nonneg.mpr (relayScaledLambda_pos hRU hm.1).le)
    refine ((integrableOn_Ioi_expMaxPdf hRE L).const_mul (M.choose m : ℝ)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hpdf_nn : 0 ≤ expMaxPdf lambdaRE L x := expMaxPdf_nonneg hRE L hx_pos.le
    have hu_nn : 0 ≤ ρ * x + ρ - 1 := by nlinarith
    have hexp_le :
        Real.exp (-(ρ * x + ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) ≤ 1 := by
      rw [neg_mul]
      exact Real.exp_le_one_iff.mpr (neg_nonpos_of_nonneg (mul_nonneg hu_nn hb_nn))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _), abs_of_nonneg hpdf_nn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hexp_le) hpdf_nn
  have hint_sum :
      IntegrableOn (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * expMaxPdf lambdaRE L x)
        (Set.Ioi 0) volume := by
    rw [show (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * expMaxPdf lambdaRE L x) =
        fun x ↦ ∑ m ∈ Finset.Icc 1 M, termFn m x * expMaxPdf lambdaRE L x from
      funext fun x ↦ Finset.sum_mul _ _ _]
    exact integrable_finset_sum' _ hint_term
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
        dfRelayNdlSnrCdf lambdaSR lambdaRU M (ρ * x + ρ - 1) * expMaxPdf lambdaRE L x) =
      ∫ x in Set.Ioi (0 : ℝ),
        expMaxPdf lambdaRE L x -
          (∑ m ∈ Finset.Icc 1 M, termFn m x) * expMaxPdf lambdaRE L x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    rw [dfRelayNdlSnrCdf_def, ite_eq_left (by nlinarith : 0 ≤ ρ * x + ρ - 1)]
    dsimp only [termFn]
    ring
  rw [hcongr, integral_sub (integrableOn_Ioi_expMaxPdf hRE L) hint_sum,
    integral_Ioi_expMaxPdf hRE hL, dfRelayNdlClosedFormSop_def]
  congr 1
  rw [show (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * expMaxPdf lambdaRE L x) =
      fun x ↦ ∑ m ∈ Finset.Icc 1 M, termFn m x * expMaxPdf lambdaRE L x from
    funext fun x ↦ Finset.sum_mul _ _ _, integral_finsetSum _ hint_term]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  set b : ℝ := 1 / lambdaSR + 1 / relayScaledLambda lambdaRU m
  have hb_pos : 0 < b := add_pos
    (one_div_pos.mpr hSR) (one_div_pos.mpr (relayScaledLambda_pos hRU hm.1))
  have hinner :
      (∫ x in Set.Ioi (0 : ℝ), termFn m x * expMaxPdf lambdaRE L x) =
        ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-b * (ρ * x + ρ - 1)) * expMaxPdf lambdaRE L x *
            ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [termFn]
    rw [show -(ρ * x + ρ - 1) * b = -b * (ρ * x + ρ - 1) by ring]
    ring
  rw [hinner, integral_mul_const]
  have hbdd : ∀ x ∈ Set.Ioi (0 : ℝ), ‖Real.exp (-b * (ρ * x + ρ - 1))‖ ≤ (1 : ℝ) := fun x hx ↦ by
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos_of_nonneg (mul_nonneg hb_pos.le (by nlinarith))
  rw [integral_Ioi_mul_expMaxPdf hRE L (by fun_prop) hbdd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hlam : 0 < relayScaledLambda lambdaRE l := relayScaledLambda_pos hRE hl.1
  rw [relay_exp_shifted_integral hb_pos hlam hrho_pos]
  have hsign := sign_mul_sign_eq m l
  have hru_pos : 0 < relayScaledLambda lambdaRU m := relayScaledLambda_pos hRU hm.1
  have hden1 : (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) * ρ +
      1 / relayScaledLambda lambdaRE l ≠ 0 := by positivity
  have hden2 : ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m +
      1 / relayScaledLambda lambdaRE l ≠ 0 := by positivity
  dsimp only [b]
  field_simp [hSR.ne', hru_pos.ne', hlam.ne']
  linear_combination (M.choose m : ℝ) * (L.choose l : ℝ) *
    Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) * hsign

private lemma integrableOn_const_exp_shifted_mul_expMaxPdf
    {a c lambdaRE ρ : ℝ} (ha : 0 < a) (hRE : 0 < lambdaRE) (hρ : 1 ≤ ρ) (L : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ c * (Real.exp (-a * (ρ * x + ρ - 1)) * expMaxPdf lambdaRE L x))
      (Set.Ioi 0) volume := by
  refine ((integrableOn_Ioi_expMaxPdf hRE L).const_mul |c|).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  have hpdf_nn : 0 ≤ expMaxPdf lambdaRE L x := expMaxPdf_nonneg hRE L hx_pos.le
  have hexp_le : Real.exp (-a * (ρ * x + ρ - 1)) ≤ 1 := by
    rw [neg_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos_of_nonneg (mul_nonneg ha.le (by nlinarith)))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hpdf_nn]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hpdf_nn hexp_le) (abs_nonneg c)

/-- **Exact SOP Integral Theorem for `R-DL` Relaying (Repaired Eq. (49))**: integrating the
`R-DL` user SNR CDF (`\eqref{eq_cdf_gamma_SRD}`) against `expMaxPdf lambdaRE L` equals
`dfRelayDlClosedFormSop`. -/
theorem dfRelayDl_sop_eq_closed_form {lambdaSU lambdaSR lambdaRU lambdaRE ρ : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE)
    (hρ : 1 ≤ ρ) {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0) :
    (∫ x in Set.Ioi (0 : ℝ),
      dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M (ρ * x + ρ - 1) * expMaxPdf lambdaRE L x) =
      dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ M L := by
  have hrho_pos : 0 < ρ := by linarith
  have hcdf_eq :
      (fun x : ℝ ↦ dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M (ρ * x + ρ - 1)) =
      fun x : ℝ ↦ if 0 ≤ ρ * x + ρ - 1 then
        1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
          ((1 - 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
            Real.exp (-(1 / lambdaSU) * (ρ * x + ρ - 1)) +
          (1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
            Real.exp (-(1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) * (ρ * x + ρ - 1)))
      else 0 := by
    funext x
    rw [dfRelayDlSnrCdf_def]
    split_ifs with hx
    · have h1_sum : Real.exp (-(ρ * x + ρ - 1) / lambdaSU) =
          ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
            Real.exp (-(ρ * x + ρ - 1) / lambdaSU) := by
        rw [← Finset.sum_mul, altSum_choose_one hM, one_mul]
      nth_rw 1 [h1_sum]
      rw [sub_sub, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show -(ρ * x + ρ - 1) / lambdaSU = -(1 / lambdaSU) * (ρ * x + ρ - 1) by ring,
        show -(ρ * x + ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) =
          -(1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) * (ρ * x + ρ - 1) by ring]
      ring
    · rfl
  let termFn : ℕ → ℝ → ℝ := fun m x ↦
    (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
      ((1 - 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
        Real.exp (-(1 / lambdaSU) * (ρ * x + ρ - 1)) +
      (1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
        Real.exp (-(1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) * (ρ * x + ρ - 1)))
  have hint_term : ∀ m ∈ Finset.Icc 1 M,
      IntegrableOn (fun x ↦ termFn m x * expMaxPdf lambdaRE L x) (Set.Ioi 0) volume := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have ha1 : 0 < 1 / lambdaSU := one_div_pos.mpr hSU
    have ha2 : 0 < 1 / lambdaSR + 1 / relayScaledLambda lambdaRU m :=
      add_pos (one_div_pos.mpr hSR) (one_div_pos.mpr (relayScaledLambda_pos hRU hm.1))
    set c1 : ℝ := (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
      (1 - 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m))
    set c2 : ℝ := (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
      (1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m))
    refine ((integrableOn_const_exp_shifted_mul_expMaxPdf ha1 hRE hρ L (c := c1)).add
      (integrableOn_const_exp_shifted_mul_expMaxPdf ha2 hRE hρ L (c := c2))).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioi
    change c1 * (Real.exp (-(1 / lambdaSU) * (ρ * x + ρ - 1)) * expMaxPdf lambdaRE L x) +
        c2 * (Real.exp (-(1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) *
          (ρ * x + ρ - 1)) * expMaxPdf lambdaRE L x) =
      termFn m x * expMaxPdf lambdaRE L x
    dsimp only [termFn, c1, c2]
    ring
  have hint_sum :
      IntegrableOn (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * expMaxPdf lambdaRE L x)
        (Set.Ioi 0) volume := by
    rw [show (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * expMaxPdf lambdaRE L x) =
        fun x ↦ ∑ m ∈ Finset.Icc 1 M, termFn m x * expMaxPdf lambdaRE L x from
      funext fun x ↦ Finset.sum_mul _ _ _]
    exact integrable_finset_sum' _ hint_term
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
        dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M (ρ * x + ρ - 1) * expMaxPdf lambdaRE L x) =
      ∫ x in Set.Ioi (0 : ℝ),
        expMaxPdf lambdaRE L x -
          (∑ m ∈ Finset.Icc 1 M, termFn m x) * expMaxPdf lambdaRE L x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    rw [congrFun hcdf_eq x, ite_eq_left (by nlinarith : 0 ≤ ρ * x + ρ - 1)]
    dsimp only [termFn]
    ring
  rw [hcongr, integral_sub (integrableOn_Ioi_expMaxPdf hRE L) hint_sum,
    integral_Ioi_expMaxPdf hRE hL, dfRelayDlClosedFormSop_def]
  congr 1
  rw [show (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * expMaxPdf lambdaRE L x) =
      fun x ↦ ∑ m ∈ Finset.Icc 1 M, termFn m x * expMaxPdf lambdaRE L x from
    funext fun x ↦ Finset.sum_mul _ _ _, integral_finsetSum _ hint_term]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_mem : m ∈ Finset.Icc 1 M := hm
  rw [Finset.mem_Icc] at hm
  set c1 : ℝ := 1 - 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)
  set c2 : ℝ := 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)
  set a1 : ℝ := 1 / lambdaSU
  set a2 : ℝ := 1 / lambdaSR + 1 / relayScaledLambda lambdaRU m
  have ha1 : 0 < a1 := one_div_pos.mpr hSU
  have ha2 : 0 < a2 := add_pos
    (one_div_pos.mpr hSR) (one_div_pos.mpr (relayScaledLambda_pos hRU hm.1))
  have hint1 := integrableOn_const_exp_shifted_mul_expMaxPdf ha1 hRE hρ L
    (c := (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * c1)
  have hint2 := integrableOn_const_exp_shifted_mul_expMaxPdf ha2 hRE hρ L
    (c := (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * c2)
  have hsplit_m :
      (∫ x in Set.Ioi (0 : ℝ), termFn m x * expMaxPdf lambdaRE L x) =
        (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * c1 *
            (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a1 * (ρ * x + ρ - 1)) * expMaxPdf lambdaRE L x) +
          (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * c2 *
            (∫ x in Set.Ioi (0 : ℝ),
              Real.exp (-a2 * (ρ * x + ρ - 1)) * expMaxPdf lambdaRE L x) := by
    have hcongr_m :
        (∫ x in Set.Ioi (0 : ℝ), termFn m x * expMaxPdf lambdaRE L x) =
        ∫ x in Set.Ioi (0 : ℝ),
          ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * c1 *
              (Real.exp (-a1 * (ρ * x + ρ - 1)) * expMaxPdf lambdaRE L x)) +
            ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * c2 *
              (Real.exp (-a2 * (ρ * x + ρ - 1)) * expMaxPdf lambdaRE L x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [termFn, c1, c2, a1, a2]
      ring
    rw [hcongr_m, integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hbdd : ∀ {a : ℝ}, 0 < a → ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖Real.exp (-a * (ρ * x + ρ - 1))‖ ≤ (1 : ℝ) := fun ha x hx ↦ by
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos_of_nonneg (mul_nonneg ha.le (by nlinarith))
  rw [hsplit_m, integral_Ioi_mul_expMaxPdf hRE L (by fun_prop) (hbdd ha1),
    integral_Ioi_mul_expMaxPdf hRE L (by fun_prop) (hbdd ha2), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hlam : 0 < relayScaledLambda lambdaRE l := relayScaledLambda_pos hRE hl.1
  rw [relay_exp_shifted_integral ha1 hlam hrho_pos, relay_exp_shifted_integral ha2 hlam hrho_pos]
  have hsign := sign_mul_sign_eq m l
  have hnd : 1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0 :=
    hnondeg m hm_mem
  have hru_pos : 0 < relayScaledLambda lambdaRU m := relayScaledLambda_pos hRU hm.1
  dsimp only [c1, c2, a1, a2]
  field_simp [hSU.ne', hSR.ne', hru_pos.ne', hlam.ne', hnd]
  linear_combination
    (M.choose m : ℝ) * (L.choose l : ℝ) * lambdaSU ^ 2 * lambdaSR *
      relayScaledLambda lambdaRU m *
      (Real.exp (-(ρ - 1) / lambdaSU) *
          (ρ * relayScaledLambda lambdaRU m * relayScaledLambda lambdaRE l +
            ρ * lambdaSR * relayScaledLambda lambdaRE l + lambdaSR * relayScaledLambda lambdaRU m) *
          (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m - 1) +
        Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) *
          (ρ * relayScaledLambda lambdaRE l + lambdaSU)) * hsign

private lemma nullSingletonClass_of_continuous_cdf_relay (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : NullSingletonClass μ :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩

/-- Continuity of `dfRelayNdlSnrCdf lambdaSR lambdaRU M` on $\mathbb{R}$ for $M \ge 1$. -/
theorem continuous_dfRelayNdlSnrCdf (lambdaSR lambdaRU : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    Continuous (dfRelayNdlSnrCdf lambdaSR lambdaRU M) := by
  rw [show dfRelayNdlSnrCdf lambdaSR lambdaRU M = fun x ↦ if 0 ≤ x then
      1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
        Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) else 0 from
    funext (dfRelayNdlSnrCdf_def lambdaSR lambdaRU M)]
  refine Continuous.if (fun x hx ↦ ?_) (by fun_prop) continuous_const
  have hfr : frontier {x : ℝ | 0 ≤ x} = {0} := by
    simpa only [Set.Ici_def] using frontier_Ici (a := (0 : ℝ))
  rw [hfr, Set.mem_singleton_iff] at hx
  subst hx
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, altSum_choose_one hM, sub_self]

/-- `dfRelayNdlSnrMeasure` has `NullSingletonClass` for positive $\lambda_{\text{SR}},
\lambda_{\text{RU}}$ and $M \ge 1$. -/
theorem nullSingletonClass_dfRelayNdlSnrMeasure {lambdaSR lambdaRU : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) {M : ℕ} (hM : 1 ≤ M) :
    NullSingletonClass (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) := by
  have _ := isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  refine nullSingletonClass_of_continuous_cdf_relay _ ?_
  rw [show cdf (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) =
      dfRelayNdlSnrCdf lambdaSR lambdaRU M from
    funext (cdf_dfRelayNdlSnrMeasure_eq hSR hRU hM)]
  exact continuous_dfRelayNdlSnrCdf lambdaSR lambdaRU hM

/-- Continuity of `dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M` on $\mathbb{R}$. -/
theorem continuous_dfRelayDlSnrCdf (lambdaSU lambdaSR lambdaRU : ℝ) (M : ℕ) :
    Continuous (dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M) := by
  rw [show dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M = fun x ↦ if 0 ≤ x then
      1 - Real.exp (-x / lambdaSU) -
        ∑ m ∈ Finset.Icc 1 M,
          ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) /
            (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
            (Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) -
              Real.exp (-x / lambdaSU)) else 0 from
    funext (dfRelayDlSnrCdf_def lambdaSU lambdaSR lambdaRU M)]
  refine Continuous.if (fun x hx ↦ ?_) (by fun_prop) continuous_const
  have hfr : frontier {x : ℝ | 0 ≤ x} = {0} := by
    simpa only [Set.Ici_def] using frontier_Ici (a := (0 : ℝ))
  rw [hfr, Set.mem_singleton_iff] at hx
  subst hx
  simp only [neg_zero, zero_div, zero_mul, Real.exp_zero, sub_self, mul_zero,
    Finset.sum_const_zero]

/-- `dfRelayDlSnrMeasure` has `NullSingletonClass` under positive SNRs, $M \ge 1$, and `hnondeg`. -/
theorem nullSingletonClass_dfRelayDlSnrMeasure {lambdaSU lambdaSR lambdaRU : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) {M : ℕ} (hM : 1 ≤ M)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0) :
    NullSingletonClass (dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M) := by
  have _ := isProbabilityMeasure_dfRelayDlSnrMeasure hSU hSR hRU hM
  refine nullSingletonClass_of_continuous_cdf_relay _ ?_
  rw [show cdf (dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M) =
      dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M from
    funext (cdf_dfRelayDlSnrMeasure_eq hSU hSR hRU hM hnondeg)]
  exact continuous_dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M

/-- Product-measure Fubini/Tonelli bridge for DF-relay SOP against `expMaxMeasure lambdaRE L`:
for any atomless probability law `μU`, the SOP
`(μU.prod (expMaxMeasure lambdaRE L)).real {p | (1 + p.1) / (1 + p.2) < ρ}` equals
`∫ x in Ioi 0, cdf μU (ρ * x + ρ - 1) * expMaxPdf lambdaRE L x`. -/
theorem sop_prod_expMaxMeasure_eq_integral {μU : Measure ℝ} [IsProbabilityMeasure μU]
    [NullSingletonClass μU] {lambdaRE ρ : ℝ} (hRE : 0 < lambdaRE) {L : ℕ} (hL : 1 ≤ L) :
    (μU.prod (expMaxMeasure lambdaRE L)).real
        {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ} =
      ∫ x in Set.Ioi (0 : ℝ), cdf μU (ρ * x + ρ - 1) * expMaxPdf lambdaRE L x := by
  set μE := expMaxMeasure lambdaRE L
  have _ : IsProbabilityMeasure μE := isProbabilityMeasure_expMaxMeasure hRE hL
  have hdens : μE = ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (expMaxPdf lambdaRE L x)) :=
    expMaxMeasure_eq_withDensity hRE hL
  have hE_nonpos : μE (Set.Iic 0) = 0 := by
    have hinter : (Set.Iic (0 : ℝ)) ∩ Set.Ioi 0 = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      linarith
    rw [hdens, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter, setLIntegral_empty]
  have hnull_strip : (μU.prod μE) (Set.univ ×ˢ Set.Iic 0) = 0 := by
    rw [Measure.prod_prod, hE_nonpos, mul_zero]
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ}
  set B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < ρ * p.2 + ρ - 1}
  set N0 : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iic 0
  have hdiff_eq : A \ N0 = B \ N0 := by
    ext p
    simp only [A, B, N0, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      Set.mem_Iic, true_and, not_le]
    constructor <;> rintro ⟨h1, hp2⟩ <;> refine ⟨?_, hp2⟩
    · have h1p : 0 < 1 + p.2 := by linarith
      rw [div_lt_iff₀ h1p] at h1
      linarith
    · have h1p : 0 < 1 + p.2 := by linarith
      rw [div_lt_iff₀ h1p]
      linarith
  have hnull_real : (μU.prod μE).real N0 = 0 := by
    rw [measureReal_def, hnull_strip, ENNReal.toReal_zero]
  have hfin : (μU.prod μE) N0 ≠ ⊤ := by
    rw [hnull_strip]
    exact ENNReal.zero_ne_top
  have hprod_real : (μU.prod μE).real A = (μU.prod μE).real B := by
    rw [← measureReal_sdiff_null hnull_real hfin, hdiff_eq, measureReal_sdiff_null hnull_real hfin]
  have hmeas_lt : MeasurableSet B :=
    measurableSet_lt measurable_fst
      ((measurable_const.mul measurable_snd).add_const _ |>.sub_const _)
  have hsec : ∀ x : ℝ,
      μU ((fun u : ℝ ↦ (u, x)) ⁻¹' B) = ENNReal.ofReal (cdf μU (ρ * x + ρ - 1)) := by
    intro x
    have hpre : (fun u : ℝ ↦ (u, x)) ⁻¹' B = Set.Iio (ρ * x + ρ - 1) := rfl
    rw [hpre, measure_congr (Iio_ae_eq_Iic (μ := μU) (a := ρ * x + ρ - 1)), ofReal_cdf]
  have hint_cdf : Integrable (fun x : ℝ ↦ cdf μU (ρ * x + ρ - 1)) μE := by
    refine Integrable.of_bound
      ((monotone_cdf μU).measurable.comp
        ((measurable_const.mul measurable_id).add_const _ |>.sub_const _)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg μU _)]
    exact cdf_le_one μU _
  have hnn_cdf : 0 ≤ᵐ[μE] fun x : ℝ ↦ cdf μU (ρ * x + ρ - 1) :=
    ae_of_all _ fun x ↦ cdf_nonneg μU _
  have hnn_pdf : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)] expMaxPdf lambdaRE L :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      expMaxPdf_nonneg hRE L (Set.mem_Ioi.mp hx).le
  rw [hprod_real, measureReal_def, Measure.prod_apply_symm hmeas_lt]
  simp_rw [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cdf hnn_cdf,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_cdf),
    hdens, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_expMaxPdf lambdaRE L).aemeasurable hnn_pdf]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- **Product-Measure Closed-Form SOP Theorem (`R-NDL`)**: the secrecy outage probability under
the joint product law `(dfRelayNdlSnrMeasure lambdaSR lambdaRU M).prod (expMaxMeasure lambdaRE L)`
equals `dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE ρ M L`. -/
theorem dfRelayNdl_prod_sop_eq_closed_form {lambdaSR lambdaRU lambdaRE ρ : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE) (hρ : 1 ≤ ρ)
    {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ((dfRelayNdlSnrMeasure lambdaSR lambdaRU M).prod (expMaxMeasure lambdaRE L)).real
        {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ} =
      dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE ρ M L := by
  have _ := isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  have _ := nullSingletonClass_dfRelayNdlSnrMeasure hSR hRU hM
  rw [sop_prod_expMaxMeasure_eq_integral hRE hL, ← dfRelayNdl_sop_eq_closed_form hSR hRU hRE hρ hL]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [cdf_dfRelayNdlSnrMeasure_eq hSR hRU hM]

/-- **Product-Measure Closed-Form SOP Theorem (`R-DL`, Repaired Eq. (49))**: under `hnondeg`,
the secrecy outage probability under the joint product law
`(dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M).prod (expMaxMeasure lambdaRE L)` equals
`dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ M L`. -/
theorem dfRelayDl_prod_sop_eq_closed_form {lambdaSU lambdaSR lambdaRU lambdaRE ρ : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE)
    (hρ : 1 ≤ ρ) {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0) :
    ((dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M).prod (expMaxMeasure lambdaRE L)).real
        {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ} =
      dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ M L := by
  have _ := isProbabilityMeasure_dfRelayDlSnrMeasure hSU hSR hRU hM
  have _ := nullSingletonClass_dfRelayDlSnrMeasure hSU hSR hRU hM hnondeg
  rw [sop_prod_expMaxMeasure_eq_integral hRE hL,
    ← dfRelayDl_sop_eq_closed_form hSU hSR hRU hRE hρ hM hL hnondeg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [cdf_dfRelayDlSnrMeasure_eq hSU hSR hRU hM hnondeg]

/-- **Secrecy-Rate Outage Bridge (`R-NDL`)**: the half-duplex secrecy-rate outage event
`(1 / 2) * secrecyRate p.1 p.2 < Rth` (equivalently `secrecyRate p.1 p.2 < 2 * Rth`) has
probability `dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE (sopThreshold (2 * Rth)) M L`. -/
theorem dfRelayNdl_prod_secrecyRate_sop_eq_closed_form {lambdaSR lambdaRU lambdaRE Rth : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE) (hR : 0 < Rth)
    {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ((dfRelayNdlSnrMeasure lambdaSR lambdaRU M).prod (expMaxMeasure lambdaRE L)).real
        {p : ℝ × ℝ | (1 / 2 : ℝ) * secrecyRate p.1 p.2 < Rth} =
      dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE (sopThreshold (2 * Rth)) M L := by
  let μU := dfRelayNdlSnrMeasure lambdaSR lambdaRU M
  let μE := expMaxMeasure lambdaRE L
  have _ : IsProbabilityMeasure μU := isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  have _ : IsProbabilityMeasure μE := isProbabilityMeasure_expMaxMeasure hRE hL
  have hU_neg : μU (Set.Iio 0) = 0 := by
    have hle : μU (Set.Iio 0) ≤ μU (Set.Iic 0) := measure_mono Set.Iio_subset_Iic_self
    have hc : μU (Set.Iic 0) = 0 := by
      have h := cdf_dfRelayNdlSnrMeasure_eq hSR hRU hM 0
      rw [dfRelayNdlSnrCdf_def, ite_eq_left le_rfl] at h
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, altSum_choose_one hM, sub_self,
        cdf_eq_real] at h
      exact (measureReal_eq_zero_iff (μ := μU)).mp h
    exact le_antisymm (hle.trans hc.le) bot_le
  have hE_neg : μE (Set.Iio 0) = 0 := by
    have hle : μE (Set.Iio 0) ≤ μE (Set.Iic 0) := measure_mono Set.Iio_subset_Iic_self
    have hc : μE (Set.Iic 0) = 0 := by
      have h := cdf_expMaxMeasure_eq hRE hL 0
      rw [ite_eq_left le_rfl, neg_zero, zero_div, Real.exp_zero, sub_self,
        zero_pow (by omega : L ≠ 0), cdf_eq_real] at h
      exact (measureReal_eq_zero_iff (μ := μE)).mp h
    exact le_antisymm (hle.trans hc.le) bot_le
  set N1 : Set (ℝ × ℝ) := Set.Iio 0 ×ˢ Set.univ
  set N2 : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio 0
  set N : Set (ℝ × ℝ) := N1 ∪ N2
  have hN0 : (μU.prod μE) N = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hU_neg, zero_mul]
    · rw [Measure.prod_prod, hE_neg, mul_zero]
  have hN_real : (μU.prod μE).real N = 0 := by rw [measureReal_def, hN0, ENNReal.toReal_zero]
  have hN_fin : (μU.prod μE) N ≠ ⊤ := by rw [hN0]; exact ENNReal.zero_ne_top
  set S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 / 2 : ℝ) * secrecyRate p.1 p.2 < Rth}
  set S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < sopThreshold (2 * Rth)}
  have hdiff : S1 \ N = S2 \ N := by
    ext p
    simp only [S1, S2, N, N1, N2, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
      Set.mem_Iio, Set.mem_univ, and_true, true_and, not_or, not_lt]
    constructor <;> rintro ⟨h, hp1, hp2⟩ <;> refine ⟨?_, hp1, hp2⟩
    · rw [← secrecyRate_lt_iff hp1 hp2 (by linarith : 0 < 2 * Rth)]
      linarith
    · have hs := (secrecyRate_lt_iff hp1 hp2 (by linarith : 0 < 2 * Rth)).mpr h
      linarith
  have hreal_eq : (μU.prod μE).real S1 = (μU.prod μE).real S2 := by
    rw [← measureReal_sdiff_null hN_real hN_fin, hdiff, measureReal_sdiff_null hN_real hN_fin]
  have hρ : 1 ≤ sopThreshold (2 * Rth) := by
    rw [sopThreshold_def]
    exact Real.one_le_rpow one_le_two (by linarith)
  exact hreal_eq.trans (dfRelayNdl_prod_sop_eq_closed_form hSR hRU hRE hρ hM hL)

/-- **Secrecy-Rate Outage Bridge (`R-DL`, Repaired Eq. (49))**: under `hnondeg`, the half-duplex
secrecy-rate outage event `(1 / 2) * secrecyRate p.1 p.2 < Rth` has probability
`dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE (sopThreshold (2 * Rth)) M L`. -/
theorem dfRelayDl_prod_secrecyRate_sop_eq_closed_form {lambdaSU lambdaSR lambdaRU lambdaRE Rth : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE)
    (hR : 0 < Rth) {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0) :
    ((dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M).prod (expMaxMeasure lambdaRE L)).real
        {p : ℝ × ℝ | (1 / 2 : ℝ) * secrecyRate p.1 p.2 < Rth} =
      dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE (sopThreshold (2 * Rth)) M L := by
  let μU := dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M
  let μE := expMaxMeasure lambdaRE L
  have _ : IsProbabilityMeasure μU := isProbabilityMeasure_dfRelayDlSnrMeasure hSU hSR hRU hM
  have _ : IsProbabilityMeasure μE := isProbabilityMeasure_expMaxMeasure hRE hL
  have hU_neg : μU (Set.Iio 0) = 0 := by
    have hle : μU (Set.Iio 0) ≤ μU (Set.Iic 0) := measure_mono Set.Iio_subset_Iic_self
    have hc : μU (Set.Iic 0) = 0 := by
      have h := cdf_dfRelayDlSnrMeasure_eq hSU hSR hRU hM hnondeg 0
      rw [dfRelayDlSnrCdf_def, ite_eq_left le_rfl] at h
      simp only [neg_zero, zero_div, zero_mul, Real.exp_zero, sub_self, mul_zero,
        Finset.sum_const_zero, cdf_eq_real] at h
      exact (measureReal_eq_zero_iff (μ := μU)).mp h
    exact le_antisymm (hle.trans hc.le) bot_le
  have hE_neg : μE (Set.Iio 0) = 0 := by
    have hle : μE (Set.Iio 0) ≤ μE (Set.Iic 0) := measure_mono Set.Iio_subset_Iic_self
    have hc : μE (Set.Iic 0) = 0 := by
      have h := cdf_expMaxMeasure_eq hRE hL 0
      rw [ite_eq_left le_rfl, neg_zero, zero_div, Real.exp_zero, sub_self,
        zero_pow (by omega : L ≠ 0), cdf_eq_real] at h
      exact (measureReal_eq_zero_iff (μ := μE)).mp h
    exact le_antisymm (hle.trans hc.le) bot_le
  set N1 : Set (ℝ × ℝ) := Set.Iio 0 ×ˢ Set.univ
  set N2 : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio 0
  set N : Set (ℝ × ℝ) := N1 ∪ N2
  have hN0 : (μU.prod μE) N = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hU_neg, zero_mul]
    · rw [Measure.prod_prod, hE_neg, mul_zero]
  have hN_real : (μU.prod μE).real N = 0 := by rw [measureReal_def, hN0, ENNReal.toReal_zero]
  have hN_fin : (μU.prod μE) N ≠ ⊤ := by rw [hN0]; exact ENNReal.zero_ne_top
  set S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 / 2 : ℝ) * secrecyRate p.1 p.2 < Rth}
  set S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < sopThreshold (2 * Rth)}
  have hdiff : S1 \ N = S2 \ N := by
    ext p
    simp only [S1, S2, N, N1, N2, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
      Set.mem_Iio, Set.mem_univ, and_true, true_and, not_or, not_lt]
    constructor <;> rintro ⟨h, hp1, hp2⟩ <;> refine ⟨?_, hp1, hp2⟩
    · rw [← secrecyRate_lt_iff hp1 hp2 (by linarith : 0 < 2 * Rth)]
      linarith
    · have hs := (secrecyRate_lt_iff hp1 hp2 (by linarith : 0 < 2 * Rth)).mpr h
      linarith
  have hreal_eq : (μU.prod μE).real S1 = (μU.prod μE).real S2 := by
    rw [← measureReal_sdiff_null hN_real hN_fin, hdiff, measureReal_sdiff_null hN_real hN_fin]
  have hρ : 1 ≤ sopThreshold (2 * Rth) := by
    rw [sopThreshold_def]
    exact Real.one_le_rpow one_le_two (by linarith)
  exact hreal_eq.trans (dfRelayDl_prod_sop_eq_closed_form hSU hSR hRU hRE hρ hM hL hnondeg)

private lemma integrableOn_cdf_comp_mul_expMaxPdf {μ : Measure ℝ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_eq : ∀ x : ℝ, cdf μ x = F x)
    {lambdaRE ρ : ℝ} (hRE : 0 < lambdaRE) (L : ℕ) :
    IntegrableOn (fun x ↦ F (ρ * x + ρ - 1) * expMaxPdf lambdaRE L x) (Set.Ioi 0) volume := by
  refine (integrableOn_Ioi_expMaxPdf hRE L).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hpdf_nn : 0 ≤ expMaxPdf lambdaRE L x := expMaxPdf_nonneg hRE L (Set.mem_Ioi.mp hx).le
  rw [← hF_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _), abs_of_nonneg hpdf_nn]
  exact mul_le_of_le_one_left hpdf_nn (cdf_le_one _ _)

/-- **Direct-Link Dominance in DF Relaying**: incorporating the source-to-user direct link via
MRC never increases the secrecy outage probability ($\mathcal{P}_{\text{out}}^{\text{R-DL}} \le
\mathcal{P}_{\text{out}}^{\text{R-NDL}}$). -/
theorem dfRelayDlSop_le_dfRelayNdlSop {lambdaSU lambdaSR lambdaRU lambdaRE ρ : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE)
    (hρ : 1 ≤ ρ) {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0) :
    dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ M L ≤
      dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE ρ M L := by
  rw [← dfRelayDl_sop_eq_closed_form hSU hSR hRU hRE hρ hM hL hnondeg,
    ← dfRelayNdl_sop_eq_closed_form hSR hRU hRE hρ hL]
  let _ : IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  let _ : IsProbabilityMeasure (expMeasure lambdaSU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hSU)
  let _ : IsProbabilityMeasure (dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayDlSnrMeasure hSU hSR hRU hM
  have hint_dl := integrableOn_cdf_comp_mul_expMaxPdf
    (measurable_dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M)
    (cdf_dfRelayDlSnrMeasure_eq hSU hSR hRU hM hnondeg) hRE L (ρ := ρ)
  have hint_ndl := integrableOn_cdf_comp_mul_expMaxPdf
    (measurable_dfRelayNdlSnrCdf lambdaSR lambdaRU M)
    (cdf_dfRelayNdlSnrMeasure_eq hSR hRU hM) hRE L (ρ := ρ)
  refine setIntegral_mono_on hint_dl hint_ndl measurableSet_Ioi fun x hx ↦ ?_
  have hpdf_nn : 0 ≤ expMaxPdf lambdaRE L x := expMaxPdf_nonneg hRE L (Set.mem_Ioi.mp hx).le
  refine mul_le_mul_of_nonneg_right ?_ hpdf_nn
  rw [← cdf_dfRelayDlSnrMeasure_eq hSU hSR hRU hM hnondeg,
    ← cdf_dfRelayNdlSnrMeasure_eq hSR hRU hM]
  set u := ρ * x + ρ - 1
  rw [cdf_eq_real, cdf_eq_real, dfRelayDlSnrMeasure_def, measureReal_def,
    Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) measurableSet_Iic]
  let μX := expMeasure lambdaSU⁻¹
  let μW := dfRelayNdlSnrMeasure lambdaSR lambdaRU M
  have hle_prod : (μX.prod μW) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic u) ≤
      (μX.prod μW) (Set.univ ×ˢ Set.Iic u) := by
    have hX_le0 : μX (Set.Iic 0) = 0 := by
      have h := cdf_expMeasure_eq (inv_pos.mpr hSU) 0
      simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self,
        cdf_eq_real] at h
      exact (measureReal_eq_zero_iff (μ := μX)).mp h
    have hsplit : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic u ⊆
        (Set.Iic (0 : ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic u) := by
      rintro ⟨a, b⟩ hab
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_prod, Set.mem_univ,
        and_true, true_and] at hab ⊢
      by_cases ha0 : a ≤ 0
      · exact Or.inl ha0
      · exact Or.inr (by linarith)
    calc (μX.prod μW) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic u)
        ≤ (μX.prod μW) ((Set.Iic (0 : ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic u)) :=
          measure_mono hsplit
      _ ≤ (μX.prod μW) (Set.Iic (0 : ℝ) ×ˢ Set.univ) +
            (μX.prod μW) (Set.univ ×ˢ Set.Iic u) := measure_union_le _ _
      _ = (μX.prod μW) (Set.univ ×ˢ Set.Iic u) := by
          rw [Measure.prod_prod, hX_le0, zero_mul, zero_add]
  have hrhs : (μX.prod μW).real (Set.univ ×ˢ Set.Iic u) = μW.real (Set.Iic u) := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul]
    rfl
  rw [← hrhs]
  change ((μX.prod μW) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic u)).toReal ≤
    ((μX.prod μW) (Set.univ ×ˢ Set.Iic u)).toReal
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle_prod

private lemma tendsto_finset_sum' {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Vanishing Direct-Link Limit**: as $\lambda_{\text{SU}} \to 0^+$ with fixed relay and
eavesdropper link SNRs, `dfRelayDlClosedFormSop` converges to `dfRelayNdlClosedFormSop`. -/
theorem tendsto_dfRelayDlClosedFormSop_nhdsWithin_zero
    {lambdaSR lambdaRU lambdaRE ρ : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE) (hρ : 1 ≤ ρ)
    (M L : ℕ) :
    Tendsto (fun lambdaSU ↦ dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ M L)
      (𝓝[>] (0 : ℝ))
      (𝓝 (dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE ρ M L)) := by
  have hrho_pos : 0 < ρ := by linarith
  simp_rw [dfRelayDlClosedFormSop_def, dfRelayNdlClosedFormSop_def]
  refine tendsto_const_nhds.sub ?_
  refine tendsto_finset_sum' _ fun m hm ↦ tendsto_finset_sum' _ fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hm hl
  set b : ℝ := 1 / lambdaSR + 1 / relayScaledLambda lambdaRU m
  set l_e : ℝ := relayScaledLambda lambdaRE l
  have hl_pos : 0 < l_e := relayScaledLambda_pos hRE hl.1
  have hden_lim : Tendsto (fun lambdaSU : ℝ ↦ 1 - lambdaSU * b) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun lambdaSU : ℝ ↦ 1 - lambdaSU * b) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun lambdaSU : ℝ ↦
      (1 - 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
        (Real.exp (-(ρ - 1) / lambdaSU) / (ρ / lambdaSU + 1 / l_e)))
      (𝓝[>] 0) (𝓝 0) := by
    have h_inv_lim : Tendsto (fun lambdaSU : ℝ ↦ 1 - 1 / (1 - lambdaSU * b)) (𝓝[>] 0) (𝓝 0) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div hden_lim one_ne_zero) using 2
      simp
    have h_ratio_lim :
        Tendsto (fun lambdaSU : ℝ ↦ Real.exp (-(ρ - 1) / lambdaSU) / (ρ / lambdaSU + 1 / l_e))
          (𝓝[>] 0) (𝓝 0) := by
      have h_top : Tendsto (fun lambdaSU : ℝ ↦ ρ / lambdaSU + 1 / l_e) (𝓝[>] 0) atTop :=
        Filter.Tendsto.atTop_add (tendsto_inv_nhdsGT_zero.const_mul_atTop hrho_pos)
          tendsto_const_nhds
      have h_norm :
          Tendsto (fun lambdaSU : ℝ ↦ ‖(ρ / lambdaSU + 1 / l_e)⁻¹‖) (𝓝[>] 0) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_inv_atTop_zero.comp h_top)
      refine squeeze_zero' ?_ ?_ h_norm
      · filter_upwards [self_mem_nhdsWithin] with lambdaSU hSU_pos
        have hpos : 0 < lambdaSU := Set.mem_Ioi.mp hSU_pos
        exact div_nonneg (Real.exp_pos _).le (by positivity)
      · filter_upwards [self_mem_nhdsWithin] with lambdaSU hSU_pos
        have hpos : 0 < lambdaSU := Set.mem_Ioi.mp hSU_pos
        have hexp1 : Real.exp (-(ρ - 1) / lambdaSU) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hρ)) hpos.le)
        rw [div_eq_mul_inv, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (by positivity) hexp1
    rw [show (fun lambdaSU : ℝ ↦
        (1 - 1 / (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
          (Real.exp (-(ρ - 1) / lambdaSU) / (ρ / lambdaSU + 1 / l_e))) =
      fun lambdaSU : ℝ ↦ (1 - 1 / (1 - lambdaSU * b)) *
        (Real.exp (-(ρ - 1) / lambdaSU) / (ρ / lambdaSU + 1 / l_e)) by
      funext lambdaSU; congr 3; dsimp only [b]; ring]
    simpa using h_inv_lim.mul h_ratio_lim
  have h2 : Tendsto (fun lambdaSU : ℝ ↦
      Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
        ((1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m) *
          (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / l_e)))
      (𝓝[>] 0)
      (𝓝 (Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
        (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / l_e))) := by
    have hden2 :
        Tendsto (fun lambdaSU : ℝ ↦ (1 - lambdaSU * b) *
          (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / l_e))
          (𝓝[>] 0)
          (𝓝 (1 * (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / l_e))) :=
      hden_lim.mul tendsto_const_nhds
    have hden_ne : 1 * (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / l_e) ≠ 0 := by
      have : 0 < ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / l_e := by
        positivity [relayScaledLambda_pos hRU hm.1]
      linarith
    rw [show (fun lambdaSU : ℝ ↦
        Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
          ((1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m) *
            (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / l_e))) =
      fun lambdaSU : ℝ ↦
        Real.exp (-(ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) /
          ((1 - lambdaSU * b) *
            (ρ / lambdaSR + ρ / relayScaledLambda lambdaRU m + 1 / l_e)) by
      funext lambdaSU; congr 2; dsimp only [b]; ring]
    convert tendsto_const_nhds.div hden2 hden_ne using 2; ring
  have hsum_lim := h1.add h2
  rw [zero_add] at hsum_lim
  exact tendsto_const_nhds.mul hsum_lim

/-! ### 2. Strict Positivity of Relay SOPs and Eq. (49) Erratum Counterexample -/

private lemma integral_Ioi_pos_of_continuousOn_pos'' {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hf_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ f u)
    (hf_pos : ∀ u ∈ Set.Ioo (1 : ℝ) 2, 0 < f u)
    (hcont : ContinuousOn f (Set.Icc (1 : ℝ) 2)) :
    0 < ∫ u in Set.Ioi (0 : ℝ), f u := by
  have hsub_icc : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆ Set.Icc (1 : ℝ) 2 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hsub : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
  have hmono_set :
      (∫ u in Set.Icc (5 / 4 : ℝ) (7 / 4), f u) ≤ ∫ u in Set.Ioi (0 : ℝ), f u :=
    setIntegral_mono_set hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn) hsub.eventuallySubset
  have hmin_mem : ∃ u₀ ∈ Set.Icc (5 / 4 : ℝ) (7 / 4),
      ∀ u ∈ Set.Icc (5 / 4 : ℝ) (7 / 4), f u₀ ≤ f u :=
    isCompact_Icc.exists_isMinOn ⟨(3 / 2 : ℝ), by norm_num⟩ (hcont.mono hsub_icc)
  obtain ⟨u₀, hu₀_icc, hu₀_min⟩ := hmin_mem
  have hu₀_pos : 0 < f u₀ :=
    hf_pos u₀ ⟨by linarith [hu₀_icc.1], by linarith [hu₀_icc.2]⟩
  have hconst_le :
      (∫ _ in Set.Icc (5 / 4 : ℝ) (7 / 4), f u₀) ≤
        ∫ u in Set.Icc (5 / 4 : ℝ) (7 / 4), f u :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hf_int.mono_set hsub)
      measurableSet_Icc fun u hu ↦ hu₀_min u hu
  have hconst_val : (∫ _ in Set.Icc (5 / 4 : ℝ) (7 / 4), f u₀) = (1 / 2 : ℝ) * f u₀ := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

/-- Strict positivity of the `R-NDL` DF relay SOP for all positive link SNRs, $1 \le \rho$, and
$M, L \ge 1$ (**Remark 11** baseline). -/
theorem dfRelayNdlClosedFormSop_pos {lambdaSR lambdaRU lambdaRE ρ : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE) (hρ : 1 ≤ ρ)
    {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    0 < dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE ρ M L := by
  rw [← dfRelayNdl_sop_eq_closed_form hSR hRU hRE hρ hL]
  let _ : IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  have hint := integrableOn_cdf_comp_mul_expMaxPdf
    (measurable_dfRelayNdlSnrCdf lambdaSR lambdaRU M)
    (cdf_dfRelayNdlSnrMeasure_eq hSR hRU hM) hRE L (ρ := ρ)
  refine integral_Ioi_pos_of_continuousOn_pos'' hint (fun u hu ↦ ?_) (fun u hu ↦ ?_) ?_
  · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    exact mul_nonneg (dfRelayNdlSnrCdf_pos hSR hRU M (by nlinarith)).le
      (expMaxPdf_nonneg hRE L hu_pos.le)
  · have hu_pos : 0 < u := by linarith [(Set.mem_Ioo.mp hu).1]
    exact mul_pos (dfRelayNdlSnrCdf_pos hSR hRU M (by nlinarith))
      (expMaxPdf_pos hRE hL hu_pos)
  · let g : ℝ → ℝ := fun x ↦
      (1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
        Real.exp (-(ρ * x + ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))) *
      expMaxPdf lambdaRE L x
    have hg_cont : Continuous g := by
      have _ := continuous_expMaxPdf lambdaRE L
      fun_prop
    refine hg_cont.continuousOn.congr fun x hx ↦ ?_
    have hx_ge : 1 ≤ x := (Set.mem_Icc.mp hx).1
    dsimp only [g]
    rw [dfRelayNdlSnrCdf_def, ite_eq_left (by nlinarith : 0 ≤ ρ * x + ρ - 1)]

/-- Strict positivity of the `R-DL` DF relay SOP for all positive link SNRs, $1 \le \rho$, and
$M, L \ge 1$ under the distinct-pole condition (**Remark 11** baseline). -/
theorem dfRelayDlClosedFormSop_pos {lambdaSU lambdaSR lambdaRU lambdaRE ρ : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE)
    (hρ : 1 ≤ ρ) {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0) :
    0 < dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ M L := by
  rw [← dfRelayDl_sop_eq_closed_form hSU hSR hRU hRE hρ hM hL hnondeg]
  let _ : IsProbabilityMeasure (expMeasure lambdaSU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hSU)
  let _ : IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  let _ : IsProbabilityMeasure (dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayDlSnrMeasure hSU hSR hRU hM
  have hint := integrableOn_cdf_comp_mul_expMaxPdf
    (measurable_dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M)
    (cdf_dfRelayDlSnrMeasure_eq hSU hSR hRU hM hnondeg) hRE L (ρ := ρ)
  refine integral_Ioi_pos_of_continuousOn_pos'' hint (fun u hu ↦ ?_) (fun u hu ↦ ?_) ?_
  · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    exact mul_nonneg (dfRelayDlSnrCdf_pos hSU hSR hRU hM hnondeg (by nlinarith)).le
      (expMaxPdf_nonneg hRE L hu_pos.le)
  · have hu_pos : 0 < u := by linarith [(Set.mem_Ioo.mp hu).1]
    exact mul_pos (dfRelayDlSnrCdf_pos hSU hSR hRU hM hnondeg (by nlinarith))
      (expMaxPdf_pos hRE hL hu_pos)
  · let g : ℝ → ℝ := fun x ↦
      (1 - Real.exp (-(ρ * x + ρ - 1) / lambdaSU) -
        ∑ m ∈ Finset.Icc 1 M,
          ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) /
            (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
            (Real.exp (-(ρ * x + ρ - 1) * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) -
              Real.exp (-(ρ * x + ρ - 1) / lambdaSU))) *
      expMaxPdf lambdaRE L x
    have hg_cont : Continuous g := by
      have _ := continuous_expMaxPdf lambdaRE L
      fun_prop
    refine hg_cont.continuousOn.congr fun x hx ↦ ?_
    have hx_ge : 1 ≤ x := (Set.mem_Icc.mp hx).1
    dsimp only [g]
    rw [dfRelayDlSnrCdf_def, ite_eq_left (by nlinarith : 0 ≤ ρ * x + ρ - 1)]

/-- **Erratum counterexample (Eq. (49), `\eqref{eq_sop_single_rel_integral}`,
`RIS.tex:1150–1157`)**: on a physical 2-hop relay topology using `relayPathLoss` (`wavelength =
4 * π`, `υ = 3`, `P = 1`, `N0 = 1`, `α = 1/2`, `dSU = dRE = 1`, `dSR = dRU = 1/2`, `M = L = 1`,
`R_th = 1`, `ρ = sopThreshold 2 = 4`), the unrepaired Eq. (49) printed in `arXiv:2403.02963v1`
strictly exceeds `1` (and disagrees with `dfRelayDlClosedFormSop`), whereas the repaired
`dfRelayDlClosedFormSop` lies strictly inside `(0, 1)`. -/
theorem dfRelayUnrepairedClosedFormSop_gt_one_and_ne_repaired :
    let wavelength := 4 * Real.pi
    let P : ℝ := 1
    let N0 : ℝ := 1
    let alpha : ℝ := 1 / 2
    let upsilon : ℝ := 3
    let lambdaSU := 2 * alpha * (P / N0) * relayPathLoss wavelength 1 upsilon
    let lambdaSR := 2 * alpha * (P / N0) * relayPathLoss wavelength (1 / 2) upsilon
    let lambdaRU := 2 * (1 - alpha) * (P / N0) * relayPathLoss wavelength (1 / 2) upsilon
    let lambdaRE := 2 * (1 - alpha) * (P / N0) * relayPathLoss wavelength 1 upsilon
    let ρ := sopThreshold (2 * 1)
    0 < dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ 1 1 ∧
      dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ 1 1 < 1 ∧
      1 < dfRelayUnrepairedClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ 1 1 ∧
      dfRelayUnrepairedClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ 1 1 ≠
        dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE ρ 1 1 := by
  dsimp only
  have hpi_ne : 4 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hpl1 : relayPathLoss (4 * Real.pi) 1 3 = 1 := by
    rw [relayPathLoss_def, div_self hpi_ne, one_pow, one_mul,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpl_half : relayPathLoss (4 * Real.pi) (1 / 2) 3 = 8 := by
    rw [relayPathLoss_def, div_self hpi_ne, one_pow, one_mul,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hρ : sopThreshold (2 * 1) = 4 := by
    rw [sopThreshold_def, show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hSU : 2 * (1 / 2 : ℝ) * ((1 : ℝ) / 1) * relayPathLoss (4 * Real.pi) 1 3 = 1 := by
    rw [hpl1]; norm_num
  have hSR : 2 * (1 / 2 : ℝ) * ((1 : ℝ) / 1) * relayPathLoss (4 * Real.pi) (1 / 2) 3 = 8 := by
    rw [hpl_half]; norm_num
  have hRU : 2 * (1 - (1 / 2 : ℝ)) * ((1 : ℝ) / 1) *
      relayPathLoss (4 * Real.pi) (1 / 2) 3 = 8 := by
    rw [hpl_half]; norm_num
  have hRE : 2 * (1 - (1 / 2 : ℝ)) * ((1 : ℝ) / 1) * relayPathLoss (4 * Real.pi) 1 3 = 1 := by
    rw [hpl1]; norm_num
  rw [hSU, hSR, hRU, hRE, hρ]
  have hdl_val :
      dfRelayDlClosedFormSop 1 8 8 1 4 1 1 =
        1 + (1 / 15 : ℝ) * Real.exp (-3) - (2 / 3 : ℝ) * Real.exp (-(3 / 4)) := by
    rw [dfRelayDlClosedFormSop_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      relayScaledLambda_def]
    norm_num
    ring
  have hunrep_val :
      dfRelayUnrepairedClosedFormSop 1 8 8 1 4 1 1 =
        1 - (1 / 5 : ℝ) * Real.exp (-3) + (4 / 3 : ℝ) * Real.exp (-(3 / 4)) := by
    rw [dfRelayUnrepairedClosedFormSop_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      relayScaledLambda_def]
    norm_num
    ring
  have hexp3_pos : 0 < Real.exp (-3) := Real.exp_pos _
  have hexp34_le : Real.exp (-(3 / 4 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp3_lt : Real.exp (-3) < 1 / 8 := by
    have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 3
    have hgt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (8 : ℝ) < Real.exp 1 ^ 3 := by
      have hsq : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      calc (8 : ℝ) = 4 * 2 := by norm_num
        _ < Real.exp 1 ^ 2 * Real.exp 1 := by nlinarith
        _ = Real.exp 1 ^ 3 := by ring
    rw [Real.exp_neg, hexp3]
    simpa only [show (8 : ℝ)⁻¹ = 1 / 8 by norm_num] using
      inv_strictAnti₀ (by norm_num : (0 : ℝ) < 8) hpow
  have hexp34_gt : (1 / 3 : ℝ) < Real.exp (-(3 / 4 : ℝ)) := by
    rw [Real.exp_neg]
    have hle : Real.exp (3 / 4 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have hlt : Real.exp (3 / 4 : ℝ) < 3 :=
      lt_of_le_of_lt hle (lt_trans Real.exp_one_lt_d9 (by norm_num))
    simpa only [one_div] using inv_strictAnti₀ (Real.exp_pos _) hlt
  rw [hdl_val, hunrep_val]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2403_02963
