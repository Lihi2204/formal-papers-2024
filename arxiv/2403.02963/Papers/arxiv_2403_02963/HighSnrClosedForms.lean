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
public import Papers.arxiv_2403_02963.HighSnrSaturation
public import Papers.arxiv_2403_02963.HighSnrSuboptimal
public import Papers.arxiv_2403_02963.OptimalScheduling
public import Papers.arxiv_2403_02963.PlanarGeometry
public import Papers.arxiv_2403_02963.SignalModel
public import Papers.arxiv_2403_02963.SuboptimalScheduling
public import Papers.arxiv_2403_02963.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Multi-User High-SNR `SS` Closed Form (Eq. (46)) and Remarks 5–6

This module formalizes the closed-form multi-user high-SNR `SS` SOP analysis in Section V-B
(Eq. (46), `\eqref{eq_SS_asymp_final}`, and Remarks 5–6) of `arXiv:2403.02963v1` (*"Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications"*):

- **High-SNR `SS` Closed Form (Eq. (46))**: `suboptAsympCoeffA`, `highSnrSuboptClosedForm`, and
  `highSnrSuboptClosedForm_eq_from_asymp`, deriving Eq. (46) from `highSnrSuboptAsympApprox` with
  exact $(\eta, P, N_0)$-cancellation.
- **Remarks 5–6 (`SS` Multi-User and Asymptotic Scaling)**: `suboptSopIntegral_strictAnti_M` and
  `highSnrSuboptSopNormalized_strictAnti_M` (Remark 5: strict decrease in $M$),
  `highSnrSuboptClosedForm_linear_L` (`RIS.tex:1058` linear $L$ scaling; see `HighSnrSaturation`
  for Remark 7 path-loss-ratio monotonicity and `RelayComparison` for Section V-C Remark 8 `OS`
  quantitative $\exp(-M \beta_{\min} N)$ scaling), `highSnrSuboptBeta1`, `highSnrSuboptBeta2`,
  `highSnrSuboptBeta1_pos`, `highSnrSuboptBeta2_pos`, and
  `tendsto_highSnrSuboptClosedForm_atTop` (repaired Remark 6 with $0 < \beta_1, \beta_2$).
- **Section V-B Errata Counterexamples**: `suboptAsympCoeffA_ne_on_piAntidiag` and
  `paperFactoredHighSnrSuboptM1_ne_repaired` (Eq. (46) multi-index scoping discrepancy), plus
  `fig2Geometry_highSnrSuboptBeta1_lt_one` and `fig2Geometry_highSnrSuboptBeta2_lt_one` (Remark 6
  $\beta_1, \beta_2 > 1$ counterexamples on `fig2Geometry`).

## Source correspondence

- Eq. (46) `\eqref{eq_SS_asymp_final}` & Remarks 5–6:
  `Papers.«arxiv-2403.02963».highSnrSuboptClosedForm`,
  `Papers.«arxiv-2403.02963».highSnrSuboptClosedForm_eq_from_asymp`,
  `Papers.«arxiv-2403.02963».tendsto_highSnrSuboptClosedForm_atTop`.

## Formalization notes

- In Eq. (46) `\eqref{eq_SS_asymp_final}` (`RIS.tex:1027–1041`), $W_m$ scopes
  $\sum_{\boldsymbol{k} \in \mathcal{S}_m}$ internally while $\mathcal{A}$ and
  $\sum_{i=1}^3 k_i p_i$ inside the summand depend on $\boldsymbol{k}$
  (`suboptAsympCoeffA_ne_on_piAntidiag`, `paperFactoredHighSnrSuboptM1_ne_repaired`).
- In Remark 6 (`RIS.tex:1063–1064`), the decay rates $\beta_1, \beta_2$ are claimed to satisfy
  $\beta_1, \beta_2 > 1$, whereas on `fig2Geometry` ($R_{\text{th}} = 1$, $\rho = 2$) we have
  $0 < \beta_1, \beta_2 < 1$ (`fig2Geometry_highSnrSuboptBeta1_lt_one`,
  `fig2Geometry_highSnrSuboptBeta2_lt_one`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2403_02963

private lemma sixteen_sub_pi_sq_pos'' : 0 < 16 - Real.pi ^ 2 := by
  nlinarith [Real.pi_pos, Real.pi_lt_four]

private lemma tendsto_sqrt_nat_mul_exp_neg' {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ Real.sqrt N * Real.exp (-β * N)) atTop (𝓝 0) := by
  have h_real : Tendsto (fun x : ℝ ↦ Real.sqrt x * Real.exp (-β * x)) atTop (𝓝 0) := by
    have hexp_eq :
        (fun x : ℝ ↦ Real.sqrt x * Real.exp (-β * x)) =
          fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) * Real.exp (-β * x) := by
      funext x
      rw [Real.sqrt_eq_rpow]
    rw [hexp_eq]
    exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 : ℝ) / 2) β hβ
  exact h_real.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sum_zero_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Tendsto (fun n ↦ f i n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [← add_zero (0 : ℝ)]
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### 1. High-SNR SS Closed Form (Eq. (46)) and Remarks 5–6 -/

/-- Multi-index scaled variance coefficient $\mathcal{A}(\boldsymbol{k}) =
\frac{16 - \pi^2}{16 \sum_{i=1}^3 k_i p_i}$ in Eq. (46) (`\eqref{eq_SS_asymp_final}`). -/
def suboptAsympCoeffA (k : Fin 3 → ℕ) : ℝ :=
  ((16 - Real.pi ^ 2) / 16) / simplexWeightedRate k

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptAsympCoeffA`. -/
theorem suboptAsympCoeffA_def (k : Fin 3 → ℕ) :
    suboptAsympCoeffA k = ((16 - Real.pi ^ 2) / 16) / simplexWeightedRate k := rfl

/-- Closed-form high-SNR SS SOP expression in Eq. (46) (`\eqref{eq_SS_asymp_final}`), obtained
by substituting `highSnrIPlusTerm` and the 3-exponential $Q$-approximation `qApproxSum` into
`\eqref{eq_SS_asymp}` and cancelling $\eta$, $P$, and $N_0$. -/
def highSnrSuboptClosedForm (pathLossRatio ρ : ℝ) (M L N : ℕ) : ℝ :=
  (L : ℝ) *
    ((1 + ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
          simplexCoeff k * (suboptAsympCoeffA k * pathLossRatio) /
            (ρ + 2 * suboptAsympCoeffA k * pathLossRatio)) *
        Real.exp (-(N : ℝ) * Real.pi ^ 2 * pathLossRatio / (16 * ρ)) +
      ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m, ∑ i : Fin 3,
          (simplexCoeff k * suboptAsympCoeffA k * qApproxWeight i * pathLossRatio /
            (2 * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio))) *
          (Real.pi * Real.sqrt (2 * Real.pi * ρ * N * simplexWeightedRate k) /
            Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio))) *
          Real.exp (-(N : ℝ) * Real.pi ^ 2 * pathLossRatio *
            (1 / 2 + qApproxRate i * suboptAsympCoeffA k * pathLossRatio / ρ) /
            (8 * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio))))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSuboptClosedForm`. -/
theorem highSnrSuboptClosedForm_def (pathLossRatio ρ : ℝ) (M L N : ℕ) :
    highSnrSuboptClosedForm pathLossRatio ρ M L N =
      (L : ℝ) *
        ((1 + ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
              simplexCoeff k * (suboptAsympCoeffA k * pathLossRatio) /
                (ρ + 2 * suboptAsympCoeffA k * pathLossRatio)) *
            Real.exp (-(N : ℝ) * Real.pi ^ 2 * pathLossRatio / (16 * ρ)) +
          ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
            ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m, ∑ i : Fin 3,
              (simplexCoeff k * suboptAsympCoeffA k * qApproxWeight i * pathLossRatio /
                (2 * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio))) *
              (Real.pi * Real.sqrt (2 * Real.pi * ρ * N * simplexWeightedRate k) /
                Real.sqrt ((16 - Real.pi ^ 2) *
                  (ρ + 2 * suboptAsympCoeffA k * pathLossRatio))) *
              Real.exp (-(N : ℝ) * Real.pi ^ 2 * pathLossRatio *
                (1 / 2 + qApproxRate i * suboptAsympCoeffA k * pathLossRatio / ρ) /
                (8 * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio)))) := rfl

private lemma highSnrIPlusTerm_general_eq
    {P N0 eta zetaSU zetaSE ρ : ℝ}
    (hP : 0 < P) (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE)
    (hρ : 0 < ρ) {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) (Qfn : ℝ → ℝ) :
    let r := zetaSU / zetaSE
    let ak := suboptAsympCoeffA k
    let sk := simplexWeightedRate k
    let snrU := P * zetaSU / N0
    let snrE := P * zetaSE / N0
    let v := suboptSigmaK eta N k ^ 2
    let ups := suboptUpsilon eta snrU snrE ρ N 1 k
    let lam := risLambdaEL eta N 1 snrE
    let mu := risMuU eta N
    (snrU / (2 * ρ * lam * ups)) *
      (Real.exp (-mu ^ 2 * snrU / (ρ * lam)) +
        (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
          Real.exp (-mu ^ 2 * snrU / (2 * v * ρ * lam * ups)) *
          Qfn (Real.sqrt 2 * mu * snrU / (ρ * lam * Real.sqrt ups))) =
      (ak * r / (ρ + 2 * ak * r)) * Real.exp (-(N : ℝ) * Real.pi ^ 2 * r / (16 * ρ)) +
        ak * r / (ρ + 2 * ak * r) *
          (Real.pi * Real.sqrt (2 * Real.pi * ρ * N * sk) /
            Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * ak * r))) *
          Real.exp (-(N : ℝ) * Real.pi ^ 2 * r / (16 * (ρ + 2 * ak * r))) *
          Qfn (Real.pi * r * Real.sqrt (N * ak) /
            (2 * Real.sqrt ρ * Real.sqrt (ρ + 2 * ak * r))) := by
  dsimp only
  set r := zetaSU / zetaSE
  set ak := suboptAsympCoeffA k
  set sk := simplexWeightedRate k
  have hr : 0 < r := div_pos hSU hSE
  have hsk : 0 < sk := simplexWeightedRate_pos hm hk
  have ha0 : 0 < (16 - Real.pi ^ 2) / 16 := div_pos sixteen_sub_pi_sq_pos'' (by norm_num)
  have hak_def : ak = ((16 - Real.pi ^ 2) / 16) / sk := rfl
  have hak : 0 < ak := by
    rw [hak_def]
    exact div_pos ha0 hsk
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [suboptUpsilon_def, suboptSigmaK_def, risLambdaEL_def, risLambdaE_def,
    risMuU_def, risSigmaU_def]
  have hv_eq :
      (eta * Real.sqrt (N * (16 - Real.pi ^ 2) / 16) / Real.sqrt sk) ^ 2 =
        eta ^ 2 * (N : ℝ) * ak := by
    have h16 : 0 < 16 - Real.pi ^ 2 := sixteen_sub_pi_sq_pos''
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hsk.le, hak_def]
    ring
  have hlam_eq : eta ^ 2 * (N : ℝ) * (P * zetaSE / N0) / ((1 : ℕ) : ℝ) =
      eta ^ 2 * (N : ℝ) * (P * zetaSE / N0) := by
    simp
  have hups_eq :
      1 / (2 * (eta ^ 2 * (N : ℝ) * ak)) +
          (P * zetaSU / N0) / (ρ * (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0))) =
        (ρ + 2 * ak * r) / (2 * eta ^ 2 * (N : ℝ) * ρ * ak) := by
    dsimp only [r]
    field_simp
  rw [hv_eq, hlam_eq, hups_eq]
  have hpre :
      (P * zetaSU / N0) /
          (2 * ρ * (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0)) *
            ((ρ + 2 * ak * r) / (2 * eta ^ 2 * (N : ℝ) * ρ * ak))) =
        ak * r / (ρ + 2 * ak * r) := by
    dsimp only [r]
    field_simp
  have hexp1 :
      -(eta * (N : ℝ) * Real.pi / 4) ^ 2 * (P * zetaSU / N0) /
          (ρ * (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0))) =
        -(N : ℝ) * Real.pi ^ 2 * r / (16 * ρ) := by
    dsimp only [r]
    field_simp
    ring
  have hexp2 :
      -(eta * (N : ℝ) * Real.pi / 4) ^ 2 * (P * zetaSU / N0) /
          (2 * (eta ^ 2 * (N : ℝ) * ak) * ρ * (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0)) *
            ((ρ + 2 * ak * r) / (2 * eta ^ 2 * (N : ℝ) * ρ * ak))) =
        -(N : ℝ) * Real.pi ^ 2 * r / (16 * (ρ + 2 * ak * r)) := by
    dsimp only [r]
    have hden : ρ + 2 * ak * (zetaSU / zetaSE) ≠ 0 := by positivity
    field_simp
    ring
  have hsqrt_ups :
      Real.sqrt ((ρ + 2 * ak * r) / (2 * eta ^ 2 * (N : ℝ) * ρ * ak)) =
        Real.sqrt (ρ + 2 * ak * r) / (eta * Real.sqrt (2 * (N : ℝ) * ρ * ak)) := by
    rw [Real.sqrt_div (by positivity),
      show 2 * eta ^ 2 * (N : ℝ) * ρ * ak = eta ^ 2 * (2 * (N : ℝ) * ρ * ak) by ring,
      Real.sqrt_mul (sq_nonneg eta), Real.sqrt_sq heta.le]
  have hqarg :
      Real.sqrt 2 * (eta * (N : ℝ) * Real.pi / 4) * (P * zetaSU / N0) /
          (ρ * (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0)) *
            (Real.sqrt (ρ + 2 * ak * r) / (eta * Real.sqrt (2 * (N : ℝ) * ρ * ak)))) =
        Real.pi * r * Real.sqrt (N * ak) / (2 * Real.sqrt ρ * Real.sqrt (ρ + 2 * ak * r)) := by
    have hs_num :
        Real.sqrt (2 * (N : ℝ) * ρ * ak) =
          Real.sqrt 2 * Real.sqrt ρ * Real.sqrt (N * ak) := by
      rw [show 2 * (N : ℝ) * ρ * ak = 2 * ρ * (N * ak) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [hs_num]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
    have hsden : Real.sqrt (ρ + 2 * ak * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [r] at hsden ⊢
    field_simp
    rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hρ.le]
    ring
  have hmid :
      (eta * (N : ℝ) * Real.pi / 4) * Real.sqrt Real.pi /
          (eta ^ 2 * (N : ℝ) * ak *
            (Real.sqrt (ρ + 2 * ak * r) / (eta * Real.sqrt (2 * (N : ℝ) * ρ * ak)))) =
        Real.pi * Real.sqrt (2 * Real.pi * ρ * N * sk) /
          Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * ak * r)) := by
    have hs_ups :
        Real.sqrt (2 * (N : ℝ) * ρ * ak) =
          Real.sqrt (2 * ρ * (N : ℝ)) * Real.sqrt ak := by
      rw [show 2 * (N : ℝ) * ρ * ak = (2 * ρ * (N : ℝ)) * ak by ring,
        Real.sqrt_mul (by positivity)]
    have hs_ak : Real.sqrt ak = Real.sqrt (16 - Real.pi ^ 2) / (4 * Real.sqrt sk) := by
      rw [hak_def,
        show (16 - Real.pi ^ 2) / 16 / sk = (16 - Real.pi ^ 2) / (4 ^ 2 * sk) by ring,
        Real.sqrt_div sixteen_sub_pi_sq_pos''.le, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hs_16 :
        Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * ak * r)) =
          Real.sqrt (16 - Real.pi ^ 2) * Real.sqrt (ρ + 2 * ak * r) :=
      Real.sqrt_mul sixteen_sub_pi_sq_pos''.le _
    have hs_num :
        Real.sqrt (2 * Real.pi * ρ * (N : ℝ) * sk) =
          Real.sqrt (2 * ρ * (N : ℝ)) * Real.sqrt Real.pi * Real.sqrt sk := by
      rw [show 2 * Real.pi * ρ * (N : ℝ) * sk = (2 * ρ * (N : ℝ)) * Real.pi * sk by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hs1 : Real.sqrt (16 - Real.pi ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr sixteen_sub_pi_sq_pos'').ne'
    have hs2 : Real.sqrt (ρ + 2 * ak * r) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs3 : Real.sqrt sk ≠ 0 := (Real.sqrt_pos.mpr hsk).ne'
    have hs4 : Real.sqrt (2 * ρ * (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h_ak_eq : ak = (Real.sqrt (16 - Real.pi ^ 2) / (4 * Real.sqrt sk)) ^ 2 := by
      rw [← hs_ak, Real.sq_sqrt hak.le]
    have halg : ∀ sD : ℝ, sD ≠ 0 →
        (eta * (N : ℝ) * Real.pi / 4) * Real.sqrt Real.pi /
            (eta ^ 2 * (N : ℝ) * (Real.sqrt (16 - Real.pi ^ 2) / (4 * Real.sqrt sk)) ^ 2 *
              (sD / (eta * (Real.sqrt (2 * ρ * (N : ℝ)) *
                (Real.sqrt (16 - Real.pi ^ 2) / (4 * Real.sqrt sk)))))) =
          Real.pi * (Real.sqrt (2 * ρ * (N : ℝ)) * Real.sqrt Real.pi * Real.sqrt sk) /
            (Real.sqrt (16 - Real.pi ^ 2) * sD) := by
      intro sD hsD
      field_simp
    rw [hs_ups, hs_16, hs_num, hs_ak]
    nth_rw 1 [h_ak_eq]
    exact halg (Real.sqrt (ρ + 2 * ak * r)) hs2
  rw [hpre, hexp1, hexp2, hsqrt_ups, hqarg, hmid]
  ring

/-- **High-SNR SS Closed-Form Derivation (Eq. (45) `\eqref{eq_SS_asymp}` $\to$ Eq. (46)
`\eqref{eq_SS_asymp_final}`)**: evaluating `highSnrSuboptAsympApprox` at
$\bar{\Gamma}_{\text{U}} = P \zeta_{\text{SU}} / N_0$ and
$\bar{\Gamma}_{\text{E}} = P \zeta_{\text{SE}} / N_0$ yields `highSnrSuboptClosedForm` identically
across all positive parameters and $M, L, N \ge 1$. -/
theorem highSnrSuboptClosedForm_eq_from_asymp
    {P N0 eta zetaSU zetaSE ρ : ℝ}
    (hP : 0 < P) (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE)
    (hρ : 0 < ρ) {M L N : ℕ} (hN : 1 ≤ N) :
    highSnrSuboptAsympApprox eta (P * zetaSU / N0) (P * zetaSE / N0) ρ M N L =
      highSnrSuboptClosedForm (zetaSU / zetaSE) ρ M L N := by
  set r := zetaSU / zetaSE
  have hr : 0 < r := div_pos hSU hSE
  rw [highSnrSuboptAsympApprox_def, highSnrSuboptClosedForm_def]
  congr 1
  have hexp0 :
      Real.exp (-risMuU eta N ^ 2 * (P * zetaSU / N0) /
          (ρ * risLambdaEL eta N 1 (P * zetaSE / N0))) =
        Real.exp (-(N : ℝ) * Real.pi ^ 2 * r / (16 * ρ)) := by
    rw [risLambdaEL_def, risLambdaE_def, risMuU_def]
    dsimp only [r]
    congr 1
    field_simp
    ring
  rw [hexp0, add_mul, one_mul, Finset.sum_mul]
  have hsplit :
      (∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
          let v := suboptSigmaK eta N k ^ 2
          let ups := suboptUpsilon eta (P * zetaSU / N0) (P * zetaSE / N0) ρ N 1 k
          let lam := risLambdaEL eta N 1 (P * zetaSE / N0)
          let mu := risMuU eta N
          simplexCoeff k * (((P * zetaSU / N0) / (2 * ρ * lam * ups)) *
            (Real.exp (-mu ^ 2 * (P * zetaSU / N0) / (ρ * lam)) +
              (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
                Real.exp (-mu ^ 2 * (P * zetaSU / N0) / (2 * v * ρ * lam * ups)) *
                qApproxSum (Real.sqrt 2 * mu * (P * zetaSU / N0) /
                  (ρ * lam * Real.sqrt ups))))) =
      (∑ m ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ m * (M.choose m : ℝ) *
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
            simplexCoeff k * (suboptAsympCoeffA k * r) / (ρ + 2 * suboptAsympCoeffA k * r)) *
          Real.exp (-(N : ℝ) * Real.pi ^ 2 * r / (16 * ρ))) +
      (∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m, ∑ i : Fin 3,
          (simplexCoeff k * suboptAsympCoeffA k * qApproxWeight i * r /
            (2 * (ρ + 2 * suboptAsympCoeffA k * r))) *
          (Real.pi * Real.sqrt (2 * Real.pi * ρ * N * simplexWeightedRate k) /
            Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * suboptAsympCoeffA k * r))) *
          Real.exp (-(N : ℝ) * Real.pi ^ 2 * r *
            (1 / 2 + qApproxRate i * suboptAsympCoeffA k * r / ρ) /
            (8 * (ρ + 2 * suboptAsympCoeffA k * r)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hinner :
        (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
          let v := suboptSigmaK eta N k ^ 2
          let ups := suboptUpsilon eta (P * zetaSU / N0) (P * zetaSE / N0) ρ N 1 k
          let lam := risLambdaEL eta N 1 (P * zetaSE / N0)
          let mu := risMuU eta N
          simplexCoeff k * (((P * zetaSU / N0) / (2 * ρ * lam * ups)) *
            (Real.exp (-mu ^ 2 * (P * zetaSU / N0) / (ρ * lam)) +
              (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
                Real.exp (-mu ^ 2 * (P * zetaSU / N0) / (2 * v * ρ * lam * ups)) *
                qApproxSum (Real.sqrt 2 * mu * (P * zetaSU / N0) /
                  (ρ * lam * Real.sqrt ups))))) =
        (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
          simplexCoeff k * (suboptAsympCoeffA k * r) / (ρ + 2 * suboptAsympCoeffA k * r)) *
            Real.exp (-(N : ℝ) * Real.pi ^ 2 * r / (16 * ρ)) +
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m, ∑ i : Fin 3,
          (simplexCoeff k * suboptAsympCoeffA k * qApproxWeight i * r /
            (2 * (ρ + 2 * suboptAsympCoeffA k * r))) *
          (Real.pi * Real.sqrt (2 * Real.pi * ρ * N * simplexWeightedRate k) /
            Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * suboptAsympCoeffA k * r))) *
          Real.exp (-(N : ℝ) * Real.pi ^ 2 * r *
            (1 / 2 + qApproxRate i * suboptAsympCoeffA k * r / ρ) /
            (8 * (ρ + 2 * suboptAsympCoeffA k * r))) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hgen := highSnrIPlusTerm_general_eq hP hN0 heta hSU hSE hρ hN hm.1 hk qApproxSum
      dsimp only at hgen ⊢
      change _ = (suboptAsympCoeffA k * r / (ρ + 2 * suboptAsympCoeffA k * r)) *
          Real.exp (-(N : ℝ) * Real.pi ^ 2 * r / (16 * ρ)) + _ at hgen
      rw [hgen, mul_add, qApproxSum_def, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        set ak := suboptAsympCoeffA k
        set sk := simplexWeightedRate k
        have hsk : 0 < sk := simplexWeightedRate_pos hm.1 hk
        have ha0 : 0 < (16 - Real.pi ^ 2) / 16 := div_pos sixteen_sub_pi_sq_pos'' (by norm_num)
        have hak : 0 < ak := by
          dsimp only [ak]
          rw [suboptAsympCoeffA_def]
          exact div_pos ha0 hsk
        have hexp_comb :
            Real.exp (-(N : ℝ) * Real.pi ^ 2 * r / (16 * (ρ + 2 * ak * r))) *
                Real.exp (-qApproxRate i *
                  (Real.pi * r * Real.sqrt (N * ak) /
                    (2 * Real.sqrt ρ * Real.sqrt (ρ + 2 * ak * r))) ^ 2 / 2) =
              Real.exp (-(N : ℝ) * Real.pi ^ 2 * r *
                (1 / 2 + qApproxRate i * ak * r / ρ) / (8 * (ρ + 2 * ak * r))) := by
          rw [← Real.exp_add]
          congr 1
          rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt hρ.le, Real.sq_sqrt (by positivity)]
          have hden : ρ + 2 * ak * r ≠ 0 := by positivity
          field_simp
          ring
        have hden : ρ + 2 * ak * r ≠ 0 := by positivity
        set B := Real.pi * Real.sqrt (2 * Real.pi * ρ * N * sk) /
          Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * ak * r))
        set E1 := Real.exp (-(N : ℝ) * Real.pi ^ 2 * r / (16 * (ρ + 2 * ak * r)))
        set E2 := Real.exp (-qApproxRate i *
          (Real.pi * r * Real.sqrt (N * ak) /
            (2 * Real.sqrt ρ * Real.sqrt (ρ + 2 * ak * r))) ^ 2 / 2)
        have hreorg :
            simplexCoeff k * (ak * r / (ρ + 2 * ak * r) * B * E1 * (qApproxWeight i / 2 * E2)) =
              (simplexCoeff k * ak * qApproxWeight i * r / (2 * (ρ + 2 * ak * r))) * B *
                (E1 * E2) := by
          field_simp
        change simplexCoeff k *
            (ak * r / (ρ + 2 * ak * r) * B * E1 * (qApproxWeight i / 2 * E2)) = _
        rw [hreorg, hexp_comb]
    rw [hinner]
    ring
  rw [hsplit]
  ring

/-- First exponential decay rate $\beta_1 = \frac{\pi^2 (\zeta_{\text{SU}} / \zeta_{\text{SE}})}
{16 \rho}$ in **Remark 6** (`RIS.tex:1063`). -/
def highSnrSuboptBeta1 (pathLossRatio ρ : ℝ) : ℝ :=
  Real.pi ^ 2 * pathLossRatio / (16 * ρ)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSuboptBeta1`. -/
theorem highSnrSuboptBeta1_def (pathLossRatio ρ : ℝ) :
    highSnrSuboptBeta1 pathLossRatio ρ = Real.pi ^ 2 * pathLossRatio / (16 * ρ) := rfl

/-- Second exponential decay rate $\beta_2^{(\boldsymbol{k}, i)} =
\frac{\pi^2 (\zeta_{\text{SU}} / \zeta_{\text{SE}})
\left(\frac{1}{2} + p_i \mathcal{A}(\boldsymbol{k})
\frac{\zeta_{\text{SU}}}{\rho \zeta_{\text{SE}}}\right)}
{8 \left(\rho + 2 \mathcal{A}(\boldsymbol{k}) \frac{\zeta_{\text{SU}}}{\zeta_{\text{SE}}}\right)}$
in **Remark 6** (`RIS.tex:1063–1064`). -/
def highSnrSuboptBeta2 (pathLossRatio ρ : ℝ) (k : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  Real.pi ^ 2 * pathLossRatio *
    (1 / 2 + qApproxRate i * suboptAsympCoeffA k * pathLossRatio / ρ) /
    (8 * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSuboptBeta2`. -/
theorem highSnrSuboptBeta2_def (pathLossRatio ρ : ℝ) (k : Fin 3 → ℕ) (i : Fin 3) :
    highSnrSuboptBeta2 pathLossRatio ρ k i =
      Real.pi ^ 2 * pathLossRatio *
        (1 / 2 + qApproxRate i * suboptAsympCoeffA k * pathLossRatio / ρ) /
        (8 * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio)) := rfl

/-- **Repaired Remark 6 positivity**: $\beta_1 > 0$ for all $r > 0, \rho > 0$ (replacing the
source paper's overly strong $\beta_1 > 1$ inequality, which fails on `fig2Geometry`). -/
theorem highSnrSuboptBeta1_pos {pathLossRatio ρ : ℝ} (hr : 0 < pathLossRatio) (hρ : 0 < ρ) :
    0 < highSnrSuboptBeta1 pathLossRatio ρ := by
  rw [highSnrSuboptBeta1_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- **Repaired Remark 6 positivity**: $\beta_2^{(\boldsymbol{k}, i)} > 0$ for every multi-index
$k \in \mathcal{S}_m$ ($m \ge 1$) and $i \in \{1, 2, 3\}$ whenever $r > 0$ and $\rho > 0$ (replacing
the source paper's overly strong $\beta_2 > 1$ inequality). -/
theorem highSnrSuboptBeta2_pos {pathLossRatio ρ : ℝ} (hr : 0 < pathLossRatio) (hρ : 0 < ρ)
    {m : ℕ} (hm : 1 ≤ m) {k : Fin 3 → ℕ}
    (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) (i : Fin 3) :
    0 < highSnrSuboptBeta2 pathLossRatio ρ k i := by
  rw [highSnrSuboptBeta2_def, suboptAsympCoeffA_def]
  have ha0 : 0 < (16 - Real.pi ^ 2) / 16 := div_pos sixteen_sub_pi_sq_pos'' (by norm_num)
  have hsk : 0 < simplexWeightedRate k := simplexWeightedRate_pos hm hk
  have hp : 0 < qApproxRate i := qApproxRate_pos i
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma integrableOn_suboptCdf_mul_maxEvePdf {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hE : 0 < snrBarE) {M N L : ℕ} (hN : 1 ≤ N) :
    IntegrableOn
      (fun x : ℝ ↦ suboptUserSnrCdf eta snrBarU M N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x)
      (Set.Ioi 0) volume := by
  refine (integrableOn_Ioi_maxEvePdf heta hE hN L).mono'
    (((continuous_suboptUserSnrCdf eta snrBarU M N).measurable.comp
      (((measurable_const.mul measurable_id).add_const _).sub_const _)).mul
      (measurable_maxEvePdf eta N L snrBarE)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hcdf_nn := suboptUserSnrCdf_nonneg heta hN snrBarU (ρ * x + ρ - 1) (M := M)
  have hpdf_nn := maxEvePdf_nonneg heta hE hN L (Set.mem_Ioi.mp hx).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcdf_nn, abs_of_nonneg hpdf_nn]
  exact mul_le_of_le_one_left hpdf_nn (suboptUserSnrCdf_le_one heta hN snrBarU _ (M := M))

private lemma integral_Ioi_pos_of_continuousOn_pos' {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (h_le : ∀ u ∈ Set.Ioi (0 : ℝ), f u ≤ g u)
    (h_lt : ∀ u ∈ Set.Ioo (1 : ℝ) 2, f u < g u)
    (hcont : ContinuousOn (fun u ↦ g u - f u) (Set.Icc (1 : ℝ) 2)) :
    (∫ u in Set.Ioi (0 : ℝ), f u) < ∫ u in Set.Ioi (0 : ℝ), g u := by
  have hsub_icc : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆ Set.Icc (1 : ℝ) 2 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hsub : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
  have hdiff_int : IntegrableOn (fun u ↦ g u - f u) (Set.Ioi 0) volume := hg_int.sub hf_int
  have hdiff_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u - f u := fun u hu ↦ sub_nonneg.mpr (h_le u hu)
  have hmono_set :
      (∫ u in Set.Icc (5 / 4 : ℝ) (7 / 4), g u - f u) ≤
        ∫ u in Set.Ioi (0 : ℝ), g u - f u :=
    setIntegral_mono_set hdiff_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hdiff_nn) hsub.eventuallySubset
  have hmin_mem : ∃ u₀ ∈ Set.Icc (5 / 4 : ℝ) (7 / 4),
      ∀ u ∈ Set.Icc (5 / 4 : ℝ) (7 / 4), g u₀ - f u₀ ≤ g u - f u :=
    isCompact_Icc.exists_isMinOn ⟨(3 / 2 : ℝ), by norm_num⟩ (hcont.mono hsub_icc)
  obtain ⟨u₀, hu₀_icc, hu₀_min⟩ := hmin_mem
  have hu₀_pos : 0 < g u₀ - f u₀ :=
    sub_pos.mpr (h_lt u₀ ⟨by linarith [hu₀_icc.1], by linarith [hu₀_icc.2]⟩)
  set c0 := g u₀ - f u₀
  have hconst_le :
      (∫ _ in Set.Icc (5 / 4 : ℝ) (7 / 4), c0) ≤
        ∫ u in Set.Icc (5 / 4 : ℝ) (7 / 4), g u - f u :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hdiff_int.mono_set hsub)
      measurableSet_Icc fun u hu ↦ hu₀_min u hu
  have hconst_val : (∫ _ in Set.Icc (5 / 4 : ℝ) (7 / 4), c0) = (1 / 2 : ℝ) * c0 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hsub_int :
      (∫ u in Set.Ioi (0 : ℝ), g u - f u) =
        (∫ u in Set.Ioi (0 : ℝ), g u) - ∫ u in Set.Ioi (0 : ℝ), f u :=
    integral_sub hg_int hf_int
  linarith

/-- **Remark 5** (`RIS.tex:1053–1056`, exact integral): for any $1 \le M_1 < M_2$ and $N, L \ge 1$,
the exact SS SOP `suboptSopIntegral` strictly decreases as the number of users $M$ increases. -/
theorem suboptSopIntegral_strictAnti_M {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    {N L M₁ M₂ : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hlt : M₁ < M₂) :
    suboptSopIntegral eta snrBarU snrBarE ρ M₂ N L <
      suboptSopIntegral eta snrBarU snrBarE ρ M₁ N L := by
  rw [suboptSopIntegral_def, suboptSopIntegral_def]
  have hint1 := integrableOn_suboptCdf_mul_maxEvePdf heta hE (M := M₁) (L := L) (ρ := ρ)
    (snrBarU := snrBarU) hN
  have hint2 := integrableOn_suboptCdf_mul_maxEvePdf heta hE (M := M₂) (L := L) (ρ := ρ)
    (snrBarU := snrBarU) hN
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have hM₂ : M₂ = M₁ + (k + 1) := by omega
  subst hM₂
  refine integral_Ioi_pos_of_continuousOn_pos' hint2 hint1 (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
  · have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    rw [suboptUserSnrCdf_def, suboptUserSnrCdf_def, pow_add]
    have hcdf_nn := userSnrCdf_nonneg heta hN snrBarU (ρ * x + ρ - 1)
    have hcdf_le := userSnrCdf_le_one eta snrBarU N (ρ * x + ρ - 1)
    have hpdf_nn := maxEvePdf_nonneg heta hE hN L hx_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg hcdf_nn M₁) (pow_le_one₀ hcdf_nn hcdf_le)) hpdf_nn
  · have hx_pos : 0 < x := by linarith [(Set.mem_Ioo.mp hx).1]
    have harg_pos : 0 < ρ * x + ρ - 1 := by nlinarith
    have hcdf_pos : 0 < userSnrCdf eta snrBarU N (ρ * x + ρ - 1) := by
      rw [← div_mul_cancel₀ (ρ * x + ρ - 1) (sq_pos_of_pos heta).ne', mul_comm _ (eta ^ 2),
        userSnrCdf_scale heta hU N (div_nonneg harg_pos.le (sq_nonneg eta))]
      exact normUserSnrCdf_pos hN (div_pos (div_pos harg_pos (sq_pos_of_pos heta)) hU)
    have hcdf_lt : userSnrCdf eta snrBarU N (ρ * x + ρ - 1) < 1 := by
      rw [userSnrCdf_of_nonneg eta snrBarU N harg_pos.le]
      have hprod : 0 < risXi eta N *
          gaussianQ ((Real.sqrt ((ρ * x + ρ - 1) / snrBarU) - risMuU eta N) / risSigmaU eta N) :=
        mul_pos (risXi_pos eta N) (gaussianQ_pos _)
      linarith
    have hpdf_pos : 0 < maxEvePdf eta N L snrBarE x := maxEvePdf_pos heta hE hN hL hx_pos
    rw [suboptUserSnrCdf_def, suboptUserSnrCdf_def, pow_add]
    have hpow_lt : userSnrCdf eta snrBarU N (ρ * x + ρ - 1) ^ (k + 1) < 1 :=
      pow_lt_one₀ hcdf_pos.le hcdf_lt (Nat.succ_ne_zero k)
    have hpow_M1 : 0 < userSnrCdf eta snrBarU N (ρ * x + ρ - 1) ^ M₁ := pow_pos hcdf_pos M₁
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right hpow_M1 hpow_lt) hpdf_pos
  · have hlin : Continuous (fun x : ℝ ↦ ρ * x + ρ - 1) := by
      rw [show (fun x : ℝ ↦ ρ * x + ρ - 1) = fun x ↦ ρ * x + (ρ - 1) by funext x; ring]
      exact (continuous_const.mul continuous_id).add_const (ρ - 1)
    have hcont1 : Continuous (fun x : ℝ ↦ suboptUserSnrCdf eta snrBarU M₁ N (ρ * x + ρ - 1)) :=
      (continuous_suboptUserSnrCdf eta snrBarU M₁ N).comp hlin
    have hcont2 :
        Continuous (fun x : ℝ ↦ suboptUserSnrCdf eta snrBarU (M₁ + (k + 1)) N (ρ * x + ρ - 1)) :=
      (continuous_suboptUserSnrCdf eta snrBarU (M₁ + (k + 1)) N).comp hlin
    have hpdf := continuous_maxEvePdf eta N L snrBarE
    exact ((hcont1.mul hpdf).sub (hcont2.mul hpdf)).continuousOn

/-- **Remark 5** (`RIS.tex:1053–1056`, high-SNR saturation limit): for any $1 \le M_1 < M_2$ and
$N, L \ge 1$, `highSnrSuboptSopNormalized` strictly decreases as $M$ increases. -/
theorem highSnrSuboptSopNormalized_strictAnti_M {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {N L M₁ M₂ : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hlt : M₁ < M₂) :
    highSnrSuboptSopNormalized r ρ M₂ N L < highSnrSuboptSopNormalized r ρ M₁ N L := by
  rw [highSnrSuboptSopNormalized_def, highSnrSuboptSopNormalized_def]
  have hint1 := integrableOn_normCdfPow_mul_maxEvePdf (r := r) (ρ := ρ) (M := M₁) (L := L) hN
  have hint2 := integrableOn_normCdfPow_mul_maxEvePdf (r := r) (ρ := ρ) (M := M₂) (L := L) hN
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have hM₂ : M₂ = M₁ + (k + 1) := by omega
  subst hM₂
  refine integral_Ioi_pos_of_continuousOn_pos' hint2 hint1 (fun u hu ↦ ?_) (fun u hu ↦ ?_) ?_
  · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hcdf_nn := normUserSnrCdf_nonneg hN (ρ * u / r)
    have hcdf_le := normUserSnrCdf_le_one N (ρ * u / r)
    have hpdf_nn := maxEvePdf_nonneg zero_lt_one zero_lt_one hN L hu_pos.le
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg hcdf_nn M₁) (pow_le_one₀ hcdf_nn hcdf_le)) hpdf_nn
  · have hu_pos : 0 < u := by linarith [(Set.mem_Ioo.mp hu).1]
    have hcdf_pos : 0 < normUserSnrCdf N (ρ * u / r) :=
      normUserSnrCdf_pos hN (div_pos (mul_pos hρ hu_pos) hr)
    have hcdf_lt : normUserSnrCdf N (ρ * u / r) < 1 := normUserSnrCdf_lt_one N (ρ * u / r)
    have hpdf_pos : 0 < maxEvePdf 1 N L 1 u := maxEvePdf_pos zero_lt_one zero_lt_one hN hL hu_pos
    have hpow_lt : normUserSnrCdf N (ρ * u / r) ^ (k + 1) < 1 :=
      pow_lt_one₀ hcdf_pos.le hcdf_lt (Nat.succ_ne_zero k)
    have hpow_M1 : 0 < normUserSnrCdf N (ρ * u / r) ^ M₁ := pow_pos hcdf_pos M₁
    rw [pow_add]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right hpow_M1 hpow_lt) hpdf_pos
  · have hcont1 : Continuous (fun u : ℝ ↦ normUserSnrCdf N (ρ * u / r) ^ M₁) :=
      ((continuous_normUserSnrCdf N).comp
        ((continuous_const.mul continuous_id).div_const r)).pow M₁
    have hcont2 : Continuous (fun u : ℝ ↦ normUserSnrCdf N (ρ * u / r) ^ (M₁ + (k + 1))) :=
      ((continuous_normUserSnrCdf N).comp
        ((continuous_const.mul continuous_id).div_const r)).pow (M₁ + (k + 1))
    have hpdf := continuous_maxEvePdf 1 N L 1
    exact ((hcont1.mul hpdf).sub (hcont2.mul hpdf)).continuousOn

/-- **Section V-B Linear $L$ Scaling** (`RIS.tex:1058`): `highSnrSuboptClosedForm` scales linearly
with the number of eavesdroppers $L$ and is independent of $(\eta, \xi, P, N_0)$ (for **Remark 7**
path-loss-ratio monotonicity `RIS.tex:1069–1071`, see
`highSnrSuboptSopNormalized_strictAnti_pathLossRatio`). -/
theorem highSnrSuboptClosedForm_linear_L (pathLossRatio ρ : ℝ) (M k L N : ℕ) :
    highSnrSuboptClosedForm pathLossRatio ρ M (k * L) N =
      (k : ℝ) * highSnrSuboptClosedForm pathLossRatio ρ M L N := by
  rw [highSnrSuboptClosedForm_def, highSnrSuboptClosedForm_def, Nat.cast_mul, mul_assoc]

/-- **Repaired Remark 6** (`RIS.tex:1062–1065`): as the number of RIS elements $N \to \infty$,
every term in `highSnrSuboptClosedForm` decays exponentially as $\exp(-\beta_1 N)$ or
$\sqrt{N} \exp(-\beta_2 N)$ with strictly positive rates $0 < \beta_1, \beta_2$, so
`highSnrSuboptClosedForm r ρ M L N → 0`. -/
theorem tendsto_highSnrSuboptClosedForm_atTop {pathLossRatio ρ : ℝ}
    (hr : 0 < pathLossRatio) (hρ : 0 < ρ) (M L : ℕ) :
    Tendsto (fun N : ℕ ↦ highSnrSuboptClosedForm pathLossRatio ρ M L N) atTop (𝓝 0) := by
  have hfun :
      (fun N : ℕ ↦ highSnrSuboptClosedForm pathLossRatio ρ M L N) =
        fun N : ℕ ↦ (L : ℝ) *
          ((1 + ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
              ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
                simplexCoeff k * (suboptAsympCoeffA k * pathLossRatio) /
                  (ρ + 2 * suboptAsympCoeffA k * pathLossRatio)) *
              Real.exp (-highSnrSuboptBeta1 pathLossRatio ρ * N) +
            ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ m * (M.choose m : ℝ) *
              ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m, ∑ i : Fin 3,
                ((simplexCoeff k * suboptAsympCoeffA k * qApproxWeight i * pathLossRatio /
                  (2 * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio))) *
                (Real.pi * Real.sqrt (2 * Real.pi * ρ * simplexWeightedRate k) /
                  Real.sqrt ((16 - Real.pi ^ 2) *
                    (ρ + 2 * suboptAsympCoeffA k * pathLossRatio)))) *
                (Real.sqrt N * Real.exp (-highSnrSuboptBeta2 pathLossRatio ρ k i * N))) := by
    funext N
    rw [highSnrSuboptClosedForm_def]
    congr 1
    congr 1
    · congr 1
      rw [highSnrSuboptBeta1_def]
      congr 1
      ring
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hsk_nn : 0 ≤ simplexWeightedRate k := by
        rw [simplexWeightedRate_def]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (qApproxRate_pos j).le
      have hsqrt :
          Real.sqrt (2 * Real.pi * ρ * (N : ℝ) * simplexWeightedRate k) =
            Real.sqrt (2 * Real.pi * ρ * simplexWeightedRate k) * Real.sqrt N := by
        rw [show 2 * Real.pi * ρ * (N : ℝ) * simplexWeightedRate k =
            (2 * Real.pi * ρ * simplexWeightedRate k) * (N : ℝ) by ring,
          Real.sqrt_mul (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hρ.le)
            hsk_nn)]
      have hexp :
          -(N : ℝ) * Real.pi ^ 2 * pathLossRatio *
              (1 / 2 + qApproxRate i * suboptAsympCoeffA k * pathLossRatio / ρ) /
              (8 * (ρ + 2 * suboptAsympCoeffA k * pathLossRatio)) =
            -highSnrSuboptBeta2 pathLossRatio ρ k i * N := by
        rw [highSnrSuboptBeta2_def]
        ring
      rw [hsqrt, hexp]
      ring
  rw [hfun, ← mul_zero (L : ℝ)]
  refine tendsto_const_nhds.mul ?_
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add ?_ ?_
  · have hβ1 := highSnrSuboptBeta1_pos hr hρ
    have hexp_lim :
        Tendsto (fun N : ℕ ↦ Real.exp (-highSnrSuboptBeta1 pathLossRatio ρ * N)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun N : ℕ ↦ -(highSnrSuboptBeta1 pathLossRatio ρ * (N : ℝ)))
          atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hβ1)
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hneg
    simpa only [mul_zero] using hexp_lim.const_mul _
  · refine tendsto_sum_zero_nat (Finset.Icc 1 M) _ fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [← mul_zero ((-1 : ℝ) ^ m * (M.choose m : ℝ))]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_sum_zero_nat (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) _
      fun k hk ↦ ?_
    refine tendsto_sum_zero_nat Finset.univ _ fun i _ ↦ ?_
    simpa only [mul_zero] using
      (tendsto_sqrt_nat_mul_exp_neg' (highSnrSuboptBeta2_pos hr hρ hm.1 hk i)).const_mul _

/-! ### 2. Counterexamples for Section V-B Eq. (46) and Remark 6 Source Discrepancies -/

/-- **Erratum counterexample (Eq. (46) `\eqref{eq_SS_asymp_final}`, `RIS.tex:1027–1041`, part 1)**:
the coefficient $\mathcal{A}(\boldsymbol{k}) = \frac{16 - \pi^2}{16 \sum_{i=1}^3 k_i p_i}$ is not
constant across $\mathcal{S}_1 = \mathrm{Finset.piAntidiag}\;\mathrm{Finset.univ}\;1$ (`![1, 0, 0]`
vs. `![0, 1, 0]`), so $\sum_{\boldsymbol{k} \in \mathcal{S}_m}$ cannot be factored into $W_m$
outside $\mathcal{A}(\boldsymbol{k})$. -/
theorem suboptAsympCoeffA_ne_on_piAntidiag :
    (![1, 0, 0] : Fin 3 → ℕ) ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1 ∧
      (![0, 1, 0] : Fin 3 → ℕ) ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1 ∧
      suboptAsympCoeffA ![1, 0, 0] ≠ suboptAsympCoeffA ![0, 1, 0] := by
  refine ⟨by decide, by decide, ?_⟩
  rw [suboptAsympCoeffA_def, suboptAsympCoeffA_def, simplexWeightedRate_def,
    simplexWeightedRate_def, Fin.sum_univ_three, Fin.sum_univ_three]
  have hv1 : ((![1, 0, 0] : Fin 3 → ℕ) 0 : ℝ) * qApproxRate 0 +
      ((![1, 0, 0] : Fin 3 → ℕ) 1 : ℝ) * qApproxRate 1 +
      ((![1, 0, 0] : Fin 3 → ℕ) 2 : ℝ) * qApproxRate 2 = 1 := by
    norm_num [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
  have hv2 : ((![0, 1, 0] : Fin 3 → ℕ) 0 : ℝ) * qApproxRate 0 +
      ((![0, 1, 0] : Fin 3 → ℕ) 1 : ℝ) * qApproxRate 1 +
      ((![0, 1, 0] : Fin 3 → ℕ) 2 : ℝ) * qApproxRate 2 = 4 := by
    norm_num [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
  rw [hv1, hv2]
  intro h
  have h16 : (16 - Real.pi ^ 2) / 16 > 0 := div_pos sixteen_sub_pi_sq_pos'' (by norm_num)
  linarith

/-- Literal un-repaired $M = 1$ expression of Eq. (46) (`\eqref{eq_SS_asymp_final}`,
`RIS.tex:1027–1041`) when the multi-index sum inside $W_1 = -\sum_{\boldsymbol{k} \in \mathcal{S}_1}
\mathrm{simplexCoeff}\;\boldsymbol{k}$ is factored outside the summand evaluated at a fixed
representative $\boldsymbol{k}_0 \in \mathcal{S}_1$. -/
def paperFactoredHighSnrSuboptM1 (pathLossRatio ρ : ℝ) (L N : ℕ) (k0 : Fin 3 → ℕ) : ℝ :=
  let W1 := -(∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1, simplexCoeff k)
  (L : ℝ) *
    ((1 + W1 * (suboptAsympCoeffA k0 * pathLossRatio) /
          (ρ + 2 * suboptAsympCoeffA k0 * pathLossRatio)) *
        Real.exp (-(N : ℝ) * Real.pi ^ 2 * pathLossRatio / (16 * ρ)) +
      ∑ i : Fin 3,
        (W1 * suboptAsympCoeffA k0 * qApproxWeight i * pathLossRatio /
          (2 * (ρ + 2 * suboptAsympCoeffA k0 * pathLossRatio))) *
        (Real.pi * Real.sqrt (2 * Real.pi * ρ * N * simplexWeightedRate k0) /
          Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * suboptAsympCoeffA k0 * pathLossRatio))) *
        Real.exp (-(N : ℝ) * Real.pi ^ 2 * pathLossRatio *
          (1 / 2 + qApproxRate i * suboptAsympCoeffA k0 * pathLossRatio / ρ) /
          (8 * (ρ + 2 * suboptAsympCoeffA k0 * pathLossRatio))))

/-- Definitional expansion of `paperFactoredHighSnrSuboptM1`. -/
theorem paperFactoredHighSnrSuboptM1_def (pathLossRatio ρ : ℝ) (L N : ℕ) (k0 : Fin 3 → ℕ) :
    paperFactoredHighSnrSuboptM1 pathLossRatio ρ L N k0 =
      let W1 := -(∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1, simplexCoeff k)
      (L : ℝ) *
        ((1 + W1 * (suboptAsympCoeffA k0 * pathLossRatio) /
              (ρ + 2 * suboptAsympCoeffA k0 * pathLossRatio)) *
            Real.exp (-(N : ℝ) * Real.pi ^ 2 * pathLossRatio / (16 * ρ)) +
          ∑ i : Fin 3,
            (W1 * suboptAsympCoeffA k0 * qApproxWeight i * pathLossRatio /
              (2 * (ρ + 2 * suboptAsympCoeffA k0 * pathLossRatio))) *
            (Real.pi * Real.sqrt (2 * Real.pi * ρ * N * simplexWeightedRate k0) /
              Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * suboptAsympCoeffA k0 * pathLossRatio))) *
            Real.exp (-(N : ℝ) * Real.pi ^ 2 * pathLossRatio *
              (1 / 2 + qApproxRate i * suboptAsympCoeffA k0 * pathLossRatio / ρ) /
              (8 * (ρ + 2 * suboptAsympCoeffA k0 * pathLossRatio)))) := rfl

private lemma exp_sub_le_of_nonpos_ge {x y : ℝ} (hxy : x ≤ y) (hy0 : y ≤ 0) :
    Real.exp y - Real.exp x ≤ y - x := by
  have hx1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (hxy.trans hy0)
  have h1 := Real.add_one_le_exp (x - y)
  have hmul : (x - y + 1) * Real.exp y ≤ Real.exp (x - y) * Real.exp y :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
  rw [← Real.exp_add, sub_add_cancel] at hmul
  have hyx_nn : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h2 : (y - x) * Real.exp y ≤ y - x :=
    mul_le_of_le_one_right hyx_nn (Real.exp_le_one_iff.mpr hy0)
  nlinarith

private noncomputable def m1SummandTerm (r : ℝ) (k : Fin 3 → ℕ) : ℝ :=
  ((suboptAsympCoeffA k * r) / (2 + 2 * suboptAsympCoeffA k * r)) *
    Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r / (16 * 2)) +
  ∑ i : Fin 3,
    (suboptAsympCoeffA k * qApproxWeight i * r / (2 * (2 + 2 * suboptAsympCoeffA k * r))) *
    (Real.pi * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate k) /
      Real.sqrt ((16 - Real.pi ^ 2) * (2 + 2 * suboptAsympCoeffA k * r))) *
    Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r *
      (1 / 2 + qApproxRate i * suboptAsympCoeffA k * r / 2) /
      (8 * (2 + 2 * suboptAsympCoeffA k * r)))

private lemma paperFactoredHighSnrSuboptM1_eq_sum_m1SummandTerm (r : ℝ) (k0 : Fin 3 → ℕ) :
    paperFactoredHighSnrSuboptM1 r 2 1 1 k0 =
      Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r / (16 * 2)) -
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
          simplexCoeff k * m1SummandTerm r k0 := by
  rw [paperFactoredHighSnrSuboptM1_def]
  dsimp only [m1SummandTerm]
  simp only [Nat.cast_one]
  set S := ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1, simplexCoeff k
  set E0 := Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r / (16 * 2))
  set B : Fin 3 → ℝ := fun i ↦
    (Real.pi * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate k0) /
      Real.sqrt ((16 - Real.pi ^ 2) * (2 + 2 * suboptAsympCoeffA k0 * r))) *
    Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r *
      (1 / 2 + qApproxRate i * suboptAsympCoeffA k0 * r / 2) /
      (8 * (2 + 2 * suboptAsympCoeffA k0 * r)))
  have hsum_const :
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
        simplexCoeff k *
          ((suboptAsympCoeffA k0 * r / (2 + 2 * suboptAsympCoeffA k0 * r)) * E0 +
            ∑ i : Fin 3,
              (suboptAsympCoeffA k0 * qApproxWeight i * r /
                (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i)) =
      S * ((suboptAsympCoeffA k0 * r / (2 + 2 * suboptAsympCoeffA k0 * r)) * E0 +
        ∑ i : Fin 3,
          (suboptAsympCoeffA k0 * qApproxWeight i * r /
            (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i) :=
    (Finset.sum_mul _ _ _).symm
  have hlhs :
      (1 : ℝ) *
        ((1 + (-S) * (suboptAsympCoeffA k0 * r) / (2 + 2 * suboptAsympCoeffA k0 * r)) * E0 +
          ∑ i : Fin 3,
            ((-S) * suboptAsympCoeffA k0 * qApproxWeight i * r /
              (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i) =
      E0 - S * ((suboptAsympCoeffA k0 * r / (2 + 2 * suboptAsympCoeffA k0 * r)) * E0 +
        ∑ i : Fin 3,
          (suboptAsympCoeffA k0 * qApproxWeight i * r /
            (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i) := by
    have hsum_i :
        (∑ i : Fin 3,
          ((-S) * suboptAsympCoeffA k0 * qApproxWeight i * r /
            (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i) =
        -(∑ i : Fin 3,
          S * ((suboptAsympCoeffA k0 * qApproxWeight i * r /
            (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i)) := by
      have hterm : ∀ i : Fin 3,
          ((-S) * suboptAsympCoeffA k0 * qApproxWeight i * r /
            (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i =
          -(S * ((suboptAsympCoeffA k0 * qApproxWeight i * r /
            (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i)) := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_neg_distrib]
    rw [hsum_i, one_mul, mul_add (a := S), Finset.mul_sum (a := S)]
    ring
  have hgoal :
      (1 : ℝ) *
        ((1 + (-S) * (suboptAsympCoeffA k0 * r) / (2 + 2 * suboptAsympCoeffA k0 * r)) * E0 +
          ∑ i : Fin 3,
            ((-S) * suboptAsympCoeffA k0 * qApproxWeight i * r /
              (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i) =
      E0 - ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
        simplexCoeff k *
          ((suboptAsympCoeffA k0 * r / (2 + 2 * suboptAsympCoeffA k0 * r)) * E0 +
            ∑ i : Fin 3,
              (suboptAsympCoeffA k0 * qApproxWeight i * r /
                (2 * (2 + 2 * suboptAsympCoeffA k0 * r))) * B i) := by
    rw [hsum_const, hlhs]
  simpa only [E0, B, S, mul_assoc] using hgoal

private lemma highSnrSuboptClosedForm_m1_eq_sum_m1SummandTerm (r : ℝ) :
    highSnrSuboptClosedForm r 2 1 1 1 =
      Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r / (16 * 2)) -
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
          simplexCoeff k * m1SummandTerm r k := by
  rw [highSnrSuboptClosedForm_def, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
  dsimp only [m1SummandTerm]
  rw [Nat.cast_one, one_mul, pow_one, Nat.choose_self, Nat.cast_one]
  have h1 :
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
        simplexCoeff k *
          ((suboptAsympCoeffA k * r / (2 + 2 * suboptAsympCoeffA k * r)) *
              Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r / (16 * 2)) +
            ∑ i : Fin 3,
              (suboptAsympCoeffA k * qApproxWeight i * r /
                  (2 * (2 + 2 * suboptAsympCoeffA k * r))) *
                (Real.pi * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate k) /
                  Real.sqrt ((16 - Real.pi ^ 2) * (2 + 2 * suboptAsympCoeffA k * r))) *
                Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r *
                  (1 / 2 + qApproxRate i * suboptAsympCoeffA k * r / 2) /
                  (8 * (2 + 2 * suboptAsympCoeffA k * r))))) =
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
        simplexCoeff k * (suboptAsympCoeffA k * r) / (2 + 2 * suboptAsympCoeffA k * r)) *
          Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r / (16 * 2)) +
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1, ∑ i : Fin 3,
        (simplexCoeff k * suboptAsympCoeffA k * qApproxWeight i * r /
          (2 * (2 + 2 * suboptAsympCoeffA k * r))) *
        (Real.pi * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate k) /
          Real.sqrt ((16 - Real.pi ^ 2) * (2 + 2 * suboptAsympCoeffA k * r))) *
        Real.exp (-(1 : ℝ) * Real.pi ^ 2 * r *
          (1 / 2 + qApproxRate i * suboptAsympCoeffA k * r / 2) /
          (8 * (2 + 2 * suboptAsympCoeffA k * r))) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  ring

private lemma m1Summand_prefactor_eq {r : ℝ} (hr : 0 < r) (i : Fin 3) {kk : Fin 3 → ℕ}
    (hskk : 0 < simplexWeightedRate kk) (hakk : 0 < suboptAsympCoeffA kk) :
    (suboptAsympCoeffA kk * qApproxWeight i * r /
        (2 * (2 + 2 * suboptAsympCoeffA kk * r))) *
      (Real.pi * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate kk) /
        Real.sqrt ((16 - Real.pi ^ 2) * (2 + 2 * suboptAsympCoeffA kk * r))) =
    (qApproxWeight i * r * Real.pi * Real.sqrt Real.pi / 4) *
      (Real.sqrt (suboptAsympCoeffA kk) /
        ((2 + 2 * suboptAsympCoeffA kk * r) *
          Real.sqrt (2 + 2 * suboptAsympCoeffA kk * r))) := by
  have hakk_def :
      suboptAsympCoeffA kk * simplexWeightedRate kk = (16 - Real.pi ^ 2) / 16 := by
    rw [suboptAsympCoeffA_def, div_mul_cancel₀ _ hskk.ne']
  have hsqrt_sk :
      suboptAsympCoeffA kk * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate kk) =
        Real.sqrt (suboptAsympCoeffA kk) * Real.sqrt Real.pi *
          Real.sqrt (16 - Real.pi ^ 2) / 2 := by
    have h1 : suboptAsympCoeffA kk = Real.sqrt (suboptAsympCoeffA kk) ^ 2 :=
      (Real.sq_sqrt hakk.le).symm
    have h2 :
        Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate kk) =
          2 * Real.sqrt Real.pi * Real.sqrt (simplexWeightedRate kk) := by
      rw [show 2 * Real.pi * 2 * 1 * simplexWeightedRate kk =
          4 * Real.pi * simplexWeightedRate kk by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h3 :
        Real.sqrt (suboptAsympCoeffA kk) * Real.sqrt (simplexWeightedRate kk) =
          Real.sqrt (16 - Real.pi ^ 2) / 4 := by
      rw [← Real.sqrt_mul hakk.le, hakk_def, Real.sqrt_div sixteen_sub_pi_sq_pos''.le,
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc suboptAsympCoeffA kk * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate kk)
        = Real.sqrt (suboptAsympCoeffA kk) *
            (Real.sqrt (suboptAsympCoeffA kk) * Real.sqrt (simplexWeightedRate kk)) *
            (2 * Real.sqrt Real.pi) := by
          nth_rw 1 [h1]; rw [h2]; ring
      _ = Real.sqrt (suboptAsympCoeffA kk) * Real.sqrt Real.pi *
            Real.sqrt (16 - Real.pi ^ 2) / 2 := by
          rw [h3]; ring
  have hsqrt_den :
      Real.sqrt ((16 - Real.pi ^ 2) * (2 + 2 * suboptAsympCoeffA kk * r)) =
        Real.sqrt (16 - Real.pi ^ 2) * Real.sqrt (2 + 2 * suboptAsympCoeffA kk * r) :=
    Real.sqrt_mul sixteen_sub_pi_sq_pos''.le _
  have hs16_ne : Real.sqrt (16 - Real.pi ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr sixteen_sub_pi_sq_pos'').ne'
  have hd_ne : 2 + 2 * suboptAsympCoeffA kk * r ≠ 0 := by positivity
  have hsd_ne : Real.sqrt (2 + 2 * suboptAsympCoeffA kk * r) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hsqrt_den]
  generalize hsN : Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate kk) = sN at hsqrt_sk ⊢
  generalize hs16 : Real.sqrt (16 - Real.pi ^ 2) = s16 at hsqrt_sk hs16_ne ⊢
  generalize hsD : Real.sqrt (2 + 2 * suboptAsympCoeffA kk * r) = sD at hsd_ne ⊢
  generalize hsA : Real.sqrt (suboptAsympCoeffA kk) = sA at hsqrt_sk ⊢
  generalize hsP : Real.sqrt Real.pi = sP at hsqrt_sk ⊢
  have hstep :
      (suboptAsympCoeffA kk * qApproxWeight i * r /
          (2 * (2 + 2 * suboptAsympCoeffA kk * r))) *
        (Real.pi * sN / (s16 * sD)) =
      (qApproxWeight i * r * Real.pi * (suboptAsympCoeffA kk * sN)) /
        (2 * (2 + 2 * suboptAsympCoeffA kk * r) * (s16 * sD)) := by
    field_simp
  rw [hstep, hsqrt_sk]
  field_simp
  ring

private lemma m1_g_diff_lower {ak a0 : ℝ} (hak_pos : 0 < ak) (hak_lt : ak < a0)
    (ha0_lt : a0 < 7 / 16) :
    let r : ℝ := 1 / 10
    let g := fun a : ℝ ↦ Real.sqrt a / ((2 + 2 * a * r) * Real.sqrt (2 + 2 * a * r))
    (1 / 4 : ℝ) * g ak * (a0 - ak) ≤ g a0 - g ak := by
  intro r g
  have ha0_pos : 0 < a0 := lt_trans hak_pos hak_lt
  have hr_pos : 0 < r := by norm_num [r]
  have hr_val : r = 1 / 10 := rfl
  dsimp only [g]
  set d0 := (2 + 2 * a0 * r) * Real.sqrt (2 + 2 * a0 * r)
  set dk := (2 + 2 * ak * r) * Real.sqrt (2 + 2 * ak * r)
  have hd0_pos : 0 < d0 := by positivity
  have hdk_pos : 0 < dk := by positivity
  have hsa0_pos : 0 < Real.sqrt a0 := Real.sqrt_pos.mpr ha0_pos
  have hsak_pos : 0 < Real.sqrt ak := Real.sqrt_pos.mpr hak_pos
  have hd_diff_le : d0 - dk ≤ (13 / 10 : ℝ) * (a0 - ak) := by
    have hd_sq :
        d0 ^ 2 - dk ^ 2 =
          (2 * r * (a0 - ak)) *
            ((2 + 2 * a0 * r) ^ 2 + (2 + 2 * a0 * r) * (2 + 2 * ak * r) +
              (2 + 2 * ak * r) ^ 2) := by
      dsimp only [d0, dk]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hck : (2 : ℝ) ≤ dk := by
      dsimp only [dk]
      have hs_ge : (1 : ℝ) ≤ Real.sqrt (2 + 2 * ak * r) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [mul_pos hak_pos hr_pos])
      nlinarith [mul_pos hak_pos hr_pos]
    have hc0 : (2 : ℝ) ≤ d0 := by
      dsimp only [d0]
      have hs_ge : (1 : ℝ) ≤ Real.sqrt (2 + 2 * a0 * r) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [mul_pos ha0_pos hr_pos])
      nlinarith [mul_pos ha0_pos hr_pos]
    have h21 : 2 + 2 * a0 * r ≤ 21 / 10 := by rw [hr_val]; linarith
    have h21k : 2 + 2 * ak * r ≤ 21 / 10 := by rw [hr_val]; linarith
    have hquad :
        (2 + 2 * a0 * r) ^ 2 + (2 + 2 * a0 * r) * (2 + 2 * ak * r) +
            (2 + 2 * ak * r) ^ 2 ≤
          3 * (21 / 10) ^ 2 := by nlinarith
    have hd2_le : d0 ^ 2 - dk ^ 2 ≤ (2 * (1 / 10) * (3 * (21 / 10) ^ 2)) * (a0 - ak) := by
      rw [hd_sq, hr_val]
      nlinarith
    have hd_ge : dk ≤ d0 := by
      dsimp only [d0, dk]
      have hlin : 2 + 2 * ak * r ≤ 2 + 2 * a0 * r := by rw [hr_val]; linarith
      exact mul_le_mul hlin (Real.sqrt_le_sqrt hlin) (by positivity) (by positivity)
    have hfac : (d0 - dk) * 4 ≤ (d0 - dk) * (d0 + dk) := by nlinarith
    have hprod : (d0 - dk) * (d0 + dk) = d0 ^ 2 - dk ^ 2 := by ring
    linarith
  have hsqrt_diff :
      (a0 - ak) / (2 * Real.sqrt a0) ≤ Real.sqrt a0 - Real.sqrt ak := by
    rw [div_le_iff₀ (by positivity)]
    have hsum_le : Real.sqrt a0 + Real.sqrt ak ≤ 2 * Real.sqrt a0 := by
      linarith [Real.sqrt_le_sqrt hak_lt.le]
    have hsq :
        (Real.sqrt a0 - Real.sqrt ak) * (Real.sqrt a0 + Real.sqrt ak) = a0 - ak := by
      calc (Real.sqrt a0 - Real.sqrt ak) * (Real.sqrt a0 + Real.sqrt ak)
          = Real.sqrt a0 ^ 2 - Real.sqrt ak ^ 2 := by ring
        _ = a0 - ak := by rw [Real.sq_sqrt ha0_pos.le, Real.sq_sqrt hak_pos.le]
    have hdiff_nn : 0 ≤ Real.sqrt a0 - Real.sqrt ak :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt hak_lt.le)
    nlinarith
  have hdk_ge : (2 : ℝ) ≤ dk := by
    dsimp only [dk]
    have hs_ge : (1 : ℝ) ≤ Real.sqrt (2 + 2 * ak * r) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [mul_pos hak_pos hr_pos])
    nlinarith [mul_pos hak_pos hr_pos]
  have hcross :
      (1 / 4 : ℝ) * Real.sqrt ak * d0 * (a0 - ak) ≤
        Real.sqrt a0 * dk - Real.sqrt ak * d0 := by
    have hrew :
        Real.sqrt a0 * dk - Real.sqrt ak * d0 =
          dk * (Real.sqrt a0 - Real.sqrt ak) - Real.sqrt ak * (d0 - dk) := by ring
    rw [hrew]
    have htermA : dk * ((a0 - ak) / (2 * Real.sqrt a0)) ≤
        dk * (Real.sqrt a0 - Real.sqrt ak) :=
      mul_le_mul_of_nonneg_left hsqrt_diff hdk_pos.le
    have htermB : Real.sqrt ak * (d0 - dk) ≤ Real.sqrt ak * ((13 / 10 : ℝ) * (a0 - ak)) :=
      mul_le_mul_of_nonneg_left hd_diff_le hsak_pos.le
    suffices hmid :
        (1 / 4 : ℝ) * Real.sqrt ak * d0 + Real.sqrt ak * (13 / 10 : ℝ) ≤
          dk / (2 * Real.sqrt a0) by
      have h1 :
          ((1 / 4 : ℝ) * Real.sqrt ak * d0 + Real.sqrt ak * (13 / 10 : ℝ)) * (a0 - ak) ≤
            (dk / (2 * Real.sqrt a0)) * (a0 - ak) :=
        mul_le_mul_of_nonneg_right hmid (by linarith)
      have h2 : (dk / (2 * Real.sqrt a0)) * (a0 - ak) =
          dk * ((a0 - ak) / (2 * Real.sqrt a0)) := by ring
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hd0_le : d0 ≤ (21 / 10) * (3 / 2) := by
      dsimp only [d0]
      have h21 : 2 + 2 * a0 * r ≤ 21 / 10 := by rw [hr_val]; linarith
      have hs32 : Real.sqrt (2 + 2 * a0 * r) ≤ 3 / 2 := by
        have h94 : (3 / 2 : ℝ) = Real.sqrt (9 / 4) := by
          rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h94]
        exact Real.sqrt_le_sqrt (by linarith)
      exact mul_le_mul h21 hs32 (by positivity) (by norm_num)
    have hsak_le : Real.sqrt ak ≤ Real.sqrt a0 := Real.sqrt_le_sqrt hak_lt.le
    have hprod_le :
        ((1 / 4 : ℝ) * Real.sqrt ak * d0 + Real.sqrt ak * (13 / 10 : ℝ)) *
            (2 * Real.sqrt a0) ≤
          ((1 / 4 : ℝ) * ((21 / 10) * (3 / 2)) + 13 / 10) * (2 * a0) := by
      have hsq_a0 : Real.sqrt a0 * Real.sqrt a0 = a0 := Real.mul_self_sqrt ha0_pos.le
      have hprod_sqrt : Real.sqrt ak * Real.sqrt a0 ≤ a0 := by nlinarith
      calc ((1 / 4 : ℝ) * Real.sqrt ak * d0 + Real.sqrt ak * (13 / 10 : ℝ)) *
              (2 * Real.sqrt a0)
          = 2 * ((1 / 4 : ℝ) * d0 + 13 / 10) * (Real.sqrt ak * Real.sqrt a0) := by ring
        _ ≤ 2 * ((1 / 4 : ℝ) * ((21 / 10) * (3 / 2)) + 13 / 10) * a0 := by
          exact mul_le_mul (by linarith) hprod_sqrt (by positivity) (by norm_num)
        _ = ((1 / 4 : ℝ) * ((21 / 10) * (3 / 2)) + 13 / 10) * (2 * a0) := by ring
    linarith
  have hd_pos : 0 < d0 * dk := mul_pos hd0_pos hdk_pos
  have hdiv := div_le_div_of_nonneg_right hcross hd_pos.le
  have hdiv_eq :
      Real.sqrt a0 / d0 - Real.sqrt ak / dk =
        (Real.sqrt a0 * dk - Real.sqrt ak * d0) / (d0 * dk) := by
    rw [div_sub_div _ _ hd0_pos.ne' hdk_pos.ne', mul_comm d0 (Real.sqrt ak)]
  have hlhs_eq :
      (1 / 4 : ℝ) * (Real.sqrt ak / dk) * (a0 - ak) =
        ((1 / 4 : ℝ) * Real.sqrt ak * d0 * (a0 - ak)) / (d0 * dk) := by
    have hd0_ne : d0 ≠ 0 := hd0_pos.ne'
    have hdk_ne : dk ≠ 0 := hdk_pos.ne'
    field_simp [hd0_ne, hdk_ne]
  rw [hdiv_eq, hlhs_eq]
  exact hdiv

private lemma m1_gh_mono (i : Fin 3) {ak a0 : ℝ} (hak_pos : 0 < ak) (hak_lt : ak < a0)
    (ha0_lt : a0 < 7 / 16) :
    let r : ℝ := 1 / 10
    let g := fun a : ℝ ↦ Real.sqrt a / ((2 + 2 * a * r) * Real.sqrt (2 + 2 * a * r))
    let h := fun a : ℝ ↦
      -(1 : ℝ) * Real.pi ^ 2 * r * (1 / 2 + qApproxRate i * a * r / 2) / (8 * (2 + 2 * a * r))
    g ak * Real.exp (h ak) ≤ g a0 * Real.exp (h a0) := by
  intro r g h
  have ha0_pos : 0 < a0 := lt_trans hak_pos hak_lt
  have hr_pos : 0 < r := by norm_num [r]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_lt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hp_ge : 1 ≤ qApproxRate i := by
    fin_cases i <;> norm_num [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
  have hp_le : qApproxRate i ≤ 4 := by
    fin_cases i <;> norm_num [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
  have hgak_pos : 0 < g ak := by dsimp only [g]; positivity
  have hh_neg_k : h ak ≤ 0 := by
    dsimp only [h]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)) (by positivity)
  have hh_sub_eq :
      h ak - h a0 =
        Real.pi ^ 2 * r ^ 2 * (qApproxRate i - 1) * (a0 - ak) /
          (8 * (2 + 2 * ak * r) * (2 + 2 * a0 * r)) := by
    dsimp only [h]
    have hd1 : 2 + 2 * ak * r ≠ 0 := by positivity
    have hd2 : 2 + 2 * a0 * r ≠ 0 := by positivity
    field_simp
    ring
  have hh_sub_nn : 0 ≤ h ak - h a0 := by
    rw [hh_sub_eq]
    have hp_nn : 0 ≤ qApproxRate i - 1 := by linarith
    have ha_nn : 0 ≤ a0 - ak := by linarith
    positivity
  have hh_anti : h a0 ≤ h ak := by linarith
  have hexp_diff : Real.exp (h ak) - Real.exp (h a0) ≤ h ak - h a0 :=
    exp_sub_le_of_nonpos_ge hh_anti hh_neg_k
  have h_diff_bound : h ak - h a0 ≤ (3 / 200 : ℝ) * (a0 - ak) := by
    rw [hh_sub_eq]
    rw [div_le_iff₀ (by positivity)]
    have hr_val : r = 1 / 10 := rfl
    rw [hr_val]
    have hp_nn : 0 ≤ qApproxRate i - 1 := by linarith
    have h1 : Real.pi ^ 2 * (qApproxRate i - 1) ≤ 16 * 3 := by nlinarith
    have hnum_le :
        Real.pi ^ 2 * (1 / 10 : ℝ) ^ 2 * (qApproxRate i - 1) * (a0 - ak) ≤
          (48 / 100 : ℝ) * (a0 - ak) := by nlinarith
    have hden_ge : (32 : ℝ) ≤ 8 * (2 + 2 * ak * (1 / 10)) * (2 + 2 * a0 * (1 / 10)) := by
      nlinarith
    nlinarith
  have hexp_a0_ge : (9 / 10 : ℝ) ≤ Real.exp (h a0) := by
    have hh0_ge : -(1 / 10 : ℝ) ≤ h a0 := by
      dsimp only [h]
      rw [le_div_iff₀ (by positivity)]
      have hr_val : r = 1 / 10 := rfl
      rw [hr_val]
      have hprod1 : qApproxRate i * a0 * (1 / 10) ≤ 4 * (1 / 2) * (1 / 10) := by nlinarith
      have hprod2 : 0 ≤ 1 / 2 + qApproxRate i * a0 * (1 / 10) / 2 := by positivity
      have hprod3 : Real.pi ^ 2 * (1 / 10) ≤ 16 / 10 := by nlinarith
      nlinarith
    have h1 := Real.add_one_le_exp (h a0)
    linarith
  have hg_diff : (1 / 4 : ℝ) * g ak * (a0 - ak) ≤ g a0 - g ak :=
    m1_g_diff_lower hak_pos hak_lt ha0_lt
  have hpos_ga : 0 ≤ g a0 - g ak := by
    have hnn : 0 ≤ (1 / 4 : ℝ) * g ak * (a0 - ak) := by
      have ha_nn : 0 ≤ a0 - ak := by linarith
      positivity
    linarith
  have hstep1 :
      ((1 / 4 : ℝ) * g ak * (a0 - ak)) * (9 / 10 : ℝ) ≤
        (g a0 - g ak) * Real.exp (h a0) :=
    mul_le_mul hg_diff hexp_a0_ge (by norm_num) hpos_ga
  have hstep2 :
      g ak * (Real.exp (h ak) - Real.exp (h a0)) ≤
        g ak * ((3 / 200 : ℝ) * (a0 - ak)) :=
    mul_le_mul_of_nonneg_left (hexp_diff.trans h_diff_bound) hgak_pos.le
  have hcomb :
      g a0 * Real.exp (h a0) - g ak * Real.exp (h ak) =
        (g a0 - g ak) * Real.exp (h a0) - g ak * (Real.exp (h ak) - Real.exp (h a0)) := by
    ring
  nlinarith

/-- **Erratum counterexample (Eq. (46) `\eqref{eq_SS_asymp_final}`, `RIS.tex:1027–1041`, part 2)**:
on concrete physical parameters ($P = 1$, $N_0 = 1$, $\eta = 1$, $\zeta_{\text{SU}} = 1/10$,
$\zeta_{\text{SE}} = 1$, $R_{\text{th}} = 1$ so $\rho = \mathrm{sopThreshold}\;1 = 2$, $M = 1$,
$L = 1$, $N = 1$) and $\boldsymbol{k}_0 = ![1, 0, 0] \in \mathcal{S}_1$, factoring $W_1$ outside
the $\boldsymbol{k}$-dependent summand strictly disagrees with both
`highSnrSuboptClosedForm (1 / 10) 2 1 1 1` and `highSnrSuboptAsympApprox 1 (1 / 10) 1 2 1 1 1`. -/
theorem paperFactoredHighSnrSuboptM1_ne_repaired :
    paperFactoredHighSnrSuboptM1 (1 / 10) 2 1 1 ![1, 0, 0] <
        highSnrSuboptClosedForm (1 / 10) 2 1 1 1 ∧
      paperFactoredHighSnrSuboptM1 (1 / 10) 2 1 1 ![1, 0, 0] ≠
        highSnrSuboptAsympApprox 1 (1 / 10) 1 2 1 1 1 := by
  have heq := highSnrSuboptClosedForm_eq_from_asymp
    (P := 1) (N0 := 1) (eta := 1) (zetaSU := 1 / 10) (zetaSE := 1) (ρ := 2)
    (M := 1) (L := 1) (N := 1)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num) zero_lt_one two_pos le_rfl
  simp only [one_mul, div_one] at heq
  suffices hlt :
      paperFactoredHighSnrSuboptM1 (1 / 10) 2 1 1 ![1, 0, 0] <
        highSnrSuboptClosedForm (1 / 10) 2 1 1 1 by
    exact ⟨hlt, by linarith⟩
  rw [paperFactoredHighSnrSuboptM1_eq_sum_m1SummandTerm,
    highSnrSuboptClosedForm_m1_eq_sum_m1SummandTerm]
  suffices hsum_lt :
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
          simplexCoeff k * m1SummandTerm (1 / 10) k) <
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
          simplexCoeff k * m1SummandTerm (1 / 10) ![1, 0, 0] by
    linarith
  have hpiA : Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1 =
      {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by decide
  have hterm_lt : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1,
      k ≠ ![1, 0, 0] → m1SummandTerm (1 / 10) k < m1SummandTerm (1 / 10) ![1, 0, 0] := by
    intro k hk hne
    have hsk0_eq : simplexWeightedRate ![1, 0, 0] = 1 := by
      rw [simplexWeightedRate_def, Fin.sum_univ_three]
      norm_num [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
    have hsk_gt : 1 < simplexWeightedRate k := by
      rw [hpiA] at hk
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · exact absurd rfl hne
      · rcases Finset.mem_insert.mp hk2 with rfl | hk3
        · rw [simplexWeightedRate_def, Fin.sum_univ_three]
          norm_num [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
        · rw [Finset.mem_singleton.mp hk3, simplexWeightedRate_def, Fin.sum_univ_three]
          norm_num [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
    have hsk_pos : 0 < simplexWeightedRate k := by linarith
    have ha0_pos : 0 < (16 - Real.pi ^ 2) / 16 := div_pos sixteen_sub_pi_sq_pos'' (by norm_num)
    have ha0_lt : (16 - Real.pi ^ 2) / 16 < 7 / 16 := by
      nlinarith [Real.pi_gt_three, Real.pi_lt_four]
    set a0 := suboptAsympCoeffA ![1, 0, 0]
    set ak := suboptAsympCoeffA k
    have ha0_eq : a0 = (16 - Real.pi ^ 2) / 16 := by
      dsimp only [a0]; rw [suboptAsympCoeffA_def, hsk0_eq, div_one]
    have hak_lt : ak < a0 := by
      dsimp only [ak, a0]
      rw [suboptAsympCoeffA_def, suboptAsympCoeffA_def, hsk0_eq]
      exact div_lt_div_of_pos_left ha0_pos zero_lt_one hsk_gt
    have hak_pos : 0 < ak := by
      dsimp only [ak]; rw [suboptAsympCoeffA_def]; exact div_pos ha0_pos hsk_pos
    have ha0_pos' : 0 < a0 := lt_trans hak_pos hak_lt
    have ha0_lt' : a0 < 7 / 16 := by linarith
    dsimp only [m1SummandTerm]
    have ht1 :
        (ak * (1 / 10) / (2 + 2 * ak * (1 / 10))) *
            Real.exp (-(1 : ℝ) * Real.pi ^ 2 * (1 / 10) / (16 * 2)) <
          (a0 * (1 / 10) / (2 + 2 * a0 * (1 / 10))) *
            Real.exp (-(1 : ℝ) * Real.pi ^ 2 * (1 / 10) / (16 * 2)) := by
      refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have ht2 : ∀ i : Fin 3,
        (ak * qApproxWeight i * (1 / 10) / (2 * (2 + 2 * ak * (1 / 10)))) *
            (Real.pi * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate k) /
              Real.sqrt ((16 - Real.pi ^ 2) * (2 + 2 * ak * (1 / 10)))) *
            Real.exp (-(1 : ℝ) * Real.pi ^ 2 * (1 / 10) *
              (1 / 2 + qApproxRate i * ak * (1 / 10) / 2) / (8 * (2 + 2 * ak * (1 / 10)))) ≤
          (a0 * qApproxWeight i * (1 / 10) / (2 * (2 + 2 * a0 * (1 / 10)))) *
            (Real.pi * Real.sqrt (2 * Real.pi * 2 * 1 * simplexWeightedRate ![1, 0, 0]) /
              Real.sqrt ((16 - Real.pi ^ 2) * (2 + 2 * a0 * (1 / 10)))) *
            Real.exp (-(1 : ℝ) * Real.pi ^ 2 * (1 / 10) *
              (1 / 2 + qApproxRate i * a0 * (1 / 10) / 2) / (8 * (2 + 2 * a0 * (1 / 10)))) := by
      intro i
      have hr : (0 : ℝ) < 1 / 10 := by norm_num
      rw [m1Summand_prefactor_eq hr i hsk_pos hak_pos,
        m1Summand_prefactor_eq hr i (by linarith) ha0_pos',
        mul_assoc (qApproxWeight i * (1 / 10) * Real.pi * Real.sqrt Real.pi / 4),
        mul_assoc (qApproxWeight i * (1 / 10) * Real.pi * Real.sqrt Real.pi / 4)]
      refine mul_le_mul_of_nonneg_left (m1_gh_mono i hak_pos hak_lt ha0_lt') ?_
      have hw : 0 < qApproxWeight i := qApproxWeight_pos i
      have hpi := Real.pi_pos
      positivity
    have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ ↦ ht2 i
    linarith
  refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨![0, 1, 0], by decide, ?_⟩
  · by_cases hne : k = ![1, 0, 0]
    · subst hne; exact le_rfl
    · exact mul_le_mul_of_nonneg_left (hterm_lt k hk hne).le (simplexCoeff_pos k).le
  · exact mul_lt_mul_of_pos_left (hterm_lt ![0, 1, 0] (by decide) (by decide))
      (simplexCoeff_pos ![0, 1, 0])

private lemma fig2Geometry_zetaSU_div_zetaSE_lt_one_tenth :
    fig2Geometry.zetaSU / fig2Geometry.zetaSE < 1 / 10 := by
  rw [fig2Geometry.zetaSU_div_zetaSE_eq]
  have hdRU : fig2Geometry.distRU = Real.sqrt 530000 := by
    rw [fig2Geometry.distRU_eq]
    have hsu : fig2Geometry.deltaSU = 900 := rfl
    have hsr : fig2Geometry.deltaSR = 200 := rfl
    have hru : fig2Geometry.deltaRU = 200 := rfl
    rw [hsu, hsr, hru]
    norm_num
  have hdRE : fig2Geometry.distRE = Real.sqrt 50000 := by
    rw [fig2Geometry.distRE_eq]
    have hse : fig2Geometry.deltaSE = 300 := rfl
    have hsr : fig2Geometry.deltaSR = 200 := rfl
    have hre : fig2Geometry.deltaRE = 200 := rfl
    rw [hse, hsr, hre]
    norm_num
  have hd_lt : fig2Geometry.distRE < fig2Geometry.distRU := by
    rw [hdRE, hdRU]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have href_lt : fig2Geometry.cosRefU < fig2Geometry.cosRefE := by
    rw [fig2Geometry.cosRefU_eq, fig2Geometry.cosRefE_eq]
    have h200 : fig2Geometry.deltaRU = 200 := rfl
    have h200' : fig2Geometry.deltaRE = 200 := rfl
    rw [h200, h200']
    exact div_lt_div_of_pos_left (by norm_num) fig2Geometry.distRE_pos hd_lt
  have hratio1 :
      ((fig2Geometry.cosInc + fig2Geometry.cosRefU) /
          (fig2Geometry.cosInc + fig2Geometry.cosRefE)) ^ 2 < 1 := by
    have hnum_pos : 0 < fig2Geometry.cosInc + fig2Geometry.cosRefU :=
      add_pos fig2Geometry.cosInc_pos fig2Geometry.cosRefU_pos
    have hden_pos : 0 < fig2Geometry.cosInc + fig2Geometry.cosRefE :=
      add_pos fig2Geometry.cosInc_pos fig2Geometry.cosRefE_pos
    have hdiv_lt :
        (fig2Geometry.cosInc + fig2Geometry.cosRefU) /
            (fig2Geometry.cosInc + fig2Geometry.cosRefE) < 1 :=
      (div_lt_one hden_pos).mpr (by linarith)
    exact pow_lt_one₀ (div_pos hnum_pos hden_pos).le hdiv_lt two_ne_zero
  have hratio2 : fig2Geometry.distRE ^ 2 / fig2Geometry.distRU ^ 2 < 1 / 10 := by
    rw [hdRE, hdRU, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hratio2_nn : 0 ≤ fig2Geometry.distRE ^ 2 / fig2Geometry.distRU ^ 2 := by positivity
  nlinarith

/-- **Erratum counterexample (`Remark 6`, `RIS.tex:1063–1064`)**: on the paper's Fig. 2–3
geometry `fig2Geometry` with $R_{\text{th}} = 1$ ($\rho = \mathrm{sopThreshold}\;1 = 2$), the
decay rate $\beta_1$ satisfies $0 < \beta_1 < 1$ rather than $\beta_1 > 1$. -/
theorem fig2Geometry_highSnrSuboptBeta1_lt_one :
    0 < highSnrSuboptBeta1 (fig2Geometry.zetaSU / fig2Geometry.zetaSE) (sopThreshold 1) ∧
      highSnrSuboptBeta1 (fig2Geometry.zetaSU / fig2Geometry.zetaSE) (sopThreshold 1) < 1 := by
  have hr_pos : 0 < fig2Geometry.zetaSU / fig2Geometry.zetaSE :=
    div_pos fig2Geometry.zetaSU_pos fig2Geometry.zetaSE_pos
  have hr_lt := fig2Geometry_zetaSU_div_zetaSE_lt_one_tenth
  have hρ : sopThreshold 1 = 2 := by rw [sopThreshold_def]; norm_num
  refine ⟨highSnrSuboptBeta1_pos hr_pos (by rw [hρ]; norm_num), ?_⟩
  rw [highSnrSuboptBeta1_def, hρ]
  have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  nlinarith

/-- **Erratum counterexample (`Remark 6`, `RIS.tex:1063–1064`)**: on `fig2Geometry` with
$R_{\text{th}} = 1$ ($\rho = 2$), the decay rate $\beta_2^{(\boldsymbol{k}, i)}$ satisfies
$0 < \beta_2^{(\boldsymbol{k}, i)} < 1$ for every $m \ge 1$, multi-index
$\boldsymbol{k} \in \mathcal{S}_m = \mathrm{Finset.piAntidiag}\;\mathrm{Finset.univ}\;m$, and
$i \in \{1, 2, 3\}$, disproving the claim $\beta_2 > 1$. -/
theorem fig2Geometry_highSnrSuboptBeta2_lt_one {m : ℕ} (hm : 1 ≤ m) {k : Fin 3 → ℕ}
    (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) (i : Fin 3) :
    0 < highSnrSuboptBeta2 (fig2Geometry.zetaSU / fig2Geometry.zetaSE) (sopThreshold 1) k i ∧
      highSnrSuboptBeta2 (fig2Geometry.zetaSU / fig2Geometry.zetaSE) (sopThreshold 1) k i < 1 := by
  have hr_pos : 0 < fig2Geometry.zetaSU / fig2Geometry.zetaSE :=
    div_pos fig2Geometry.zetaSU_pos fig2Geometry.zetaSE_pos
  have hr_lt := fig2Geometry_zetaSU_div_zetaSE_lt_one_tenth
  have hρ : sopThreshold 1 = 2 := by rw [sopThreshold_def]; norm_num
  refine ⟨highSnrSuboptBeta2_pos hr_pos (by rw [hρ]; norm_num) hm hk i, ?_⟩
  rw [highSnrSuboptBeta2_def, hρ]
  set r := fig2Geometry.zetaSU / fig2Geometry.zetaSE
  set ak := suboptAsympCoeffA k
  have hsk_ge : (1 : ℝ) ≤ simplexWeightedRate k := by
    have hk_sum : ∑ j : Fin 3, k j = m := (Finset.mem_piAntidiag.mp hk).1
    rw [Fin.sum_univ_three] at hk_sum
    rw [simplexWeightedRate_def, Fin.sum_univ_three]
    simp only [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
    have hk0 : (0 : ℝ) ≤ k 0 := Nat.cast_nonneg _
    have hk1 : (0 : ℝ) ≤ k 1 := Nat.cast_nonneg _
    have hk2 : (0 : ℝ) ≤ k 2 := Nat.cast_nonneg _
    have hsum : (1 : ℝ) ≤ (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k 0 + k 1 + k 2)
    linarith
  have hak_pos : 0 < ak := by
    dsimp only [ak]
    rw [suboptAsympCoeffA_def]
    exact div_pos (div_pos sixteen_sub_pi_sq_pos'' (by norm_num)) (by linarith)
  have hak_le : ak ≤ 1 := by
    dsimp only [ak]
    rw [suboptAsympCoeffA_def]
    refine (div_le_one (by linarith)).mpr ?_
    have h16 : (16 - Real.pi ^ 2) / 16 ≤ 1 := by
      have : 0 ≤ Real.pi ^ 2 := sq_nonneg _
      linarith
    linarith
  have hpi_le : qApproxRate i ≤ 4 := by
    fin_cases i <;> norm_num [qApproxRate_zero, qApproxRate_one, qApproxRate_two]
  have hpi_nn : 0 ≤ qApproxRate i := (qApproxRate_pos i).le
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hnum_lt :
      Real.pi ^ 2 * r * (1 / 2 + qApproxRate i * ak * r / 2) < 8 * (2 + 2 * ak * r) := by
    have h1 : qApproxRate i * ak * r / 2 ≤ 4 * 1 * (1 / 10) / 2 := by
      have ha_r : ak * r ≤ 1 * (1 / 10) := by nlinarith
      nlinarith
    have h2 : Real.pi ^ 2 * r < 16 * (1 / 10) := by nlinarith
    have h3 : 0 ≤ 1 / 2 + qApproxRate i * ak * r / 2 := by positivity
    have h4 : 0 < 2 * ak * r := by positivity
    nlinarith
  exact (div_lt_one (by positivity)).mpr hnum_lt

end Papers.arxiv_2403_02963
