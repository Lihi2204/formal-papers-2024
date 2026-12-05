module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2403_02963.GaussianIntegrals
public import Papers.arxiv_2403_02963.SuboptimalScheduling
public import Papers.arxiv_2403_02963.SystemModel

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Relations

/-!
# Optimal Opportunistic User Scheduling (OS Scheme) and Dominance Inequalities

This module formalizes Section IV of `arXiv:2403.02963v1` (*"Opportunistic User Scheduling for
Secure RIS-aided Wireless Communications"*), covering the global-CSI optimal scheduling (OS)
scheme, its product factorization (`\eqref{eq_SOP_optimal}`), its closed-form evaluation via
Theorem 1, and its strict outage-probability dominance over both suboptimal scheduling (SS) and
single-user transmission ($\mathcal{P}_{\text{out}}^{\text{OS}} \le
\mathcal{P}_{\text{out}}^{\text{SS}} \le \mathcal{P}_{\text{out}}^{\text{single}}$).

## Main declarations

- **Global-CSI maximum secrecy rate (`Papers.«arxiv-2403.02963».maxSecrecyRate`)**:
  - `Papers.«arxiv-2403.02963».maxSecrecyRate`, `Papers.«arxiv-2403.02963».maxSecrecyRate_def`,
    `Papers.«arxiv-2403.02963».maxSecrecyRate_lt_iff`: exact equivalence between
    $\max_{m \in \mathcal{M}} C_S^{(m)} < R_{\text{th}}$ and joint outage across all $M$ users.
  - `Papers.«arxiv-2403.02963».secrecyRate_le_maxSecrecyRate`,
    `Papers.«arxiv-2403.02963».suboptSecrecyRate_le_maxSecrecyRate`:
    sample-path rate dominance showing that OS achieves at least as high an instantaneous secrecy
    rate as any individual user or SS-scheduled user on every channel realization.
- **Product-measure factorization and closed-form OS SOP (`\eqref{eq_SOP_optimal}`)**:
  - `Papers.«arxiv-2403.02963».optChannelMeasure`, `Papers.«arxiv-2403.02963».optSop`,
    `Papers.«arxiv-2403.02963».opt_sop_eq_singleUser_pow`:
    proves $\mathcal{P}_{\text{out}}^{\text{OS}} = (\mathcal{P}_{\text{out}}^{\text{single}})^M$
    directly on the $M$-fold product probability space.
  - `Papers.«arxiv-2403.02963».optApproxSop`, `Papers.«arxiv-2403.02963».optClosedFormSop`,
    `Papers.«arxiv-2403.02963».theorem_opt_sop_closed_form`: closed-form OS SOP via the $M = 1$
    case of Theorem 1.
- **Stochastic dominance chain ($\mathcal{P}_{\text{out}}^{\text{OS}} \le
  \mathcal{P}_{\text{out}}^{\text{SS}} \le \mathcal{P}_{\text{out}}^{\text{single}}$)**:
  - `Papers.«arxiv-2403.02963».suboptSopIntegral_le_singleUserSopIntegral`: proves
    $\mathcal{P}_{\text{out}}^{\text{SS}} \le \mathcal{P}_{\text{out}}^{\text{single}}$ from
    pointwise CDF ordering $F_{\Gamma_{\text{U}}}^M \le F_{\Gamma_{\text{U}}}$.
  - `Papers.«arxiv-2403.02963».optSop_le_suboptSop`,
    `Papers.«arxiv-2403.02963».sop_ordering_chain`: proves
    $\mathcal{P}_{\text{out}}^{\text{OS}} \le \mathcal{P}_{\text{out}}^{\text{SS}} \le
    \mathcal{P}_{\text{out}}^{\text{single}}$ via Jensen's inequality (`ConvexOn.map_integral_le`)
    for $t \mapsto t^M$ on $[0, \infty)$ under `maxEveMeasure`.

## Source correspondence

- `\eqref{eq_SOP_optimal}`: `Papers.«arxiv-2403.02963».maxSecrecyRate`,
  `Papers.«arxiv-2403.02963».optSop`, `Papers.«arxiv-2403.02963».opt_sop_eq_singleUser_pow`.
- Section IV closed-form OS SOP: `Papers.«arxiv-2403.02963».optClosedFormSop`,
  `Papers.«arxiv-2403.02963».theorem_opt_sop_closed_form`.
- Section IV & Section VII-A scheme ordering: `Papers.«arxiv-2403.02963».optSop_le_suboptSop`,
  `Papers.«arxiv-2403.02963».suboptSopIntegral_le_singleUserSopIntegral`,
  `Papers.«arxiv-2403.02963».sop_ordering_chain`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat

namespace Papers.arxiv_2403_02963

/-! ### 1. Maximum Secrecy Rate and Sample-Path Dominance -/

/-- Instantaneous secrecy rate $\max_{m \in \mathcal{M}} C_S^{(m)}$ achieved by the optimal
scheduling (OS) scheme when global eavesdropper CSI is available (`\eqref{eq_SOP_optimal}`). -/
def maxSecrecyRate {M : ℕ} (hM : 1 ≤ M) (gammaU gammaE : Fin M → ℝ) : ℝ :=
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  Finset.univ.sup' Finset.univ_nonempty fun m ↦ secrecyRate (gammaU m) (gammaE m)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».maxSecrecyRate`. -/
theorem maxSecrecyRate_def {M : ℕ} (hM : 1 ≤ M) (gammaU gammaE : Fin M → ℝ) :
    maxSecrecyRate hM gammaU gammaE =
      have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      Finset.univ.sup' Finset.univ_nonempty fun m ↦ secrecyRate (gammaU m) (gammaE m) := rfl

/-- Outage event characterization for OS: for nonnegative SNRs and $R_{\text{th}} > 0$,
$\max_{m \in \mathcal{M}} C_S^{(m)} < R_{\text{th}}$ if and only if
$\frac{1 + \Gamma_{\text{U}}^{(m)}}{1 + \Gamma_{\text{E}}^{(m)}} < 2^{R_{\text{th}}}$ for
every user $m \in \mathcal{M}$. -/
theorem maxSecrecyRate_lt_iff {M : ℕ} (hM : 1 ≤ M) {gammaU gammaE : Fin M → ℝ}
    (hU : ∀ m, 0 ≤ gammaU m) (hE : ∀ m, 0 ≤ gammaE m) {Rth : ℝ} (hR : 0 < Rth) :
    maxSecrecyRate hM gammaU gammaE < Rth ↔
      ∀ m : Fin M, (1 + gammaU m) / (1 + gammaE m) < sopThreshold Rth := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [maxSecrecyRate_def, Finset.sup'_lt_iff]
  refine ⟨fun h m ↦ ?_, fun h m _ ↦ ?_⟩
  · exact (secrecyRate_lt_iff (hU m) (hE m) hR).mp (h m (Finset.mem_univ m))
  · exact (secrecyRate_lt_iff (hU m) (hE m) hR).mpr (h m)

/-- Single-user rate dominance: for every user $m$, $C_S^{(m)} \le \max_{k \in \mathcal{M}}
C_S^{(k)}$. -/
theorem secrecyRate_le_maxSecrecyRate {M : ℕ} (hM : 1 ≤ M) (gammaU gammaE : Fin M → ℝ)
    (m : Fin M) :
    secrecyRate (gammaU m) (gammaE m) ≤ maxSecrecyRate hM gammaU gammaE := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact Finset.le_sup' (fun k : Fin M ↦ secrecyRate (gammaU k) (gammaE k)) (Finset.mem_univ m)

/-- Sample-path dominance of OS over SS: on any channel realization, if $m^*$ is the user
scheduled by the SS criterion (maximizing $\Gamma_{\text{U}}^{(m)}$), its secrecy rate
$C_S^{(m^*)}$ is bounded above by the OS secrecy rate $\max_{m \in \mathcal{M}} C_S^{(m)}$. -/
theorem suboptSecrecyRate_le_maxSecrecyRate {M : ℕ} (hM : 1 ≤ M)
    (gammaU gammaE : Fin M → ℝ) (mStar : Fin M) :
    secrecyRate (gammaU mStar) (gammaE mStar) ≤ maxSecrecyRate hM gammaU gammaE :=
  secrecyRate_le_maxSecrecyRate hM gammaU gammaE mStar

/-! ### 2. Product-Measure Factorization and Closed-Form OS SOP (`\eqref{eq_SOP_optimal}`) -/

/-- Joint probability measure over $M$ independent user–eavesdropper SNR pairs
$(\Gamma_{\text{U}}^{(m)}, \Gamma_{\text{E}}^{(m)})$ for $m \in \{1, \dots, M\}$. -/
def optChannelMeasure (eta snrBarU snrBarE : ℝ) (M N L : ℕ) : Measure (Fin M → ℝ × ℝ) :=
  Measure.pi fun _ : Fin M ↦ (userSnrMeasure eta snrBarU N).prod (maxEveMeasure eta N L snrBarE)

/-- `optChannelMeasure` is a probability measure whenever $\eta > 0$, $\bar{\Gamma}_{\text{E}} > 0$,
$N \ge 1$, and $L \ge 1$. -/
theorem isProbabilityMeasure_optChannelMeasure {eta snrBarE : ℝ} (heta : 0 < eta)
    (hE : 0 < snrBarE) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (snrBarU : ℝ) (M : ℕ) :
    IsProbabilityMeasure (optChannelMeasure eta snrBarU snrBarE M N L) := by
  have _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  have _ := isProbabilityMeasure_maxEveMeasure heta hE hN hL
  rw [optChannelMeasure]
  exact inferInstance

/-- Secrecy outage probability $\mathcal{P}_{\text{out}}^{\text{OS}} =
\mathbb{P}\!\left[\max_{m \in \mathcal{M}} C_S^{(m)} < R_{\text{th}}\right]$ of the optimal
scheduling scheme (`\eqref{eq_SOP_optimal}`). -/
def optSop (eta snrBarU snrBarE Rth : ℝ) (M N L : ℕ) : ℝ :=
  (optChannelMeasure eta snrBarU snrBarE M N L).real
    {w : Fin M → ℝ × ℝ | ∀ m : Fin M, (1 + (w m).1) / (1 + (w m).2) < sopThreshold Rth}

/-- Definitional expansion of `Papers.«arxiv-2403.02963».optSop`. -/
theorem optSop_def (eta snrBarU snrBarE Rth : ℝ) (M N L : ℕ) :
    optSop eta snrBarU snrBarE Rth M N L =
      (optChannelMeasure eta snrBarU snrBarE M N L).real
        {w : Fin M → ℝ × ℝ |
          ∀ m : Fin M, (1 + (w m).1) / (1 + (w m).2) < sopThreshold Rth} := rfl

private lemma userSnrMeasure_ae_nonneg {eta snrBarU : ℝ} (heta : 0 < eta) (hU : 0 < snrBarU)
    {N : ℕ} (hN : 1 ≤ N) : ∀ᵐ u ∂userSnrMeasure eta snrBarU N, 0 ≤ u := by
  have _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  rw [ae_iff]
  have huniv : {a : ℝ | ¬0 ≤ a} = ⋃ n : ℕ, Set.Iic (-(1 : ℝ) / ((n : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion, Set.mem_Iic, neg_div]
    refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hy)
      exact ⟨n, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [huniv]
  refine measure_iUnion_null fun n ↦ ?_
  have hlt : ¬ (0 : ℝ) ≤ -(1 : ℝ) / ((n : ℝ) + 1) := by
    rw [neg_div]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real,
    cdf_userSnrMeasure_eq heta hU hN, userSnrCdf_def, ite_eq_right hlt, ENNReal.ofReal_zero]

private lemma maxEveMeasure_ae_nonneg {eta snrBarE : ℝ} (heta : 0 < eta) (hE : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∀ᵐ e ∂maxEveMeasure eta N L snrBarE, 0 ≤ e := by
  rw [ae_iff, maxEveMeasure_eq_withDensity heta hE hN hL]
  change (((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
    (fun x ↦ ENNReal.ofReal (maxEvePdf eta N L snrBarE x))) (Set.Ici (0 : ℝ))ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ici.compl,
    Measure.restrict_restrict measurableSet_Ici.compl]
  have hinter : (Set.Ici (0 : ℝ))ᶜ ∩ Set.Ioi 0 = ∅ := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ici, not_le, Set.mem_Ioi,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    linarith
  rw [hinter, setLIntegral_empty]

/-- Equivalence between `optSop` and the direct capacity-outage event
$\{\max_{m \in \mathcal{M}} C_S^{(m)} < R_{\text{th}}\}$ for $R_{\text{th}} > 0$. -/
theorem optSop_eq_maxSecrecyRate_prob {eta snrBarU snrBarE Rth : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hR : 0 < Rth)
    {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    optSop eta snrBarU snrBarE Rth M N L =
      (optChannelMeasure eta snrBarU snrBarE M N L).real
        {w : Fin M → ℝ × ℝ |
          maxSecrecyRate hM (fun m ↦ (w m).1) (fun m ↦ (w m).2) < Rth} := by
  let _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  let _ := isProbabilityMeasure_maxEveMeasure heta hE hN hL
  let μPair : Measure (ℝ × ℝ) := (userSnrMeasure eta snrBarU N).prod (maxEveMeasure eta N L snrBarE)
  have hfst : ∀ᵐ p : ℝ × ℝ ∂μPair, 0 ≤ p.1 :=
    (measurePreserving_fst (μ := userSnrMeasure eta snrBarU N)
      (ν := maxEveMeasure eta N L snrBarE)).quasiMeasurePreserving.ae
      (userSnrMeasure_ae_nonneg heta hU hN)
  have hsnd : ∀ᵐ p : ℝ × ℝ ∂μPair, 0 ≤ p.2 :=
    (measurePreserving_snd (μ := userSnrMeasure eta snrBarU N)
      (ν := maxEveMeasure eta N L snrBarE)).quasiMeasurePreserving.ae
      (maxEveMeasure_ae_nonneg heta hE hN hL)
  have hpair_ae : ∀ᵐ p ∂μPair, 0 ≤ p.1 ∧ 0 ≤ p.2 := hfst.and hsnd
  have hpi_ae : ∀ᵐ w ∂optChannelMeasure eta snrBarU snrBarE M N L,
      ∀ m : Fin M, 0 ≤ (w m).1 ∧ 0 ≤ (w m).2 :=
    ae_all_iff.mpr fun m ↦
      (measurePreserving_eval (fun _ : Fin M ↦ μPair) m).quasiMeasurePreserving.ae hpair_ae
  rw [optSop_def]
  refine measureReal_congr ?_
  filter_upwards [hpi_ae] with w hw
  exact (maxSecrecyRate_lt_iff hM (fun m ↦ (hw m).1) (fun m ↦ (hw m).2) hR).symm

/-- **Product Factorization Theorem (`\eqref{eq_SOP_optimal}`)**: under i.i.d. user and maximum
eavesdropper channel statistics across $M \ge 1$ users, the OS secrecy outage probability equals
the $M$-th power of the single-user secrecy outage probability
$\mathcal{P}_{\text{out}}^{\text{OS}} = (\mathcal{P}_{\text{out}}^{\text{single}})^M$. -/
theorem opt_sop_eq_singleUser_pow {eta snrBarU snrBarE Rth : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE)
    {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    optSop eta snrBarU snrBarE Rth M N L =
      singleUserSopIntegral eta snrBarU snrBarE (sopThreshold Rth) N L ^ M := by
  let _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  let _ := isProbabilityMeasure_maxEveMeasure heta hE hN hL
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < sopThreshold Rth}
  have hset :
      {w : Fin M → ℝ × ℝ | ∀ m : Fin M, (1 + (w m).1) / (1 + (w m).2) < sopThreshold Rth} =
        Set.univ.pi (fun _ : Fin M ↦ E) := by
    ext w
    simp only [Set.mem_univ_pi, E]
    rfl
  rw [optSop_def, optChannelMeasure, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← measureReal_def]
  exact singleUser_sop_eq_integral heta hU hE hN hL

/-- Closed-form $q$-approximated OS secrecy outage probability $(\mathcal{P}_{\text{out},1})^M$
using the $M = 1$ case of `suboptApproxSop`. -/
def optApproxSop (eta snrBarU snrBarE Rth : ℝ) (M N L : ℕ) : ℝ :=
  suboptApproxSop eta snrBarU snrBarE (sopThreshold Rth) 1 N L ^ M

/-- Definitional expansion of `Papers.«arxiv-2403.02963».optApproxSop`. -/
theorem optApproxSop_def (eta snrBarU snrBarE Rth : ℝ) (M N L : ℕ) :
    optApproxSop eta snrBarU snrBarE Rth M N L =
      suboptApproxSop eta snrBarU snrBarE (sopThreshold Rth) 1 N L ^ M := rfl

/-- Closed-form OS secrecy outage probability using the $M = 1$ case of `suboptClosedFormSop`. -/
def optClosedFormSop (eta snrBarU snrBarE Rth : ℝ) (M N L : ℕ) : ℝ :=
  suboptClosedFormSop eta snrBarU snrBarE (sopThreshold Rth) 1 N L ^ M

/-- Definitional expansion of `Papers.«arxiv-2403.02963».optClosedFormSop`. -/
theorem optClosedFormSop_def (eta snrBarU snrBarE Rth : ℝ) (M N L : ℕ) :
    optClosedFormSop eta snrBarU snrBarE Rth M N L =
      suboptClosedFormSop eta snrBarU snrBarE (sopThreshold Rth) 1 N L ^ M := rfl

/-- Closed-form evaluation of the OS secrecy outage probability (`\eqref{eq_SOP_optimal}` with
$M = 1$ in Theorem 1) for any target secrecy rate $R_{\text{th}} \ge 0$. -/
theorem theorem_opt_sop_closed_form {eta snrBarU snrBarE Rth : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hR : 0 ≤ Rth)
    (M : ℕ) {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    optApproxSop eta snrBarU snrBarE Rth M N L =
      optClosedFormSop eta snrBarU snrBarE Rth M N L := by
  have hrho : 1 ≤ sopThreshold Rth := by
    rw [sopThreshold_def]
    exact Real.one_le_rpow one_le_two hR
  rw [optApproxSop_def, optClosedFormSop_def,
    theorem_subopt_sop_closed_form heta hU hE hrho hN]

/-! ### 3. Stochastic Dominance Chain: OS $\le$ SS $\le$ Single-User -/

private lemma integrableOn_cdfPow_mul_maxEvePdf {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hE : 0 < snrBarE) {N : ℕ} (hN : 1 ≤ N) (M L : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ userSnrCdf eta snrBarU N (ρ * x + ρ - 1) ^ M * maxEvePdf eta N L snrBarE x)
      (Set.Ioi 0) volume := by
  refine (integrableOn_Ioi_maxEvePdf heta hE hN L).mono'
    (((continuous_userSnrCdf eta snrBarU N).measurable.comp
      ((measurable_const.mul measurable_id).add_const _ |>.sub_const _)).pow_const M |>.mul
      (measurable_maxEvePdf eta N L snrBarE)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hcdf_nn : 0 ≤ userSnrCdf eta snrBarU N (ρ * x + ρ - 1) :=
    userSnrCdf_nonneg heta hN snrBarU _
  have hpdf_nn : 0 ≤ maxEvePdf eta N L snrBarE x :=
    maxEvePdf_nonneg heta hE hN L (Set.mem_Ioi.mp hx).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hcdf_nn M), abs_of_nonneg hpdf_nn]
  exact mul_le_of_le_one_left hpdf_nn (pow_le_one₀ hcdf_nn (userSnrCdf_le_one eta snrBarU N _))

/-- **SS vs. Single-User Dominance**: for any $M \ge 1$ users, suboptimal scheduling achieves at
most the secrecy outage probability of single-user transmission,
$\mathcal{P}_{\text{out}}^{\text{SS}} \le \mathcal{P}_{\text{out}}^{\text{single}}$. -/
theorem suboptSopIntegral_le_singleUserSopIntegral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hE : 0 < snrBarE) {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    suboptSopIntegral eta snrBarU snrBarE ρ M N L ≤
      singleUserSopIntegral eta snrBarU snrBarE ρ N L := by
  rw [suboptSopIntegral_def, singleUserSopIntegral_def]
  have hint1 : IntegrableOn
      (fun x : ℝ ↦ suboptUserSnrCdf eta snrBarU M N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x)
      (Set.Ioi 0) volume := by
    simpa only [suboptUserSnrCdf_def] using
      integrableOn_cdfPow_mul_maxEvePdf heta hE hN M L
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ userSnrCdf eta snrBarU N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x)
      (Set.Ioi 0) volume := by
    simpa only [pow_one] using integrableOn_cdfPow_mul_maxEvePdf heta hE hN 1 L
  refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun x hx ↦ ?_
  have hcdf_nn : 0 ≤ userSnrCdf eta snrBarU N (ρ * x + ρ - 1) :=
    userSnrCdf_nonneg heta hN snrBarU _
  have hcdf_le : userSnrCdf eta snrBarU N (ρ * x + ρ - 1) ≤ 1 :=
    userSnrCdf_le_one eta snrBarU N _
  have hpdf_pos : 0 < maxEvePdf eta N L snrBarE x :=
    maxEvePdf_pos heta hE hN hL (Set.mem_Ioi.mp hx)
  rw [suboptUserSnrCdf_def]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  rw [pow_add, pow_one]
  exact mul_le_of_le_one_left (mul_nonneg hcdf_nn hpdf_pos.le) (pow_le_one₀ hcdf_nn hcdf_le)
    |> le_trans (le_of_eq (by ring))

/-- **OS vs. SS Dominance (Jensen's Inequality)**: for any $M \ge 1$ users, optimal scheduling
achieves at most the secrecy outage probability of suboptimal scheduling,
$\mathcal{P}_{\text{out}}^{\text{OS}} \le \mathcal{P}_{\text{out}}^{\text{SS}}$. -/
theorem optSop_le_suboptSop {eta snrBarU snrBarE Rth : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE)
    {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    optSop eta snrBarU snrBarE Rth M N L ≤
      suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L := by
  rw [opt_sop_eq_singleUser_pow heta hU hE hN hL]
  let ρ := sopThreshold Rth
  let μE : Measure ℝ := maxEveMeasure eta N L snrBarE
  have _ : IsProbabilityMeasure μE := isProbabilityMeasure_maxEveMeasure heta hE hN hL
  have hdens : μE = ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (maxEvePdf eta N L snrBarE x)) :=
    maxEveMeasure_eq_withDensity heta hE hN hL
  have hnn_pdf : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)] maxEvePdf eta N L snrBarE :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      maxEvePdf_nonneg heta hE hN L (Set.mem_Ioi.mp hx).le
  let g : ℝ → ℝ := fun x ↦ userSnrCdf eta snrBarU N (ρ * x + ρ - 1)
  have hg_meas : Measurable g :=
    (continuous_userSnrCdf eta snrBarU N).measurable.comp
      ((measurable_const.mul measurable_id).add_const _ |>.sub_const _)
  have hg_mem : ∀ᵐ x ∂μE, g x ∈ Set.Ici (0 : ℝ) :=
    ae_of_all μE fun x ↦ Set.mem_Ici.mpr (userSnrCdf_nonneg heta hN snrBarU _)
  have hg_int : Integrable g μE :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all μE fun x ↦ by
      rw [Real.norm_of_nonneg (userSnrCdf_nonneg heta hN snrBarU _)]
      exact userSnrCdf_le_one eta snrBarU N _)
  have hgM_int : Integrable ((fun t : ℝ ↦ t ^ M) ∘ g) μE :=
    Integrable.of_bound (hg_meas.pow_const M).aestronglyMeasurable 1 (ae_of_all μE fun x ↦ by
      dsimp only [Function.comp_def, g]
      have hnn : 0 ≤ userSnrCdf eta snrBarU N (ρ * x + ρ - 1) :=
        userSnrCdf_nonneg heta hN snrBarU _
      rw [Real.norm_of_nonneg (pow_nonneg hnn M)]
      exact pow_le_one₀ hnn (userSnrCdf_le_one eta snrBarU N _))
  have hjensen := (convexOn_pow M).map_integral_le
    (continuous_pow M).continuousOn isClosed_Ici hg_mem hg_int hgM_int
  have hint_single : (∫ x, g x ∂μE) = singleUserSopIntegral eta snrBarU snrBarE ρ N L := by
    rw [hdens, TauCeti.Probability.integral_withDensity_ofReal
        (measurable_maxEvePdf eta N L snrBarE).aemeasurable hnn_pdf,
      singleUserSopIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hint_subopt : (∫ x, (g x) ^ M ∂μE) = suboptSopIntegral eta snrBarU snrBarE ρ M N L := by
    rw [hdens, TauCeti.Probability.integral_withDensity_ofReal
        (measurable_maxEvePdf eta N L snrBarE).aemeasurable hnn_pdf,
      suboptSopIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm, suboptUserSnrCdf_def]
  change (∫ x, g x ∂μE) ^ M ≤ ∫ x, (g x) ^ M ∂μE at hjensen
  rwa [hint_single, hint_subopt] at hjensen

/-- **Complete Secrecy Outage Ordering Theorem**: for all $M, N, L \ge 1$ and positive channel
parameters, $\mathcal{P}_{\text{out}}^{\text{OS}} \le \mathcal{P}_{\text{out}}^{\text{SS}} \le
\mathcal{P}_{\text{out}}^{\text{single}}$. -/
theorem sop_ordering_chain {eta snrBarU snrBarE Rth : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE)
    {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    optSop eta snrBarU snrBarE Rth M N L ≤
        suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L ∧
      suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L ≤
        singleUserSopIntegral eta snrBarU snrBarE (sopThreshold Rth) N L :=
  ⟨optSop_le_suboptSop heta hU hE hN hL,
    suboptSopIntegral_le_singleUserSopIntegral heta hE hM hN hL⟩

end Papers.arxiv_2403_02963
