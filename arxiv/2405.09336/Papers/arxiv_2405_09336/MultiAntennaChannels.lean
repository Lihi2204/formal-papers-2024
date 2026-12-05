module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Fernández,
   J. Alfonso Bailón-Martínez, Juan E. Galeote-Cazorla, and F. Javier López-Martínez,
   "Analytical Characterization of the Operational Diversity Order in Fading Channels",
   arXiv:2405.09336 (v1), https://arxiv.org/abs/2405.09336. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_09336.LineOfSightChannels
import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
import TauCeti.Probability.Density
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Operational Diversity Order in Multi-Antenna Rician Fading Channels

Formalization of Section IV-B (Multiple antennas: $N$-branch Selection Combining (SC) and Maximal
Ratio Combining (MRC) under Rician fading, Eq. (13), observations (i) and (iii) on asymptotic
full diversity order $N$, super-$N$ operational diversity order under dominant line-of-sight
($K > 1$), Fig. 3 sub-$N$ and monotonicity bounds for $0 \le K \le 1$, and the normalization
discrepancy for the printed prefactor $A_{K, N}$) from Fernández, Bailón-Martínez,
Galeote-Cazorla, and López-Martínez, *Analytical Characterization of the Operational Diversity
Order in Fading Channels* (`arXiv:2405.09336v1`).

## Main declarations

- `Papers.arxiv_2405_09336.operationalDiversityOrder_sc_rician_eq`,
  `Papers.arxiv_2405_09336.tendsto_sc_ricianODO_atTop`,
  `Papers.arxiv_2405_09336.eventually_gt_nat_sc_ricianODO_atTop`,
  `Papers.arxiv_2405_09336.exists_gt_nat_sc_ricianODO`,
  `Papers.arxiv_2405_09336.sc_ricianODO_lt_nat`,
  `Papers.arxiv_2405_09336.strictMonoOn_sc_ricianODO`: $N$-branch Selection Combining (SC) under
  Rician fading, its $N$-fold ODO scaling
  $\delta_{\mathrm{Rice}}^{\mathrm{SC}} = N \delta_{\mathrm{Rice}}$, asymptotic convergence to $N$
  (observation (i)), super-$N$ ODO under $K > 1$ (observation (iii)), and sub-$N$ bound and strict
  monotonicity in $\Omega_0$ for $0 \le K \le 1$ (Fig. 3).
- `Papers.arxiv_2405_09336.ricianMRCPDF`, `Papers.arxiv_2405_09336.ricianMRCCDF`,
  `Papers.arxiv_2405_09336.ricianMRCPrefactor`, `Papers.arxiv_2405_09336.ricianMRCODO`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder_ricianMRC_eq`,
  `Papers.arxiv_2405_09336.ricianMRCCDF_eq_fadingCDF`,
  `Papers.arxiv_2405_09336.ricianMRCODO_one`: $N$-branch Maximal Ratio Combining (MRC) under
  Rician fading (repaired Eq. (13)) and its reduction to Eq. (12) for $N = 1$.
- `Papers.arxiv_2405_09336.ricianMRCPDF_pos`, `Papers.arxiv_2405_09336.ricianMRCCDF_pos`,
  `Papers.arxiv_2405_09336.ricianMRCODO_pos`,
  `Papers.arxiv_2405_09336.hasDerivAt_ricianMRCCDF`,
  `Papers.arxiv_2405_09336.rpow_ten_linearApprox_ricianMRC_eq`: strict positivity, CDF
  derivative, and Lemma 1 local outage probability approximation for $N$-branch MRC under Rician
  fading.
- `Papers.arxiv_2405_09336.tendsto_ricianMRCODO_atTop`,
  `Papers.arxiv_2405_09336.eventually_gt_nat_ricianMRCODO_atTop`,
  `Papers.arxiv_2405_09336.exists_gt_nat_ricianMRCODO`,
  `Papers.arxiv_2405_09336.ricianMRCODO_lt_nat`: Section IV-B observations (i) and (iii) and
  Fig. 3 sub-$N$ bound for $N$-branch MRC under Rician fading.
- `Papers.arxiv_2405_09336.ricianMRCPrefactorPrinted`,
  `Papers.arxiv_2405_09336.ricianMRCODOPrinted`,
  `Papers.arxiv_2405_09336.ricianMRCODOPrinted_one`,
  `Papers.arxiv_2405_09336.ricianMRCODOPrinted_one_ne_ricianODO`: literal printed prefactor and
  ODO from Eq. (13) and proof that it differs from Eq. (12) by a factor of $1 / \Omega_0$ at
  $N = 1$.

## Source correspondence

- Section IV-B, $N$-branch SC under Rician fading, observations (i), (iii), and Fig. 3:
  `Papers.arxiv_2405_09336.operationalDiversityOrder_sc_rician_eq`,
  `Papers.arxiv_2405_09336.tendsto_sc_ricianODO_atTop`,
  `Papers.arxiv_2405_09336.eventually_gt_nat_sc_ricianODO_atTop`,
  `Papers.arxiv_2405_09336.exists_gt_nat_sc_ricianODO`,
  `Papers.arxiv_2405_09336.sc_ricianODO_lt_nat`,
  `Papers.arxiv_2405_09336.strictMonoOn_sc_ricianODO`.
- Section IV-B, Eq. (13), observations (i), (iii), and Fig. 3 for MRC:
  `Papers.arxiv_2405_09336.ricianMRCPDF`, `Papers.arxiv_2405_09336.ricianMRCCDF`,
  `Papers.arxiv_2405_09336.ricianMRCPrefactor`, `Papers.arxiv_2405_09336.ricianMRCODO`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder_ricianMRC_eq`,
  `Papers.arxiv_2405_09336.ricianMRCCDF_eq_fadingCDF`,
  `Papers.arxiv_2405_09336.ricianMRCODO_one`,
  `Papers.arxiv_2405_09336.hasDerivAt_ricianMRCCDF`,
  `Papers.arxiv_2405_09336.rpow_ten_linearApprox_ricianMRC_eq`,
  `Papers.arxiv_2405_09336.tendsto_ricianMRCODO_atTop`,
  `Papers.arxiv_2405_09336.eventually_gt_nat_ricianMRCODO_atTop`,
  `Papers.arxiv_2405_09336.exists_gt_nat_ricianMRCODO`,
  `Papers.arxiv_2405_09336.ricianMRCODO_lt_nat`.

## Formalization notes

- In Section IV-B, Eq. (13), the printed prefactor
  $A_{K,N}(W_{\mathrm{th}}, \Omega_0) = \left(\frac{1+K}{\Omega_0}\right)^{(N+1)/2}
  \left(\frac{W_{\mathrm{th}}}{N K}\right)^{(N-1)/2}
  e^{-K N - \frac{(1+K) W_{\mathrm{th}}}{\Omega_0}}$
  places $\Omega_0$ inside the exponent $(N+1)/2$ (mixing the unnormalized power PDF
  $f_W(W_{\mathrm{th}})$ with the outer normalized factor $W_{\mathrm{th}} / \Omega_0$), instead of
  the normalized fading evaluation $f_g(W_{\mathrm{th}} / \Omega_0)$ which has $\Omega_0$ inside
  the exponent $(N-1)/2$:
  $(1+K)^{(N+1)/2} \left(\frac{W_{\mathrm{th}}}{\Omega_0 N K}\right)^{(N-1)/2}
  e^{-K N - \frac{(1+K) W_{\mathrm{th}}}{\Omega_0}}$.
  As a result, at $N = 1$ the literal printed formula
  (`Papers.arxiv_2405_09336.ricianMRCODOPrinted`) equals $\delta_{\mathrm{Rice}} / \Omega_0$
  (`Papers.arxiv_2405_09336.ricianMRCODOPrinted_one`) and fails the paper's stated reduction to
  Eq. (12) whenever $\Omega_0 \ne 1$
  (`Papers.arxiv_2405_09336.ricianMRCODOPrinted_one_ne_ricianODO`), whereas the repaired
  normalized formula (`Papers.arxiv_2405_09336.ricianMRCODO`) equals
  `operationalDiversityOrder` of the normalized MRC Rician distribution
  (`Papers.arxiv_2405_09336.operationalDiversityOrder_ricianMRC_eq`) and reduces identically to
  Eq. (12) at $N = 1$ (`Papers.arxiv_2405_09336.ricianMRCODO_one`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_09336

open MeasureTheory Filter Topology PaperLib
open scoped NNReal

/-! ### Section IV-B: Multi-Antenna Selection Combining (SC) under Rician Fading -/

/-- In an $N$-branch Selection Combining (SC) receiver ($N \ge 1$) with i.i.d. Rician fading
branches ($K \ge 0$, $W_{\mathrm{th}} > 0$, $\Omega_0 > 0$), the operational diversity order
equals $N$ times the single-antenna Rician operational diversity order:
$\delta_{\mathrm{Rice}}^{\mathrm{SC}} = N \delta_{\mathrm{Rice}}$. -/
theorem operationalDiversityOrder_sc_rician_eq (K : ℝ) {N : ℕ} (hN : 1 ≤ N) {WTh Ω₀ : ℝ}
    (hK : 0 ≤ K) (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) :
    operationalDiversityOrder (scPDF (ricianPDF K) (ricianCDF K) N)
        (scCDF (ricianCDF K) N) WTh Ω₀ =
      (N : ℝ) * ricianODO K WTh Ω₀ := by
  rw [operationalDiversityOrder_sc_eq_mul (ricianPDF K) (ricianCDF K) hN WTh Ω₀
    (ricianCDF_pos hK (div_pos hW hΩ₀)).ne', operationalDiversityOrder_rician_eq]

/-- **Section IV-B, Observation (i) for SC**: As $\Omega_0 \to \infty$, the $N$-branch SC Rician
operational diversity order converges to the full diversity order $N$. -/
theorem tendsto_sc_ricianODO_atTop {K WTh : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hW : 0 < WTh) :
    Tendsto
      (fun Ω₀ ↦ operationalDiversityOrder (scPDF (ricianPDF K) (ricianCDF K) N)
        (scCDF (ricianCDF K) N) WTh Ω₀)
      atTop (nhds (N : ℝ)) := by
  have hlim : Tendsto (fun Ω₀ ↦ (N : ℝ) * ricianODO K WTh Ω₀) atTop (nhds ((N : ℝ) * 1)) :=
    (tendsto_ricianODO_atTop hK hW).const_mul (N : ℝ)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ hΩ₀
  exact (operationalDiversityOrder_sc_rician_eq K hN hK hW hΩ₀).symm

/-- **Section IV-B, Observation (iii) for SC**: Under a dominant line-of-sight component ($K > 1$),
$N \ge 1$, and $W_{\mathrm{th}} > 0$, the $N$-branch SC Rician operational diversity order exceeds
the asymptotic diversity order $N$ for all sufficiently large operating powers $\Omega_0$. -/
theorem eventually_gt_nat_sc_ricianODO_atTop {K WTh : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : 1 < K)
    (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop,
      (N : ℝ) < operationalDiversityOrder (scPDF (ricianPDF K) (ricianCDF K) N)
        (scCDF (ricianCDF K) N) WTh Ω₀ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_one_lt_ricianODO_atTop hK hW] with
    Ω₀ hΩ₀ hlt
  rw [operationalDiversityOrder_sc_rician_eq K hN (by linarith) hW hΩ₀]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [mul_lt_mul_of_pos_left hlt hN_pos]

/-- **Section IV-B, Observation (iii) for SC (Existential Form)**: Under a dominant line-of-sight
component ($K > 1$), $N \ge 1$, and $W_{\mathrm{th}} > 0$, there exists an operating power
$\Omega_0 > 0$ at which the $N$-branch SC Rician operational diversity order exceeds $N$. -/
theorem exists_gt_nat_sc_ricianODO {K WTh : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : 1 < K)
    (hW : 0 < WTh) :
    ∃ Ω₀ > 0,
      (N : ℝ) < operationalDiversityOrder (scPDF (ricianPDF K) (ricianCDF K) N)
        (scCDF (ricianCDF K) N) WTh Ω₀ :=
  ((eventually_gt_atTop (0 : ℝ)).and (eventually_gt_nat_sc_ricianODO_atTop hN hK hW)).exists

/-- **Section IV-B, Fig. 3 ($0 \le K \le 1$) for SC**: For $N \ge 1$, $0 \le K \le 1$,
$W_{\mathrm{th}} > 0$, and $\Omega_0 > 0$, the $N$-branch SC Rician ODO stays strictly below $N$. -/
theorem sc_ricianODO_lt_nat {K WTh Ω₀ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) :
    operationalDiversityOrder (scPDF (ricianPDF K) (ricianCDF K) N)
        (scCDF (ricianCDF K) N) WTh Ω₀ < (N : ℝ) := by
  rw [operationalDiversityOrder_sc_rician_eq K hN hK0 hW hΩ₀]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [mul_lt_mul_of_pos_left (ricianODO_lt_one hK0 hK1 hW hΩ₀) hN_pos]

/-- **Section IV-B, Fig. 3 ($0 \le K \le 1$) for SC**: For $N \ge 1$, $0 \le K \le 1$, and
$W_{\mathrm{th}} > 0$, the $N$-branch SC Rician operational diversity order is strictly increasing
in $\Omega_0$ on $(0, \infty)$. -/
theorem strictMonoOn_sc_ricianODO {K WTh : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hW : 0 < WTh) :
    StrictMonoOn
      (fun Ω₀ ↦ operationalDiversityOrder (scPDF (ricianPDF K) (ricianCDF K) N)
        (scCDF (ricianCDF K) N) WTh Ω₀)
      (Set.Ioi 0) := by
  intro Ω₁ hΩ₁ Ω₂ hΩ₂ h₁₂
  dsimp only
  rw [operationalDiversityOrder_sc_rician_eq K hN hK0 hW hΩ₁,
    operationalDiversityOrder_sc_rician_eq K hN hK0 hW hΩ₂]
  exact mul_lt_mul_of_pos_left (strictMonoOn_ricianODO hK0 hK1 hW hΩ₁ hΩ₂ h₁₂)
    (Nat.cast_pos.mpr (by omega))

/-! ### Section IV-B: Multi-Antenna Maximal Ratio Combining (MRC) under Rician Fading -/

/-- The probability density function of the normalized fading power coefficient under $N$-branch
Maximal Ratio Combining (MRC) with i.i.d. Rician branches of factor $K$:
$f_{\mathrm{Rice}}^{\mathrm{MRC}}(K, N, y) = (1 + K)^{(N + 1)/2}
\left(\frac{y}{N K}\right)^{(N - 1)/2} e^{-K N - (1 + K) y}
I_{N - 1}\!\left(2 \sqrt{K N (1 + K) y}\right)$. -/
def ricianMRCPDF (K : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  (1 + K) ^ (((N + 1 : ℕ) : ℝ) / 2) * (y / ((N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) *
    Real.exp (-K * (N : ℝ) - (1 + K) * y) *
    Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (K * (N : ℝ) * (1 + K) * y))

theorem ricianMRCPDF_def (K : ℝ) (N : ℕ) (y : ℝ) :
    ricianMRCPDF K N y =
      (1 + K) ^ (((N + 1 : ℕ) : ℝ) / 2) * (y / ((N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) *
        Real.exp (-K * (N : ℝ) - (1 + K) * y) *
        Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (K * (N : ℝ) * (1 + K) * y)) := rfl

/-- The cumulative distribution function of the normalized fading power coefficient under
$N$-branch Maximal Ratio Combining (MRC) with i.i.d. Rician branches of factor $K$:
$F_{\mathrm{Rice}}^{\mathrm{MRC}}(K, N, y) =
1 - Q_N\!\left(\sqrt{2 K N}; \sqrt{2 (1 + K) y}\right)$. -/
def ricianMRCCDF (K : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  1 - ProbabilityTheory.marcumQ (N : ℝ)
    (Real.sqrt (2 * K * (N : ℝ))) (Real.sqrt (2 * (1 + K) * y))

theorem ricianMRCCDF_def (K : ℝ) (N : ℕ) (y : ℝ) :
    ricianMRCCDF K N y =
      1 - ProbabilityTheory.marcumQ (N : ℝ)
        (Real.sqrt (2 * K * (N : ℝ))) (Real.sqrt (2 * (1 + K) * y)) := rfl

/-- The repaired normalized prefactor $A_{K, N}(W_{\mathrm{th}}, \Omega_0)$ for the $N$-branch
MRC Rician operational diversity order (Section IV-B, Eq. (13)):
$A_{K, N}(W_{\mathrm{th}}, \Omega_0) = (1 + K)^{(N + 1)/2}
\left(\frac{W_{\mathrm{th}}}{\Omega_0 N K}\right)^{(N - 1)/2}
e^{-K N - (1 + K) W_{\mathrm{th}} / \Omega_0}$. -/
def ricianMRCPrefactor (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) : ℝ :=
  (1 + K) ^ (((N + 1 : ℕ) : ℝ) / 2) * (WTh / (Ω₀ * (N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) *
    Real.exp (-K * (N : ℝ) - (1 + K) * WTh / Ω₀)

theorem ricianMRCPrefactor_def (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) :
    ricianMRCPrefactor K N WTh Ω₀ =
      (1 + K) ^ (((N + 1 : ℕ) : ℝ) / 2) * (WTh / (Ω₀ * (N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) *
        Real.exp (-K * (N : ℝ) - (1 + K) * WTh / Ω₀) := rfl

/-- The closed-form operational diversity order $\delta_{\mathrm{Rice}}^{\mathrm{MRC}}$ for
$N$-branch Maximal Ratio Combining (MRC) under Rician fading (repaired Eq. (13)):
$\delta_{\mathrm{Rice}}^{\mathrm{MRC}} = \frac{W_{\mathrm{th}}}{\Omega_0}
\frac{A_{K, N}(W_{\mathrm{th}}, \Omega_0)
I_{N - 1}\!\left(2 \sqrt{K N (1 + K) W_{\mathrm{th}} / \Omega_0}\right)}
{1 - Q_N\!\left(\sqrt{2 K N}; \sqrt{2 (1 + K) W_{\mathrm{th}} / \Omega_0}\right)}$. -/
def ricianMRCODO (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) : ℝ :=
  (WTh / Ω₀) *
    ((ricianMRCPrefactor K N WTh Ω₀ *
        Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (K * (N : ℝ) * (1 + K) * WTh / Ω₀))) /
      (1 - ProbabilityTheory.marcumQ (N : ℝ)
        (Real.sqrt (2 * K * (N : ℝ))) (Real.sqrt (2 * (1 + K) * WTh / Ω₀))))

theorem ricianMRCODO_def (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) :
    ricianMRCODO K N WTh Ω₀ =
      (WTh / Ω₀) *
        ((ricianMRCPrefactor K N WTh Ω₀ *
            Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (K * (N : ℝ) * (1 + K) * WTh / Ω₀))) /
          (1 - ProbabilityTheory.marcumQ (N : ℝ) (Real.sqrt (2 * K * (N : ℝ)))
            (Real.sqrt (2 * (1 + K) * WTh / Ω₀)))) := rfl

/-- The general operational diversity order evaluated on `ricianMRCPDF K N` and `ricianMRCCDF K N`
equals `ricianMRCODO K N WTh Ω₀`. -/
theorem operationalDiversityOrder_ricianMRC_eq (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) :
    operationalDiversityOrder (ricianMRCPDF K N) (ricianMRCCDF K N) WTh Ω₀ =
      ricianMRCODO K N WTh Ω₀ := by
  simp only [operationalDiversityOrder_def, ricianMRCPDF_def, ricianMRCCDF_def,
    ricianMRCODO_def, ricianMRCPrefactor_def, div_div, mul_assoc, mul_div_assoc]

/-- For $K > 0$, $N \ge 1$, and $y \ge 0$, the generalized Marcum-$Q$ representation of the
$N$-branch MRC Rician CDF equals the density-defined CDF
$\int_0^y f_{\mathrm{Rice}}^{\mathrm{MRC}}(K, N, u)\,du$. -/
theorem ricianMRCCDF_eq_fadingCDF {K y : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N) (hy : 0 ≤ y) :
    ricianMRCCDF K N y = fadingCDF (ricianMRCPDF K N) 0 y := by
  have hK1 : 0 < 1 + K := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [ricianMRCCDF_def, ProbabilityTheory.marcumQ_of_nonneg (N : ℝ) _ (Real.sqrt_nonneg _),
    sub_sub_cancel, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  let l : ℝ≥0 := Real.toNNReal (2 * K * (N : ℝ))
  have hl_coe : (l : ℝ) = 2 * K * (N : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hl_pos : 0 < l := by rw [← NNReal.coe_pos, hl_coe]; positivity
  let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
    (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) l
  change ProbabilityTheory.cdf
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (N : ℝ)) l) (2 * (1 + K) * y) =
    fadingCDF (ricianMRCPDF K N) 0 y
  rw [ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity
      (by positivity : (0 : ℝ) < 2 * (N : ℝ)) l,
    show TauCeti.Probability.noncentralChiSquaredPDF (2 * (N : ℝ)) l = fun x ↦ ENNReal.ofReal
        (TauCeti.Probability.noncentralChiSquaredPDFReal (2 * (N : ℝ)) l x) from
      funext fun x ↦ TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal _ l x,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun u ↦ TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg _ l u)
      measurableSet_Iic
      (TauCeti.Probability.measurable_noncentralChiSquaredPDFReal _ l).aemeasurable]
  have hsplit : Set.Iic (2 * (1 + K) * y) = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 (2 * (1 + K) * y) := by
    ext u; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hu ↦ (le_or_gt u 0).imp id fun hu0 ↦ ⟨hu0, hu⟩,
      fun h ↦ h.elim (fun hu0 ↦ hu0.trans (by positivity)) And.right⟩
  have hint_all := TauCeti.Probability.integrable_noncentralChiSquaredPDFReal (2 * (N : ℝ)) l
  rw [hsplit, MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hint_all.integrableOn hint_all.integrableOn,
    setIntegral_congr_fun measurableSet_Iic fun u hu ↦
      TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hu, integral_zero, zero_add]
  let kern : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * Real.exp (-(u + 2 * K * (N : ℝ)) / 2) *
    (u / (2 * K * (N : ℝ))) ^ (((N - 1 : ℕ) : ℝ) / 2) *
    Real.besselI ((N - 1 : ℕ) : ℝ) (Real.sqrt (2 * K * (N : ℝ) * u))
  have hcongr : ∫ u in Set.Ioc 0 (2 * (1 + K) * y),
      TauCeti.Probability.noncentralChiSquaredPDFReal (2 * (N : ℝ)) l u =
      ∫ u in Set.Ioc 0 (2 * (1 + K) * y), kern u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by positivity) hl_pos hu.1,
      hl_coe, show (2 * (N : ℝ)) / 4 - 1 / 2 = ((N - 1 : ℕ) : ℝ) / 2 by
        rw [Nat.cast_sub hN, Nat.cast_one]; ring,
      show (2 * (N : ℝ)) / 2 - 1 = ((N - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hN, Nat.cast_one]; ring]
  rw [hcongr, ← intervalIntegral.integral_of_le (by positivity)]
  have hcomp := intervalIntegral.integral_comp_mul_left kern
    (show 2 * (1 + K) ≠ 0 by positivity) (a := 0) (b := y)
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hmul : (∫ u in (0 : ℝ)..(2 * (1 + K) * y), kern u) =
      (2 * (1 + K)) * ∫ v in (0 : ℝ)..y, kern (2 * (1 + K) * v) := by
    rw [show 2 * (1 + K) * y = (2 * (1 + K)) * y by ring, hcomp,
      mul_inv_cancel_left₀ (by positivity)]
  rw [hmul, ← intervalIntegral.integral_const_mul, fadingCDF_def]
  refine intervalIntegral.integral_congr (fun v hv ↦ ?_)
  rw [Set.uIcc_of_le hy] at hv; have hv0 : 0 ≤ v := hv.1; dsimp [kern, ricianMRCPDF]
  have h_rpow : ((2 * (1 + K) * v) / (2 * K * (N : ℝ))) ^ (((N - 1 : ℕ) : ℝ) / 2) =
      (1 + K) ^ (((N - 1 : ℕ) : ℝ) / 2) * (v / ((N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) := by
    rw [show (2 * (1 + K) * v) / (2 * K * (N : ℝ)) = (1 + K) * (v / ((N : ℝ) * K)) by
        field_simp [hK.ne', hN_pos.ne'], Real.mul_rpow hK1.le (by positivity)]
  have h_exp_pow : (1 + K) * (1 + K) ^ (((N - 1 : ℕ) : ℝ) / 2) =
      (1 + K) ^ (((N + 1 : ℕ) : ℝ) / 2) := by
    calc (1 + K) * (1 + K) ^ (((N - 1 : ℕ) : ℝ) / 2)
        = (1 + K) ^ (1 : ℝ) * (1 + K) ^ (((N - 1 : ℕ) : ℝ) / 2) := by rw [Real.rpow_one]
      _ = (1 + K) ^ (1 + ((N - 1 : ℕ) : ℝ) / 2) := (Real.rpow_add hK1 _ _).symm
      _ = (1 + K) ^ (((N + 1 : ℕ) : ℝ) / 2) := by
        congr 1; rw [Nat.cast_sub hN]; push_cast; ring
  have h_sqrt : Real.sqrt (2 * K * (N : ℝ) * (2 * (1 + K) * v)) =
      2 * Real.sqrt (K * (N : ℝ) * (1 + K) * v) := by
    rw [show 2 * K * (N : ℝ) * (2 * (1 + K) * v) =
        (2 : ℝ) ^ 2 * (K * (N : ℝ) * (1 + K) * v) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h_rpow, h_sqrt, show Real.exp (-(2 * (1 + K) * v + 2 * K * (N : ℝ)) / 2) =
      Real.exp (-K * (N : ℝ) - (1 + K) * v) by congr 1; ring]
  calc _ = ((1 + K) * (1 + K) ^ (((N - 1 : ℕ) : ℝ) / 2)) *
        (v / ((N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) *
        Real.exp (-K * (N : ℝ) - (1 + K) * v) *
        Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (K * (N : ℝ) * (1 + K) * v)) := by ring
    _ = _ := by rw [h_exp_pow]

/-- For $N = 1$, the repaired $N$-branch MRC Rician operational diversity order `ricianMRCODO`
reduces identically to the single-antenna Rician operational diversity order `ricianODO`
(Eq. (12)). -/
@[simp]
theorem ricianMRCODO_one (K WTh Ω₀ : ℝ) :
    ricianMRCODO K 1 WTh Ω₀ = ricianODO K WTh Ω₀ := by
  simp [ricianMRCODO_def, ricianMRCPrefactor_def, ricianODO_def]

/-! ### Power-Series Representation and Analytical Properties of $N$-Branch MRC -/

/-- Normalized entire power series $\sum_{m=0}^\infty \frac{n!\,x^m}{m!\,(m + n)!}$ associated
with $I_n(2 \sqrt{x})$. -/
private def besselISeries (n : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, (n.factorial : ℝ) * x ^ m / ((m.factorial : ℝ) * ((m + n).factorial : ℝ))

private theorem summable_besselISeries_term (n : ℕ) (x : ℝ) :
    Summable (fun m : ℕ ↦
      (n.factorial : ℝ) * x ^ m / ((m.factorial : ℝ) * ((m + n).factorial : ℝ))) := by
  refine (Real.summable_pow_div_factorial |x|).of_norm_bounded (fun m ↦ ?_)
  have hfn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfm : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfmn : (0 : ℝ) < ((m + n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m + n))
  have hle : (n.factorial : ℝ) ≤ ((m + n).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left n m))
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfn,
    abs_of_pos (mul_pos hfm hfmn), mul_comm (n.factorial : ℝ), mul_div_mul_comm]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hfmn).mpr hle)

private theorem continuous_besselISeries (n : ℕ) : Continuous (besselISeries n) := by
  rw [continuous_iff_continuousAt]; intro x₀; set R : ℝ := |x₀| + 1
  have hcontOn : ContinuousOn (besselISeries n) (Metric.closedBall 0 R) := by
    refine continuousOn_tsum
      (u := fun m ↦ (n.factorial : ℝ) * R ^ m / ((m.factorial : ℝ) * ((m + n).factorial : ℝ)))
      (fun m ↦ by fun_prop) (summable_besselISeries_term n R) (fun m x hx ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    have hfn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hden : (0 : ℝ) < (m.factorial : ℝ) * ((m + n).factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfn, abs_of_pos hden]; gcongr
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith))

/-- For $x \ge 0$, $I_n(2 \sqrt{x}) = \frac{(\sqrt{x})^n}{n!} \sum_{m=0}^\infty
\frac{n!\,x^m}{m!\,(m + n)!}$. -/
private theorem besselI_two_mul_sqrt_eq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.besselI n (2 * Real.sqrt x) =
      (Real.sqrt x ^ n / (n.factorial : ℝ)) * besselISeries n x := by
  rw [← (Real.hasSum_besselI_natCast n (2 * Real.sqrt x)).tsum_eq, besselISeries,
    ← tsum_mul_left]
  congr 1; ext m
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (2 * Real.sqrt x / 2) ^ (2 * m + n) = Real.sqrt x ^ n * x ^ m := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, pow_add, pow_mul, Real.sq_sqrt hx, mul_comm]
  rw [hpow]; field_simp [hfn]

/-- Helper identity $z^{n / 2} = (\sqrt{z})^n$ for $z \ge 0$ and $n \in \mathbb{N}$. -/
private theorem rpow_natCast_div_two {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    z ^ ((n : ℝ) / 2) = Real.sqrt z ^ n := by
  rw [div_eq_inv_mul, Real.rpow_mul hz, Real.rpow_natCast, ← one_div, ← Real.sqrt_eq_rpow]

/-- For $K > 0$, $N \ge 1$, and $u \ge 0$, the $N$-branch MRC Rician PDF admits the smooth
factorization
$f_{\mathrm{Rice}}^{\mathrm{MRC}}(K, N, u) =
\frac{(1 + K)^N e^{-K N}}{(N - 1)!} u^{N - 1} e^{-(1 + K) u}
\mathrm{besselISeries}(N - 1, K N (1 + K) u)$. -/
private theorem ricianMRCPDF_eq_mul_besselISeries {K u : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N)
    (hu : 0 ≤ u) :
    ricianMRCPDF K N u =
      ((1 + K) ^ N * Real.exp (-K * (N : ℝ)) / (((N - 1).factorial : ℝ))) *
        (u ^ (N - 1) *
          (Real.exp (-((1 + K) * u)) *
            besselISeries (N - 1) (K * (N : ℝ) * (1 + K) * u))) := by
  have hK1 : 0 < 1 + K := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have huNK : 0 ≤ u / ((N : ℝ) * K) := by positivity
  have hexp : Real.exp (-K * (N : ℝ) - (1 + K) * u) =
      Real.exp (-K * (N : ℝ)) * Real.exp (-((1 + K) * u)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hsqrt_prod : Real.sqrt (u / ((N : ℝ) * K)) ^ (N - 1) *
      Real.sqrt (K * (N : ℝ) * (1 + K) * u) ^ (N - 1) =
        Real.sqrt (1 + K) ^ (N - 1) * u ^ (N - 1) := by
    rw [← mul_pow, ← Real.sqrt_mul huNK,
      show (u / ((N : ℝ) * K)) * (K * (N : ℝ) * (1 + K) * u) = (1 + K) * u ^ 2 by
        field_simp [hK.ne', hN_pos.ne'], Real.sqrt_mul hK1.le, Real.sqrt_sq hu, mul_pow]
  have hsqrt_K : Real.sqrt (1 + K) ^ (N + 1) * Real.sqrt (1 + K) ^ (N - 1) = (1 + K) ^ N := by
    rw [← pow_add, show (N + 1) + (N - 1) = 2 * N by omega, pow_mul, Real.sq_sqrt hK1.le]
  rw [ricianMRCPDF_def, rpow_natCast_div_two hK1.le (N + 1), rpow_natCast_div_two huNK (N - 1),
    besselI_two_mul_sqrt_eq (N - 1) (by positivity), hexp]
  calc _ = Real.sqrt (1 + K) ^ (N + 1) * (Real.sqrt (u / ((N : ℝ) * K)) ^ (N - 1) *
          Real.sqrt (K * (N : ℝ) * (1 + K) * u) ^ (N - 1)) * Real.exp (-K * (N : ℝ)) /
        (((N - 1).factorial : ℝ)) *
        (Real.exp (-((1 + K) * u)) * besselISeries (N - 1) (K * (N : ℝ) * (1 + K) * u)) := by ring
    _ = (Real.sqrt (1 + K) ^ (N + 1) * Real.sqrt (1 + K) ^ (N - 1)) * Real.exp (-K * (N : ℝ)) /
        (((N - 1).factorial : ℝ)) *
        (u ^ (N - 1) * (Real.exp (-((1 + K) * u)) *
          besselISeries (N - 1) (K * (N : ℝ) * (1 + K) * u))) := by rw [hsqrt_prod]; ring
    _ = _ := by rw [hsqrt_K]

/-- For $K > 0$, $N \ge 1$, and $y > 0$, the $N$-branch MRC Rician PDF is strictly positive. -/
theorem ricianMRCPDF_pos {K y : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N) (hy : 0 < y) :
    0 < ricianMRCPDF K N y := by
  rw [ricianMRCPDF_def]
  have hK1 : 0 < 1 + K := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 : 0 < Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (K * (N : ℝ) * (1 + K) * y)) :=
    Real.besselI_pos (by have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
      (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  have h1 : 0 < (1 + K) ^ (((N + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hK1 _
  have h2 : 0 < (y / ((N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos (mul_pos (mul_pos h1 h2) (Real.exp_pos _)) h4

private theorem besselISeries_head_terms (n : ℕ) (x : ℝ) :
    (n.factorial : ℝ) * x ^ 0 / (((0 : ℕ).factorial : ℝ) * (((0 + n : ℕ).factorial : ℝ))) = 1 ∧
      (n.factorial : ℝ) * x ^ 1 / (((1 : ℕ).factorial : ℝ) * (((1 + n : ℕ).factorial : ℝ))) =
        x / ((n : ℝ) + 1) := by
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine ⟨by simp [hfn], ?_⟩
  rw [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, Nat.add_comm 1 n, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm ((n : ℝ) + 1) _, mul_div_mul_left _ _ hfn]

/-- Lower bound $1 + \frac{x}{n + 1} \le \mathrm{besselISeries}(n, x)$ for $x \ge 0$ from the
$m = 0$ and $m = 1$ terms. -/
private theorem one_add_div_le_besselISeries (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 + x / ((n : ℝ) + 1) ≤ besselISeries n x := by
  have hle := (summable_besselISeries_term n x).sum_le_tsum
    (Finset.range 2) (fun _ _ ↦ by positivity)
  rw [Finset.sum_range_succ, Finset.sum_range_one, (besselISeries_head_terms n x).1,
    (besselISeries_head_terms n x).2] at hle
  exact hle

/-- Constant $M = \sum_{m=0}^\infty \frac{1}{m!}$ bounding the quadratic tail of
$\mathrm{besselISeries}(n, x)$ on $[0, 1]$. -/
private def mrcTailConst : ℝ := ∑' m : ℕ, (1 : ℝ) ^ m / (m.factorial : ℝ)

private theorem mrcTailConst_nonneg : 0 ≤ mrcTailConst :=
  tsum_nonneg (fun _ ↦ by positivity)

/-- Upper bound $\mathrm{besselISeries}(n, x) \le 1 + \frac{x}{n + 1} + M x^2$ for
$0 \le x \le 1$. -/
private theorem besselISeries_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    besselISeries n x ≤ 1 + x / ((n : ℝ) + 1) + mrcTailConst * x ^ 2 := by
  rw [besselISeries]
  have hsum := summable_besselISeries_term n x
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    (besselISeries_head_terms n x).1, (besselISeries_head_terms n x).2, add_le_add_iff_left,
    mrcTailConst, ← tsum_mul_right]
  refine (hsum.comp_injective (add_left_injective 2)).tsum_le_tsum (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial 1).mul_right (x ^ 2))
  rw [pow_add, ← mul_assoc, mul_comm ((n.factorial : ℝ) * x ^ m), mul_div_assoc, mul_comm (x ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
  have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnum : (n.factorial : ℝ) * x ^ m ≤ (n.factorial : ℝ) * (1 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx1 m) hfn_pos.le
  have hden : (m.factorial : ℝ) * (n.factorial : ℝ) ≤
      ((m + 2).factorial : ℝ) * ((m + 2 + n).factorial : ℝ) :=
    mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m 2)))
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left n (m + 2)))) hfn_pos.le (by positivity)
  calc (n.factorial : ℝ) * x ^ m / (((m + 2).factorial : ℝ) * ((m + 2 + n).factorial : ℝ))
      ≤ (n.factorial : ℝ) * (1 : ℝ) ^ m / ((m.factorial : ℝ) * (n.factorial : ℝ)) :=
        div_le_div₀ (by positivity) hnum (mul_pos hfm_pos hfn_pos) hden
    _ = (1 : ℝ) ^ m / (m.factorial : ℝ) := by
      rw [mul_comm (m.factorial : ℝ), mul_div_mul_left _ _ hfn]

/-- Exact interval integral of $u^{N - 1} + d u^N + c u^{N + 1}$ on $[0, y]$ for $N \ge 1$. -/
private theorem integral_pow_quadratic {N : ℕ} (hN : 1 ≤ N) (d c y : ℝ) :
    (∫ u in (0 : ℝ)..y, (u ^ (N - 1) + d * u ^ N + c * u ^ (N + 1))) =
      y ^ N / (N : ℝ) + d / ((N : ℝ) + 1) * y ^ (N + 1) +
        c / ((N : ℝ) + 2) * y ^ (N + 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hN2_ne : (N : ℝ) + 2 ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun x : ℝ ↦ x ^ N / (N : ℝ) + d / ((N : ℝ) + 1) * x ^ (N + 1) +
          c / ((N : ℝ) + 2) * x ^ (N + 2))
        (u ^ (N - 1) + d * u ^ N + c * u ^ (N + 1)) u := fun u _ ↦ by
    refine ((((hasDerivAt_pow N u).div_const (N : ℝ)).add
      ((hasDerivAt_pow (N + 1) u).const_mul _)).add
      ((hasDerivAt_pow (N + 2) u).const_mul _)).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; push_cast; field_simp [hN_ne, hN1_ne, hN2_ne]
  have hcont : Continuous fun u : ℝ ↦ u ^ (N - 1) + d * u ^ N + c * u ^ (N + 1) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 y),
    zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]
  ring

/-- Lower bound $1 - z \le e^{-z}$ for all $z \in \mathbb{R}$. -/
private theorem mrc_one_sub_le_exp_neg (z : ℝ) : 1 - z ≤ Real.exp (-z) := by
  linarith [Real.add_one_le_exp (-z)]

/-- Upper bound $e^{-z} \le 1 - z + z^2$ for all $z \ge 0$. -/
private theorem mrc_exp_neg_le_one_sub_add_sq {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 - z + z ^ 2 := by
  have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h2 : 0 ≤ 1 - z + z ^ 2 := by nlinarith [sq_nonneg (z - 1 / 2)]
  have h3 : 1 ≤ (1 + z) * (1 - z + z ^ 2) := by
    have : 0 ≤ z ^ 3 := pow_nonneg hz 3
    linarith [show (1 + z) * (1 - z + z ^ 2) = 1 + z ^ 3 by ring]
  have h4 : Real.exp z * Real.exp (-z) ≤ Real.exp z * (1 - z + z ^ 2) := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact le_trans h3 (mul_le_mul_of_nonneg_right h1 h2)
  exact le_of_mul_le_mul_left h4 (Real.exp_pos z)

/-- Pointwise polynomial bounds on the $N$-branch MRC kernel
$g_{K, N}(u) = e^{-(1 + K) u} \mathrm{besselISeries}(N - 1, K N (1 + K) u)$ when $K > 0$,
$N \ge 1$, $u \ge 0$, $(1 + K) u \le 1$, and $K N (1 + K) u \le 1$. -/
private theorem ricianMRC_kernel_bounds {K u : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N)
    (hu : 0 ≤ u) (hau : (1 + K) * u ≤ 1) (hbNu : K * (N : ℝ) * (1 + K) * u ≤ 1) :
    1 + ((1 + K) * (K - 1)) * u - ((1 + K) * (K * (1 + K))) * u ^ 2 ≤
        Real.exp (-((1 + K) * u)) * besselISeries (N - 1) (K * (N : ℝ) * (1 + K) * u) ∧
      Real.exp (-((1 + K) * u)) * besselISeries (N - 1) (K * (N : ℝ) * (1 + K) * u) ≤
        1 + ((1 + K) * (K - 1)) * u +
          (mrcTailConst * (K * (N : ℝ) * (1 + K)) ^ 2 +
            (1 + K) ^ 2 * (2 + mrcTailConst)) * u ^ 2 := by
  set a : ℝ := 1 + K; set b : ℝ := K * (1 + K)
  set bN : ℝ := K * (N : ℝ) * (1 + K); set M : ℝ := mrcTailConst
  have hM : 0 ≤ M := mrcTailConst_nonneg
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : bN * u / (((N - 1 : ℕ) : ℝ) + 1) = b * u := by
    rw [show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by rw [Nat.cast_sub hN]; push_cast; ring]
    dsimp [bN, b]; field_simp [hN_pos.ne']
  have hexp_lo := mrc_one_sub_le_exp_neg (a * u)
  have hexp_hi := mrc_exp_neg_le_one_sub_add_sq (by dsimp [a]; positivity : 0 ≤ a * u)
  have hbNu0 : 0 ≤ bN * u := by dsimp [bN]; positivity
  have hbes_lo : 1 + b * u ≤ besselISeries (N - 1) (bN * u) := by
    simpa only [hdiv] using one_add_div_le_besselISeries (N - 1) hbNu0
  have hbes_hi : besselISeries (N - 1) (bN * u) ≤ 1 + b * u + M * (bN * u) ^ 2 := by
    simpa only [hdiv] using besselISeries_le (N - 1) hbNu0 hbNu
  have hba : b - a = (1 + K) * (K - 1) := by dsimp [a, b]; ring
  have hbu : b * u ≤ 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have : b * u ≤ bN * u := by dsimp [b, bN]; nlinarith [show 0 ≤ K * (1 + K) * u by positivity]
    linarith
  constructor
  · calc 1 + ((1 + K) * (K - 1)) * u - (a * b) * u ^ 2 = (1 - a * u) * (1 + b * u) := by
          rw [← hba]; ring
      _ ≤ Real.exp (-(a * u)) * besselISeries (N - 1) (bN * u) :=
          mul_le_mul hexp_lo hbes_lo (by dsimp [b]; positivity) (Real.exp_nonneg _)
  · have hbes_nn : 0 ≤ besselISeries (N - 1) (bN * u) := le_trans (by dsimp [b]; positivity) hbes_lo
    have hmul : Real.exp (-(a * u)) * besselISeries (N - 1) (bN * u) ≤
        (1 - a * u + (a * u) ^ 2) * (1 + b * u + M * (bN * u) ^ 2) :=
      mul_le_mul hexp_hi hbes_hi hbes_nn (by nlinarith [sq_nonneg (a * u)])
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have h1 : (1 - a * u) * (M * bN ^ 2 * u ^ 2) ≤ M * bN ^ 2 * u ^ 2 := by
      nlinarith [show 0 ≤ M * bN ^ 2 * u ^ 2 by positivity, show 0 ≤ a * u by positivity]
    have h2 : (a * u) ^ 2 * (1 + b * u + M * (bN * u) ^ 2) ≤ a ^ 2 * (2 + M) * u ^ 2 := by
      have hsq : (bN * u) ^ 2 ≤ 1 := by nlinarith [show 0 ≤ bN * u by dsimp [bN]; positivity]
      have hf : 1 + b * u + M * (bN * u) ^ 2 ≤ 2 + M := by nlinarith
      rw [show (a * u) ^ 2 = a ^ 2 * u ^ 2 by ring]; nlinarith [sq_nonneg u]
    have h_ab : 0 ≤ a * b * u ^ 2 := by positivity
    linarith [show (1 - a * u + (a * u) ^ 2) * (1 + b * u + M * (bN * u) ^ 2) =
      1 + (b - a) * u - a * b * u ^ 2 + (1 - a * u) * (M * bN ^ 2 * u ^ 2) +
        (a * u) ^ 2 * (1 + b * u + M * (bN * u) ^ 2) by ring]

/-- Smooth function coinciding with `ricianMRCPDF K N` on $[0, \infty)$. -/
private def ricianMRCPDFSmooth (K : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ((1 + K) ^ N * Real.exp (-K * (N : ℝ)) / (((N - 1).factorial : ℝ))) *
    (u ^ (N - 1) * (Real.exp (-((1 + K) * u)) * besselISeries (N - 1) (K * (N : ℝ) * (1 + K) * u)))

private theorem continuous_ricianMRCPDFSmooth (K : ℝ) (N : ℕ) :
    Continuous (ricianMRCPDFSmooth K N) := by
  unfold ricianMRCPDFSmooth
  exact continuous_const.mul ((continuous_pow (N - 1)).mul
    ((Real.continuous_exp.comp (by fun_prop)).mul
      ((continuous_besselISeries (N - 1)).comp (by fun_prop))))

/-- For $K > 0$, $N \ge 1$, and $y > 0$, the $N$-branch MRC Rician CDF is strictly positive. -/
theorem ricianMRCCDF_pos {K y : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N) (hy : 0 < y) :
    0 < ricianMRCCDF K N y := by
  rw [ricianMRCCDF_eq_fadingCDF hK hN hy.le, fadingCDF_def]
  have hcongr : (∫ u in (0 : ℝ)..y, ricianMRCPDF K N u) =
      ∫ u in (0 : ℝ)..y, ricianMRCPDFSmooth K N u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hy.le] at hu; exact ricianMRCPDF_eq_mul_besselISeries hK hN hu.1
  rw [hcongr]
  set α : ℝ := (1 + K) ^ N * Real.exp (-K * (N : ℝ)) / (((N - 1).factorial : ℝ))
  set c : ℝ := α * Real.exp (-((1 + K) * y))
  have hK1 : 0 < 1 + K := by linarith
  have hfac : (0 : ℝ) < ((N - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (N - 1))
  have hα : 0 < α := by dsimp [α]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hle : (∫ u in (0 : ℝ)..y, c * u ^ (N - 1)) ≤
      ∫ u in (0 : ℝ)..y, ricianMRCPDFSmooth K N u := by
    refine intervalIntegral.integral_mono_on hy.le
      ((by fun_prop : Continuous (fun u : ℝ ↦ c * u ^ (N - 1))).intervalIntegrable 0 y)
      ((continuous_ricianMRCPDFSmooth K N).intervalIntegrable 0 y) (fun u hu ↦ ?_)
    dsimp [ricianMRCPDFSmooth, c]
    have hexp : Real.exp (-((1 + K) * y)) ≤ Real.exp (-((1 + K) * u)) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.2])
    have hbes : 1 ≤ besselISeries (N - 1) (K * (N : ℝ) * (1 + K) * u) := by
      have hu0 : 0 ≤ u := hu.1
      have h1 := one_add_div_le_besselISeries (N - 1)
        (x := K * (N : ℝ) * (1 + K) * u) (by positivity)
      have h2 : 0 ≤ K * (N : ℝ) * (1 + K) * u / (((N - 1 : ℕ) : ℝ) + 1) := by positivity
      linarith
    rw [show α * Real.exp (-((1 + K) * y)) * u ^ (N - 1) =
        α * (u ^ (N - 1) * (Real.exp (-((1 + K) * y)) * 1)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul hexp hbes zero_le_one (Real.exp_nonneg _)) (pow_nonneg hu.1 _)) hα.le
  have hint_pow : (∫ u in (0 : ℝ)..y, c * u ^ (N - 1)) = c * (y ^ N / (N : ℝ)) := by
    rw [intervalIntegral.integral_const_mul]
    simpa only [zero_mul, add_zero, zero_div] using
      congrArg (c * ·) (integral_pow_quadratic hN 0 0 y)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (mul_pos hc (div_pos (pow_pos hy N) hN_pos)) (hint_pow ▸ hle)

/-- For $K > 0$, $N \ge 1$, $W_{\mathrm{th}} > 0$, and $\Omega_0 > 0$, the $N$-branch MRC Rician
operational diversity order $\delta_{\mathrm{Rice}}^{\mathrm{MRC}}$ is strictly positive. -/
theorem ricianMRCODO_pos {K WTh Ω₀ : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N) (hW : 0 < WTh)
    (hΩ₀ : 0 < Ω₀) :
    0 < ricianMRCODO K N WTh Ω₀ := by
  rw [← operationalDiversityOrder_ricianMRC_eq]
  exact operationalDiversityOrder_pos hW hΩ₀ (ricianMRCPDF_pos hK hN (div_pos hW hΩ₀))
    (ricianMRCCDF_pos hK hN (div_pos hW hΩ₀))

/-- For $K > 0$, $N \ge 1$, and $y > 0$, the $N$-branch MRC Rician CDF
$F_{\mathrm{Rice}}^{\mathrm{MRC}}(K, N, \cdot)$ has derivative
$f_{\mathrm{Rice}}^{\mathrm{MRC}}(K, N, y)$ at $y$. -/
theorem hasDerivAt_ricianMRCCDF {K y : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N) (hy : 0 < y) :
    HasDerivAt (ricianMRCCDF K N) (ricianMRCPDF K N y) y := by
  have hderiv_smooth :
      HasDerivAt (fadingCDF (ricianMRCPDFSmooth K N) 0) (ricianMRCPDF K N y) y := by
    rw [ricianMRCPDF_eq_mul_besselISeries hK hN hy.le]
    exact hasDerivAt_fadingCDF (continuous_ricianMRCPDFSmooth K N) 0 y
  refine hderiv_smooth.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with u hu
  rw [ricianMRCCDF_eq_fadingCDF hK hN hu.le, fadingCDF_def, fadingCDF_def]
  exact intervalIntegral.integral_congr fun v hv ↦ by
    rw [Set.uIcc_of_le hu.le] at hv; exact ricianMRCPDF_eq_mul_besselISeries hK hN hv.1

/-- Lemma 1 instantiated to $N$-branch MRC under Rician fading ($K > 0$, $N \ge 1$,
$W_{\mathrm{th}} > 0$, $\Omega_0 > 0$, $\Omega > 0$): exponentiating the first-order decibel
linear approximation of the log-outage probability yields the $N$-branch MRC Rician ODO
power-law approximation. -/
theorem rpow_ten_linearApprox_ricianMRC_eq {K WTh Ω₀ Ω : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N)
    (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω) :
    (10 : ℝ) ^
        linearApprox (logOutageProbDB (ricianMRCCDF K N) WTh)
          (RadioPropagation.toDecibel Ω) (RadioPropagation.toDecibel Ω₀) =
      odoOutageApprox (ricianMRCPDF K N) (ricianMRCCDF K N) WTh Ω₀ Ω :=
  rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox
    (hasDerivAt_ricianMRCCDF hK hN (div_pos hW hΩ₀)) hΩ₀ hΩ
    (ricianMRCCDF_pos hK hN (div_pos hW hΩ₀))

/-- Combined polynomial bounds on $y f_{\mathrm{Rice}}^{\mathrm{MRC}}(K, N, y)$ and
$F_{\mathrm{Rice}}^{\mathrm{MRC}}(K, N, y)$ for $K > 0$, $N \ge 1$, $y \ge 0$,
$(1 + K) y \le 1$, and $K N (1 + K) y \le 1$. -/
private theorem ricianMRC_pdf_cdf_bounds {K y : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N)
    (hy : 0 ≤ y) (hay : (1 + K) * y ≤ 1) (hbNy : K * (N : ℝ) * (1 + K) * y ≤ 1) :
    let α : ℝ := (1 + K) ^ N * Real.exp (-K * (N : ℝ)) / (((N - 1).factorial : ℝ))
    let d : ℝ := (1 + K) * (K - 1)
    let C₁ : ℝ := (1 + K) * (K * (1 + K))
    let C₂ : ℝ := mrcTailConst * (K * (N : ℝ) * (1 + K)) ^ 2 + (1 + K) ^ 2 * (2 + mrcTailConst)
    α * (y ^ N + d * y ^ (N + 1) - C₁ * y ^ (N + 2)) ≤ y * ricianMRCPDF K N y ∧
      y * ricianMRCPDF K N y ≤ α * (y ^ N + d * y ^ (N + 1) + C₂ * y ^ (N + 2)) ∧
      α * (y ^ N / (N : ℝ) + d / ((N : ℝ) + 1) * y ^ (N + 1) -
          C₁ / ((N : ℝ) + 2) * y ^ (N + 2)) ≤ ricianMRCCDF K N y ∧
      ricianMRCCDF K N y ≤ α * (y ^ N / (N : ℝ) + d / ((N : ℝ) + 1) * y ^ (N + 1) +
          C₂ / ((N : ℝ) + 2) * y ^ (N + 2)) := by
  intro α d C₁ C₂
  set a : ℝ := 1 + K; set bN : ℝ := K * (N : ℝ) * (1 + K)
  set g : ℝ → ℝ := fun u ↦ Real.exp (-(a * u)) * besselISeries (N - 1) (bN * u)
  have hK1 : 0 < 1 + K := by linarith
  have hfac : (0 : ℝ) < ((N - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (N - 1))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hbN0 : 0 ≤ K * (N : ℝ) * (1 + K) := by positivity
  have hgy := ricianMRC_kernel_bounds hK hN hy hay hbNy
  have hpow_y : y * y ^ (N - 1) = y ^ N := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
  have hpdf_y : y * ricianMRCPDF K N y = α * (y ^ N * g y) := by
    rw [ricianMRCPDF_eq_mul_besselISeries hK hN hy]; dsimp [α, g, a, bN]; rw [← hpow_y]; ring
  have hpow_N : y ^ (N + 1) = y ^ N * y ∧ y ^ (N + 2) = y ^ N * y ^ 2 :=
    ⟨pow_succ y N, by rw [← pow_add]⟩
  have hpdf_lo : α * (y ^ N + d * y ^ (N + 1) - C₁ * y ^ (N + 2)) ≤ y * ricianMRCPDF K N y := by
    rw [hpdf_y, hpow_N.1, hpow_N.2, show y ^ N + d * (y ^ N * y) - C₁ * (y ^ N * y ^ 2) =
        y ^ N * (1 + d * y - C₁ * y ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgy.1 (pow_nonneg hy N)) hα
  have hpdf_hi : y * ricianMRCPDF K N y ≤ α * (y ^ N + d * y ^ (N + 1) + C₂ * y ^ (N + 2)) := by
    rw [hpdf_y, hpow_N.1, hpow_N.2, show y ^ N + d * (y ^ N * y) + C₂ * (y ^ N * y ^ 2) =
        y ^ N * (1 + d * y + C₂ * y ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgy.2 (pow_nonneg hy N)) hα
  have hhg_cont : Continuous (fun u : ℝ ↦ u ^ (N - 1) * g u) := (continuous_pow (N - 1)).mul
    ((Real.continuous_exp.comp (by fun_prop)).mul ((continuous_besselISeries _).comp (by fun_prop)))
  have hcdf_eq : ricianMRCCDF K N y = α * ∫ u in (0 : ℝ)..y, u ^ (N - 1) * g u := by
    rw [ricianMRCCDF_eq_fadingCDF hK hN hy, fadingCDF_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hy] at hu; exact ricianMRCPDF_eq_mul_besselISeries hK hN hu.1
  have hpow_u : ∀ u : ℝ, u ^ N = u ^ (N - 1) * u ∧ u ^ (N + 1) = u ^ (N - 1) * u ^ 2 := fun u ↦
    ⟨by rw [← pow_succ, Nat.sub_add_cancel hN], by rw [← pow_add, show N - 1 + 2 = N + 1 by omega]⟩
  have hcdf_lo : α * (y ^ N / (N : ℝ) + d / ((N : ℝ) + 1) * y ^ (N + 1) -
      C₁ / ((N : ℝ) + 2) * y ^ (N + 2)) ≤ ricianMRCCDF K N y := by
    rw [hcdf_eq]; refine mul_le_mul_of_nonneg_left ?_ hα
    have hq : (∫ u in (0 : ℝ)..y, (u ^ (N - 1) + d * u ^ N - C₁ * u ^ (N + 1))) =
        y ^ N / (N : ℝ) + d / ((N : ℝ) + 1) * y ^ (N + 1) - C₁ / ((N : ℝ) + 2) * y ^ (N + 2) := by
      simpa [sub_eq_add_neg, neg_div, neg_mul] using integral_pow_quadratic hN d (-C₁) y
    rw [← hq]
    refine intervalIntegral.integral_mono_on hy
      ((by fun_prop : Continuous fun u : ℝ ↦
          u ^ (N - 1) + d * u ^ N - C₁ * u ^ (N + 1)).intervalIntegrable 0 y)
      (hhg_cont.intervalIntegrable 0 y) (fun u hu ↦ ?_)
    have hgu := (ricianMRC_kernel_bounds hK hN hu.1
      (le_trans (mul_le_mul_of_nonneg_left hu.2 hK1.le) hay)
      (le_trans (mul_le_mul_of_nonneg_left hu.2 hbN0) hbNy)).1
    rw [(hpow_u u).1, (hpow_u u).2,
      show u ^ (N - 1) + d * (u ^ (N - 1) * u) - C₁ * (u ^ (N - 1) * u ^ 2) =
        u ^ (N - 1) * (1 + d * u - C₁ * u ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hgu (pow_nonneg hu.1 (N - 1))
  have hcdf_hi : ricianMRCCDF K N y ≤ α * (y ^ N / (N : ℝ) + d / ((N : ℝ) + 1) * y ^ (N + 1) +
      C₂ / ((N : ℝ) + 2) * y ^ (N + 2)) := by
    rw [hcdf_eq]; refine mul_le_mul_of_nonneg_left ?_ hα
    rw [← integral_pow_quadratic hN d C₂ y]
    refine intervalIntegral.integral_mono_on hy (hhg_cont.intervalIntegrable 0 y)
      ((by fun_prop : Continuous fun u : ℝ ↦
          u ^ (N - 1) + d * u ^ N + C₂ * u ^ (N + 1)).intervalIntegrable 0 y) (fun u hu ↦ ?_)
    have hgu := (ricianMRC_kernel_bounds hK hN hu.1
      (le_trans (mul_le_mul_of_nonneg_left hu.2 hK1.le) hay)
      (le_trans (mul_le_mul_of_nonneg_left hu.2 hbN0) hbNy)).2
    rw [(hpow_u u).1, (hpow_u u).2,
      show u ^ (N - 1) + d * (u ^ (N - 1) * u) + C₂ * (u ^ (N - 1) * u ^ 2) =
        u ^ (N - 1) * (1 + d * u + C₂ * u ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hgu (pow_nonneg hu.1 (N - 1))
  exact ⟨hpdf_lo, hpdf_hi, hcdf_lo, hcdf_hi⟩

/-- **Section IV-B, Observation (i) for MRC**: For any $K > 0$, $N \ge 1$, and
$W_{\mathrm{th}} > 0$, the $N$-branch MRC Rician operational diversity order
$\delta_{\mathrm{Rice}}^{\mathrm{MRC}}$ converges to the full diversity order $N$ as
$\Omega_0 \to \infty$. -/
theorem tendsto_ricianMRCODO_atTop {K WTh : ℝ} {N : ℕ} (hK : 0 < K) (hN : 1 ≤ N)
    (hW : 0 < WTh) :
    Tendsto (ricianMRCODO K N WTh) atTop (nhds (N : ℝ)) := by
  set α : ℝ := (1 + K) ^ N * Real.exp (-K * (N : ℝ)) / (((N - 1).factorial : ℝ))
  set a : ℝ := 1 + K; set bN : ℝ := K * (N : ℝ) * (1 + K); set d : ℝ := (1 + K) * (K - 1)
  set C₁ : ℝ := (1 + K) * (K * (1 + K))
  set C₂ : ℝ := mrcTailConst * bN ^ 2 + a ^ 2 * (2 + mrcTailConst)
  have hK1 : 0 < a := by dsimp [a]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < ((N - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (N - 1))
  have hα : 0 < α := by dsimp [α]; positivity
  set B : ℝ := max a bN
  have hev : ∀ᶠ Ω₀ in atTop, 0 < WTh / Ω₀ ∧ a * (WTh / Ω₀) ≤ 1 ∧ bN * (WTh / Ω₀) ≤ 1 := by
    filter_upwards [eventually_gt_atTop (WTh * B)] with Ω₀ hΩ₀
    have hΩ₀_pos : 0 < Ω₀ := lt_trans (mul_pos hW (lt_of_lt_of_le hK1 (le_max_left _ _))) hΩ₀
    have hyB : (WTh / Ω₀) * B < 1 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hΩ₀_pos, one_mul]; exact hΩ₀
    exact ⟨div_pos hW hΩ₀_pos, by have := le_max_left a bN; nlinarith [div_pos hW hΩ₀_pos],
      by have := le_max_right a bN; nlinarith [div_pos hW hΩ₀_pos]⟩
  have hy_t : Tendsto (fun Ω₀ : ℝ ↦ WTh / Ω₀) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hpow : ∀ y : ℝ, y ^ (N + 1) = y ^ N * y ∧ y ^ (N + 2) = y ^ N * y ^ 2 := fun y ↦
    ⟨pow_succ y N, by rw [← pow_add]⟩
  have hnum : Tendsto (fun Ω₀ : ℝ ↦
      (WTh / Ω₀) * ricianMRCPDF K N (WTh / Ω₀) / (α * (WTh / Ω₀) ^ N)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using ((hy_t.const_mul d).const_add 1).sub ((hy_t.pow 2).const_mul C₁))
      (by simpa using ((hy_t.const_mul d).const_add 1).add ((hy_t.pow 2).const_mul C₂))
      (hev.mono fun Ω₀ ⟨hy, ha, hb⟩ ↦ ?_) (hev.mono fun Ω₀ ⟨hy, ha, hb⟩ ↦ ?_)
    · have hlo := (ricianMRC_pdf_cdf_bounds hK hN hy.le ha hb).1
      rw [(hpow _).1, (hpow _).2] at hlo; rw [le_div_iff₀ (mul_pos hα (pow_pos hy N))]
      dsimp only [α, d, C₁]; linarith
    · have hhi := (ricianMRC_pdf_cdf_bounds hK hN hy.le ha hb).2.1
      rw [(hpow _).1, (hpow _).2] at hhi; rw [div_le_iff₀ (mul_pos hα (pow_pos hy N))]
      dsimp only [α, d, C₂, a, bN]; linarith
  have hden : Tendsto (fun Ω₀ : ℝ ↦
      ricianMRCCDF K N (WTh / Ω₀) / (α * (WTh / Ω₀) ^ N)) atTop (nhds (1 / (N : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (((hy_t.const_mul (d / ((N : ℝ) + 1))).const_add (1 / (N : ℝ))).sub
          ((hy_t.pow 2).const_mul (C₁ / ((N : ℝ) + 2)))))
      (by simpa using (((hy_t.const_mul (d / ((N : ℝ) + 1))).const_add (1 / (N : ℝ))).add
          ((hy_t.pow 2).const_mul (C₂ / ((N : ℝ) + 2)))))
      (hev.mono fun Ω₀ ⟨hy, ha, hb⟩ ↦ ?_) (hev.mono fun Ω₀ ⟨hy, ha, hb⟩ ↦ ?_)
    · have hlo := (ricianMRC_pdf_cdf_bounds hK hN hy.le ha hb).2.2.1
      rw [(hpow _).1, (hpow _).2] at hlo; rw [le_div_iff₀ (mul_pos hα (pow_pos hy N))]
      dsimp only [α, d, C₁]; exact le_trans (le_of_eq (by ring)) hlo
    · have hhi := (ricianMRC_pdf_cdf_bounds hK hN hy.le ha hb).2.2.2
      rw [(hpow _).1, (hpow _).2] at hhi; rw [div_le_iff₀ (mul_pos hα (pow_pos hy N))]
      dsimp only [α, d, C₂, a, bN]; exact le_trans hhi (le_of_eq (by ring))
  have hquot := Filter.Tendsto.div hnum hden (one_div_ne_zero hN_pos.ne')
  rw [one_div_one_div] at hquot
  refine hquot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun Ω₀ hΩ₀ ↦ ?_)
  have hden_ne : α * (WTh / Ω₀) ^ N ≠ 0 := (mul_pos hα (pow_pos (div_pos hW hΩ₀) N)).ne'
  dsimp only [Pi.div_apply]
  rw [← operationalDiversityOrder_ricianMRC_eq, operationalDiversityOrder_def,
    div_div_div_cancel_right₀ hden_ne, mul_div_assoc]

/-- **Section IV-B, Observation (iii) for MRC**: Under a dominant line-of-sight component ($K > 1$),
$N \ge 1$, and $W_{\mathrm{th}} > 0$, the $N$-branch MRC Rician operational diversity order
exceeds the asymptotic diversity order $N$ for all sufficiently large operating powers $\Omega_0$.
-/
theorem eventually_gt_nat_ricianMRCODO_atTop {K WTh : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : 1 < K)
    (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop, (N : ℝ) < ricianMRCODO K N WTh Ω₀ := by
  have hK0 : 0 < K := by linarith
  set α : ℝ := (1 + K) ^ N * Real.exp (-K * (N : ℝ)) / (((N - 1).factorial : ℝ))
  set a : ℝ := 1 + K; set bN : ℝ := K * (N : ℝ) * (1 + K); set d : ℝ := (1 + K) * (K - 1)
  set C₁ : ℝ := (1 + K) * (K * (1 + K))
  set C₂ : ℝ := mrcTailConst * bN ^ 2 + a ^ 2 * (2 + mrcTailConst)
  set C : ℝ := C₁ + (N : ℝ) * (C₂ / ((N : ℝ) + 2))
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 < d := by dsimp [d]; nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfac : (0 : ℝ) < ((N - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (N - 1))
  have hα : 0 < α := by dsimp [α]; positivity
  have hdN : 0 < d / ((N : ℝ) + 1) := div_pos hd hN1_pos
  set B : ℝ := max a (max bN ((C + 1) / (d / ((N : ℝ) + 1))))
  filter_upwards [eventually_gt_atTop (WTh * B)] with Ω₀ hΩ₀
  have hΩ₀_pos : 0 < Ω₀ := lt_trans (mul_pos hW (lt_of_lt_of_le ha (le_max_left _ _))) hΩ₀
  set y : ℝ := WTh / Ω₀; have hy_pos : 0 < y := div_pos hW hΩ₀_pos
  have hyB : y * B < 1 := by
    dsimp [y]; rw [div_mul_eq_mul_div, div_lt_iff₀ hΩ₀_pos, one_mul]; exact hΩ₀
  have hay : a * y ≤ 1 := by have : a ≤ B := le_max_left _ _; nlinarith
  have hbNy : bN * y ≤ 1 := by
    have : bN ≤ B := le_trans (le_max_left _ _) (le_max_right _ _); nlinarith
  have hy_small : C * y < d / ((N : ℝ) + 1) := by
    have hle : (C + 1) / (d / ((N : ℝ) + 1)) ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : y * ((C + 1) / (d / ((N : ℝ) + 1))) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hy_pos.le) hyB
    rw [← mul_div_assoc, div_lt_iff₀ hdN, one_mul] at h1; nlinarith
  have hb := ricianMRC_pdf_cdf_bounds hK0 hN hy_pos.le hay hbNy
  have hN_cdf_hi := mul_le_mul_of_nonneg_left hb.2.2.2 hN_pos.le
  have hdiff_id : α * (y ^ N + d * y ^ (N + 1) - C₁ * y ^ (N + 2)) -
        (N : ℝ) * (α * (y ^ N / (N : ℝ) + d / ((N : ℝ) + 1) * y ^ (N + 1) +
          C₂ / ((N : ℝ) + 2) * y ^ (N + 2))) = α * y ^ (N + 1) * (d / ((N : ℝ) + 1) - C * y) := by
    dsimp [C]; rw [show y ^ (N + 2) = y ^ (N + 1) * y by rw [pow_succ]]
    field_simp [hN_pos.ne', hN1_pos.ne']; ring
  have hpos_diff : 0 < α * y ^ (N + 1) * (d / ((N : ℝ) + 1) - C * y) :=
    mul_pos (mul_pos hα (pow_pos hy_pos (N + 1))) (by linarith)
  rw [← operationalDiversityOrder_ricianMRC_eq, operationalDiversityOrder_def,
    ← mul_div_assoc, lt_div_iff₀ (ricianMRCCDF_pos hK0 hN hy_pos)]
  change (N : ℝ) * ricianMRCCDF K N y < y * ricianMRCPDF K N y; linarith [hb.1]

/-- **Section IV-B, Observation (iii) for MRC (Existential Form)**: Under a dominant line-of-sight
component ($K > 1$), $N \ge 1$, and $W_{\mathrm{th}} > 0$, there exists an operating power
$\Omega_0 > 0$ at which the $N$-branch MRC Rician operational diversity order exceeds $N$. -/
theorem exists_gt_nat_ricianMRCODO {K WTh : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : 1 < K)
    (hW : 0 < WTh) :
    ∃ Ω₀ > 0, (N : ℝ) < ricianMRCODO K N WTh Ω₀ :=
  ((eventually_gt_atTop (0 : ℝ)).and (eventually_gt_nat_ricianMRCODO_atTop hN hK hW)).exists

/-- For $z > 0$ and $N \ge 1$, the modified Bessel functions satisfy
$2 N I_N(z) < z I_{N - 1}(z)$. -/
private theorem two_mul_nat_mul_besselI_lt {z : ℝ} (hz : 0 < z) {N : ℕ} (hN : 1 ≤ N) :
    2 * (N : ℝ) * Real.besselI (N : ℝ) z < z * Real.besselI ((N - 1 : ℕ) : ℝ) z := by
  set n : ℕ := N - 1
  have hL := (Real.hasSum_besselI_natCast N z).mul_left (N : ℝ)
  have hR := (Real.hasSum_besselI_natCast n z).mul_left (z / 2)
  have hterm : ∀ j : ℕ,
      (z / 2) * ((z / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))) =
      ((z / 2) ^ (2 * j + N) / ((j.factorial : ℝ) * ((j + N).factorial : ℝ))) *
        ((j + N : ℕ) : ℝ) := fun j ↦ by
    have h1 : j + N = (j + n) + 1 := by omega
    have hfac : ((j + N).factorial : ℝ) = ((j + N : ℕ) : ℝ) * ((j + n).factorial : ℝ) := by
      rw [h1, Nat.factorial_succ, Nat.cast_mul]
    have hpow : (z / 2) * (z / 2) ^ (2 * j + n) = (z / 2) ^ (2 * j + N) := by
      rw [show 2 * j + N = (2 * j + n) + 1 by omega, pow_succ']
    have hjN : ((j + N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac, ← hpow]; field_simp [hjN]
  have hlt : (N : ℝ) * Real.besselI (N : ℝ) z < (z / 2) * Real.besselI (n : ℝ) z := by
    refine hasSum_lt (i := 1) (fun j ↦ ?_) ?_ hL hR
    · rw [hterm j, mul_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left N j)) (by positivity)
    · rw [hterm 1, mul_comm (N : ℝ)]
      have hpos : 0 < (z / 2) ^ (2 * 1 + N) /
          (((1 : ℕ).factorial : ℝ) * (((1 + N : ℕ).factorial : ℝ))) := by positivity
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) hpos
  linarith

/-- **Section IV-B, Fig. 3 ($0 < K \le 1$) for MRC**: For $0 < K \le 1$, $N \ge 1$,
$W_{\mathrm{th}} > 0$, and $\Omega_0 > 0$, the $N$-branch MRC Rician operational diversity order
stays strictly below the asymptotic diversity order $N$. -/
theorem ricianMRCODO_lt_nat {K WTh Ω₀ : ℝ} {N : ℕ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    (hN : 1 ≤ N) (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) :
    ricianMRCODO K N WTh Ω₀ < (N : ℝ) := by
  have hK1_pos : 0 < 1 + K := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < ((N - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set a : ℝ := 1 + K; set bN : ℝ := K * (N : ℝ) * (1 + K)
  set g : ℝ → ℝ := fun u ↦ Real.exp (-(a * u)) * besselISeries (N - 1) (bN * u)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (by fun_prop)).mul ((continuous_besselISeries _).comp (by fun_prop))
  have hbN_pos : 0 < bN := by dsimp [bN]; positivity
  have hg_eq : ∀ {t : ℝ}, 0 < t → besselISeries (N - 1) (bN * t) =
      ((N - 1).factorial : ℝ) * ((2 * Real.sqrt (bN * t) / 2) ^ (-((N - 1 : ℕ) : ℝ)) *
        Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (bN * t))) := by
    intro t ht
    have hcancel : Real.sqrt (bN * t) ^ (-((N - 1 : ℕ) : ℝ)) *
        Real.sqrt (bN * t) ^ ((N - 1 : ℕ) : ℝ) = 1 := by
      rw [← Real.rpow_add (Real.sqrt_pos.mpr (mul_pos hbN_pos ht)), neg_add_cancel, Real.rpow_zero]
    rw [besselI_two_mul_sqrt_eq (N - 1) (mul_pos hbN_pos ht).le,
      mul_div_cancel_left₀ _ two_ne_zero, ← Real.rpow_natCast (Real.sqrt (bN * t)) (N - 1)]
    symm; calc _ = (((N - 1).factorial : ℝ) / ((N - 1).factorial : ℝ)) *
        (Real.sqrt (bN * t) ^ (-((N - 1 : ℕ) : ℝ)) * Real.sqrt (bN * t) ^ ((N - 1 : ℕ) : ℝ)) *
        besselISeries (N - 1) (bN * t) := by ring
      _ = _ := by rw [div_self hfac_pos.ne', hcancel, one_mul, one_mul]
  have hg_anti : StrictAntiOn g (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hg_cont.continuousOn (fun u hu ↦ ?_)
    have hu_pos : 0 < u := by simpa only [interior_Ici, Set.mem_Ioi] using hu
    set z : ℝ := 2 * Real.sqrt (bN * u); have hz_pos : 0 < z := by positivity
    have hφ := Real.hasDerivAt_rpow_neg_mul_besselI ((N - 1 : ℕ) : ℝ) hz_pos.ne'
    rw [show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by rw [Nat.cast_sub hN, Nat.cast_one]; ring] at hφ
    have hz_deriv : HasDerivAt (fun t ↦ 2 * Real.sqrt (bN * t)) (2 * (bN / z)) u :=
      ((((hasDerivAt_id' u).const_mul bN).sqrt (mul_pos hbN_pos hu_pos).ne').const_mul
        2).congr_deriv (by dsimp [z]; ring)
    have hser : HasDerivAt (fun t ↦ besselISeries (N - 1) (bN * t))
        (((N - 1).factorial : ℝ) * ((z / 2) ^ (-((N - 1 : ℕ) : ℝ)) * Real.besselI (N : ℝ) z) *
          (2 * (bN / z))) u := by
      refine (((hφ.comp u hz_deriv).const_mul ((N - 1).factorial : ℝ)).congr_of_eventuallyEq
        ?_).congr_deriv (by ring)
      exact (eventually_gt_nhds hu_pos).mono fun t ht ↦ hg_eq ht
    have hexp : HasDerivAt (fun t ↦ Real.exp (-(a * t))) (-a * Real.exp (-(a * u))) u :=
      (((hasDerivAt_id' u).const_mul (-a)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by ring)).exp.congr_deriv (by ring)
    have hg_deriv : HasDerivAt g _ u := hexp.mul hser
    rw [hg_deriv.deriv, hg_eq hu_pos, show
      -a * Real.exp (-(a * u)) * (((N - 1).factorial : ℝ) *
          ((z / 2) ^ (-((N - 1 : ℕ) : ℝ)) * Real.besselI ((N - 1 : ℕ) : ℝ) z)) +
        Real.exp (-(a * u)) * (((N - 1).factorial : ℝ) *
          ((z / 2) ^ (-((N - 1 : ℕ) : ℝ)) * Real.besselI (N : ℝ) z) * (2 * (bN / z))) =
      (Real.exp (-(a * u)) * ((N - 1).factorial : ℝ) * (z / 2) ^ (-((N - 1 : ℕ) : ℝ)) *
          (a / z)) *
        (2 * K * (N : ℝ) * Real.besselI (N : ℝ) z - z * Real.besselI ((N - 1 : ℕ) : ℝ) z) by
      dsimp [a, bN]; field_simp [hz_pos.ne']; ring]
    have hpre : 0 < Real.exp (-(a * u)) * ((N - 1).factorial : ℝ) *
        (z / 2) ^ (-((N - 1 : ℕ) : ℝ)) * (a / z) := by
      have := Real.rpow_pos_of_pos (half_pos hz_pos) (-((N - 1 : ℕ) : ℝ)); positivity
    have hI := Real.besselI_pos (by linarith : -1 < (N : ℝ)) hz_pos
    have hK_mul : 2 * K * (N : ℝ) * Real.besselI (N : ℝ) z ≤
        2 * (N : ℝ) * Real.besselI (N : ℝ) z := by
      nlinarith [mul_nonneg hN_pos.le hI.le]
    exact mul_neg_of_pos_of_neg hpre
      (sub_neg.mpr (lt_of_le_of_lt hK_mul (two_mul_nat_mul_besselI_lt hz_pos hN)))
  set y : ℝ := WTh / Ω₀; have hy_pos : 0 < y := div_pos hW hΩ₀
  set α : ℝ := (1 + K) ^ N * Real.exp (-K * (N : ℝ)) / (((N - 1).factorial : ℝ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hpdf_y : y * ricianMRCPDF K N y = α * (y ^ N * g y) := by
    rw [ricianMRCPDF_eq_mul_besselISeries hK0 hN hy_pos.le]
    have hpow : y * y ^ (N - 1) = y ^ N := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
    dsimp [α, g, a, bN]; rw [← hpow]; ring
  have hcdf_eq : ricianMRCCDF K N y = α * ∫ u in (0 : ℝ)..y, u ^ (N - 1) * g u := by
    rw [ricianMRCCDF_eq_fadingCDF hK0 hN hy_pos.le, fadingCDF_def,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hy_pos.le] at hu; exact ricianMRCPDF_eq_mul_besselISeries hK0 hN hu.1
  have hint_c : Continuous (fun u : ℝ ↦ u ^ (N - 1) * g u) := (continuous_pow (N - 1)).mul hg_cont
  have hq : ∀ b : ℝ, (∫ u in (0 : ℝ)..b, u ^ (N - 1)) = b ^ N / (N : ℝ) := fun b ↦ by
    simpa only [zero_mul, add_zero, zero_div] using integral_pow_quadratic hN 0 0 b
  have hle1 : (y / 2) ^ N / (N : ℝ) * g (y / 2) ≤ ∫ u in (0 : ℝ)..(y / 2), u ^ (N - 1) * g u := by
    rw [← hq (y / 2), ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun u : ℝ ↦ u ^ (N - 1) * g (y / 2)).intervalIntegrable 0 (y / 2))
      (hint_c.intervalIntegrable 0 (y / 2)) (fun u hu ↦ mul_le_mul_of_nonneg_left
        (hg_anti.antitoneOn hu.1 (by linarith : (0 : ℝ) ≤ y / 2) hu.2) (pow_nonneg hu.1 _))
  have hle2 : (y ^ N / (N : ℝ) - (y / 2) ^ N / (N : ℝ)) * g y ≤
      ∫ u in (y / 2)..y, u ^ (N - 1) * g u := by
    have hsub : (∫ u in (y / 2)..y, u ^ (N - 1)) = y ^ N / (N : ℝ) - (y / 2) ^ N / (N : ℝ) := by
      have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((continuous_pow (N - 1)).intervalIntegrable 0 (y / 2))
        ((continuous_pow (N - 1)).intervalIntegrable (y / 2) y)
      rw [hq y, hq (y / 2)] at this; linarith
    rw [← hsub, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun u : ℝ ↦ u ^ (N - 1) * g y).intervalIntegrable (y / 2) y)
      (hint_c.intervalIntegrable (y / 2) y) (fun u hu ↦ mul_le_mul_of_nonneg_left
        (hg_anti.antitoneOn (by linarith [hu.1] : (0 : ℝ) ≤ u) hy_pos.le hu.2)
        (pow_nonneg (by linarith [hu.1]) _))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hint_c.intervalIntegrable 0 (y / 2)) (hint_c.intervalIntegrable (y / 2) y)
  have hstrict_int : (y ^ N / (N : ℝ)) * g y < ∫ u in (0 : ℝ)..y, u ^ (N - 1) * g u := by
    have := mul_lt_mul_of_pos_left
      (hg_anti (by linarith : (0 : ℝ) ≤ y / 2) hy_pos.le (by linarith))
      (div_pos (pow_pos (half_pos hy_pos) N) hN_pos)
    rw [sub_mul] at hle2; linarith
  rw [← operationalDiversityOrder_ricianMRC_eq, operationalDiversityOrder_def, ← mul_div_assoc,
    div_lt_iff₀ (ricianMRCCDF_pos hK0 hN hy_pos)]
  change y * ricianMRCPDF K N y < (N : ℝ) * ricianMRCCDF K N y
  rw [hpdf_y, hcdf_eq]
  have hmul_N := mul_lt_mul_of_pos_left hstrict_int hN_pos
  rw [← mul_assoc, mul_div_cancel₀ _ hN_pos.ne'] at hmul_N
  linarith [mul_lt_mul_of_pos_left hmul_N hα_pos]

/-! ### Normalization Discrepancy for Section IV-B, Eq. (13) -/

/-- The literal printed prefactor
$A_{K, N}^{\mathrm{printed}}(W_{\mathrm{th}}, \Omega_0) =
\left(\frac{1 + K}{\Omega_0}\right)^{(N + 1)/2}
\left(\frac{W_{\mathrm{th}}}{N K}\right)^{(N - 1)/2}
e^{-K N - (1 + K) W_{\mathrm{th}} / \Omega_0}$
as written in Section IV-B, Eq. (13). -/
def ricianMRCPrefactorPrinted (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) : ℝ :=
  ((1 + K) / Ω₀) ^ (((N + 1 : ℕ) : ℝ) / 2) * (WTh / ((N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) *
    Real.exp (-K * (N : ℝ) - (1 + K) * WTh / Ω₀)

theorem ricianMRCPrefactorPrinted_def (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) :
    ricianMRCPrefactorPrinted K N WTh Ω₀ =
      ((1 + K) / Ω₀) ^ (((N + 1 : ℕ) : ℝ) / 2) *
        (WTh / ((N : ℝ) * K)) ^ (((N - 1 : ℕ) : ℝ) / 2) *
        Real.exp (-K * (N : ℝ) - (1 + K) * WTh / Ω₀) := rfl

/-- The literal printed $N$-branch MRC Rician operational diversity order formula from
Section IV-B, Eq. (13), using `ricianMRCPrefactorPrinted`. -/
def ricianMRCODOPrinted (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) : ℝ :=
  (WTh / Ω₀) *
    ((ricianMRCPrefactorPrinted K N WTh Ω₀ *
        Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (K * (N : ℝ) * (1 + K) * WTh / Ω₀))) /
      (1 - ProbabilityTheory.marcumQ (N : ℝ)
        (Real.sqrt (2 * K * (N : ℝ))) (Real.sqrt (2 * (1 + K) * WTh / Ω₀))))

theorem ricianMRCODOPrinted_def (K : ℝ) (N : ℕ) (WTh Ω₀ : ℝ) :
    ricianMRCODOPrinted K N WTh Ω₀ =
      (WTh / Ω₀) *
        ((ricianMRCPrefactorPrinted K N WTh Ω₀ *
            Real.besselI ((N - 1 : ℕ) : ℝ) (2 * Real.sqrt (K * (N : ℝ) * (1 + K) * WTh / Ω₀))) /
          (1 - ProbabilityTheory.marcumQ (N : ℝ) (Real.sqrt (2 * K * (N : ℝ)))
            (Real.sqrt (2 * (1 + K) * WTh / Ω₀)))) := rfl

/-- At $N = 1$, the literal printed formula `ricianMRCODOPrinted` equals
$\delta_{\mathrm{Rice}} / \Omega_0$ rather than $\delta_{\mathrm{Rice}}$. -/
theorem ricianMRCODOPrinted_one (K WTh Ω₀ : ℝ) :
    ricianMRCODOPrinted K 1 WTh Ω₀ = ricianODO K WTh Ω₀ / Ω₀ := by
  simp only [ricianMRCODOPrinted_def, ricianMRCPrefactorPrinted_def, ricianODO_def]
  have h1 : (((1 + 1 : ℕ) : ℝ) / 2) = 1 := by norm_num
  have h0 : (((1 - 1 : ℕ) : ℝ) / 2) = 0 := by norm_num
  rw [h1, h0, Real.rpow_one, Real.rpow_zero]
  simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, mul_one]; ring

/-- Counterexample to the literal printed Eq. (13) reduction claim: for $K \ge 0$,
$W_{\mathrm{th}} > 0$, $\Omega_0 > 0$, and $\Omega_0 \ne 1$, the literal printed formula
`ricianMRCODOPrinted K 1 WTh Ω₀` at $N = 1$ does not equal `ricianODO K WTh Ω₀`. -/
theorem ricianMRCODOPrinted_one_ne_ricianODO {K WTh Ω₀ : ℝ} (hK : 0 ≤ K) (hW : 0 < WTh)
    (hΩ₀ : 0 < Ω₀) (hne : Ω₀ ≠ 1) :
    ricianMRCODOPrinted K 1 WTh Ω₀ ≠ ricianODO K WTh Ω₀ := by
  rw [ricianMRCODOPrinted_one K WTh Ω₀]
  have hpos : 0 < ricianODO K WTh Ω₀ := ricianODO_pos hK hW hΩ₀
  intro heq
  have h1 : ricianODO K WTh Ω₀ = ricianODO K WTh Ω₀ * Ω₀ := (div_eq_iff hΩ₀.ne').mp heq
  have h2 : ricianODO K WTh Ω₀ * 1 = ricianODO K WTh Ω₀ * Ω₀ := by linarith
  exact hne (mul_left_cancel₀ hpos.ne' h2).symm

end Papers.arxiv_2405_09336

end
