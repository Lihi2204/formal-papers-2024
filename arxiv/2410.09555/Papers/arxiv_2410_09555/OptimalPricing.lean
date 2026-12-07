module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdoulaye Ndiaye, "Parallel Execution Fee
   Mechanisms", arXiv:2410.09555 (v2), https://arxiv.org/abs/2410.09555. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.MM1Sojourn
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Papers.arxiv_2410_09555.Model

/-!
# Welfare-Maximizing Relative Pricing and $M/M/1$ Isoelastic Approximations

Formalization of Section 4.3 (*Welfare Maximizing Relative Pricing*: Proposition 3, $M/M/1$
exponential delay specialization, Corollary 1, and Corollary 2) and Appendix A (*Expression of
delay costs*) of Abdoulaye Ndiaye, *Parallel Execution Fee Mechanisms* (`arXiv:2410.09555v2`),
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_09555

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {N : ℕ}

/-! ### 1. Proposition 3: Socially Optimal Relative Pricing -/

private theorem hasDerivAt_queueWelfare {M : ParallelQueueMarket N} {i : Fin N}
    {lam V' D' C' : ℝ}
    (hV : HasDerivAt (M.grossValue i) V' lam)
    (hD : HasDerivAt (M.delayDiscount i) D' lam)
    (hC : HasDerivAt (M.delayCost i) C' lam) :
    HasDerivAt (queueWelfare M i)
      (V' * M.delayDiscount i lam + M.grossValue i lam * D' -
        (M.delayCost i lam + lam * C')) lam := by
  have h1 := hV.mul hD
  have h2 := (hasDerivAt_id lam).mul hC
  rw [one_mul] at h2
  convert h1.sub h2 using 1
  · ext x; exact queueWelfare_apply M i x
  · simp

/-- First-order equivalence for the socially optimal relative price in queue `i`:
$W_i'(\lambda_i) = \mu \iff
p_i(\lambda_i) = -V_i(\lambda_i)\overline{D}_i'(\lambda_i) +
\lambda_i\overline{C}_i'(\lambda_i) + \mu$. -/
theorem proposition_three_socially_optimal_relative_price_iff
    {M : ParallelQueueMarket N} {i : Fin N} {lam V' D' C' W' μ : ℝ}
    (hV : HasDerivAt (M.grossValue i) V' lam) (hD : HasDerivAt (M.delayDiscount i) D' lam)
    (hC : HasDerivAt (M.delayCost i) C' lam) (hmarg : M.marginalValue i lam = V')
    (hW : HasDerivAt (queueWelfare M i) W' lam) :
    W' = μ ↔ equilibriumPrice M i lam = -M.grossValue i lam * D' + lam * C' + μ := by
  have hW_eq := hW.unique (hasDerivAt_queueWelfare hV hD hC)
  rw [hW_eq, ← hmarg, equilibriumPrice_apply]
  constructor <;> intro h <;> linarith

/-- Forward direction of Proposition 3: at $W_i'(\lambda_i) = \mu$, the supporting relative price
is $p_i(\lambda_i) = -V_i(\lambda_i)\overline{D}_i'(\lambda_i) +
\lambda_i\overline{C}_i'(\lambda_i) + \mu$. -/
theorem proposition_three_socially_optimal_relative_price
    {M : ParallelQueueMarket N} {i : Fin N} {lam V' D' C' W' μ : ℝ}
    (hV : HasDerivAt (M.grossValue i) V' lam) (hD : HasDerivAt (M.delayDiscount i) D' lam)
    (hC : HasDerivAt (M.delayCost i) C' lam) (hmarg : M.marginalValue i lam = V')
    (hW : HasDerivAt (queueWelfare M i) W' lam) (hfoc : W' = μ) :
    equilibriumPrice M i lam = -M.grossValue i lam * D' + lam * C' + μ :=
  (proposition_three_socially_optimal_relative_price_iff hV hD hC hmarg hW).mp hfoc

/-! ### 2. $M/M/1$ Stationary Delay Expectations and Derivatives -/

/-- Expected additive delay cost $\overline{C}_i(\lambda) = \mathbb{E}[c T]$ under the unit-rate
$M/M/1$ stationary sojourn-time measure `mm1SojournMeasure lam 1`. -/
def mm1LinearDelayCost (c lam : ℝ) : ℝ :=
  ∫ t, c * t ∂ProbabilityTheory.mm1SojournMeasure lam 1

theorem mm1LinearDelayCost_def :
    mm1LinearDelayCost =
      fun c lam ↦ ∫ t, c * t ∂ProbabilityTheory.mm1SojournMeasure lam 1 := by rfl

@[simp]
theorem mm1LinearDelayCost_apply (c lam : ℝ) :
    mm1LinearDelayCost c lam = ∫ t, c * t ∂ProbabilityTheory.mm1SojournMeasure lam 1 := by rfl

/-- Expected multiplicative delay discount $\overline{D}_i(\lambda) = \mathbb{E}[e^{-d T}]$ under
the unit-rate $M/M/1$ stationary sojourn-time measure `mm1SojournMeasure lam 1`. -/
def mm1ExpDelayDiscount (d lam : ℝ) : ℝ :=
  ∫ t, Real.exp (-d * t) ∂ProbabilityTheory.mm1SojournMeasure lam 1

theorem mm1ExpDelayDiscount_def :
    mm1ExpDelayDiscount =
      fun d lam ↦ ∫ t, Real.exp (-d * t) ∂ProbabilityTheory.mm1SojournMeasure lam 1 := by rfl

@[simp]
theorem mm1ExpDelayDiscount_apply (d lam : ℝ) :
    mm1ExpDelayDiscount d lam =
      ∫ t, Real.exp (-d * t) ∂ProbabilityTheory.mm1SojournMeasure lam 1 := by rfl

/-- Closed-form expected linear delay cost $\overline{C}_i(\lambda) = \frac{c}{1 - \lambda}$ for
$0 \le \lambda < 1$. -/
theorem mm1LinearDelayCost_eq {c lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    mm1LinearDelayCost c lam = c / (1 - lam) := by
  rw [mm1LinearDelayCost_apply,
    ProbabilityTheory.integral_const_mul_mm1SojournMeasure hlam0 hlam1 c]

/-- Closed-form expected exponential delay discount
$\overline{D}_i(\lambda) = \frac{1 - \lambda}{1 + d - \lambda}$ for $0 \le \lambda < 1$ and
$d > 0$. -/
theorem mm1ExpDelayDiscount_eq {d lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hd : 0 < d) :
    mm1ExpDelayDiscount d lam = (1 - lam) / (1 + d - lam) := by
  rw [mm1ExpDelayDiscount_apply,
    ProbabilityTheory.integral_exp_neg_mul_mm1SojournMeasure hlam0 hlam1 hd.le]
  ring_nf

/-- Derivative $\frac{d}{d\lambda}\left(\frac{c}{1 - \lambda}\right) = \frac{c}{(1 - \lambda)^2}$
for $\lambda < 1$. -/
theorem hasDerivAt_mm1LinearDelayCost {c lam : ℝ} (hlam1 : lam < 1) :
    HasDerivAt (fun x ↦ c / (1 - x)) (c / (1 - lam) ^ 2) lam := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) lam := by
    convert (hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam) using 1 <;> [rfl; norm_num]
  convert (hsub.inv (sub_ne_zero.mpr hlam1.ne')).const_mul c using 1
  · ext x; exact div_eq_mul_inv c (1 - x)
  · ring

/-- Derivative $\frac{d}{d\lambda}\left(\frac{1 - \lambda}{1 + d - \lambda}\right) =
-\frac{d}{(1 + d - \lambda)^2}$ for $\lambda < 1$ and $d > 0$. -/
theorem hasDerivAt_mm1ExpDelayDiscount {d lam : ℝ} (hlam1 : lam < 1) (hd : 0 < d) :
    HasDerivAt (fun x ↦ (1 - x) / (1 + d - x)) (-d / (1 + d - lam) ^ 2) lam := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) lam := by
    convert (hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam) using 1 <;> [rfl; norm_num]
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + d - x) (-1) lam := by
    convert (hasDerivAt_const lam (1 + d)).sub (hasDerivAt_id lam) using 1 <;> [rfl; norm_num]
  convert hnum.div hden (by linarith : 1 + d - lam ≠ 0) using 1
  ring

/-! ### 3. Isoelastic Specialization and Corollary 1 -/

/-- Isoelastic gross valuation $V_i(\lambda) = \frac{(\lambda / \Lambda)^{1 - 1 / \varepsilon}}
{1 - 1 / \varepsilon}$. -/
def isoelasticGrossValue (Λ ε lam : ℝ) : ℝ :=
  (lam / Λ) ^ (1 - 1 / ε) / (1 - 1 / ε)

theorem isoelasticGrossValue_def :
    isoelasticGrossValue = fun Λ ε lam ↦ (lam / Λ) ^ (1 - 1 / ε) / (1 - 1 / ε) := by rfl

@[simp]
theorem isoelasticGrossValue_apply (Λ ε lam : ℝ) :
    isoelasticGrossValue Λ ε lam = (lam / Λ) ^ (1 - 1 / ε) / (1 - 1 / ε) := by rfl

/-- Exact socially optimal relative price in an $M/M/1$ queue with isoelastic valuation. -/
def mm1IsoelasticOptimalPrice (Λ ε c d μ lam : ℝ) : ℝ :=
  isoelasticGrossValue Λ ε lam * (d / (1 + d - lam) ^ 2) + lam * (c / (1 - lam) ^ 2) + μ

theorem mm1IsoelasticOptimalPrice_def :
    mm1IsoelasticOptimalPrice = fun Λ ε c d μ lam ↦
      isoelasticGrossValue Λ ε lam * (d / (1 + d - lam) ^ 2) + lam * (c / (1 - lam) ^ 2) + μ := by
  rfl

@[simp]
theorem mm1IsoelasticOptimalPrice_apply (Λ ε c d μ lam : ℝ) :
    mm1IsoelasticOptimalPrice Λ ε c d μ lam =
      isoelasticGrossValue Λ ε lam * (d / (1 + d - lam) ^ 2) + lam * (c / (1 - lam) ^ 2) + μ := by
  rfl

/-- High-parallelization small-load approximation to the socially optimal relative price. -/
def approxOptimalPrice (Λ ε c d μ lam : ℝ) : ℝ :=
  isoelasticGrossValue Λ ε lam * (d / (1 + d) ^ 2) + c * lam + μ

theorem approxOptimalPrice_def :
    approxOptimalPrice = fun Λ ε c d μ lam ↦
      isoelasticGrossValue Λ ε lam * (d / (1 + d) ^ 2) + c * lam + μ := by rfl

@[simp]
theorem approxOptimalPrice_apply (Λ ε c d μ lam : ℝ) :
    approxOptimalPrice Λ ε c d μ lam =
      isoelasticGrossValue Λ ε lam * (d / (1 + d) ^ 2) + c * lam + μ := by rfl

/-- Small-load congestion amplification factor
$\max\!\left(\left(\frac{1 + d}{1 + d - \lambda}\right)^2, \frac{1}{(1 - \lambda)^2}\right)$. -/
def smallLoadAmplification (d lam : ℝ) : ℝ :=
  max (((1 + d) / (1 + d - lam)) ^ 2) (1 / (1 - lam) ^ 2)

theorem smallLoadAmplification_def :
    smallLoadAmplification = fun d lam ↦
      max (((1 + d) / (1 + d - lam)) ^ 2) (1 / (1 - lam) ^ 2) := by rfl

@[simp]
theorem smallLoadAmplification_apply (d lam : ℝ) :
    smallLoadAmplification d lam =
      max (((1 + d) / (1 + d - lam)) ^ 2) (1 / (1 - lam) ^ 2) := by rfl

/-- Exact socially optimal relative price in the $M/M/1$ isoelastic specialization. -/
theorem socially_optimal_price_mm1_isoelastic
    {M : ParallelQueueMarket N} {i : Fin N} {Λ ε c d μ lam V' : ℝ}
    (hlam1 : lam < 1) (hd : 0 < d) (hV_eq : M.grossValue i lam = isoelasticGrossValue Λ ε lam)
    (hV_deriv : HasDerivAt (M.grossValue i) V' lam) (hmarg : M.marginalValue i lam = V')
    (hD : M.delayDiscount i = fun x ↦ (1 - x) / (1 + d - x))
    (hC : M.delayCost i = fun x ↦ c / (1 - x)) (hW : HasDerivAt (queueWelfare M i) μ lam) :
    equilibriumPrice M i lam = mm1IsoelasticOptimalPrice Λ ε c d μ lam := by
  have hD' : HasDerivAt (M.delayDiscount i) (-d / (1 + d - lam) ^ 2) lam :=
    hD ▸ hasDerivAt_mm1ExpDelayDiscount hlam1 hd
  have hC' : HasDerivAt (M.delayCost i) (c / (1 - lam) ^ 2) lam :=
    hC ▸ hasDerivAt_mm1LinearDelayCost hlam1
  have hp := proposition_three_socially_optimal_relative_price hV_deriv hD' hC' hmarg hW rfl
  rw [hp, hV_eq, mm1IsoelasticOptimalPrice_apply]
  ring

private theorem isoelasticGrossValue_pos {Λ ε lam : ℝ}
    (hlam : 0 < lam) (hΛ : 0 < Λ) (hε : 1 < ε) :
    0 < isoelasticGrossValue Λ ε lam := by
  have hexp : 0 < 1 - 1 / ε := sub_pos.mpr ((div_lt_one (by linarith)).mpr hε)
  rw [isoelasticGrossValue_apply]
  exact div_pos (Real.rpow_pos_of_pos (div_pos hlam hΛ) _) hexp

private theorem one_le_smallLoadAmplification {d lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hd : 0 < d) :
    1 ≤ smallLoadAmplification d lam := by
  have hge : 1 ≤ (1 + d) / (1 + d - lam) := (one_le_div (by linarith)).mpr (by linarith)
  exact le_trans (by nlinarith) (le_max_left _ _)

private theorem single_queue_price_sandwich {Λ ε c d μ lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hΛ : 0 < Λ) (hε : 1 < ε)
    (hc : 0 ≤ c) (hd : 0 < d) (hμ : 0 ≤ μ) :
    0 < approxOptimalPrice Λ ε c d μ lam ∧
      approxOptimalPrice Λ ε c d μ lam ≤ mm1IsoelasticOptimalPrice Λ ε c d μ lam ∧
      mm1IsoelasticOptimalPrice Λ ε c d μ lam ≤
        smallLoadAmplification d lam * approxOptimalPrice Λ ε c d μ lam := by
  have hV_pos := isoelasticGrossValue_pos hlam0 hΛ hε
  have h1d_pos : 0 < 1 + d := by linarith
  have h1dlam_pos : 0 < 1 + d - lam := by linarith
  have h1lam_pos : 0 < 1 - lam := by linarith
  have hA_pos : 0 < isoelasticGrossValue Λ ε lam * (d / (1 + d) ^ 2) :=
    mul_pos hV_pos (div_pos hd (sq_pos_of_pos h1d_pos))
  have hB_nonneg : 0 ≤ c * lam := mul_nonneg hc hlam0.le
  have hS_ge_one := one_le_smallLoadAmplification hlam0 hlam1 hd
  have hα1_ge : 1 ≤ ((1 + d) / (1 + d - lam)) ^ 2 := by
    have hge : 1 ≤ (1 + d) / (1 + d - lam) := (one_le_div h1dlam_pos).mpr (by linarith)
    nlinarith
  have hα2_ge : 1 ≤ 1 / (1 - lam) ^ 2 := by
    have hge : 1 ≤ 1 / (1 - lam) := (one_le_div h1lam_pos).mpr (by linarith)
    rw [← one_div_pow]; nlinarith
  have hα1_le : ((1 + d) / (1 + d - lam)) ^ 2 ≤ smallLoadAmplification d lam := le_max_left _ _
  have hα2_le : 1 / (1 - lam) ^ 2 ≤ smallLoadAmplification d lam := le_max_right _ _
  have hterm1 : isoelasticGrossValue Λ ε lam * (d / (1 + d - lam) ^ 2) =
      ((1 + d) / (1 + d - lam)) ^ 2 * (isoelasticGrossValue Λ ε lam * (d / (1 + d) ^ 2)) := by
    field_simp [h1d_pos.ne', h1dlam_pos.ne']
  have hterm2 : lam * (c / (1 - lam) ^ 2) = (1 / (1 - lam) ^ 2) * (c * lam) := by
    field_simp [h1lam_pos.ne']
  refine ⟨by rw [approxOptimalPrice_apply]; linarith, ?_, ?_⟩
  · rw [approxOptimalPrice_apply, mm1IsoelasticOptimalPrice_apply, hterm1, hterm2]
    linarith [le_mul_of_one_le_left hA_pos.le hα1_ge, le_mul_of_one_le_left hB_nonneg hα2_ge]
  · rw [approxOptimalPrice_apply, mm1IsoelasticOptimalPrice_apply, hterm1, hterm2]
    linarith [mul_le_mul_of_nonneg_right hα1_le hA_pos.le,
      mul_le_mul_of_nonneg_right hα2_le hB_nonneg, le_mul_of_one_le_left hμ hS_ge_one]

/-- Non-asymptotic two-sided ratio bounds for Corollary 1. -/
theorem corollary_one_price_ratio_bounds
    {lam_i lam_j Λ_i Λ_j ε_i ε_j c d μ : ℝ}
    (hlami0 : 0 < lam_i) (hlami1 : lam_i < 1) (hlamj0 : 0 < lam_j) (hlamj1 : lam_j < 1)
    (hΛi : 0 < Λ_i) (hΛj : 0 < Λ_j) (hεi : 1 < ε_i) (hεj : 1 < ε_j)
    (hc : 0 ≤ c) (hd : 0 < d) (hμ : 0 ≤ μ) :
    (smallLoadAmplification d lam_j)⁻¹ *
        (approxOptimalPrice Λ_i ε_i c d μ lam_i / approxOptimalPrice Λ_j ε_j c d μ lam_j) ≤
      mm1IsoelasticOptimalPrice Λ_i ε_i c d μ lam_i /
        mm1IsoelasticOptimalPrice Λ_j ε_j c d μ lam_j ∧
      mm1IsoelasticOptimalPrice Λ_i ε_i c d μ lam_i /
          mm1IsoelasticOptimalPrice Λ_j ε_j c d μ lam_j ≤
        smallLoadAmplification d lam_i *
          (approxOptimalPrice Λ_i ε_i c d μ lam_i / approxOptimalPrice Λ_j ε_j c d μ lam_j) := by
  obtain ⟨hPi_ap_pos, hPi_le1, hPi_le2⟩ :=
    single_queue_price_sandwich hlami0 hlami1 hΛi hεi hc hd hμ
  obtain ⟨hPj_ap_pos, hPj_le1, hPj_le2⟩ :=
    single_queue_price_sandwich hlamj0 hlamj1 hΛj hεj hc hd hμ
  have hSj_pos : 0 < smallLoadAmplification d lam_j :=
    lt_of_lt_of_le zero_lt_one (one_le_smallLoadAmplification hlamj0 hlamj1 hd)
  have hPj_ex_pos : 0 < mm1IsoelasticOptimalPrice Λ_j ε_j c d μ lam_j :=
    lt_of_lt_of_le hPj_ap_pos hPj_le1
  constructor
  · have hmul := mul_le_mul hPi_le1 hPj_le2 hPj_ex_pos.le (le_trans hPi_ap_pos.le hPi_le1)
    convert (div_le_div_iff₀ (mul_pos hSj_pos hPj_ap_pos) hPj_ex_pos).mpr hmul using 1; ring
  · have hmul := mul_le_mul hPi_le2 hPj_le1 hPj_ap_pos.le
      (mul_nonneg (le_trans zero_le_one (one_le_smallLoadAmplification hlami0 hlami1 hd))
        hPi_ap_pos.le)
    convert (div_le_div_iff₀ hPj_ex_pos hPj_ap_pos).mpr hmul using 1; ring

private theorem continuousAt_smallLoadAmplification {d : ℝ} (hd : 0 < d) :
    ContinuousAt (smallLoadAmplification d) 0 := by
  have h1 : ContinuousAt (fun x : ℝ ↦ ((1 + d) / (1 + d - x)) ^ 2) 0 :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)).pow 2
  have h2 : ContinuousAt (fun x : ℝ ↦ 1 / (1 - x) ^ 2) 0 :=
    continuousAt_const.div
      ((continuousAt_const.sub (continuousAt_id : ContinuousAt id (0 : ℝ))).pow 2) (by norm_num)
  exact h1.sup h2

private theorem smallLoadAmplification_zero {d : ℝ} (hd : 0 < d) :
    smallLoadAmplification d 0 = 1 := by
  simp [smallLoadAmplification_apply, div_self (by linarith : 1 + d ≠ 0)]

/-- Asymptotic exactness in Corollary 1 as $(\lambda_i, \lambda_j) \to (0^+, 0^+)$, for all
$\mu \ge 0$. -/
theorem corollary_one_tendsto_ratio_one
    {Λ_i Λ_j ε_i ε_j c d μ : ℝ}
    (hΛi : 0 < Λ_i) (hΛj : 0 < Λ_j) (hεi : 1 < ε_i) (hεj : 1 < ε_j)
    (hc : 0 ≤ c) (hd : 0 < d) (hμ : 0 ≤ μ) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (mm1IsoelasticOptimalPrice Λ_i ε_i c d μ p.1 /
            mm1IsoelasticOptimalPrice Λ_j ε_j c d μ p.2) /
          (approxOptimalPrice Λ_i ε_i c d μ p.1 / approxOptimalPrice Λ_j ε_j c d μ p.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      (smallLoadAmplification d p.2)⁻¹ ≤
        (mm1IsoelasticOptimalPrice Λ_i ε_i c d μ p.1 /
            mm1IsoelasticOptimalPrice Λ_j ε_j c d μ p.2) /
          (approxOptimalPrice Λ_i ε_i c d μ p.1 / approxOptimalPrice Λ_j ε_j c d μ p.2) ∧
      (mm1IsoelasticOptimalPrice Λ_i ε_i c d μ p.1 /
          mm1IsoelasticOptimalPrice Λ_j ε_j c d μ p.2) /
        (approxOptimalPrice Λ_i ε_i c d μ p.1 / approxOptimalPrice Λ_j ε_j c d μ p.2) ≤
      smallLoadAmplification d p.1 := by
    filter_upwards [Filter.prod_mem_prod hIoo hIoo] with p ⟨hp1, hp2⟩
    obtain ⟨hlo, hhi⟩ :=
      corollary_one_price_ratio_bounds hp1.1 hp1.2 hp2.1 hp2.2 hΛi hΛj hεi hεj hc hd hμ
    obtain ⟨hPi_pos, _, _⟩ := single_queue_price_sandwich hp1.1 hp1.2 hΛi hεi hc hd hμ
    obtain ⟨hPj_pos, _, _⟩ := single_queue_price_sandwich hp2.1 hp2.2 hΛj hεj hc hd hμ
    have hR_pos := div_pos hPi_pos hPj_pos
    exact ⟨(le_div_iff₀ hR_pos).mpr hlo, (div_le_iff₀ hR_pos).mpr hhi⟩
  have hprod_le : 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ) :=
    Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have hfst : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_fst.mono_left hprod_le
  have hsnd : Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_snd.mono_left hprod_le
  have hupper : Tendsto (fun p : ℝ × ℝ ↦ smallLoadAmplification d p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (continuousAt_smallLoadAmplification hd).tendsto.comp hfst
    rwa [smallLoadAmplification_zero hd] at h
  have hlower : Tendsto (fun p : ℝ × ℝ ↦ (smallLoadAmplification d p.2)⁻¹)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (continuousAt_smallLoadAmplification hd).tendsto.comp hsnd
    rw [smallLoadAmplification_zero hd] at h
    simpa using h.inv₀ one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-! ### 4. Corollary 2: Local-Congestion and Perfectly Elastic Limits -/

private theorem tendsto_isoelasticGrossValue_atTop {Λ lam : ℝ} (hlam : 0 < lam) (hΛ : 0 < Λ) :
    Tendsto (fun ε : ℝ ↦ isoelasticGrossValue Λ ε lam) atTop (𝓝 (lam / Λ)) := by
  have hexp : Tendsto (fun ε : ℝ ↦ 1 - 1 / ε) atTop (𝓝 1) := by
    have hinv : Tendsto (fun ε : ℝ ↦ (1 : ℝ) / ε) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun ε : ℝ ↦ ε) atTop atTop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hr_pos : 0 < lam / Λ := div_pos hlam hΛ
  have hpow : Tendsto (fun ε : ℝ ↦ (lam / Λ) ^ (1 - 1 / ε)) atTop (𝓝 (lam / Λ)) := by
    have hcont : Continuous fun y : ℝ ↦ Real.exp (Real.log (lam / Λ) * y) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hlim := (hcont.tendsto 1).comp hexp
    rw [Function.comp_def] at hlim
    simp_rw [← Real.rpow_def_of_pos hr_pos] at hlim
    rwa [Real.rpow_one] at hlim
  have hdiv : Tendsto (fun ε : ℝ ↦ (lam / Λ) ^ (1 - 1 / ε) / (1 - 1 / ε)) atTop
      (𝓝 ((lam / Λ) / 1)) := hpow.div hexp one_ne_zero
  rwa [div_one] at hdiv

private theorem tendsto_approxOptimalPrice_queue {Λ c d lam : ℝ} (hlam : 0 < lam) (hΛ : 0 < Λ) :
    Tendsto (fun q : ℝ × ℝ ↦ approxOptimalPrice Λ q.2 c d q.1 lam)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((lam / Λ) * (d / (1 + d) ^ 2) + c * lam)) := by
  have hμ : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  have hsnd : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝[>] (0 : ℝ) ×ˢ atTop) atTop := tendsto_snd
  have hV := (tendsto_isoelasticGrossValue_atTop hlam hΛ).comp hsnd
  have hmul : Tendsto (fun q : ℝ × ℝ ↦ isoelasticGrossValue Λ q.2 lam * (d / (1 + d) ^ 2))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((lam / Λ) * (d / (1 + d) ^ 2))) :=
    hV.mul tendsto_const_nhds
  have hsum : Tendsto
      (fun q : ℝ × ℝ ↦ isoelasticGrossValue Λ q.2 lam * (d / (1 + d) ^ 2) + c * lam + q.1)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((lam / Λ) * (d / (1 + d) ^ 2) + c * lam + 0)) :=
    (hmul.add tendsto_const_nhds).add hμ
  rwa [add_zero] at hsum

/-- First part of Corollary 2: limit as $\mu \to 0^+$ and
$\varepsilon_i, \varepsilon_j \to \infty$. -/
theorem corollary_two_elastic_zero_mu_limit
    {lam_i lam_j Λ_i Λ_j c d : ℝ}
    (hlami : 0 < lam_i) (hlamj : 0 < lam_j) (hΛi : 0 < Λ_i) (hΛj : 0 < Λ_j)
    (hc : 0 ≤ c) (hd : 0 < d) :
    Tendsto
      (fun t : ℝ × ℝ × ℝ ↦
        approxOptimalPrice Λ_i t.2.1 c d t.1 lam_i /
          approxOptimalPrice Λ_j t.2.2 c d t.1 lam_j)
      (𝓝[>] (0 : ℝ) ×ˢ atTop ×ˢ atTop)
      (𝓝 (((lam_i / Λ_i) * (d / (1 + d) ^ 2) + c * lam_i) /
        ((lam_j / Λ_j) * (d / (1 + d) ^ 2) + c * lam_j))) := by
  have hmap_i : Tendsto (fun t : ℝ × ℝ × ℝ ↦ (t.1, t.2.1))
      (𝓝[>] (0 : ℝ) ×ˢ atTop ×ˢ atTop) (𝓝[>] (0 : ℝ) ×ˢ atTop) :=
    tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
  have hmap_j : Tendsto (fun t : ℝ × ℝ × ℝ ↦ (t.1, t.2.2))
      (𝓝[>] (0 : ℝ) ×ˢ atTop ×ˢ atTop) (𝓝[>] (0 : ℝ) ×ˢ atTop) :=
    tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)
  have hnum := (tendsto_approxOptimalPrice_queue (c := c) (d := d) hlami hΛi).comp hmap_i
  have hden := (tendsto_approxOptimalPrice_queue (c := c) (d := d) hlamj hΛj).comp hmap_j
  have hden_pos : 0 < (lam_j / Λ_j) * (d / (1 + d) ^ 2) + c * lam_j := by
    linarith [mul_pos (div_pos hlamj hΛj) (div_pos hd (sq_pos_of_pos (by linarith : 0 < 1 + d))),
      mul_nonneg hc hlamj.le]
  exact hnum.div hden hden_pos.ne'

/-- Second part of Corollary 2: multiplicative delay limit at $c = 0$ and as $c \to 0^+$. -/
theorem corollary_two_multiplicative_delay_limit
    {lam_i lam_j Λ_i Λ_j d : ℝ}
    (hlami : 0 < lam_i) (hlamj : 0 < lam_j) (hΛi : 0 < Λ_i) (hΛj : 0 < Λ_j) (hd : 0 < d) :
    ((lam_i / Λ_i) * (d / (1 + d) ^ 2) + 0 * lam_i) /
        ((lam_j / Λ_j) * (d / (1 + d) ^ 2) + 0 * lam_j) =
      (lam_i / lam_j) * (Λ_j / Λ_i) ∧
    Tendsto
      (fun c : ℝ ↦
        ((lam_i / Λ_i) * (d / (1 + d) ^ 2) + c * lam_i) /
          ((lam_j / Λ_j) * (d / (1 + d) ^ 2) + c * lam_j))
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam_i / lam_j) * (Λ_j / Λ_i))) := by
  have hd_ne : d / (1 + d) ^ 2 ≠ 0 := (div_pos hd (sq_pos_of_pos (by linarith))).ne'
  have h0 : ((lam_i / Λ_i) * (d / (1 + d) ^ 2) + 0 * lam_i) /
      ((lam_j / Λ_j) * (d / (1 + d) ^ 2) + 0 * lam_j) = (lam_i / lam_j) * (Λ_j / Λ_i) := by
    simp only [zero_mul, add_zero]
    field_simp [hlami.ne', hlamj.ne', hΛi.ne', hΛj.ne', hd_ne]
  refine ⟨h0, ?_⟩
  have hden0 : (lam_j / Λ_j) * (d / (1 + d) ^ 2) + 0 * lam_j ≠ 0 := by
    simp only [zero_mul, add_zero]
    exact mul_ne_zero (div_ne_zero hlamj.ne' hΛj.ne') hd_ne
  have hid : Tendsto (fun c : ℝ ↦ c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun c : ℝ ↦ (lam_i / Λ_i) * (d / (1 + d) ^ 2) + c * lam_i)
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam_i / Λ_i) * (d / (1 + d) ^ 2) + 0 * lam_i)) :=
    tendsto_const_nhds.add (hid.mul tendsto_const_nhds)
  have hden : Tendsto (fun c : ℝ ↦ (lam_j / Λ_j) * (d / (1 + d) ^ 2) + c * lam_j)
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam_j / Λ_j) * (d / (1 + d) ^ 2) + 0 * lam_j)) :=
    tendsto_const_nhds.add (hid.mul tendsto_const_nhds)
  have hdiv := (hnum.div hden hden0).congr (fun _ ↦ rfl)
  rwa [h0] at hdiv

private theorem tendsto_mm1IsoelasticOptimalPrice_queue {Λ c d lam : ℝ}
    (hlam : 0 < lam) (hΛ : 0 < Λ) :
    Tendsto (fun q : ℝ × ℝ ↦ mm1IsoelasticOptimalPrice Λ q.2 c d q.1 lam)
      (𝓝[>] (0 : ℝ) ×ˢ atTop)
      (𝓝 ((lam / Λ) * (d / (1 + d - lam) ^ 2) + lam * (c / (1 - lam) ^ 2))) := by
  have hμ : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  have hsnd : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝[>] (0 : ℝ) ×ˢ atTop) atTop := tendsto_snd
  have hV := (tendsto_isoelasticGrossValue_atTop hlam hΛ).comp hsnd
  have hmul : Tendsto (fun q : ℝ × ℝ ↦ isoelasticGrossValue Λ q.2 lam * (d / (1 + d - lam) ^ 2))
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((lam / Λ) * (d / (1 + d - lam) ^ 2))) :=
    hV.mul tendsto_const_nhds
  have hsum : Tendsto
      (fun q : ℝ × ℝ ↦
        isoelasticGrossValue Λ q.2 lam * (d / (1 + d - lam) ^ 2) + lam * (c / (1 - lam) ^ 2) + q.1)
      (𝓝[>] (0 : ℝ) ×ˢ atTop)
      (𝓝 ((lam / Λ) * (d / (1 + d - lam) ^ 2) + lam * (c / (1 - lam) ^ 2) + 0)) :=
    (hmul.add tendsto_const_nhds).add hμ
  rwa [add_zero] at hsum

/-- Exact-price Corollary 2 limit as $\mu \to 0^+$ and $\varepsilon_i, \varepsilon_j \to \infty$
(without passing to the small-load approximation first). -/
theorem corollary_two_exact_elastic_zero_mu_limit
    {lam_i lam_j Λ_i Λ_j c d : ℝ}
    (hlami0 : 0 < lam_i) (hlami1 : lam_i < 1) (hlamj0 : 0 < lam_j) (hlamj1 : lam_j < 1)
    (hΛi : 0 < Λ_i) (hΛj : 0 < Λ_j) (hc : 0 ≤ c) (hd : 0 < d) :
    Tendsto
      (fun t : ℝ × ℝ × ℝ ↦
        mm1IsoelasticOptimalPrice Λ_i t.2.1 c d t.1 lam_i /
          mm1IsoelasticOptimalPrice Λ_j t.2.2 c d t.1 lam_j)
      (𝓝[>] (0 : ℝ) ×ˢ atTop ×ˢ atTop)
      (𝓝 (((lam_i / Λ_i) * (d / (1 + d - lam_i) ^ 2) + lam_i * (c / (1 - lam_i) ^ 2)) /
        ((lam_j / Λ_j) * (d / (1 + d - lam_j) ^ 2) + lam_j * (c / (1 - lam_j) ^ 2)))) := by
  have hmap_i : Tendsto (fun t : ℝ × ℝ × ℝ ↦ (t.1, t.2.1))
      (𝓝[>] (0 : ℝ) ×ˢ atTop ×ˢ atTop) (𝓝[>] (0 : ℝ) ×ˢ atTop) :=
    tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
  have hmap_j : Tendsto (fun t : ℝ × ℝ × ℝ ↦ (t.1, t.2.2))
      (𝓝[>] (0 : ℝ) ×ˢ atTop ×ˢ atTop) (𝓝[>] (0 : ℝ) ×ˢ atTop) :=
    tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)
  have hnum := (tendsto_mm1IsoelasticOptimalPrice_queue (c := c) (d := d) hlami0 hΛi).comp hmap_i
  have hden := (tendsto_mm1IsoelasticOptimalPrice_queue (c := c) (d := d) hlamj0 hΛj).comp hmap_j
  have hden_pos :
      0 < (lam_j / Λ_j) * (d / (1 + d - lam_j) ^ 2) + lam_j * (c / (1 - lam_j) ^ 2) := by
    have h1i : 0 < 1 - lam_i := sub_pos.mpr hlami1
    have h1 : 0 < 1 + d - lam_j := by linarith
    have h2 : 0 < 1 - lam_j := by linarith
    positivity
  exact hnum.div hden hden_pos.ne'

/-- Exact-price multiplicative delay limit ($c = 0$): the $\mu \to 0^+, \varepsilon \to \infty$
limit ratio relative to $(\lambda_i / \lambda_j)(\Lambda_j / \Lambda_i)$ equals
$((1 + d - \lambda_j) / (1 + d - \lambda_i))^2$, which tends to $1$ as
$(\lambda_i, \lambda_j) \to (0^+, 0^+)$. -/
theorem corollary_two_exact_multiplicative_delay_limit
    {Λ_i Λ_j d : ℝ} (hΛi : 0 < Λ_i) (hΛj : 0 < Λ_j) (hd : 0 < d) :
    (∀ {lam_i lam_j : ℝ}, 0 < lam_i → lam_i < 1 → 0 < lam_j → lam_j < 1 →
      (((lam_i / Λ_i) * (d / (1 + d - lam_i) ^ 2) + lam_i * ((0 : ℝ) / (1 - lam_i) ^ 2)) /
        ((lam_j / Λ_j) * (d / (1 + d - lam_j) ^ 2) + lam_j * ((0 : ℝ) / (1 - lam_j) ^ 2))) /
          ((lam_i / lam_j) * (Λ_j / Λ_i)) =
        ((1 + d - lam_j) / (1 + d - lam_i)) ^ 2) ∧
    Tendsto (fun p : ℝ × ℝ ↦ ((1 + d - p.2) / (1 + d - p.1)) ^ 2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine ⟨fun {lam_i lam_j} hlami0 hlami1 hlamj0 hlamj1 ↦ ?_, ?_⟩
  · have h1i : 1 + d - lam_i ≠ 0 := by linarith
    have h1j : 1 + d - lam_j ≠ 0 := by linarith
    simp only [zero_div, mul_zero, add_zero]
    field_simp [hlami0.ne', hlamj0.ne', hΛi.ne', hΛj.ne', hd.ne', h1i, h1j]
  · have hprod_le : 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ) :=
      Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    have hfst : Tendsto (fun p : ℝ × ℝ ↦ 1 + d - p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (1 + d)) := by
      simpa using tendsto_const_nhds.sub (tendsto_fst.mono_left hprod_le)
    have hsnd : Tendsto (fun p : ℝ × ℝ ↦ 1 + d - p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (1 + d)) := by
      simpa using tendsto_const_nhds.sub (tendsto_snd.mono_left hprod_le)
    have hdiv : Tendsto (fun p : ℝ × ℝ ↦ (1 + d - p.2) / (1 + d - p.1))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((1 + d) / (1 + d))) :=
      hsnd.div hfst (by linarith)
    rw [div_self (by linarith)] at hdiv
    simpa using hdiv.pow 2

end Papers.arxiv_2410_09555

end
