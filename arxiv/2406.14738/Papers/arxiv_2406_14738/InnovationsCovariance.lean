module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v1),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14738.LinearOUSolutions
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.Sup

/-!
# Second-Order Innovation Covariance and Shifted SGD Unbiasedness

This module formalizes the statistical distribution, autocovariance structure, and independence
properties of the rescaled second-order finite-difference innovations $\tilde\Xi_n$, together
with unbiasedness of the shifted discrete-time SGD update at $\theta = \theta_\ast = 0$ and a
concrete Wiener-space counterexample documenting the sign discrepancy in Eq. (23) of Jan
Albrecht and Sebastian Reich, *Parameter estimation for partially observed second-order diffusion
processes* (`arXiv:2406.14738v1`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_14738.xiTildeOfIntegrated`, `Papers.arxiv_2406_14738.ibCovKernel`,
  `Papers.arxiv_2406_14738.covariance_integratedBrownian_grid`,
  `Papers.arxiv_2406_14738.covariance_xiTildeOfIntegrated_self`: shared integrated-Brownian
  second-difference representation and covariance kernel helpers.
* `Papers.arxiv_2406_14738.IsLinearOU.hasGaussianLaw_xiTilde`,
  `Papers.arxiv_2406_14738.IsLinearOU.hasGaussianLaw_xiTilde_prod`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_xiTilde`,
  `Papers.arxiv_2406_14738.IsLinearOU.variance_xiTilde`,
  `Papers.arxiv_2406_14738.IsLinearOU.hasLaw_xiTilde`: exact Gaussian law
  $\tilde\Xi_n \sim \mathcal{N}(0, 2/3)$ and pairwise joint Gaussianity for $n \ge 1$.
* `Papers.arxiv_2406_14738.IsLinearOU.covariance_xiTilde_succ`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_xiTilde_mul_succ`,
  `Papers.arxiv_2406_14738.IsLinearOU.covariance_xiTilde_of_one_lt_dist`,
  `Papers.arxiv_2406_14738.IsLinearOU.indepFun_xiTilde_of_one_lt_dist`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_xiTilde_mul_of_one_lt_dist`: lag-1
  autocovariance $1/6$ and vanishing autocovariance / independence for $|m - n| > 1$.
* `Papers.arxiv_2406_14738.IsLinearOU.indepFun_xiTilde_velCenteredApprox`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_shiftedSGDStepOU_at_zero`: independence of
  $\tilde\Xi_{n+2}$ from $\tilde U_n$ and zero expected drift of the shifted SGD step at
  $\theta = \theta_\ast = 0$.
* `Papers.arxiv_2406_14738.wiener_shiftedSGDStepOU_sign_typo_counterexample`,
  `Papers.arxiv_2406_14738.exists_shiftedSGDStepOU_sign_typo_counterexample`: genuine
  Wiener-space counterexample demonstrating the sign discrepancy in the literal Eq. (23) update.

## Source correspondence

* `draft_v1.tex`, Section 2:
  * Eq. (23) (`\label{eq:SGD}`, line 206) and lines 215–228:
    `IsLinearOU.indepFun_xiTilde_velCenteredApprox`, `IsLinearOU.integral_shiftedSGDStepOU_at_zero`.
  * Eq. (24) (line 213) and Eq. (28) (`\label{eq:Xi_variance}`, line 243):
    `IsLinearOU.hasGaussianLaw_xiTilde`, `IsLinearOU.hasGaussianLaw_xiTilde_prod`,
    `IsLinearOU.integral_xiTilde`, `IsLinearOU.variance_xiTilde`, `IsLinearOU.hasLaw_xiTilde`.
  * Eq. (29) (lines 249–253): `IsLinearOU.covariance_xiTilde_succ`,
    `IsLinearOU.integral_xiTilde_mul_succ`, `IsLinearOU.covariance_xiTilde_of_one_lt_dist`,
    `IsLinearOU.indepFun_xiTilde_of_one_lt_dist`, `IsLinearOU.integral_xiTilde_mul_of_one_lt_dist`.

## Formalization Notes

* In `draft_v1.tex` line 206, the 1D shifted OU update is written as
  $\theta_{n+1} := \theta_n + \alpha_{t_n} \tilde U_n (\tilde U_{n+5/2} - \tilde U_{n+3/2} -
  \theta_n \tilde U_{n+2} \tau)$ with a plus sign in front of $\alpha_{t_n}$ and a minus sign on
  $\theta_n \tilde U_{n+2}\tau$, rather than the sign-corrected `shiftedSGDStepOU` matching
  Eq. (34). Theorems
  `wiener_shiftedSGDStepOU_sign_typo_counterexample` and
  `exists_shiftedSGDStepOU_sign_typo_counterexample` verify on the genuine linear OU process over
  `stdWienerInfinitePi` with $\theta_\ast = \sigma = \tau = c_1 = c_2 = 1$, $n = 1$, and
  $u_0 = 100$ that the literal formula has expectation strictly below $\theta_\ast = 1$ and
  differs in expectation from `shiftedSGDStepOU`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace BigOperators Real

namespace Papers.arxiv_2406_14738

/-! ### Part 1: Shared integrated-Brownian innovation helpers -/

section IntegratedBrownianHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Integrated-Brownian second-difference representation of the rescaled velocity innovation
$\tilde\Xi_n$. -/
noncomputable def xiTildeOfIntegrated (B : ℝ≥0 → Ω → ℝ) (τ : ℝ) (n : ℤ) (ω : Ω) : ℝ :=
  (1 / (τ * Real.sqrt τ)) * (integratedBrownian B (gridTime τ (n + 1)) ω -
    2 * integratedBrownian B (gridTime τ n) ω + integratedBrownian B (gridTime τ (n - 1)) ω)

/-- Definitional expansion of `xiTildeOfIntegrated`. -/
theorem xiTildeOfIntegrated_def (B : ℝ≥0 → Ω → ℝ) (τ : ℝ) (n : ℤ) (ω : Ω) :
    xiTildeOfIntegrated B τ n ω =
      (1 / (τ * Real.sqrt τ)) * (integratedBrownian B (gridTime τ (n + 1)) ω -
        2 * integratedBrownian B (gridTime τ n) ω +
        integratedBrownian B (gridTime τ (n - 1)) ω) := by
  rfl

/-- Almost-sure equality between `xiTilde` and `xiTildeOfIntegrated` for a zero-drift linear
Ornstein–Uhlenbeck process driven by a Brownian motion `B`. -/
theorem xiTilde_ae_eq_xiTildeOfIntegrated {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    (fun ω ↦ xiTilde (X · ω) σ τ n) =ᵐ[P] xiTildeOfIntegrated B τ n := by
  filter_upwards [hB.cont] with ω hBc
  simpa only [xiTildeOfIntegrated_def, gridTime_def] using
    hOU.xiTilde_eq_integratedBrownian hσ hW hBc hτ hn

/-- Square-integrability of `xiTildeOfIntegrated B τ n` under `P`. -/
theorem memLp_xiTildeOfIntegrated {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (τ : ℝ) (n : ℤ) : MemLp (xiTildeOfIntegrated B τ n) 2 P := by
  rw [show xiTildeOfIntegrated B τ n = fun ω ↦ (1 / (τ * Real.sqrt τ)) *
      (integratedBrownian B (gridTime τ (n + 1)) ω -
        2 * integratedBrownian B (gridTime τ n) ω +
        integratedBrownian B (gridTime τ (n - 1)) ω) from
      funext (xiTildeOfIntegrated_def B τ n)]
  exact (((hB.memLp_integratedBrownian (gridTime τ (n + 1))).sub
    ((hB.memLp_integratedBrownian (gridTime τ n)).const_mul 2)).add
    (hB.memLp_integratedBrownian (gridTime τ (n - 1)))).const_mul (1 / (τ * Real.sqrt τ))

/-- Square-integrability of `xiTilde` for a zero-drift linear OU process. -/
theorem memLp_xiTilde_zeroDrift {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    MemLp (fun ω ↦ xiTilde (X · ω) σ τ n) 2 P :=
  (memLp_xiTildeOfIntegrated hB τ n).ae_eq
    (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hn).symm

/-- Zero expectation of `xiTildeOfIntegrated B τ n`. -/
theorem integral_xiTildeOfIntegrated {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (τ : ℝ) (n : ℤ) : P[xiTildeOfIntegrated B τ n] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm2 := (hB.memLp_integratedBrownian (gridTime τ (n + 1))).integrable one_le_two
  have hm1 := (hB.memLp_integratedBrownian (gridTime τ n)).integrable one_le_two
  have hm0 := (hB.memLp_integratedBrownian (gridTime τ (n - 1))).integrable one_le_two
  have hm12 : Integrable (fun ω ↦ 2 * integratedBrownian B (gridTime τ n) ω) P := hm1.const_mul 2
  have hm21 : Integrable (fun ω ↦ integratedBrownian B (gridTime τ (n + 1)) ω -
      2 * integratedBrownian B (gridTime τ n) ω) P := hm2.sub hm12
  simp_rw [xiTildeOfIntegrated_def]
  rw [integral_const_mul,
    show (fun ω ↦ integratedBrownian B (gridTime τ (n + 1)) ω -
        2 * integratedBrownian B (gridTime τ n) ω +
        integratedBrownian B (gridTime τ (n - 1)) ω) =
      fun ω ↦ (integratedBrownian B (gridTime τ (n + 1)) ω -
        2 * integratedBrownian B (gridTime τ n) ω) +
        integratedBrownian B (gridTime τ (n - 1)) ω from rfl,
    MeasureTheory.integral_add hm21 hm0,
    MeasureTheory.integral_sub hm2 hm12, integral_const_mul,
    hB.integral_integratedBrownian, hB.integral_integratedBrownian,
    hB.integral_integratedBrownian]
  ring

/-- Unit-step covariance kernel for integrated Brownian motion on integer grid points. -/
noncomputable def ibCovKernel (j k : ℤ) : ℝ :=
  (min (j : ℝ) (k : ℝ)) ^ 2 * (3 * max (j : ℝ) (k : ℝ) - min (j : ℝ) (k : ℝ)) / 6

/-- Definitional expansion of `ibCovKernel`. -/
theorem ibCovKernel_def (j k : ℤ) :
    ibCovKernel j k =
      (min (j : ℝ) (k : ℝ)) ^ 2 * (3 * max (j : ℝ) (k : ℝ) - min (j : ℝ) (k : ℝ)) / 6 := by
  rfl

/-- Explicit polynomial expression for `ibCovKernel j k` when `j ≤ k`. -/
theorem ibCovKernel_of_le {j k : ℤ} (hjk : j ≤ k) :
    ibCovKernel j k = (j : ℝ) ^ 2 * (3 * (k : ℝ) - (j : ℝ)) / 6 := by
  have h : (j : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hjk
  simp only [ibCovKernel_def, min_eq_left h, max_eq_right h]

/-- Explicit polynomial expression for `ibCovKernel j k` when `k ≤ j`. -/
theorem ibCovKernel_of_ge {j k : ℤ} (hjk : k ≤ j) :
    ibCovKernel j k = (k : ℝ) ^ 2 * (3 * (j : ℝ) - (k : ℝ)) / 6 := by
  have h : (k : ℝ) ≤ (j : ℝ) := Int.cast_le.mpr hjk
  simp only [ibCovKernel_def, min_eq_right h, max_eq_left h]

/-- Exact covariance of integrated Brownian motion at nonnegative grid points `t_j` and `t_k`. -/
theorem covariance_integratedBrownian_grid {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 < τ) {j k : ℤ} (hj : 0 ≤ j) (hk : 0 ≤ k) :
    cov[integratedBrownian B (gridTime τ j), integratedBrownian B (gridTime τ k); P] =
      τ ^ 3 * ibCovKernel j k := by
  rw [hB.covariance_integratedBrownian, coe_gridTime hτ.le hj, coe_gridTime hτ.le hk]
  simp only [ibCovKernel_def, ← min_mul_of_nonneg (j : ℝ) (k : ℝ) hτ.le,
    ← max_mul_of_nonneg (j : ℝ) (k : ℝ) hτ.le]
  ring

private lemma covariance_second_diff_left {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c y : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) (hc : MemLp c 2 P)
    (hy : MemLp y 2 P) :
    cov[fun ω ↦ a ω - 2 * b ω + c ω, y; P] =
      cov[a, y; P] - 2 * cov[b, y; P] + cov[c, y; P] := by
  rw [show (fun ω ↦ a ω - 2 * b ω + c ω) = (a - (2 : ℝ) • b) + c by ext ω; simp [two_mul],
    covariance_add_left (ha.sub (hb.const_smul (2 : ℝ))) hc hy,
    covariance_sub_left ha (hb.const_smul (2 : ℝ)) hy, covariance_smul_left]

private lemma covariance_xiTildeOfIntegrated_eq_kernel {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 < τ) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    cov[xiTildeOfIntegrated B τ n, xiTildeOfIntegrated B τ m; P] =
      ibCovKernel (n + 1) (m + 1) - 2 * ibCovKernel (n + 1) m + ibCovKernel (n + 1) (m - 1) -
        2 * ibCovKernel n (m + 1) + 4 * ibCovKernel n m - 2 * ibCovKernel n (m - 1) +
        ibCovKernel (n - 1) (m + 1) - 2 * ibCovKernel (n - 1) m + ibCovKernel (n - 1) (m - 1) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hxi (k : ℤ) : xiTildeOfIntegrated B τ k = fun ω ↦ (1 / (τ * Real.sqrt τ)) *
      (integratedBrownian B (gridTime τ (k + 1)) ω - 2 * integratedBrownian B (gridTime τ k) ω +
        integratedBrownian B (gridTime τ (k - 1)) ω) :=
    funext (xiTildeOfIntegrated_def B τ k)
  rw [hxi n, hxi m]
  have hI (k : ℤ) := hB.memLp_integratedBrownian (gridTime τ k)
  have hmy : MemLp (fun ω ↦ integratedBrownian B (gridTime τ (m + 1)) ω -
      2 * integratedBrownian B (gridTime τ m) ω +
      integratedBrownian B (gridTime τ (m - 1)) ω) 2 P :=
    ((hI _).sub ((hI _).const_mul 2)).add (hI _)
  have hR (x : Ω → ℝ) (hx : MemLp x 2 P) :
      cov[x, fun ω ↦ integratedBrownian B (gridTime τ (m + 1)) ω -
        2 * integratedBrownian B (gridTime τ m) ω +
        integratedBrownian B (gridTime τ (m - 1)) ω; P] =
      cov[x, integratedBrownian B (gridTime τ (m + 1)); P] -
        2 * cov[x, integratedBrownian B (gridTime τ m); P] +
        cov[x, integratedBrownian B (gridTime τ (m - 1)); P] := by
    rw [covariance_comm, covariance_second_diff_left (hI _) (hI _) (hI _) hx,
      covariance_comm _ x, covariance_comm _ x, covariance_comm _ x]
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_second_diff_left (hI _) (hI _) (hI _) hmy,
    hR _ (hI _), hR _ (hI _), hR _ (hI _)]
  repeat rw [covariance_integratedBrownian_grid hB hτ (by omega) (by omega)]
  have := hτ.ne'
  field_simp; ring_nf; rw [Real.sq_sqrt hτ.le]; ring

/-- Self-covariance (variance) of `xiTildeOfIntegrated B τ n` equals `2 / 3` for all `n ≥ 1`. -/
theorem covariance_xiTildeOfIntegrated_self {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 < τ) {n : ℤ} (hn : 1 ≤ n) :
    cov[xiTildeOfIntegrated B τ n, xiTildeOfIntegrated B τ n; P] = 2 / 3 := by
  rw [covariance_xiTildeOfIntegrated_eq_kernel hB hτ hn hn]
  repeat first | rw [ibCovKernel_of_le (by omega)] | rw [ibCovKernel_of_ge (by omega)]
  push_cast; ring

private lemma covariance_xiTildeOfIntegrated_succ {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 < τ) {n : ℤ} (hn : 1 ≤ n) :
    cov[xiTildeOfIntegrated B τ n, xiTildeOfIntegrated B τ (n + 1); P] = 1 / 6 := by
  rw [covariance_xiTildeOfIntegrated_eq_kernel hB hτ hn (by omega)]
  repeat first | rw [ibCovKernel_of_le (by omega)] | rw [ibCovKernel_of_ge (by omega)]
  push_cast; ring

private lemma covariance_xiTildeOfIntegrated_of_add_one_lt {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 < τ) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : n + 1 < m) :
    cov[xiTildeOfIntegrated B τ n, xiTildeOfIntegrated B τ m; P] = 0 := by
  rw [covariance_xiTildeOfIntegrated_eq_kernel hB hτ hn hm]
  repeat rw [ibCovKernel_of_le (by omega)]
  push_cast; ring

end IntegratedBrownianHelpers

/-! ### Part 2: Gaussian law, autocovariance, and independence of $\tilde\Xi_n$ -/

section InnovationCovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma isGaussianProcess_xiTildeOfIntegrated {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (τ : ℝ) :
    IsGaussianProcess (fun (n : {n : ℤ // 1 ≤ n}) ω ↦ xiTildeOfIntegrated B τ n.1 ω) P := by
  refine hB.isGaussianProcess_integratedBrownian.of_isGaussianProcess fun n ↦ ?_
  let t₀ := gridTime τ (n.1 - 1)
  let t₁ := gridTime τ n.1
  let t₂ := gridTime τ (n.1 + 1)
  let I : Finset ℝ≥0 := {t₀, t₁, t₂}
  refine ⟨I, (1 / (τ * Real.sqrt τ)) • (ContinuousLinearMap.proj ⟨t₂, by simp [I]⟩ -
    (2 : ℝ) • ContinuousLinearMap.proj ⟨t₁, by simp [I]⟩ +
    ContinuousLinearMap.proj ⟨t₀, by simp [I]⟩), fun ω ↦ ?_⟩
  simp only [xiTildeOfIntegrated_def, FunLike.coe_smul, add_apply, sub_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, t₀, t₁, t₂, Finset.restrict]

/-- Gaussianity of each rescaled innovation $\tilde\Xi_n$ ($n \ge 1$) for a zero-drift linear OU
process driven by a Brownian motion. -/
theorem IsLinearOU.hasGaussianLaw_xiTilde {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    HasGaussianLaw (fun ω ↦ xiTilde (X · ω) σ τ n) P :=
  ((isGaussianProcess_xiTildeOfIntegrated hB τ).hasGaussianLaw_eval ⟨n, hn⟩).congr
    (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hn).symm

/-- Pairwise joint Gaussianity of $(\tilde\Xi_n, \tilde\Xi_m)$ for all $n, m \ge 1$. -/
theorem IsLinearOU.hasGaussianLaw_xiTilde_prod {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    HasGaussianLaw (fun ω ↦ (xiTilde (X · ω) σ τ n, xiTilde (X · ω) σ τ m)) P := by
  refine ((isGaussianProcess_xiTildeOfIntegrated hB τ).hasGaussianLaw_prodMk
    (s := ⟨n, hn⟩) (t := ⟨m, hm⟩)).congr ?_
  filter_upwards [xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hn,
    xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hm] with ω h1 h2
  simp [h1, h2]

/-- Zero expectation of $\tilde\Xi_n$ for all $n \ge 1$. -/
theorem IsLinearOU.integral_xiTilde {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    P[fun ω ↦ xiTilde (X · ω) σ τ n] = 0 := by
  rw [integral_congr_ae (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hn)]
  exact integral_xiTildeOfIntegrated hB τ n

/-- Exact variance $\mathrm{Var}(\tilde\Xi_n) = 2/3$ for all $n \ge 1$. -/
theorem IsLinearOU.variance_xiTilde {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    Var[fun ω ↦ xiTilde (X · ω) σ τ n; P] = 2 / 3 := by
  rw [variance_congr (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hn),
    ← covariance_self (memLp_xiTildeOfIntegrated hB τ n).aemeasurable,
    covariance_xiTildeOfIntegrated_self hB hτ hn]

/-- Exact Gaussian marginal distribution $\tilde\Xi_n \sim \mathcal{N}(0, 2/3)$ for all
$n \ge 1$. -/
theorem IsLinearOU.hasLaw_xiTilde {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ xiTilde (X · ω) σ τ n) (gaussianReal 0 ⟨2 / 3, by norm_num⟩) P := by
  have hG := hOU.hasGaussianLaw_xiTilde hB hσ hτ hW hn
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hOU.integral_xiTilde hB hσ hτ hW hn,
    hOU.variance_xiTilde hB hσ hτ hW hn]
  congr 1; exact NNReal.eq (by rw [Real.coe_toNNReal _ (by norm_num)]; rfl)

private lemma covariance_congr_ae {P : Measure Ω} {X₁ X₂ Y₁ Y₂ : Ω → ℝ}
    (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) : cov[X₁, Y₁; P] = cov[X₂, Y₂; P] := by
  simp only [covariance, integral_congr_ae hX, integral_congr_ae hY]
  exact integral_congr_ae (by filter_upwards [hX, hY] with ω h1 h2; rw [h1, h2])

/-- Exact lag-1 autocovariance $\mathrm{Cov}(\tilde\Xi_n, \tilde\Xi_{n+1}) = 1/6$ for all
$n \ge 1$. -/
theorem IsLinearOU.covariance_xiTilde_succ {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    cov[fun ω ↦ xiTilde (X · ω) σ τ n, fun ω ↦ xiTilde (X · ω) σ τ (n + 1); P] = 1 / 6 := by
  rw [covariance_congr_ae (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hn)
      (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU (by omega : 1 ≤ n + 1)),
    covariance_xiTildeOfIntegrated_succ hB hτ hn]

/-- Exact lag-1 cross-moment $\mathbb{E}[\tilde\Xi_n \tilde\Xi_{n+1}] = 1/6$ for all
$n \ge 1$. -/
theorem IsLinearOU.integral_xiTilde_mul_succ {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    ∫ ω, xiTilde (X · ω) σ τ n * xiTilde (X · ω) σ τ (n + 1) ∂P = 1 / 6 := by
  have hc := hOU.covariance_xiTilde_succ hB hσ hτ hW hn
  rw [covariance, hOU.integral_xiTilde hB hσ hτ hW hn,
    hOU.integral_xiTilde hB hσ hτ hW (by omega : 1 ≤ n + 1)] at hc
  simpa using hc

/-- Vanishing autocovariance $\mathrm{Cov}(\tilde\Xi_n, \tilde\Xi_m) = 0$ for $|m - n| > 1$. -/
theorem IsLinearOU.covariance_xiTilde_of_one_lt_dist {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hdist : 1 < |m - n|) :
    cov[fun ω ↦ xiTilde (X · ω) σ τ n, fun ω ↦ xiTilde (X · ω) σ τ m; P] = 0 := by
  rw [covariance_congr_ae (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hn)
      (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU hm), lt_abs] at *
  rcases hdist with h1 | h2
  · exact covariance_xiTildeOfIntegrated_of_add_one_lt hB hτ hn hm (by omega)
  · rw [covariance_comm]
    exact covariance_xiTildeOfIntegrated_of_add_one_lt hB hτ hm hn (by omega)

/-- Mutual independence of $\tilde\Xi_n$ and $\tilde\Xi_m$ whenever $|m - n| > 1$. -/
theorem IsLinearOU.indepFun_xiTilde_of_one_lt_dist {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hdist : 1 < |m - n|) :
    IndepFun (fun ω ↦ xiTilde (X · ω) σ τ n) (fun ω ↦ xiTilde (X · ω) σ τ m) P :=
  (hOU.hasGaussianLaw_xiTilde_prod hB hσ hτ hW hn hm).indepFun_of_covariance_eq_zero
    (hOU.covariance_xiTilde_of_one_lt_dist hB hσ hτ hW hn hm hdist)

/-- Vanishing cross-moment $\mathbb{E}[\tilde\Xi_n \tilde\Xi_m] = 0$ for $|m - n| > 1$. -/
theorem IsLinearOU.integral_xiTilde_mul_of_one_lt_dist {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hdist : 1 < |m - n|) :
    ∫ ω, xiTilde (X · ω) σ τ n * xiTilde (X · ω) σ τ m ∂P = 0 := by
  have hc := hOU.covariance_xiTilde_of_one_lt_dist hB hσ hτ hW hn hm hdist
  rw [covariance, hOU.integral_xiTilde hB hσ hτ hW hn,
    hOU.integral_xiTilde hB hσ hτ hW hm] at hc
  simpa using hc

end InnovationCovariance

/-! ### Part 3: Shifted SGD independence and zero-drift unbiasedness -/

section ShiftedSGDUnbiasedness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma tendsto_leftRiemannSum_Icc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      ((b - a) / ((k : ℝ) + 1)) * f (a + (j : ℝ) * (b - a) / ((k : ℝ) + 1)))
      atTop (𝓝 (∫ s in a..b, f s)) := by
  have hsh := intervalIntegral.integral_comp_add_left f a (a := 0) (b := b - a)
  rw [add_zero, add_sub_cancel] at hsh; rw [← hsh]
  have hf' : Continuous (fun s : ℝ ↦ f (a + s)) := hf.comp (continuous_const.add continuous_id)
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with h0 | hpos
  · exact ⟨0, fun k _ ↦ by simp [← h0, hε]⟩
  obtain ⟨δ, hδ0, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf'.continuousOn))
    (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ); refine ⟨N, fun k hk ↦ ?_⟩
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hstep : (b - a) / ((k : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hk0]
    have : (b - a) / δ < (k : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
    rw [div_lt_iff₀ hδ0] at this; linarith
  let grid (j : ℕ) : ℝ := (j : ℝ) * (b - a) / ((k : ℝ) + 1)
  have hge : grid (k + 1) = b - a := by simp only [grid, Nat.cast_add, Nat.cast_one]; field_simp
  have hs1 : (∫ s in (0 : ℝ)..(b - a), f (a + s)) =
      ∑ j ∈ Finset.range (k + 1), ∫ s in grid j..grid (j + 1), f (a + s) := by
    rw [show (0 : ℝ) = grid 0 by simp [grid], ← hge]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      fun j _ ↦ hf'.intervalIntegrable _ _).symm
  have hs2 : (∑ j ∈ Finset.range (k + 1), ((b - a) / ((k : ℝ) + 1)) * f (a + grid j)) =
      ∑ j ∈ Finset.range (k + 1), ∫ _s in grid j..grid (j + 1), f (a + grid j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1; simp only [grid, Nat.cast_add, Nat.cast_one]; ring
  rw [Real.dist_eq, ← Real.norm_eq_abs, hs1, hs2, ← Finset.sum_sub_distrib]
  have htle (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      ‖(∫ _s in grid j..grid (j + 1), f (a + grid j)) -
        (∫ s in grid j..grid (j + 1), f (a + s))‖ ≤
        (ε / (2 * (b - a))) * ((b - a) / ((k : ℝ) + 1)) := by
    have hgle : grid j ≤ grid (j + 1) := by
      simp only [grid, Nat.cast_add, Nat.cast_one]; gcongr; linarith
    have hdg : grid (j + 1) - grid j = (b - a) / ((k : ℝ) + 1) := by
      simp only [grid, Nat.cast_add, Nat.cast_one]; ring
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hf'.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a)))
      fun s hs ↦ ?_).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hgle), hdg, mul_comm])
    rw [uIoc_of_le hgle] at hs
    have hg0 : 0 ≤ grid j := by simp only [grid]; positivity
    have hg1 : grid (j + 1) ≤ b - a := by
      simp only [grid]; rw [div_le_iff₀ hk0]
      have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Finset.mem_range.mp hj
      nlinarith
    have hdist : dist (grid j) s < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]; linarith [hs.2]
    exact (hδ (grid j) ⟨hg0, hgle.trans hg1⟩ s ⟨hg0.trans hs.1.le, hs.2.trans hg1⟩ hdist).le
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum htle).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp; norm_num

private lemma indepFun_const_left_of_tendsto_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {U₀ : Ω → ℝ} (hU₀ : AEMeasurable U₀ P)
    {Y_seq : ℕ → Ω → WithLp 2 (ℝ × ℝ)} {Y : Ω → WithLp 2 (ℝ × ℝ)}
    (hY_meas : ∀ k, AEMeasurable (Y_seq k) P) (hind : ∀ k, IndepFun U₀ (Y_seq k) P)
    (hY_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y_seq k ω) atTop (𝓝 (Y ω))) :
    IndepFun U₀ Y P := by
  have hY : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop hY_meas hY_lim
  rw [indepFun_iff_charFun_prod hU₀ hY]; intro t
  have hdom {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
      [BorelSpace E] {W_seq : ℕ → Ω → E} {W : Ω → E}
      (hWm : ∀ k, AEMeasurable (W_seq k) P) (hW : AEMeasurable W P)
      (hWl : ∀ᵐ ω ∂P, Tendsto (fun k ↦ W_seq k ω) atTop (𝓝 (W ω))) (u : E) :
      Tendsto (fun k ↦ charFun (P.map (W_seq k)) u) atTop (𝓝 (charFun (P.map W) u)) := by
    have hk (k : ℕ) : charFun (P.map (W_seq k)) u =
        ∫ ω, Complex.exp ((⟪W_seq k ω, u⟫_ℝ : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map (hWm k) (by fun_prop)]
    rw [charFun_apply, integral_map hW (by fun_prop)]; simp_rw [hk]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((by fun_prop : Measurable fun z : E ↦
        Complex.exp ((⟪z, u⟫_ℝ : ℂ) * Complex.I)).comp_aemeasurable (hWm k)).aestronglyMeasurable)
      (integrable_const 1) (fun _ ↦ ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [hWl] with ω hω
    exact ((by fun_prop : Continuous fun z : E ↦
      Complex.exp ((⟪z, u⟫_ℝ : ℂ) * Complex.I)).tendsto (W ω)).comp hω
  let Z_seq (k : ℕ) (ω : Ω) : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) :=
    WithLp.toLp 2 (U₀ ω, Y_seq k ω)
  have hL := hdom (fun k ↦ (by fun_prop : Measurable fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦
      WithLp.toLp 2 p).comp_aemeasurable (hU₀.prodMk (hY_meas k)))
    ((by fun_prop : Measurable fun p : ℝ × WithLp 2 (ℝ × ℝ) ↦
      WithLp.toLp 2 p).comp_aemeasurable (hU₀.prodMk hY))
    (by filter_upwards [hY_lim] with ω hω
        exact ((by fun_prop : Continuous fun y : WithLp 2 (ℝ × ℝ) ↦
          WithLp.toLp 2 (U₀ ω, y)).tendsto (Y ω)).comp hω) t
  have hk (k : ℕ) : charFun (P.map (Z_seq k)) t =
      charFun (P.map U₀) t.ofLp.1 * charFun (P.map (Y_seq k)) t.ofLp.2 :=
    (indepFun_iff_charFun_prod hU₀ (hY_meas k)).mp (hind k) t
  change Tendsto (fun k ↦ charFun (P.map (Z_seq k)) t) atTop _ at hL
  simp_rw [hk] at hL
  exact tendsto_nhds_unique hL (tendsto_const_nhds.mul (hdom hY_meas hY hY_lim t.ofLp.2))

/-- Independence of the shifted innovation $\tilde\Xi_{n+2}$ from the centered velocity
approximation $\tilde U_n$ for a zero-drift linear OU process whenever $U_0$ is independent of the
driving Brownian motion `B`. -/
theorem IsLinearOU.indepFun_xiTilde_velCenteredApprox {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0_meas : AEMeasurable (U 0) P)
    (hU0_ind : IndepFun (U 0) (fun ω t ↦ B t ω) P) {n : ℤ} (hn : 1 ≤ n) :
    IndepFun (fun ω ↦ xiTilde (X · ω) σ τ (n + 2))
      (fun ω ↦ velCenteredApprox (X · ω) τ n) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Ξib : Ω → ℝ := xiTildeOfIntegrated B τ (n + 2)
  let VB : Ω → ℝ := fun ω ↦ (Real.sqrt σ / (2 * τ)) *
    (integratedBrownian B (gridTime τ (n + 1)) ω - integratedBrownian B (gridTime τ (n - 1)) ω)
  have hΞm : MemLp Ξib 2 P := memLp_xiTildeOfIntegrated hB τ (n + 2)
  have hVBm : MemLp VB 2 P := ((hB.memLp_integratedBrownian (gridTime τ (n + 1))).sub
    (hB.memLp_integratedBrownian (gridTime τ (n - 1)))).const_mul _
  have hGauss : HasGaussianLaw (fun ω ↦ (Ξib ω, VB ω)) P := by
    let G : Bool → Ω → ℝ := fun b ω ↦ if b then Ξib ω else VB ω
    have hGP : IsGaussianProcess G P := by
      refine hB.isGaussianProcess_integratedBrownian.of_isGaussianProcess fun b ↦ ?_
      cases b
      · let t₀ := gridTime τ (n - 1); let t₁ := gridTime τ (n + 1); let I : Finset ℝ≥0 := {t₀, t₁}
        refine ⟨I, (Real.sqrt σ / (2 * τ)) • (ContinuousLinearMap.proj ⟨t₁, by simp [I]⟩ -
          ContinuousLinearMap.proj ⟨t₀, by simp [I]⟩), fun ω ↦ ?_⟩
        simp only [G, Bool.false_eq_true, ↓reduceIte, VB, FunLike.coe_smul, sub_apply,
          ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, t₀, t₁, Finset.restrict]
      · let t₁ := gridTime τ (n + 1); let t₂ := gridTime τ (n + 2); let t₃ := gridTime τ (n + 3)
        let I : Finset ℝ≥0 := {t₁, t₂, t₃}
        refine ⟨I, (1 / (τ * Real.sqrt τ)) • (ContinuousLinearMap.proj ⟨t₃, by simp [I]⟩ -
          (2 : ℝ) • ContinuousLinearMap.proj ⟨t₂, by simp [I]⟩ +
          ContinuousLinearMap.proj ⟨t₁, by simp [I]⟩), fun ω ↦ ?_⟩
        simp only [G, ↓reduceIte, Ξib, xiTildeOfIntegrated_def, FunLike.coe_smul, add_apply,
          sub_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, t₁, t₂, t₃,
          Finset.restrict, show n + 2 + 1 = n + 3 by ring, show n + 2 - 1 = n + 1 by ring]
    simpa [G] using hGP.hasGaussianLaw_prodMk (s := true) (t := false)
  have hcov0 : cov[Ξib, VB; P] = 0 := by
    change cov[fun ω ↦ xiTildeOfIntegrated B τ (n + 2) ω, VB; P] = 0
    dsimp only [VB]; simp_rw [xiTildeOfIntegrated_def]
    have hI (k : ℤ) := hB.memLp_integratedBrownian (gridTime τ k)
    have hVy : MemLp (fun ω ↦ integratedBrownian B (gridTime τ (n + 1)) ω -
        integratedBrownian B (gridTime τ (n - 1)) ω) 2 P :=
      (hI (n + 1)).sub (hI (n - 1))
    have hlin (x : Ω → ℝ) (hx : MemLp x 2 P) :
        cov[x, fun ω ↦ integratedBrownian B (gridTime τ (n + 1)) ω -
            integratedBrownian B (gridTime τ (n - 1)) ω; P] =
          cov[x, integratedBrownian B (gridTime τ (n + 1)); P] -
            cov[x, integratedBrownian B (gridTime τ (n - 1)); P] :=
      covariance_sub_right hx (hI (n + 1)) (hI (n - 1))
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_second_diff_left (hI _) (hI _) (hI _) hVy,
      hlin _ (hI _), hlin _ (hI _), hlin _ (hI _)]
    repeat rw [covariance_integratedBrownian_grid hB hτ (by omega) (by omega)]
    repeat rw [ibCovKernel_of_ge (by omega)]
    push_cast; ring
  have hΞ_VB : IndepFun Ξib VB P := hGauss.indepFun_of_covariance_eq_zero hcov0
  have hU0_pair : IndepFun (U 0) (fun ω ↦ WithLp.toLp 2 (Ξib ω, VB ω)) P := by
    let rI (t : ℝ≥0) (k : ℕ) (f : ℝ≥0 → ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1),
      ((t : ℝ) / ((k : ℝ) + 1)) * f (((j : ℝ) * (t : ℝ) / ((k : ℝ) + 1)).toNNReal)
    have hrI_lim (t : ℝ≥0) (ω : Ω) (hBc : Continuous (B · ω)) :
        Tendsto (fun k ↦ rI t k (B · ω)) atTop (𝓝 (integratedBrownian B t ω)) := by
      simpa [rI, integratedBrownian_apply] using
        tendsto_leftRiemannSum_Icc (continuous_toNNReal_comp hBc) (NNReal.coe_nonneg t)
    let F_seq (k : ℕ) (f : ℝ≥0 → ℝ) : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2
      ((1 / (τ * Real.sqrt τ)) * (rI (gridTime τ (n + 2 + 1)) k f -
        2 * rI (gridTime τ (n + 2)) k f + rI (gridTime τ (n + 2 - 1)) k f),
       (Real.sqrt σ / (2 * τ)) * (rI (gridTime τ (n + 1)) k f - rI (gridTime τ (n - 1)) k f))
    have hrI_ae (t : ℝ≥0) (k : ℕ) : AEMeasurable (fun ω ↦ rI t k (B · ω)) P :=
      Finset.aemeasurable_fun_sum _ fun j _ ↦ (hB.toIsPreBrownianReal.aemeasurable _).const_mul _
    have hFm (k : ℕ) : AEMeasurable (fun ω ↦ F_seq k (B · ω)) P :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ WithLp.toLp 2 p).comp_aemeasurable
        ((((hrI_ae _ k).sub ((hrI_ae _ k).const_mul 2)).add (hrI_ae _ k)).const_mul _ |>.prodMk
          (((hrI_ae _ k).sub (hrI_ae _ k)).const_mul _))
    refine indepFun_const_left_of_tendsto_ae hU0_meas hFm (fun k ↦ hU0_ind.comp measurable_id
      (show Measurable (F_seq k) from by
        dsimp only [F_seq, rI]
        exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ WithLp.toLp 2 p).comp
          (Measurable.prodMk (by fun_prop) (by fun_prop)))) ?_
    filter_upwards [hB.cont] with ω hBc
    have hΞlim : Tendsto (fun k ↦ (1 / (τ * Real.sqrt τ)) *
        (rI (gridTime τ (n + 2 + 1)) k (B · ω) - 2 * rI (gridTime τ (n + 2)) k (B · ω) +
          rI (gridTime τ (n + 2 - 1)) k (B · ω))) atTop (𝓝 (Ξib ω)) := by
      simpa only [Ξib, xiTildeOfIntegrated_def] using
        tendsto_const_nhds.mul (((hrI_lim _ ω hBc).sub (tendsto_const_nhds.mul
          (hrI_lim _ ω hBc))).add (hrI_lim _ ω hBc))
    have hVBlim : Tendsto (fun k ↦ (Real.sqrt σ / (2 * τ)) *
        (rI (gridTime τ (n + 1)) k (B · ω) - rI (gridTime τ (n - 1)) k (B · ω)))
        atTop (𝓝 (VB ω)) :=
      tendsto_const_nhds.mul ((hrI_lim _ ω hBc).sub (hrI_lim _ ω hBc))
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ WithLp.toLp 2 p).tendsto (Ξib ω, VB ω)).comp
      (hΞlim.prodMk_nhds hVBlim)
  have hU0_VB_Ξ : IndepFun (fun ω ↦ U 0 ω + VB ω) Ξib P := by
    let U0mk := hU0_meas.mk (U 0); let Ξmk := hΞm.aemeasurable.mk Ξib
    let Vmk := hVBm.aemeasurable.mk VB
    have h1 : IndepFun U0mk (fun ω ↦ (Ξmk ω, Vmk ω)) P :=
      (hU0_pair.comp measurable_id
        (by fun_prop : Measurable fun z : WithLp 2 (ℝ × ℝ) ↦ z.ofLp)).congr hU0_meas.ae_eq_mk
          (by filter_upwards [hΞm.aemeasurable.ae_eq_mk, hVBm.aemeasurable.ae_eq_mk] with ω h1 h2
              simp [Ξmk, Vmk, h1, h2])
    have h2 : IndepFun Ξmk Vmk P :=
      hΞ_VB.congr hΞm.aemeasurable.ae_eq_mk hVBm.aemeasurable.ae_eq_mk
    rw [ProbabilityTheory.IndepFun_iff_Indep] at h1 h2
    change Indep (MeasurableSpace.comap U0mk Real.measurableSpace)
      (MeasurableSpace.comap (fun ω ↦ (Ξmk ω, Vmk ω))
        (MeasurableSpace.prod Real.measurableSpace Real.measurableSpace)) P at h1
    rw [MeasurableSpace.comap_prodMk, sup_comm] at h1
    have hsup := ProbabilityTheory.Indep.sup_left h2.symm h1
      hVBm.aemeasurable.measurable_mk.comap_le hU0_meas.measurable_mk.comap_le
      hΞm.aemeasurable.measurable_mk.comap_le
    have hcomap : MeasurableSpace.comap (fun ω ↦ (U0mk ω, Vmk ω))
          (MeasurableSpace.prod Real.measurableSpace Real.measurableSpace) ≤
        MeasurableSpace.comap Vmk Real.measurableSpace ⊔
          MeasurableSpace.comap U0mk Real.measurableSpace := by
      rw [MeasurableSpace.comap_prodMk, sup_comm]
    have hpair : IndepFun (fun ω ↦ (U0mk ω, Vmk ω)) Ξmk P :=
      (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left hsup hcomap)
    exact (hpair.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) measurable_id).congr
      (by filter_upwards [hU0_meas.ae_eq_mk, hVBm.aemeasurable.ae_eq_mk] with ω h1 h2
          simp [U0mk, Vmk, h1, h2]) hΞm.aemeasurable.ae_eq_mk.symm
  refine hU0_VB_Ξ.symm.congr
    (xiTilde_ae_eq_xiTildeOfIntegrated hB hσ hτ hW hOU (by omega)).symm ?_
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hBc hB0
  have hWc : Continuous (W · ω) := by
    simpa only [show (W · ω) = fun r ↦ B r.toNNReal ω from funext fun r ↦ hW r ω] using
      continuous_toNNReal_comp hBc
  have hX (k : ℤ) (hk : 0 ≤ k) : X (sampleTime τ k) ω =
      X 0 ω + sampleTime τ k * U 0 ω + Real.sqrt σ * integratedBrownian B (gridTime τ k) ω := by
    have hx := hOU.zero_drift_pos (ω := ω) hWc le_rfl (sampleTime_nonneg hτ.le hk)
    rw [intervalIntegral.integral_congr (g := fun r ↦ B r.toNNReal ω)
        (fun r _ ↦ by rw [hW, hW, Real.toNNReal_zero, hB0, sub_zero]),
      show (∫ r in (0 : ℝ)..sampleTime τ k, B r.toNNReal ω) =
        integratedBrownian B (gridTime τ k) ω by
        rw [integratedBrownian_apply, gridTime_def,
          Real.coe_toNNReal _ (sampleTime_nonneg hτ.le hk)],
      sub_zero] at hx
    exact hx
  rw [velCenteredApprox_def, velHalfApprox_def, velHalfApprox_def]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, sub_add_cancel,
    hX (n + 1) (by omega), hX (n - 1) (by omega)]
  dsimp only [VB]; simp only [sampleTime_def]; push_cast
  have hτ_ne : τ ≠ 0 := hτ.ne'; symm; field_simp; ring

/-- Zero expected drift of the shifted discrete-time SGD step `shiftedSGDStepOU` at
$\theta = \theta_\ast = 0$ whenever $U_0$ is square-integrable and independent of the driving
Brownian motion `B`. -/
theorem IsLinearOU.integral_shiftedSGDStepOU_at_zero {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0_mem : MemLp (U 0) 2 P)
    (hU0_ind : IndepFun (U 0) (fun ω t ↦ B t ω) P) (c₁ c₂ : ℝ) {n : ℤ} (hn : 1 ≤ n) :
    P[fun ω ↦ shiftedSGDStepOU (X · ω) τ c₁ c₂ n 0] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hind := hOU.indepFun_xiTilde_velCenteredApprox hB hσ hτ hW hU0_mem.aemeasurable hU0_ind hn
  have hvm : MemLp (fun ω ↦ velCenteredApprox (X · ω) τ n) 2 P := by
    simpa [velCenteredApprox_def, smul_eq_mul] using
      ((memLp_velHalfApprox hB hτ hW hOU hU0_mem (by omega : 0 ≤ n)).add
        (memLp_velHalfApprox hB hτ hW hOU hU0_mem (by omega : 0 ≤ n - 1))).const_mul (1 / 2 : ℝ)
  have hseq : (fun ω ↦ shiftedSGDStepOU (X · ω) τ c₁ c₂ n 0) =
      fun ω ↦ -(learningRate c₁ c₂ (sampleTime τ n) * Real.sqrt (σ * τ)) *
        (xiTilde (X · ω) σ τ (n + 2) * velCenteredApprox (X · ω) τ n) := by
    ext ω
    simp only [shiftedSGDStepOU_def, xiTilde_def, zero_mul, add_zero, zero_sub,
      show n + 2 - 1 = n + 1 by ring]
    have := (Real.sqrt_pos.mpr (mul_pos hσ hτ)).ne'
    field_simp
  rw [hseq, integral_const_mul,
    ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
      (memLp_xiTilde_zeroDrift hB hσ hτ hW hOU (by omega : 1 ≤ n + 2)).aestronglyMeasurable
      hvm.aestronglyMeasurable,
    hOU.integral_xiTilde hB hσ hτ hW (by omega : 1 ≤ n + 2), zero_mul, mul_zero]

end ShiftedSGDUnbiasedness

/-! ### Part 4: Counterexample for the sign discrepancy in the shifted OU SGD step -/

section ShiftedSGDSignCounterexample

private noncomputable def unitOUFluctuation (r : ℝ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess r.toNNReal ω

private lemma aestronglyMeasurable_unitOUFluctuation_prod :
    AEStronglyMeasurable (Function.uncurry unitOUFluctuation)
      ((volume.restrict (Ioc (0 : ℝ) 4)).prod stdWienerInfinitePi) := by
  let P := stdWienerInfinitePi; let μ := volume.restrict (Ioc (0 : ℝ) 4)
  have hV_ae (r : ℝ) : AEStronglyMeasurable (unitOUFluctuation r) P :=
    (isBrownianReal_gluedWienerProcess.memLp_ornsteinUhlenbeckPathwise 1 0 1 0
      r.toNNReal).aestronglyMeasurable
  let rgrid (n k : ℕ) : ℝ := (k : ℝ) / ((n : ℝ) + 1)
  let Hn (n : ℕ) (p : ℝ × (ℕ → C(unitInterval, ℝ))) : ℝ :=
    ∑ k ∈ Finset.range (4 * (n + 1) + 1),
      (Set.indicator {r : ℝ | Nat.floor (((n : ℝ) + 1) * r) = k} (fun _ ↦ (1 : ℝ)) p.1) *
        unitOUFluctuation (rgrid n k) p.2
  have hHn_meas (n : ℕ) : AEStronglyMeasurable (Hn n) (μ.prod P) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    have hm : Measurable (fun r : ℝ ↦
        Set.indicator {r : ℝ | Nat.floor (((n : ℝ) + 1) * r) = k} (fun _ ↦ (1 : ℝ)) r) :=
      measurable_const.indicator ((Nat.measurable_floor.comp
        (measurable_const.mul measurable_id)) (measurableSet_singleton k))
    exact (hm.comp measurable_fst).aestronglyMeasurable.mul (hV_ae (rgrid n k)).comp_snd
  refine aestronglyMeasurable_of_tendsto_ae atTop hHn_meas ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with ⟨r, ω⟩ hr
  have hcont : Continuous (fun s : ℝ ↦ unitOUFluctuation s ω) :=
    (continuous_ornsteinUhlenbeckPathwise 1 0 1 0
      (continuous_gluedWienerProcess ω)).comp continuous_real_toNNReal
  have hfloor_lt (n : ℕ) : Nat.floor (((n : ℝ) + 1) * r) < 4 * (n + 1) + 1 := by
    rw [Nat.floor_lt (mul_nonneg (by positivity) hr.1.le)]; push_cast; nlinarith [hr.1, hr.2]
  have hEq (n : ℕ) : Hn n (r, ω) =
      unitOUFluctuation (rgrid n (Nat.floor (((n : ℝ) + 1) * r))) ω := by
    dsimp only [Hn]; rw [Finset.sum_eq_single (Nat.floor (((n : ℝ) + 1) * r))]
    · simp
    · intro k _ hkne; simp [Set.indicator_of_notMem, hkne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (hfloor_lt n)) hnot
  have ht_lim : Tendsto (fun n : ℕ ↦ rgrid n (Nat.floor (((n : ℝ) + 1) * r))) atTop (𝓝 r) := by
    have hlo : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa only [sub_zero, Function.comp_apply, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_nhds (x := r)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds (x := r)) ?_ ?_
    · filter_upwards with n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl := Nat.lt_floor_add_one (((n : ℝ) + 1) * r)
      dsimp only [rgrid]; rw [le_div_iff₀ hn1, sub_mul, div_mul_cancel₀ _ hn1.ne']; linarith
    · filter_upwards with n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl := Nat.floor_le (mul_nonneg hn1.le hr.1.le)
      dsimp only [rgrid]; rw [div_le_iff₀ hn1]; linarith
  exact (hcont.tendsto r |>.comp ht_lim).congr (fun n ↦ (hEq n).symm)

private lemma integrable_unitOUFluctuation_sq_prod :
    Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ (unitOUFluctuation p.1 p.2) ^ 2)
      ((volume.restrict (Ioc (0 : ℝ) 4)).prod stdWienerInfinitePi) := by
  let P := stdWienerInfinitePi; let μ := volume.restrict (Ioc (0 : ℝ) 4)
  have hB : IsBrownianReal gluedWienerProcess P := isBrownianReal_gluedWienerProcess
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ (unitOUFluctuation p.1 p.2) ^ 2) (μ.prod P) :=
    aestronglyMeasurable_unitOUFluctuation_prod.pow 2
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun r ↦
    (hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 0 r.toNNReal).integrable_sq, ?_⟩
  have hEq (r : ℝ) : ∫ ω, ‖(unitOUFluctuation r ω) ^ 2‖ ∂P =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r.toNNReal : ℝ))) := by
    have hv := hB.variance_ornsteinUhlenbeckPathwise one_pos 0 1 0 r.toNNReal
    have hm := hB.integral_ornsteinUhlenbeckPathwise 1 0 1 0 r.toNNReal
    have hmem := hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 0 r.toNNReal
    rw [variance_eq_integral hmem.aemeasurable, hm, ornsteinUhlenbeckMean_apply] at hv
    simp only [mul_zero, add_zero, sub_zero] at hv
    rw [coe_ornsteinUhlenbeckVar one_pos r.toNNReal.coe_nonneg 1] at hv
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ∫ ω, (ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess r.toNNReal ω) ^ 2 ∂P = _
    rw [hv]; simp only [mul_one, one_pow]
  simp_rw [hEq]
  have : Continuous (fun r : ℝ ↦ (r.toNNReal : ℝ)) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  exact (by fun_prop : Continuous fun r : ℝ ↦
    (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r.toNNReal : ℝ)))).integrableOn_Ioc.integrable

private lemma integrable_unitOUFluctuation_prod :
    Integrable (Function.uncurry unitOUFluctuation)
      ((volume.restrict (Ioc (0 : ℝ) 4)).prod stdWienerInfinitePi) := by
  refine ((integrable_const (1 : ℝ)).add integrable_unitOUFluctuation_sq_prod).mono'
    aestronglyMeasurable_unitOUFluctuation_prod (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.uncurry, Pi.add_apply]; rw [Real.norm_eq_abs]
  nlinarith [sq_abs (unitOUFluctuation p.1 p.2), sq_nonneg (|unitOUFluctuation p.1 p.2| - 1)]

private noncomputable def unitOUHalfFluct (k : ℤ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  ∫ r in (k : ℝ)..((k : ℝ) + 1), unitOUFluctuation r ω

private lemma unitOUHalfFluct_props {k : ℤ} (hk0 : 0 ≤ k) (hk3 : k ≤ 3) :
    MemLp (unitOUHalfFluct k) 2 stdWienerInfinitePi ∧
      stdWienerInfinitePi[unitOUHalfFluct k] = 0 ∧
      ∫ ω, (unitOUHalfFluct k ω) ^ 2 ∂stdWienerInfinitePi ≤ 1 / 2 := by
  let P := stdWienerInfinitePi
  have hB : IsBrownianReal gluedWienerProcess P := isBrownianReal_gluedWienerProcess
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hsub : Ioc (k : ℝ) ((k : ℝ) + 1) ⊆ Ioc (0 : ℝ) 4 :=
    Ioc_subset_Ioc (by exact_mod_cast hk0) (by exact_mod_cast (by omega : k + 1 ≤ 4))
  have hV_sub : Integrable (Function.uncurry unitOUFluctuation)
      ((volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))).prod P) :=
    integrable_unitOUFluctuation_prod.mono_measure
      (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hV2_sub : Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      (unitOUFluctuation p.1 p.2) ^ 2)
      ((volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))).prod P) :=
    integrable_unitOUFluctuation_sq_prod.mono_measure
      (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hmean : P[unitOUHalfFluct k] = 0 := by
    have hV_uIoc : Integrable (Function.uncurry unitOUFluctuation)
        ((volume.restrict (uIoc (k : ℝ) ((k : ℝ) + 1))).prod P) := by rwa [uIoc_of_le hk_le]
    dsimp only [unitOUHalfFluct]
    rw [← MeasureTheory.intervalIntegral_integral_swap (a := (k : ℝ)) (b := (k : ℝ) + 1)
      (μ := P) (f := unitOUFluctuation) hV_uIoc]
    have hzero (r : ℝ) : ∫ ω, unitOUFluctuation r ω ∂P = 0 := by
      simpa [unitOUFluctuation, ornsteinUhlenbeckMean_apply] using
        hB.integral_ornsteinUhlenbeckPathwise 1 0 1 0 r.toNNReal
    simp_rw [hzero]; exact intervalIntegral.integral_zero
  have hmeas : AEStronglyMeasurable (unitOUHalfFluct k) P := by
    have heq : (fun ω ↦ ∫ r in Ioc (k : ℝ) ((k : ℝ) + 1), unitOUFluctuation r ω) =
        unitOUHalfFluct k := funext fun ω ↦ (intervalIntegral.integral_of_le hk_le).symm
    rw [← heq]; exact hV_sub.integral_prod_right.aestronglyMeasurable
  have hrhs_int : Integrable (fun ω ↦ ∫ r in (k : ℝ)..((k : ℝ) + 1),
      (unitOUFluctuation r ω) ^ 2) P := by
    simp_rw [intervalIntegral.integral_of_le hk_le]; exact hV2_sub.integral_prod_right
  have hpt : ∀ ω, ‖(unitOUHalfFluct k ω) ^ 2‖ ≤
      ∫ r in (k : ℝ)..((k : ℝ) + 1), (unitOUFluctuation r ω) ^ 2 := fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcont : Continuous (fun r : ℝ ↦ unitOUFluctuation r ω) :=
      (continuous_ornsteinUhlenbeckPathwise 1 0 1 0
        (continuous_gluedWienerProcess ω)).comp continuous_real_toNNReal
    have h1 := hcont.intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + 1)
    have h2 : IntervalIntegrable (fun r ↦ (unitOUFluctuation r ω) ^ 2) volume
        (k : ℝ) ((k : ℝ) + 1) :=
      (hcont.pow 2).intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + 1)
    let c : ℝ := ∫ r in (k : ℝ)..((k : ℝ) + 1), unitOUFluctuation r ω
    have h1c : IntervalIntegrable (fun r ↦ (2 * c) * unitOUFluctuation r ω) volume
        (k : ℝ) ((k : ℝ) + 1) :=
      h1.const_mul (2 * c)
    have h12 : IntervalIntegrable
        (fun r ↦ (unitOUFluctuation r ω) ^ 2 - (2 * c) * unitOUFluctuation r ω) volume
        (k : ℝ) ((k : ℝ) + 1) :=
      h2.sub h1c
    have hnn : 0 ≤ ∫ r in (k : ℝ)..((k : ℝ) + 1), (unitOUFluctuation r ω - c) ^ 2 :=
      intervalIntegral.integral_nonneg hk_le fun _ _ ↦ sq_nonneg _
    rw [show (fun r : ℝ ↦ (unitOUFluctuation r ω - c) ^ 2) =
        fun r ↦ ((unitOUFluctuation r ω) ^ 2 - (2 * c) * unitOUFluctuation r ω) + c ^ 2 by
          ext r; ring,
      intervalIntegral.integral_add h12 intervalIntegrable_const,
      intervalIntegral.integral_sub h2 h1c, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul,
      show ((k : ℝ) + 1 - (k : ℝ)) = 1 by ring, one_mul] at hnn
    have hc2 : 2 * c * (∫ r in (k : ℝ)..((k : ℝ) + 1), unitOUFluctuation r ω) = 2 * c ^ 2 := by
      dsimp only [c]; ring
    change c ^ 2 ≤ _; dsimp only [c]; linarith
  have hsq_int : Integrable (fun ω ↦ (unitOUHalfFluct k ω) ^ 2) P :=
    hrhs_int.mono' (hmeas.pow 2) (Eventually.of_forall hpt)
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq_int, hmean, ?_⟩
  have h1 : ∫ ω, (unitOUHalfFluct k ω) ^ 2 ∂P ≤
      ∫ ω, (∫ r in (k : ℝ)..((k : ℝ) + 1), (unitOUFluctuation r ω) ^ 2) ∂P :=
    integral_mono hsq_int hrhs_int fun ω ↦ by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hpt ω
  have hV2_uIoc : Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
      (unitOUFluctuation p.1 p.2) ^ 2) ((volume.restrict (uIoc (k : ℝ) ((k : ℝ) + 1))).prod P) := by
    rwa [uIoc_of_le hk_le]
  rw [← MeasureTheory.intervalIntegral_integral_swap (a := (k : ℝ)) (b := (k : ℝ) + 1)
    (μ := P) (f := fun r ω ↦ (unitOUFluctuation r ω) ^ 2) hV2_uIoc] at h1
  have hpt_r (r : ℝ) : ∫ ω, (unitOUFluctuation r ω) ^ 2 ∂P ≤ 1 / 2 := by
    have hv := hB.variance_ornsteinUhlenbeckPathwise one_pos 0 1 0 r.toNNReal
    have hm := hB.integral_ornsteinUhlenbeckPathwise 1 0 1 0 r.toNNReal
    have hmr := hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 0 r.toNNReal
    rw [variance_eq_integral hmr.aemeasurable, hm, ornsteinUhlenbeckMean_apply] at hv
    simp only [mul_zero, add_zero, sub_zero] at hv
    rw [coe_ornsteinUhlenbeckVar one_pos r.toNNReal.coe_nonneg 1] at hv
    have hexp_pos : 0 < Real.exp (-2 * (r.toNNReal : ℝ)) := Real.exp_pos _
    change ∫ ω, (ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess r.toNNReal ω) ^ 2 ∂P ≤ _
    rw [hv]; nlinarith
  have hint_r : IntervalIntegrable (fun r ↦ ∫ ω, (unitOUFluctuation r ω) ^ 2 ∂P) volume
      (k : ℝ) ((k : ℝ) + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hk_le]; exact hV2_sub.integral_prod_left
  have h2 := intervalIntegral.integral_mono_on hk_le hint_r intervalIntegrable_const
    fun r _ ↦ hpt_r r
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show ((k : ℝ) + 1 - (k : ℝ)) * (1 / 2 : ℝ) = 1 / 2 by ring] at h2
  exact h1.trans h2

private lemma linComb_unitOUHalfFluct_props (a b : ℝ) {j k : ℤ}
    (hj0 : 0 ≤ j) (hj3 : j ≤ 3) (hk0 : 0 ≤ k) (hk3 : k ≤ 3) :
    let Z : (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun ω ↦ a * unitOUHalfFluct j ω + b * unitOUHalfFluct k ω
    MemLp Z 2 stdWienerInfinitePi ∧ stdWienerInfinitePi[Z] = 0 ∧
      ∫ ω, (Z ω) ^ 2 ∂stdWienerInfinitePi ≤ a ^ 2 + b ^ 2 := by
  let P := stdWienerInfinitePi
  obtain ⟨hjm, hje, hjv⟩ := unitOUHalfFluct_props hj0 hj3
  obtain ⟨hkm, hke, hkv⟩ := unitOUHalfFluct_props hk0 hk3
  have hm : MemLp (fun ω ↦ a * unitOUHalfFluct j ω + b * unitOUHalfFluct k ω) 2 P :=
    (hjm.const_mul a).add (hkm.const_mul b)
  have he : P[fun ω ↦ a * unitOUHalfFluct j ω + b * unitOUHalfFluct k ω] = 0 := by
    rw [MeasureTheory.integral_add ((hjm.integrable one_le_two).const_mul a)
      ((hkm.integrable one_le_two).const_mul b), integral_const_mul, integral_const_mul,
      hje, hke, mul_zero, mul_zero, add_zero]
  have h2 : ∫ ω, (a * unitOUHalfFluct j ω + b * unitOUHalfFluct k ω) ^ 2 ∂P ≤ a ^ 2 + b ^ 2 := by
    have h := integral_add_two_sq_le (hjm.const_mul a) (hkm.const_mul b)
    have hja : ∫ ω, (a * unitOUHalfFluct j ω) ^ 2 ∂P =
        a ^ 2 * ∫ ω, (unitOUHalfFluct j ω) ^ 2 ∂P := by
      simp_rw [mul_pow, integral_const_mul]
    have hkb : ∫ ω, (b * unitOUHalfFluct k ω) ^ 2 ∂P =
        b ^ 2 * ∫ ω, (unitOUHalfFluct k ω) ^ 2 ∂P := by
      simp_rw [mul_pow, integral_const_mul]
    have ha0 : 0 ≤ 2 * a ^ 2 := by positivity
    have hb0 : 0 ≤ 2 * b ^ 2 := by positivity
    nlinarith [h, hja, hkb, hjv, hkv]
  exact ⟨hm, he, h2⟩

private lemma affine_prod_integral_le {A B : (ℕ → C(unitInterval, ℝ)) → ℝ}
    (hAm : MemLp A 2 stdWienerInfinitePi) (hBm : MemLp B 2 stdWienerInfinitePi)
    (hA0 : stdWienerInfinitePi[A] = 0) (hB0 : stdWienerInfinitePi[B] = 0)
    {vA vB : ℝ} (hAv : ∫ ω, (A ω) ^ 2 ∂stdWienerInfinitePi ≤ vA)
    (hBv : ∫ ω, (B ω) ^ 2 ∂stdWienerInfinitePi ≤ vB) (dA dB : ℝ) :
    Integrable (fun ω ↦ (dA + A ω) * (dB + B ω)) stdWienerInfinitePi ∧
      stdWienerInfinitePi[fun ω ↦ (dA + A ω) * (dB + B ω)] ≤ dA * dB + (vA + vB) / 2 := by
  let P := stdWienerInfinitePi
  have h1 : Integrable (fun _ : ℕ → C(unitInterval, ℝ) ↦ dA * dB) P := integrable_const _
  have h2 : Integrable (fun ω ↦ dA * B ω) P := (hBm.integrable one_le_two).const_mul dA
  have h3 : Integrable (fun ω ↦ dB * A ω) P := (hAm.integrable one_le_two).const_mul dB
  have h4 : Integrable (fun ω ↦ A ω * B ω) P := hAm.integrable_mul hBm
  have hEq : (fun ω ↦ (dA + A ω) * (dB + B ω)) =
      fun ω ↦ (dA * dB + dA * B ω + dB * A ω) + A ω * B ω := by
    ext ω; ring
  have h123 : Integrable (fun ω ↦ dA * dB + dA * B ω + dB * A ω) P := (h1.add h2).add h3
  have hint : Integrable (fun ω ↦ (dA + A ω) * (dB + B ω)) P := by
    rw [hEq]; exact h123.add h4
  have hRHS : Integrable (fun ω ↦ ((A ω) ^ 2 + (B ω) ^ 2) / 2) P :=
    (hAm.integrable_sq.add hBm.integrable_sq).div_const 2
  have hmono : ∫ ω, A ω * B ω ∂P ≤ (vA + vB) / 2 := by
    have hle : ∫ ω, A ω * B ω ∂P ≤ ∫ ω, ((A ω) ^ 2 + (B ω) ^ 2) / 2 ∂P :=
      integral_mono h4 hRHS fun ω ↦ by dsimp only; nlinarith [sq_nonneg (A ω - B ω)]
    rw [integral_div, MeasureTheory.integral_add hAm.integrable_sq hBm.integrable_sq] at hle
    linarith
  have heval : P[fun ω ↦ (dA + A ω) * (dB + B ω)] = dA * dB + P[fun ω ↦ A ω * B ω] := by
    rw [hEq, MeasureTheory.integral_add (f := fun ω ↦ dA * dB + dA * B ω + dB * A ω)
        (g := fun ω ↦ A ω * B ω) h123 h4,
      MeasureTheory.integral_add (f := fun ω ↦ dA * dB + dA * B ω) (g := fun ω ↦ dB * A ω)
        (h1.add h2) h3,
      MeasureTheory.integral_add (f := fun _ ↦ dA * dB) (g := fun ω ↦ dA * B ω) h1 h2,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hA0, hB0]
    ring
  exact ⟨hint, by linarith⟩

/-- Concrete Wiener-space counterexample demonstrating the sign discrepancy in the literal Eq. (23)
shifted OU SGD update: on `stdWienerInfinitePi` driven by `gluedWienerProcess` with parameters
$\theta_\ast = \sigma = \tau = c_1 = c_2 = 1$, $n = 1$, and initial velocity $u_0 = 100$, the
literal update has expectation strictly below $\theta_\ast = 1$ and differs in expectation from
the sign-corrected `shiftedSGDStepOU`. -/
theorem wiener_shiftedSGDStepOU_sign_typo_counterexample :
    let B := gluedWienerProcess
    let W : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦ B r.toNNReal ω
    let U := ouVel 1 1 100 B
    let X := ouPos 1 1 0 100 B
    let literalStep : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
      (1 : ℝ) + learningRate 1 1 (sampleTime 1 1) * velCenteredApprox (X · ω) 1 1 *
        (velHalfApprox (X · ω) 1 3 - velHalfApprox (X · ω) 1 2 -
          1 * velCenteredApprox (X · ω) 1 3 * 1)
    IsLinearOU 1 1 W X U ∧
      Integrable literalStep stdWienerInfinitePi ∧
      Integrable (fun ω ↦ shiftedSGDStepOU (X · ω) 1 1 1 1 1) stdWienerInfinitePi ∧
      stdWienerInfinitePi[literalStep] < 1 ∧
      stdWienerInfinitePi[literalStep] ≠
        stdWienerInfinitePi[fun ω ↦ shiftedSGDStepOU (X · ω) 1 1 1 1 1] := by
  let P := stdWienerInfinitePi; let B := gluedWienerProcess
  let W : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦ B r.toNNReal ω
  let U := ouVel 1 1 100 B; let X := ouPos 1 1 0 100 B
  have hOU : IsLinearOU 1 1 W X U := isLinearOU_ouProcess 1 1 0 100 continuous_gluedWienerProcess
  let x : ℝ := Real.exp (-1)
  have hvelHalf (k : ℤ) (hk : 0 ≤ k) (ω : ℕ → C(unitInterval, ℝ)) :
      velHalfApprox (X · ω) 1 k =
        100 * (x ^ k.toNat - x ^ (k.toNat + 1)) + unitOUHalfFluct k ω := by
    rw [velHalfApprox_def, one_div_one, one_smul]
    have hXsub : X (sampleTime 1 (k + 1)) ω - X (sampleTime 1 k) ω =
        ∫ r in (k : ℝ)..((k : ℝ) + 1), U r ω := by
      simp only [X, ouPos_def, sampleTime_def, mul_one, Int.cast_add, Int.cast_one]
      have huc : Continuous (fun r : ℝ ↦ U r ω) :=
        continuous_ouVel 1 1 100 (continuous_gluedWienerProcess ω)
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (huc.intervalIntegrable 0 (k : ℝ)) (huc.intervalIntegrable (k : ℝ) ((k : ℝ) + 1))
      linarith
    have hcongr : (∫ r in (k : ℝ)..((k : ℝ) + 1), U r ω) =
        ∫ r in (k : ℝ)..((k : ℝ) + 1), (100 * Real.exp (-r) + unitOUFluctuation r ω) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hr
      dsimp only [U, unitOUFluctuation, B]
      rw [ouVel_eq_exp_add_zero, ouVel_def, Real.sqrt_one,
        Real.coe_toNNReal _ (le_trans (by exact_mod_cast hk) hr.1)]
      simp only [neg_mul, one_mul]; ring
    have hucV : Continuous (fun r : ℝ ↦ unitOUFluctuation r ω) :=
      (continuous_ornsteinUhlenbeckPathwise 1 0 1 0
        (continuous_gluedWienerProcess ω)).comp continuous_real_toNNReal
    have hdecomp : (∫ r in (k : ℝ)..((k : ℝ) + 1), U r ω) =
        (∫ r in (k : ℝ)..((k : ℝ) + 1), 100 * Real.exp (-r)) + unitOUHalfFluct k ω := by
      rw [hcongr, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun r : ℝ ↦ 100 * Real.exp (-r)).intervalIntegrable _ _)
        (hucV.intervalIntegrable _ _)]
      rfl
    have hd : ∀ r ∈ uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun s : ℝ ↦ -100 * Real.exp (-s)) (100 * Real.exp (-r)) r := fun r _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s) (-1) r := (hasDerivAt_id r).neg
      simpa using (hlin.exp.const_mul (-100)).congr_deriv (by ring)
    have hdet := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun r : ℝ ↦ 100 * Real.exp (-r)).intervalIntegrable _ _)
    have hpow (m : ℕ) : Real.exp (-(m : ℝ)) = x ^ m := by
      dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hk_nat : (k : ℝ) = ((k.toNat : ℕ) : ℝ) := by norm_cast; exact (Int.toNat_of_nonneg hk).symm
    have hkp1 : ((k.toNat : ℕ) : ℝ) + 1 = ((k.toNat + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hXsub, hdecomp, hdet, hk_nat, hkp1, hpow (k.toNat + 1), hpow k.toNat]; ring
  let d1 : ℝ := 50 * (1 - x ^ 2)
  let Z1 := fun ω ↦ (1 / 2 : ℝ) * unitOUHalfFluct 1 ω + (1 / 2 : ℝ) * unitOUHalfFluct 0 ω
  let dDiff : ℝ := 100 * (-(x ^ 2) + 2 * x ^ 3 - x ^ 4)
  let ZDiff := fun ω ↦ 1 * unitOUHalfFluct 3 ω + (-1 : ℝ) * unitOUHalfFluct 2 ω
  let d3 : ℝ := 50 * (x ^ 2 - x ^ 4)
  let Z3 := fun ω ↦ (1 / 2 : ℝ) * unitOUHalfFluct 3 ω + (1 / 2 : ℝ) * unitOUHalfFluct 2 ω
  let ZLit := fun ω ↦ (1 / 2 : ℝ) * unitOUHalfFluct 3 ω + (-3 / 2 : ℝ) * unitOUHalfFluct 2 ω
  let ZCorr := fun ω ↦ (3 / 2 : ℝ) * unitOUHalfFluct 3 ω + (-1 / 2 : ℝ) * unitOUHalfFluct 2 ω
  obtain ⟨hZ1m, hZ1e, hZ1v⟩ := linComb_unitOUHalfFluct_props (1 / 2) (1 / 2) (j := 1) (k := 0)
    (by omega) (by omega) le_rfl (by omega)
  obtain ⟨hZDm, hZDe, hZDv⟩ := linComb_unitOUHalfFluct_props 1 (-1) (j := 3) (k := 2)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hZLm, hZLe, hZLv⟩ := linComb_unitOUHalfFluct_props (1 / 2) (-3 / 2) (j := 3) (k := 2)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hZCm, hZCe, hZCv⟩ := linComb_unitOUHalfFluct_props (3 / 2) (-1 / 2) (j := 3) (k := 2)
    (by omega) (by omega) (by omega) (by omega)
  have hx_lo : (0.35 : ℝ) < x := by
    have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv := inv_strictAnti₀ (Real.exp_pos 1) h1
    rw [← Real.exp_neg] at hinv; change (2.8 : ℝ)⁻¹ < x at hinv
    linarith [show (0.35 : ℝ) < (2.8 : ℝ)⁻¹ by norm_num]
  have hx_hi : x < (0.38 : ℝ) := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have hd1_gt : (40 : ℝ) < d1 := by
    dsimp only [d1]; have : x ^ 2 < (0.38 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hdiff3_lt : dDiff - d3 < -5 := by
    dsimp only [dDiff, d3]
    have hfac : -(x ^ 2) + 2 * x ^ 3 - x ^ 4 - (1 / 2 : ℝ) * (x ^ 2 - x ^ 4) =
        -(1 / 2 : ℝ) * x ^ 2 * (3 - x) * (1 - x) := by ring
    have hx2 : (0.12 : ℝ) < x ^ 2 := by nlinarith
    have h3x : (2 : ℝ) < 3 - x := by linarith
    have h1x : (0.6 : ℝ) < 1 - x := by linarith
    have hprod : (0.144 : ℝ) < x ^ 2 * (3 - x) * (1 - x) := by nlinarith
    nlinarith
  have hdDiff_lt : dDiff < -4 := by
    dsimp only [dDiff]
    have hfac : -(x ^ 2) + 2 * x ^ 3 - x ^ 4 = -(x ^ 2 * (1 - x) ^ 2) := by ring
    have hx2 : (0.12 : ℝ) < x ^ 2 := by nlinarith
    have h1x2 : (0.36 : ℝ) < (1 - x) ^ 2 := by nlinarith
    nlinarith
  have hvc1 (ω : ℕ → C(unitInterval, ℝ)) : velCenteredApprox (X · ω) 1 1 = d1 + Z1 ω := by
    rw [velCenteredApprox_def, smul_eq_mul, sub_self, hvelHalf 1 (by omega), hvelHalf 0 le_rfl]
    dsimp only [d1, Z1]; norm_num; ring
  have hvc3 (ω : ℕ → C(unitInterval, ℝ)) : velCenteredApprox (X · ω) 1 3 = d3 + Z3 ω := by
    rw [velCenteredApprox_def, smul_eq_mul, show (3 : ℤ) - 1 = 2 by ring,
      hvelHalf 3 (by omega), hvelHalf 2 (by omega)]
    dsimp only [d3, Z3]; norm_num; ring
  have hvh32 (ω : ℕ → C(unitInterval, ℝ)) :
      velHalfApprox (X · ω) 1 3 - velHalfApprox (X · ω) 1 2 = dDiff + ZDiff ω := by
    rw [hvelHalf 3 (by omega), hvelHalf 2 (by omega)]
    dsimp only [dDiff, ZDiff]; norm_num; ring
  let literalStep : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
    (1 : ℝ) + learningRate 1 1 (sampleTime 1 1) * velCenteredApprox (X · ω) 1 1 *
      (velHalfApprox (X · ω) 1 3 - velHalfApprox (X · ω) 1 2 -
        1 * velCenteredApprox (X · ω) 1 3 * 1)
  have hα : learningRate 1 1 (sampleTime 1 1) = (1 / 2 : ℝ) := by
    rw [learningRate_def, sampleTime_def]; norm_num
  have hlit_pt (ω : ℕ → C(unitInterval, ℝ)) :
      literalStep ω = 1 + (1 / 2 : ℝ) * ((d1 + Z1 ω) * ((dDiff - d3) + ZLit ω)) := by
    dsimp only [literalStep]; rw [hα, hvc1, hvh32, hvc3]; dsimp only [ZDiff, Z3, ZLit]; ring
  have hcorr_pt (ω : ℕ → C(unitInterval, ℝ)) :
      shiftedSGDStepOU (X · ω) 1 1 1 1 1 =
        1 - (1 / 2 : ℝ) * ((d1 + Z1 ω) * ((dDiff + d3) + ZCorr ω)) := by
    rw [shiftedSGDStepOU_def, hα, hvc1,
      show (1 : ℤ) + 2 = 3 by ring, show (1 : ℤ) + 1 = 2 by ring, hvh32, hvc3]
    dsimp only [ZDiff, Z3, ZCorr]; ring
  have hlit_eq : literalStep =
      fun ω ↦ 1 + (1 / 2 : ℝ) * ((d1 + Z1 ω) * ((dDiff - d3) + ZLit ω)) := funext hlit_pt
  have hcorr_eq : (fun ω ↦ shiftedSGDStepOU (X · ω) 1 1 1 1 1) =
      fun ω ↦ 1 - (1 / 2 : ℝ) * ((d1 + Z1 ω) * ((dDiff + d3) + ZCorr ω)) := funext hcorr_pt
  obtain ⟨hp1_int, hp1_le⟩ := affine_prod_integral_le hZ1m hZLm hZ1e hZLe hZ1v hZLv d1 (dDiff - d3)
  obtain ⟨hp2_int, _⟩ := affine_prod_integral_le hZ1m hZCm hZ1e hZCe hZ1v hZCv d1 (dDiff + d3)
  obtain ⟨hdiff_int, hdiff_le⟩ := affine_prod_integral_le hZ1m hZDm hZ1e hZDe hZ1v hZDv d1 dDiff
  have hlit_int : Integrable literalStep P := by
    rw [hlit_eq]; exact (integrable_const (1 : ℝ)).add (hp1_int.const_mul (1 / 2 : ℝ))
  have hcorr_int : Integrable (fun ω ↦ shiftedSGDStepOU (X · ω) 1 1 1 1 1) P := by
    rw [hcorr_eq]; exact (integrable_const (1 : ℝ)).sub (hp2_int.const_mul (1 / 2 : ℝ))
  have hlit_lt : P[literalStep] < 1 := by
    rw [hlit_eq, MeasureTheory.integral_add (f := fun _ ↦ (1 : ℝ))
        (g := fun ω ↦ (1 / 2 : ℝ) * ((d1 + Z1 ω) * ((dDiff - d3) + ZLit ω)))
        (integrable_const _) (hp1_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    dsimp only [Z1, ZLit] at hp1_le ⊢
    have hprod1 : d1 * (dDiff - d3) < -200 := by nlinarith
    linarith
  have hdiff_ne : P[literalStep] ≠ P[fun ω ↦ shiftedSGDStepOU (X · ω) 1 1 1 1 1] := by
    have hsub_eq : (fun ω ↦ literalStep ω - shiftedSGDStepOU (X · ω) 1 1 1 1 1) =
        fun ω ↦ (d1 + Z1 ω) * (dDiff + ZDiff ω) := by
      ext ω; rw [hlit_pt, hcorr_pt]; dsimp only [ZLit, ZCorr, ZDiff]; ring
    have hsub_lt : P[literalStep] - P[fun ω ↦ shiftedSGDStepOU (X · ω) 1 1 1 1 1] < 0 := by
      rw [← MeasureTheory.integral_sub hlit_int hcorr_int, hsub_eq]
      dsimp only [Z1, ZDiff] at hdiff_le ⊢
      have hprod2 : d1 * dDiff < -160 := by nlinarith
      linarith
    exact ne_of_lt (sub_lt_zero.mp hsub_lt)
  exact ⟨hOU, hlit_int, hcorr_int, hlit_lt, hdiff_ne⟩

/-- Existential counterexample showing that under all standing assumptions for a Brownian-driven
linear Ornstein–Uhlenbeck process with $\theta_\ast > 0, \sigma > 0, \tau > 0, c_1, c_2 > 0$ and
$n \ge 1$, the literal sign-flipped shifted SGD update from the source paper is strictly biased
below $\theta_\ast$ and differs in expectation from `shiftedSGDStepOU`. -/
theorem exists_shiftedSGDStepOU_sign_typo_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (W X U : ℝ → Ω → ℝ) (θ_star σ τ c₁ c₂ : ℝ) (n : ℤ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ IsBrownianReal B P ∧
      (∀ r ω, W r ω = B r.toNNReal ω) ∧ IsLinearOU θ_star σ W X U ∧
      0 < θ_star ∧ 0 < σ ∧ 0 < τ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ n ∧
      (let literalStep : Ω → ℝ := fun ω ↦
        θ_star + learningRate c₁ c₂ (sampleTime τ n) * velCenteredApprox (X · ω) τ n *
          (velHalfApprox (X · ω) τ (n + 2) - velHalfApprox (X · ω) τ (n + 1) -
            θ_star * velCenteredApprox (X · ω) τ (n + 2) * τ)
      Integrable literalStep P ∧
      Integrable (fun ω ↦ shiftedSGDStepOU (X · ω) τ c₁ c₂ n θ_star) P ∧
      P[literalStep] < θ_star ∧
      P[literalStep] ≠ P[fun ω ↦ shiftedSGDStepOU (X · ω) τ c₁ c₂ n θ_star]) := by
  obtain ⟨hOU, hlit_int, hcorr_int, hlit_lt, hdiff_ne⟩ :=
    wiener_shiftedSGDStepOU_sign_typo_counterexample
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, gluedWienerProcess,
    fun r ω ↦ gluedWienerProcess r.toNNReal ω, ouPos 1 1 0 100 gluedWienerProcess,
    ouVel 1 1 100 gluedWienerProcess, 1, 1, 1, 1, 1, 1,
    inferInstance, inferInstance, isBrownianReal_gluedWienerProcess, fun _ _ ↦ rfl, hOU,
    one_pos, one_pos, one_pos, one_pos, one_pos, le_rfl,
    hlit_int, hcorr_int, hlit_lt, hdiff_ne⟩

end ShiftedSGDSignCounterexample

end Papers.arxiv_2406_14738
