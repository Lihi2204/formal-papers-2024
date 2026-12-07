module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v2),
   https://arxiv.org/abs/2406.03072v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Optimal Bias and Reduced 1D Potential for Markovian Next-Token Prediction

This module develops the 1D analytic and convex-optimization core for the canonical low-rank
reparameterization of a single-layer transformer trained on a stationary binary Markov chain with
switching probabilities $p, q \in (0, 1)$.

## Main declarations

- `Papers.arxiv_2406_03072.logisticLoss`: the logistic loss $z \mapsto \log(1 + \exp(-z))$,
  with positivity, analyticity, first and second derivatives, strict convexity, and binary
  cross-entropy equivalence.
- `Papers.arxiv_2406_03072.piZero`, `Papers.arxiv_2406_03072.piOne`,
  `Papers.arxiv_2406_03072.entropyRate`, `Papers.arxiv_2406_03072.marginalEntropy`: stationary
  distribution and `Real.binEntropy`-based entropies of the binary Markov chain, together with the
  strict entropy-rate inequality for $p + q \neq 1$.
- `Papers.arxiv_2406_03072.psi`, `Papers.arxiv_2406_03072.expOptimalShift`,
  `Papers.arxiv_2406_03072.optimalShift`, `Papers.arxiv_2406_03072.optimalBias2D`:
  the shifted bias objective $\psi(p, q, E, B)$ and its unique global minimizer $B_\ast(E)$.
- `Papers.arxiv_2406_03072.phi`, `Papers.arxiv_2406_03072.eStar`:
  the reduced 1D potential $\Phi(E) = \psi(p, q, E, B_\ast(E))$, its real-analyticity, envelope
  derivative, strict convexity, unique global minimizer $E_\ast$, special values at $0$ and
  $E_\ast$, asymptotic derivative limits, and coercivity.

## Source correspondence

- `arXiv:2406.03072v2`, `loss_wo_bias.tex`,
  `proofs_wo_bias.tex`, `proofs_with_bias.tex`, and
  `proofs_gf_analysis.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open Filter Set
open scoped Topology

/-! ### Private analytic and optimization helpers -/

private theorem analyticAt_sqrt_of_pos {g : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x)
    (hpos : 0 < g x) : AnalyticAt ℝ (fun t ↦ Real.sqrt (g t)) x :=
  ((analyticAt_const (v := (1 / 2 : ℝ))).mul (hg.log hpos)).rexp'.congr <| by
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]
    rfl

private theorem strictConvexOn_isMinOn_of_hasDerivAt_zero {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (hderiv : HasDerivAt f 0 x₀) :
    IsMinOn f Set.univ x₀ ∧ ∀ x, f x = f x₀ ↔ x = x₀ := by
  have hlt : ∀ x, x ≠ x₀ → f x₀ < f x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hs := hf.slope_lt_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ x₀) hlt hderiv
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hs
      linarith
    · have hs := hf.lt_slope_of_hasDerivAt (Set.mem_univ x₀) (Set.mem_univ x) hgt hderiv
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hs
      linarith
  refine ⟨fun x _ ↦ ?_, fun x ↦ ⟨fun hfx ↦ ?_, fun h ↦ by rw [h]⟩⟩
  · rcases eq_or_ne x x₀ with rfl | hx
    · exact le_rfl
    · exact (hlt x hx).le
  · by_contra hx
    exact (hlt x hx).ne' hfx

/-! ### Logistic loss and binary cross-entropy -/

/-- The logistic loss function $z \mapsto \log(1 + \exp(-z))$. -/
noncomputable def logisticLoss (z : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-z))

/-- Unfolding identity for `logisticLoss`. -/
theorem logisticLoss_def (z : ℝ) :
    logisticLoss z = Real.log (1 + Real.exp (-z)) :=
  rfl

/-- The logistic loss is strictly positive everywhere on `ℝ`. -/
theorem logisticLoss_pos (z : ℝ) : 0 < logisticLoss z := by
  rw [logisticLoss_def]
  exact Real.log_pos (by linarith [Real.exp_pos (-z)])

/-- `logisticLoss` is real-analytic at every point `z : ℝ`. -/
theorem analyticAt_logisticLoss (z : ℝ) : AnalyticAt ℝ logisticLoss z := by
  have hpos : 0 < 1 + Real.exp (-z) := by positivity
  have hinner : AnalyticAt ℝ (fun t ↦ 1 + Real.exp (-t)) z :=
    analyticAt_const.add analyticAt_id.neg.rexp'
  exact hinner.log hpos

/-- `logisticLoss` is real-analytic on all of `ℝ`. -/
theorem analyticOnNhd_logisticLoss : AnalyticOnNhd ℝ logisticLoss Set.univ :=
  fun z _ ↦ analyticAt_logisticLoss z

/-- The derivative of `logisticLoss` at `z` is `Real.sigmoid z - 1`. -/
theorem hasDerivAt_logisticLoss (z : ℝ) :
    HasDerivAt logisticLoss (Real.sigmoid z - 1) z := by
  have hpos : 1 + Real.exp (-z) ≠ 0 := by positivity
  have hinner : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z :=
    ((hasDerivAt_const z 1).add (hasDerivAt_neg z).exp).congr_deriv (by ring)
  have hlog : HasDerivAt logisticLoss ((-Real.exp (-z)) / (1 + Real.exp (-z))) z :=
    hinner.log hpos
  refine hlog.congr_deriv ?_
  rw [Real.sigmoid_def]
  field_simp
  ring

/-- Equivalent derivative of `logisticLoss` expressed as `-Real.sigmoid (-z)`. -/
theorem hasDerivAt_logisticLoss_neg_sigmoid (z : ℝ) :
    HasDerivAt logisticLoss (-Real.sigmoid (-z)) z := by
  refine (hasDerivAt_logisticLoss z).congr_deriv ?_
  rw [Real.sigmoid_neg]
  ring

/-- The derivative function `deriv logisticLoss` evaluates to `Real.sigmoid z - 1`. -/
theorem deriv_logisticLoss (z : ℝ) : deriv logisticLoss z = Real.sigmoid z - 1 :=
  (hasDerivAt_logisticLoss z).deriv

/-- The second derivative of `logisticLoss` at `z` is `Real.sigmoid z * (1 - Real.sigmoid z)`. -/
theorem hasDerivAt_deriv_logisticLoss (z : ℝ) :
    HasDerivAt (deriv logisticLoss) (Real.sigmoid z * (1 - Real.sigmoid z)) z := by
  have hfn : deriv logisticLoss = fun t ↦ Real.sigmoid t - 1 := funext deriv_logisticLoss
  rw [hfn]
  exact ((Real.hasDerivAt_sigmoid z).sub (hasDerivAt_const z 1)).congr_deriv (by ring)

/-- Formula for the second derivative of `logisticLoss`. -/
theorem deriv2_logisticLoss_eq (z : ℝ) :
    deriv (deriv logisticLoss) z = Real.sigmoid z * (1 - Real.sigmoid z) :=
  (hasDerivAt_deriv_logisticLoss z).deriv

/-- The second derivative of `logisticLoss` is strictly positive everywhere. -/
theorem deriv2_logisticLoss_pos (z : ℝ) : 0 < deriv (deriv logisticLoss) z := by
  rw [deriv2_logisticLoss_eq]
  exact mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z))

/-- `logisticLoss` is strictly convex on `ℝ`. -/
theorem strictConvexOn_logisticLoss : StrictConvexOn ℝ Set.univ logisticLoss := by
  have hcont : Continuous logisticLoss :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_logisticLoss z).continuousAt
  have hmono : StrictMono (deriv logisticLoss) := by
    intro a b hab
    rw [deriv_logisticLoss, deriv_logisticLoss]
    exact sub_lt_sub_right (Real.sigmoid_strictMono hab) 1
  exact hmono.strictConvexOn_univ_of_deriv hcont

/-- Log-sigmoid identity in terms of `logisticLoss`. -/
theorem log_sigmoid_eq_neg_logisticLoss (z : ℝ) :
    Real.log (Real.sigmoid z) = -logisticLoss z := by
  rw [Real.sigmoid_def, Real.log_inv, logisticLoss_def]

/-- Complementary log-sigmoid identity in terms of `logisticLoss`. -/
theorem log_one_sub_sigmoid_eq_neg_logisticLoss_neg (z : ℝ) :
    Real.log (1 - Real.sigmoid z) = -logisticLoss (-z) := by
  rw [← Real.sigmoid_neg, log_sigmoid_eq_neg_logisticLoss]

/-- Equivalence between binary cross-entropy loss with sigmoid probabilities and logistic loss
for binary labels `y ∈ {0, 1}`. -/
theorem crossEntropy_sigmoid_eq_logisticLoss {y z : ℝ} (hy : y = 0 ∨ y = 1) :
    -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z)) =
      logisticLoss ((2 * y - 1) * z) := by
  rw [log_sigmoid_eq_neg_logisticLoss, log_one_sub_sigmoid_eq_neg_logisticLoss_neg]
  rcases hy with rfl | rfl <;> ring_nf

/-! ### Binary Markov chain stationary distribution and entropies -/

/-- Stationary probability of state `0` for a binary Markov chain with transition probabilities
`p` (from `0` to `1`) and `q` (from `1` to `0`). -/
noncomputable def piZero (p q : ℝ) : ℝ :=
  q / (p + q)

/-- Stationary probability of state `1` for a binary Markov chain with transition probabilities
`p` (from `0` to `1`) and `q` (from `1` to `0`). -/
noncomputable def piOne (p q : ℝ) : ℝ :=
  p / (p + q)

/-- Unfolding identity for `piZero`. -/
theorem piZero_def (p q : ℝ) : piZero p q = q / (p + q) :=
  rfl

/-- Unfolding identity for `piOne`. -/
theorem piOne_def (p q : ℝ) : piOne p q = p / (p + q) :=
  rfl

/-- Positivity of `piZero` for interior Markov switching probabilities. -/
theorem piZero_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < piZero p q := by
  rw [piZero_def]
  exact div_pos hq.1 (add_pos hp.1 hq.1)

/-- Positivity of `piOne` for interior Markov switching probabilities. -/
theorem piOne_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < piOne p q := by
  rw [piOne_def]
  exact div_pos hp.1 (add_pos hp.1 hq.1)

/-- Upper bound `piZero p q < 1` for interior Markov switching probabilities. -/
theorem piZero_lt_one {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    piZero p q < 1 := by
  rw [piZero_def, div_lt_one (add_pos hp.1 hq.1)]
  linarith [hp.1]

/-- Upper bound `piOne p q < 1` for interior Markov switching probabilities. -/
theorem piOne_lt_one {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    piOne p q < 1 := by
  rw [piOne_def, div_lt_one (add_pos hp.1 hq.1)]
  linarith [hq.1]

/-- `piZero p q` lies in the open unit interval `(0, 1)`. -/
theorem piZero_mem_Ioo {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    piZero p q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨piZero_pos hp hq, piZero_lt_one hp hq⟩

/-- `piOne p q` lies in the open unit interval `(0, 1)`. -/
theorem piOne_mem_Ioo {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    piOne p q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨piOne_pos hp hq, piOne_lt_one hp hq⟩

/-- The stationary probabilities sum to `1` whenever `p + q ≠ 0`. -/
theorem piZero_add_piOne {p q : ℝ} (hpq : p + q ≠ 0) :
    piZero p q + piOne p q = 1 := by
  rw [piZero_def, piOne_def]
  field_simp
  ring

/-- Complement identity `1 - piOne p q = piZero p q` whenever `p + q ≠ 0`. -/
theorem one_sub_piOne {p q : ℝ} (hpq : p + q ≠ 0) :
    1 - piOne p q = piZero p q := by
  linarith [piZero_add_piOne hpq]

/-- Ratio of stationary probabilities `piOne / piZero = p / q`. -/
theorem piOne_div_piZero {p q : ℝ} (hpq : p + q ≠ 0) (hq : q ≠ 0) :
    piOne p q / piZero p q = p / q := by
  rw [piOne_def, piZero_def]
  field_simp

/-- Stationarity identity for state `1`: `piZero p q * p + piOne p q * (1 - q) = piOne p q`. -/
theorem piZero_mul_p_add_piOne_mul_one_sub_q {p q : ℝ} (hpq : p + q ≠ 0) :
    piZero p q * p + piOne p q * (1 - q) = piOne p q := by
  rw [piZero_def, piOne_def]
  field_simp
  ring

/-- Stationarity identity for state `0`: `piZero p q * (1 - p) + piOne p q * q = piZero p q`. -/
theorem piZero_mul_one_sub_p_add_piOne_mul_q {p q : ℝ} (hpq : p + q ≠ 0) :
    piZero p q * (1 - p) + piOne p q * q = piZero p q := by
  rw [piZero_def, piOne_def]
  field_simp
  ring

/-- Entropy rate of the stationary binary Markov chain `(p, q)`. -/
noncomputable def entropyRate (p q : ℝ) : ℝ :=
  piZero p q * Real.binEntropy p + piOne p q * Real.binEntropy q

/-- Unfolding identity for `entropyRate`. -/
theorem entropyRate_def (p q : ℝ) :
    entropyRate p q = piZero p q * Real.binEntropy p + piOne p q * Real.binEntropy q :=
  rfl

/-- Marginal entropy of the stationary binary Markov chain `(p, q)`. -/
noncomputable def marginalEntropy (p q : ℝ) : ℝ :=
  Real.binEntropy (piOne p q)

/-- Unfolding identity for `marginalEntropy`. -/
theorem marginalEntropy_def (p q : ℝ) :
    marginalEntropy p q = Real.binEntropy (piOne p q) :=
  rfl

/-- The entropy rate of a binary Markov chain is bounded above by its marginal entropy. -/
theorem entropyRate_le_marginalEntropy {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : entropyRate p q ≤ marginalEntropy p q := by
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  rw [entropyRate_def, marginalEntropy_def]
  have hconc := Real.strictConcave_binEntropy.concaveOn.2 (Set.Ioo_subset_Icc_self hp)
    ⟨sub_nonneg.mpr hq.2.le, by linarith [hq.1]⟩
    (piZero_pos hp hq).le (piOne_pos hp hq).le (piZero_add_piOne hpq)
  simpa only [smul_eq_mul, piZero_mul_p_add_piOne_mul_one_sub_q hpq, Real.binEntropy_one_sub]
    using hconc

/-- Whenever `p + q ≠ 1`, the entropy rate is strictly smaller than the marginal entropy. -/
theorem entropyRate_lt_marginalEntropy {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq_ne : p + q ≠ 1) :
    entropyRate p q < marginalEntropy p q := by
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hne : p ≠ 1 - q := fun h ↦ hpq_ne (by linarith)
  rw [entropyRate_def, marginalEntropy_def]
  have hconc := Real.strictConcave_binEntropy.2 (Set.Ioo_subset_Icc_self hp)
    ⟨sub_nonneg.mpr hq.2.le, by linarith [hq.1]⟩
    hne (piZero_pos hp hq) (piOne_pos hp hq) (piZero_add_piOne hpq)
  simpa only [smul_eq_mul, piZero_mul_p_add_piOne_mul_one_sub_q hpq, Real.binEntropy_one_sub]
    using hconc

/-! ### Shifted 1D bias objective and optimal bias -/

/-- The 1D population cross-entropy objective `psi p q E B` as a function of the scalar energy
coordinate `E` and shifted bias `B = b - e^2 / 2`. -/
noncomputable def psi (p q E B : ℝ) : ℝ :=
  piZero p q * ((1 - p) * logisticLoss (-B) + p * logisticLoss B) +
    piOne p q * (q * logisticLoss (-(E + B)) + (1 - q) * logisticLoss (E + B))

/-- Unfolding identity for `psi`. -/
theorem psi_def (p q E B : ℝ) :
    psi p q E B =
      piZero p q * ((1 - p) * logisticLoss (-B) + p * logisticLoss B) +
        piOne p q * (q * logisticLoss (-(E + B)) + (1 - q) * logisticLoss (E + B)) :=
  rfl

/-- Positive root $\exp(B_\ast(E))$ of the first-order optimality quadratic for `psi p q E`. -/
noncomputable def expOptimalShift (p q E : ℝ) : ℝ :=
  (p / q - 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E)) / (2 * Real.exp E)

/-- Unfolding identity for `expOptimalShift`. -/
theorem expOptimalShift_def (p q E : ℝ) :
    expOptimalShift p q E =
      (p / q - 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E)) /
        (2 * Real.exp E) :=
  rfl

/-- Optimal shifted bias $B_\ast(E) = \log(\exp(B_\ast(E)))$. -/
noncomputable def optimalShift (p q E : ℝ) : ℝ :=
  Real.log (expOptimalShift p q E)

/-- Unfolding identity for `optimalShift`. -/
theorem optimalShift_def (p q E : ℝ) :
    optimalShift p q E = Real.log (expOptimalShift p q E) :=
  rfl

/-- Closed-form optimal bias $b_\ast(e, w)$ for the 2D canonical transformer parameters `(e, w)`. -/
noncomputable def optimalBias2D (p q e w : ℝ) : ℝ :=
  optimalShift p q (e ^ 2 * (1 + 2 * w * |w|)) + e ^ 2 / 2

/-- Unfolding identity for `optimalBias2D`. -/
theorem optimalBias2D_def (p q e w : ℝ) :
    optimalBias2D p q e w = optimalShift p q (e ^ 2 * (1 + 2 * w * |w|)) + e ^ 2 / 2 :=
  rfl

/-- Shift relation between `optimalBias2D` and `optimalShift`. -/
theorem optimalBias2D_sub_half_sq (p q e w : ℝ) :
    optimalBias2D p q e w - e ^ 2 / 2 = optimalShift p q (e ^ 2 * (1 + 2 * w * |w|)) := by
  rw [optimalBias2D_def]
  ring

/-- `expOptimalShift p q E` is strictly positive for all `p, q ∈ (0, 1)` and `E : ℝ`. -/
theorem expOptimalShift_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (E : ℝ) : 0 < expOptimalShift p q E := by
  rw [expOptimalShift_def]
  have hr : 0 < p / q := div_pos hp.1 hq.1
  have hA : 0 < Real.exp E := Real.exp_pos E
  have hlt : (p / q - 1) ^ 2 < (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E := by
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hr) hA]
  have hsqrt : |p / q - 1| < Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hnum : 0 < p / q - 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) := by
    linarith [neg_le_abs (p / q - 1)]
  exact div_pos hnum (by positivity)

/-- `Real.exp (optimalShift p q E) = expOptimalShift p q E` for `p, q ∈ (0, 1)`. -/
theorem exp_optimalShift {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (E : ℝ) : Real.exp (optimalShift p q E) = expOptimalShift p q E :=
  Real.exp_log (expOptimalShift_pos hp hq E)

/-- `expOptimalShift p q E` satisfies the optimality quadratic equation
$\exp(E) x^2 - (p / q - 1) x - p / q = 0$. -/
theorem exp_mul_expOptimalShift_sq_sub {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) :
    Real.exp E * expOptimalShift p q E ^ 2 - (p / q - 1) * expOptimalShift p q E - p / q = 0 := by
  have hr : 0 < p / q := div_pos hp.1 hq.1
  have hA : 0 < Real.exp E := Real.exp_pos E
  set x := expOptimalShift p q E
  have hx2 : 2 * Real.exp E * x - (p / q - 1) =
      Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) := by
    change 2 * Real.exp E * expOptimalShift p q E - (p / q - 1) = _
    rw [expOptimalShift_def]
    have hA_ne : Real.exp E ≠ 0 := hA.ne'
    field_simp
    ring
  have hsq : (2 * Real.exp E * x - (p / q - 1)) ^ 2 =
      (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E := by
    rw [hx2, Real.sq_sqrt (by positivity)]
  have hmul : 4 * Real.exp E * (Real.exp E * x ^ 2 - (p / q - 1) * x - p / q) = 0 := by
    linear_combination hsq
  exact (mul_eq_zero.mp hmul).resolve_left (by positivity)

/-- Partial derivative of `psi p q E B` with respect to `B`. -/
theorem hasDerivAt_psi_shift (p q E B : ℝ) :
    HasDerivAt (psi p q E)
      (piZero p q * (Real.sigmoid B - p) + piOne p q * (Real.sigmoid (E + B) - (1 - q))) B := by
  have h1 : HasDerivAt (fun t ↦ logisticLoss (-t)) (Real.sigmoid B) B := by
    refine ((hasDerivAt_logisticLoss (-B)).comp B (hasDerivAt_neg B)).congr_deriv ?_
    rw [Real.sigmoid_neg]
    ring
  have h2 : HasDerivAt logisticLoss (Real.sigmoid B - 1) B := hasDerivAt_logisticLoss B
  have h3 : HasDerivAt (fun t ↦ logisticLoss (-(E + t))) (Real.sigmoid (E + B)) B := by
    have hi : HasDerivAt (fun t ↦ -(E + t)) (-1) B :=
      ((hasDerivAt_const B E).add (hasDerivAt_id B)).neg.congr_deriv (by ring)
    refine ((hasDerivAt_logisticLoss (-(E + B))).comp B hi).congr_deriv ?_
    rw [Real.sigmoid_neg]
    ring
  have h4 : HasDerivAt (fun t ↦ logisticLoss (E + t)) (Real.sigmoid (E + B) - 1) B := by
    have hi : HasDerivAt (fun t ↦ E + t) 1 B :=
      ((hasDerivAt_const B E).add (hasDerivAt_id B)).congr_deriv (by ring)
    exact ((hasDerivAt_logisticLoss (E + B)).comp B hi).congr_deriv (by ring)
  have hleft : HasDerivAt (fun t ↦ piZero p q * ((1 - p) * logisticLoss (-t) + p * logisticLoss t))
      (piZero p q * ((1 - p) * Real.sigmoid B + p * (Real.sigmoid B - 1))) B :=
    ((h1.const_mul (1 - p)).add (h2.const_mul p)).const_mul (piZero p q)
  have hright : HasDerivAt
      (fun t ↦ piOne p q * (q * logisticLoss (-(E + t)) + (1 - q) * logisticLoss (E + t)))
      (piOne p q * (q * Real.sigmoid (E + B) + (1 - q) * (Real.sigmoid (E + B) - 1))) B :=
    ((h3.const_mul q).add (h4.const_mul (1 - q))).const_mul (piOne p q)
  have hsum : HasDerivAt (psi p q E) _ B := hleft.add hright
  exact hsum.congr_deriv (by ring)

/-- Derivative of `psi p q E` at `B`. -/
theorem deriv_psi_shift (p q E B : ℝ) :
    deriv (psi p q E) B =
      piZero p q * (Real.sigmoid B - p) + piOne p q * (Real.sigmoid (E + B) - (1 - q)) :=
  (hasDerivAt_psi_shift p q E B).deriv

/-- For fixed `p, q ∈ (0, 1)` and `E : ℝ`, the objective `B ↦ psi p q E B` is strictly convex
on `ℝ`. -/
theorem strictConvexOn_psi_shift {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) : StrictConvexOn ℝ Set.univ (psi p q E) := by
  have hcont : Continuous (psi p q E) :=
    continuous_iff_continuousAt.mpr fun B ↦ (hasDerivAt_psi_shift p q E B).continuousAt
  have hmono : StrictMono (deriv (psi p q E)) := by
    intro a b hab
    rw [deriv_psi_shift, deriv_psi_shift]
    have h0 := mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.sigmoid_strictMono hab) p)
      (piZero_pos hp hq)
    have h1 := mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Real.sigmoid_strictMono (by linarith : E + a < E + b)) (1 - q))
      (piOne_pos hp hq)
    exact add_lt_add h0 h1
  exact hmono.strictConvexOn_univ_of_deriv hcont

/-- The first derivative of `B ↦ psi p q E B` vanishes at `optimalShift p q E`. -/
theorem deriv_psi_shift_optimalShift_eq_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) :
    deriv (psi p q E) (optimalShift p q E) = 0 := by
  rw [deriv_psi_shift]
  set B := optimalShift p q E
  set x := expOptimalShift p q E
  have hx_pos : 0 < x := expOptimalShift_pos hp hq E
  have hx_eq : Real.exp B = x := exp_optimalShift hp hq E
  have hA_pos : 0 < Real.exp E := Real.exp_pos E
  have hsigB : Real.sigmoid B = x / (x + 1) := by
    rw [Real.sigmoid_def, Real.exp_neg, hx_eq]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hx1_ne : x + 1 ≠ 0 := by linarith
    field_simp
  have hsigEB : Real.sigmoid (E + B) = (Real.exp E * x) / (1 + Real.exp E * x) := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_add, hx_eq]
    have hAx_ne : Real.exp E * x ≠ 0 := (mul_pos hA_pos hx_pos).ne'
    have h1Ax_ne : 1 + Real.exp E * x ≠ 0 := by positivity
    have hAx1_ne : Real.exp E * x + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hq_ne : q ≠ 0 := hq.1.ne'
  have hquad := exp_mul_expOptimalShift_sq_sub hp hq E
  have hstat : piZero p q * p + piOne p q * (1 - q) = piOne p q :=
    piZero_mul_p_add_piOne_mul_one_sub_q hpq
  have hx1_ne : x + 1 ≠ 0 := by linarith
  have h1Ax_ne : 1 + Real.exp E * x ≠ 0 := by positivity
  rw [hsigB, hsigEB]
  calc
    piZero p q * (x / (x + 1) - p) +
        piOne p q * (Real.exp E * x / (1 + Real.exp E * x) - (1 - q))
      = piZero p q * (x / (x + 1)) - piOne p q * (1 - Real.exp E * x / (1 + Real.exp E * x)) := by
          linarith
    _ = q / (p + q) * (x / (x + 1)) - p / (p + q) * (1 / (1 + Real.exp E * x)) := by
          rw [piZero_def, piOne_def]
          have h1 : 1 - Real.exp E * x / (1 + Real.exp E * x) = 1 / (1 + Real.exp E * x) := by
            field_simp
            ring
          rw [h1]
    _ = (q / (p + q) / ((x + 1) * (1 + Real.exp E * x))) *
          (Real.exp E * x ^ 2 - (p / q - 1) * x - p / q) := by
          field_simp
          ring
    _ = 0 := by
          rw [hquad, mul_zero]

/-- `HasDerivAt` version of vanishing derivative of `psi p q E` at `optimalShift p q E`. -/
theorem hasDerivAt_psi_shift_optimalShift {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) :
    HasDerivAt (psi p q E) 0 (optimalShift p q E) :=
  (hasDerivAt_psi_shift p q E (optimalShift p q E)).congr_deriv
    (by rw [← deriv_psi_shift, deriv_psi_shift_optimalShift_eq_zero hp hq E])

/-- `optimalShift p q E` is a global minimizer of `B ↦ psi p q E B` over `ℝ`. -/
theorem isMinOn_psi_optimalShift {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) :
    IsMinOn (psi p q E) Set.univ (optimalShift p q E) :=
  (strictConvexOn_isMinOn_of_hasDerivAt_zero (strictConvexOn_psi_shift hp hq E)
    (hasDerivAt_psi_shift_optimalShift hp hq E)).1

/-- Uniqueness of the global minimizer `optimalShift p q E` for `B ↦ psi p q E B`. -/
theorem psi_eq_optimalShift_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E B : ℝ) :
    psi p q E B = psi p q E (optimalShift p q E) ↔ B = optimalShift p q E :=
  (strictConvexOn_isMinOn_of_hasDerivAt_zero (strictConvexOn_psi_shift hp hq E)
    (hasDerivAt_psi_shift_optimalShift hp hq E)).2 B

/-- Special value at `E = 0`: `optimalShift p q 0 = Real.log (p / q)`. -/
theorem optimalShift_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    optimalShift p q 0 = Real.log (p / q) := by
  have hr : 0 < p / q := div_pos hp.1 hq.1
  rw [optimalShift_def, expOptimalShift_def, Real.exp_zero]
  have hdisc : (p / q - 1) ^ 2 + 4 * (p / q) * 1 = (p / q + 1) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq (by linarith)]
  have hval : (p / q - 1 + (p / q + 1)) / (2 * 1) = p / q := by ring
  rw [hval]

/-- Special value at the target energy $E_\ast = \log((1 - p)(1 - q) / (pq))$:
`optimalShift p q E_* = Real.log (p / (1 - p))`. -/
theorem optimalShift_target {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    optimalShift p q (Real.log ((1 - p) * (1 - q) / (p * q))) = Real.log (p / (1 - p)) := by
  have hpos : 0 < (1 - p) * (1 - q) / (p * q) :=
    div_pos (mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)) (mul_pos hp.1 hq.1)
  rw [optimalShift_def, expOptimalShift_def, Real.exp_log hpos]
  have hq_ne : q ≠ 0 := hq.1.ne'
  have hp_ne : p ≠ 0 := hp.1.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  have hdisc : (p / q - 1) ^ 2 + 4 * (p / q) * ((1 - p) * (1 - q) / (p * q)) =
      ((2 - p - q) / q) ^ 2 := by
    field_simp
    ring
  have hnonneg : 0 ≤ (2 - p - q) / q := div_nonneg (by linarith [hp.2, hq.2]) hq.1.le
  rw [hdisc, Real.sqrt_sq hnonneg]
  have hval : (p / q - 1 + (2 - p - q) / q) / (2 * ((1 - p) * (1 - q) / (p * q))) =
      p / (1 - p) := by
    field_simp
    ring
  rw [hval]

/-- When `e = 0`, the optimal 2D bias equals `Real.log (p / q)`. -/
theorem optimalBias2D_zero_e {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (w : ℝ) : optimalBias2D p q 0 w = Real.log (p / q) := by
  rw [optimalBias2D_def]
  simp [optimalShift_zero hp hq]

/-- On the global minimum locus $e^2(1 + 2w|w|) = \log((1 - p)(1 - q)/(pq))$, the shifted
optimal 2D bias satisfies $b_\ast - e^2/2 = \log(p/(1 - p))$. -/
theorem optimalBias2D_target {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {e w : ℝ} (h : e ^ 2 * (1 + 2 * w * |w|) = Real.log ((1 - p) * (1 - q) / (p * q))) :
    optimalBias2D p q e w - e ^ 2 / 2 = Real.log (p / (1 - p)) := by
  rw [optimalBias2D_sub_half_sq, h, optimalShift_target hp hq]

/-! ### Reduced 1D potential $\Phi(E)$ -/

/-- The reduced 1D potential $\Phi(E) = \psi(p, q, E, B_\ast(E))$ obtained by minimizing out
the shifted bias coordinate. -/
noncomputable def phi (p q E : ℝ) : ℝ :=
  psi p q E (optimalShift p q E)

/-- Unfolding identity for `phi`. -/
theorem phi_def (p q E : ℝ) : phi p q E = psi p q E (optimalShift p q E) :=
  rfl

/-- Target energy value $E_\ast(p, q) = \log((1 - p)(1 - q) / (pq))$. -/
noncomputable def eStar (p q : ℝ) : ℝ :=
  Real.log ((1 - p) * (1 - q) / (p * q))

/-- Unfolding identity for `eStar`. -/
theorem eStar_def (p q : ℝ) : eStar p q = Real.log ((1 - p) * (1 - q) / (p * q)) :=
  rfl

/-- `optimalShift p q` is real-analytic on all of `ℝ` for `p, q ∈ (0, 1)`. -/
theorem analyticOnNhd_optimalShift {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : AnalyticOnNhd ℝ (optimalShift p q) Set.univ := by
  intro E _
  have hr : 0 < p / q := div_pos hp.1 hq.1
  have hD : AnalyticAt ℝ (fun t ↦ (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp t) E :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id.rexp')
  have hD_pos : 0 < (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E := by positivity
  have hsqrt : AnalyticAt ℝ
      (fun t ↦ Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp t)) E :=
    analyticAt_sqrt_of_pos hD hD_pos
  have hnum : AnalyticAt ℝ
      (fun t ↦ p / q - 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp t)) E :=
    analyticAt_const.add hsqrt
  have hden : AnalyticAt ℝ (fun t ↦ 2 * Real.exp t) E :=
    analyticAt_const.mul analyticAt_id.rexp'
  have hexp : AnalyticAt ℝ (expOptimalShift p q) E :=
    (hnum.div hden (by positivity)).congr (Filter.Eventually.of_forall fun t ↦ rfl)
  exact hexp.log (expOptimalShift_pos hp hq E)

/-- The reduced potential `phi p q` is real-analytic on all of `ℝ` for `p, q ∈ (0, 1)`. -/
theorem analyticOnNhd_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℝ (phi p q) Set.univ := by
  intro E _
  have hB : AnalyticAt ℝ (optimalShift p q) E := analyticOnNhd_optimalShift hp hq E (Set.mem_univ E)
  have hEB : AnalyticAt ℝ (fun t ↦ t + optimalShift p q t) E := analyticAt_id.add hB
  have h1 : AnalyticAt ℝ (fun t ↦ logisticLoss (-optimalShift p q t)) E :=
    (analyticAt_logisticLoss _).comp hB.neg
  have h2 : AnalyticAt ℝ (fun t ↦ logisticLoss (optimalShift p q t)) E :=
    (analyticAt_logisticLoss _).comp hB
  have h3 : AnalyticAt ℝ (fun t ↦ logisticLoss (-(t + optimalShift p q t))) E :=
    (analyticAt_logisticLoss _).comp hEB.neg
  have h4 : AnalyticAt ℝ (fun t ↦ logisticLoss (t + optimalShift p q t)) E :=
    (analyticAt_logisticLoss _).comp hEB
  have hfull : AnalyticAt ℝ (fun t ↦
      piZero p q * ((1 - p) * logisticLoss (-optimalShift p q t) +
        p * logisticLoss (optimalShift p q t)) +
      piOne p q * (q * logisticLoss (-(t + optimalShift p q t)) +
        (1 - q) * logisticLoss (t + optimalShift p q t))) E :=
    (analyticAt_const.mul ((analyticAt_const.mul h1).add (analyticAt_const.mul h2))).add
      (analyticAt_const.mul ((analyticAt_const.mul h3).add (analyticAt_const.mul h4)))
  exact hfull.congr (Filter.Eventually.of_forall fun t ↦ (psi_def p q t (optimalShift p q t)).symm)

/-- Rationalized expression for `Real.sigmoid (optimalShift p q E)`. -/
theorem sigmoid_optimalShift_eq {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) :
    Real.sigmoid (optimalShift p q E) =
      (2 * (p / q)) / (p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E)) := by
  have hr : 0 < p / q := div_pos hp.1 hq.1
  have hA : 0 < Real.exp E := Real.exp_pos E
  set r := p / q
  set S := Real.sqrt ((r - 1) ^ 2 + 4 * r * Real.exp E)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = (r - 1) ^ 2 + 4 * r * Real.exp E := Real.sq_sqrt (by positivity)
  have hx_pos : 0 < expOptimalShift p q E := expOptimalShift_pos hp hq E
  have hexp : Real.exp (-optimalShift p q E) = (expOptimalShift p q E)⁻¹ := by
    rw [Real.exp_neg, exp_optimalShift hp hq E]
  have hprod : expOptimalShift p q E * (S - (r - 1)) = 2 * r := by
    rw [expOptimalShift_def]
    change (r - 1 + S) / (2 * Real.exp E) * (S - (r - 1)) = 2 * r
    have hA_ne : Real.exp E ≠ 0 := hA.ne'
    field_simp
    linear_combination hS_sq
  have hinv : (expOptimalShift p q E)⁻¹ = (S - (r - 1)) / (2 * r) := by
    apply eq_div_of_mul_eq (by positivity)
    rw [inv_mul_eq_iff_eq_mul₀ hx_pos.ne']
    exact hprod.symm
  have h1 : 1 + (S - (r - 1)) / (2 * r) = (r + 1 + S) / (2 * r) := by
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring
  rw [Real.sigmoid_def, hexp, hinv, h1, inv_div]

/-- Envelope-theorem derivative formula for the reduced potential `phi p q`. -/
theorem hasDerivAt_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (E : ℝ) :
    HasDerivAt (phi p q) (piZero p q * (p - Real.sigmoid (optimalShift p q E))) E := by
  have hB_diff : DifferentiableAt ℝ (optimalShift p q) E :=
    (analyticOnNhd_optimalShift hp hq E (Set.mem_univ E)).differentiableAt
  set B := optimalShift p q
  set B' := deriv B E
  have hB : HasDerivAt B B' E := hB_diff.hasDerivAt
  have hEB : HasDerivAt (fun t ↦ t + B t) (1 + B') E := (hasDerivAt_id E).add hB
  have h1 : HasDerivAt (fun t ↦ logisticLoss (-B t)) (Real.sigmoid (B E) * B') E := by
    refine ((hasDerivAt_logisticLoss (-B E)).comp E hB.neg).congr_deriv ?_
    rw [Real.sigmoid_neg]
    ring
  have h2 : HasDerivAt (fun t ↦ logisticLoss (B t)) ((Real.sigmoid (B E) - 1) * B') E :=
    ((hasDerivAt_logisticLoss (B E)).comp E hB).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t ↦ logisticLoss (-(t + B t)))
      (Real.sigmoid (E + B E) * (1 + B')) E := by
    refine ((hasDerivAt_logisticLoss (-(E + B E))).comp E hEB.neg).congr_deriv ?_
    rw [Real.sigmoid_neg]
    ring
  have h4 : HasDerivAt (fun t ↦ logisticLoss (t + B t))
      ((Real.sigmoid (E + B E) - 1) * (1 + B')) E := by
    refine ((hasDerivAt_logisticLoss (E + B E)).comp E hEB).congr_deriv ?_
    ring
  have hleft := ((h1.const_mul (1 - p)).add (h2.const_mul p)).const_mul (piZero p q)
  have hright := ((h3.const_mul q).add (h4.const_mul (1 - q))).const_mul (piOne p q)
  have hsum : HasDerivAt (phi p q) _ E := hleft.add hright
  refine hsum.congr_deriv ?_
  have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq E
  rw [deriv_psi_shift] at hopt
  change _ = _
  have hopt' : piZero p q * (Real.sigmoid (B E) - p) +
      piOne p q * (Real.sigmoid (E + B E) - (1 - q)) = 0 := hopt
  linear_combination (1 + B') * hopt'

/-- Closed-form derivative `deriv (phi p q) E`. -/
theorem deriv_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (E : ℝ) :
    deriv (phi p q) E = piZero p q * (p - Real.sigmoid (optimalShift p q E)) :=
  (hasDerivAt_phi hp hq E).deriv

/-- `E ↦ Real.sigmoid (optimalShift p q E)` is strictly decreasing on `ℝ`. -/
theorem strictAnti_sigmoid_optimalShift {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAnti (fun E ↦ Real.sigmoid (optimalShift p q E)) := by
  intro a b hab
  dsimp only
  rw [sigmoid_optimalShift_eq hp hq a, sigmoid_optimalShift_eq hp hq b]
  have hr : 0 < p / q := div_pos hp.1 hq.1
  have hexp : Real.exp a < Real.exp b := Real.exp_strictMono hab
  have hdisc : (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp a <
      (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp b := by
    linarith [mul_lt_mul_of_pos_left hexp (mul_pos (by norm_num : (0 : ℝ) < 4) hr)]
  have hsqrt : Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp a) <
      Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp b) :=
    Real.sqrt_lt_sqrt (by positivity) hdisc
  have hden_pos : 0 < p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp a) := by
    positivity
  exact div_lt_div_of_pos_left (by positivity) hden_pos (by linarith)

/-- `deriv (phi p q)` is strictly increasing on `ℝ`. -/
theorem strictMono_deriv_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : StrictMono (deriv (phi p q)) := by
  intro a b hab
  rw [deriv_phi hp hq a, deriv_phi hp hq b]
  have hsig : Real.sigmoid (optimalShift p q b) < Real.sigmoid (optimalShift p q a) :=
    strictAnti_sigmoid_optimalShift hp hq hab
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hsig p) (piZero_pos hp hq)

/-- The reduced potential `phi p q` is strictly convex on `ℝ`. -/
theorem strictConvexOn_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ Set.univ (phi p q) :=
  (strictMono_deriv_phi hp hq).strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_phi hp hq E).continuousAt)

/-- Explicit `HasDerivAt` formula for the second derivative of `phi p q`. -/
theorem hasDerivAt_deriv_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (E : ℝ) :
    HasDerivAt (deriv (phi p q))
      (piZero p q * (4 * (p / q) ^ 2 * Real.exp E /
        (Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) *
          (p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E)) ^ 2))) E := by
  have hfun : deriv (phi p q) = fun t ↦
      piZero p q * (p - (2 * (p / q)) /
        (p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp t))) := by
    ext t
    rw [deriv_phi hp hq t, sigmoid_optimalShift_eq hp hq t]
  rw [hfun]
  have hr : 0 < p / q := div_pos hp.1 hq.1
  have hD : HasDerivAt (fun t ↦ (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp t)
      (4 * (p / q) * Real.exp E) E := by
    simpa using ((Real.hasDerivAt_exp E).const_mul (4 * (p / q))).const_add ((p / q - 1) ^ 2)
  have hD_ne : (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E ≠ 0 := by positivity
  have hS : HasDerivAt (fun t ↦ Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp t))
      (4 * (p / q) * Real.exp E /
        (2 * Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))) E :=
    hD.sqrt hD_ne
  have hden : HasDerivAt
      (fun t ↦ p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp t))
      (4 * (p / q) * Real.exp E /
        (2 * Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))) E := by
    simpa using hS.const_add (p / q + 1)
  have hden_ne : p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) ≠ 0 := by
    positivity
  have hq_deriv := (hasDerivAt_const E (2 * (p / q))).div hden hden_ne
  have htot := (hq_deriv.const_sub p).const_mul (piZero p q)
  convert htot using 1
  have hS_ne : Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  ring

/-- The second derivative of `phi p q` is strictly positive everywhere on `ℝ`. -/
theorem hasDerivAt_deriv_phi_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) : 0 < deriv (deriv (phi p q)) E := by
  rw [(hasDerivAt_deriv_phi hp hq E).deriv]
  have hpi : 0 < piZero p q := piZero_pos hp hq
  have hr : 0 < p / q := div_pos hp.1 hq.1
  have hexp : 0 < Real.exp E := Real.exp_pos E
  have hS : 0 < Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Derivative of `phi p q` vanishes at `eStar p q`. -/
theorem deriv_phi_eStar {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (phi p q) (eStar p q) = 0 := by
  rw [deriv_phi hp hq, eStar_def, optimalShift_target hp hq, Real.sigmoid_def, Real.exp_neg]
  have hp_pos : 0 < p := hp.1
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  rw [Real.exp_log (div_pos hp_pos h1p_pos)]
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have h1p_ne : 1 - p ≠ 0 := h1p_pos.ne'
  have hsig : (1 + (p / (1 - p))⁻¹)⁻¹ = p := by
    field_simp
    ring
  rw [hsig, sub_self, mul_zero]

/-- `deriv (phi p q) E = 0` if and only if `E = eStar p q`. -/
theorem deriv_phi_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) : deriv (phi p q) E = 0 ↔ E = eStar p q := by
  rw [← deriv_phi_eStar hp hq]
  exact (strictMono_deriv_phi hp hq).injective.eq_iff

/-- `0 < deriv (phi p q) E` if and only if `eStar p q < E`. -/
theorem deriv_phi_pos_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (E : ℝ) : 0 < deriv (phi p q) E ↔ eStar p q < E := by
  rw [← deriv_phi_eStar hp hq]
  exact (strictMono_deriv_phi hp hq).lt_iff_lt

/-- `deriv (phi p q) E < 0` if and only if `E < eStar p q`. -/
theorem deriv_phi_neg_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (E : ℝ) : deriv (phi p q) E < 0 ↔ E < eStar p q := by
  rw [← deriv_phi_eStar hp hq]
  exact (strictMono_deriv_phi hp hq).lt_iff_lt

private theorem logisticLoss_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logisticLoss (Real.log (a / b)) = -Real.log (a / (a + b)) := by
  rw [logisticLoss_def, Real.exp_neg, Real.exp_log (div_pos ha hb)]
  have h1 : 1 + (a / b)⁻¹ = (a / (a + b))⁻¹ := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    have hab_ne : a + b ≠ 0 := (add_pos ha hb).ne'
    field_simp
  rw [h1, Real.log_inv]

private theorem binaryCE_log_odds {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - r) * logisticLoss (-Real.log (r / (1 - r))) +
      r * logisticLoss (Real.log (r / (1 - r))) = Real.binEntropy r := by
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have hneg : -Real.log (r / (1 - r)) = Real.log ((1 - r) / r) := by
    rw [← Real.log_inv, inv_div]
  rw [hneg, logisticLoss_log_div hr1 hr.1, logisticLoss_log_div hr.1 hr1]
  have hsum : r + (1 - r) = 1 := by ring
  have hsum' : 1 - r + r = 1 := by ring
  rw [hsum, hsum', div_one, div_one, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

/-- At `E = eStar p q`, the reduced potential `phi p q` equals the Markov entropy rate. -/
theorem phi_eStar_eq_entropyRate {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : phi p q (eStar p q) = entropyRate p q := by
  rw [phi_def, psi_def, eStar_def, optimalShift_target hp hq]
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hsum : Real.log ((1 - p) * (1 - q) / (p * q)) + Real.log (p / (1 - p)) =
      Real.log ((1 - q) / q) := by
    rw [← Real.log_mul (div_pos (mul_pos h1p h1q) (mul_pos hp.1 hq.1)).ne'
      (div_pos hp.1 h1p).ne']
    congr 1
    have hp_ne : p ≠ 0 := hp.1.ne'
    have hq_ne : q ≠ 0 := hq.1.ne'
    have h1p_ne : 1 - p ≠ 0 := h1p.ne'
    field_simp
  rw [hsum, binaryCE_log_odds hp]
  have hq_mem : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1q, by linarith [hq.1]⟩
  have hq_ce := binaryCE_log_odds hq_mem
  rw [sub_sub_cancel, Real.binEntropy_one_sub] at hq_ce
  rw [hq_ce, entropyRate_def]

/-- At `E = 0`, the reduced potential `phi p q` equals the marginal entropy. -/
theorem phi_zero_eq_marginalEntropy {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : phi p q 0 = marginalEntropy p q := by
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  rw [phi_def, psi_def, optimalShift_zero hp hq, zero_add]
  have hpi : piOne p q / (1 - piOne p q) = p / q := by
    rw [one_sub_piOne hpq, piOne_div_piZero hpq hq.1.ne']
  have hce : piZero p q * ((1 - p) * logisticLoss (-Real.log (p / q)) +
        p * logisticLoss (Real.log (p / q))) +
      piOne p q * (q * logisticLoss (-Real.log (p / q)) +
        (1 - q) * logisticLoss (Real.log (p / q))) =
      (1 - piOne p q) * logisticLoss (-Real.log (piOne p q / (1 - piOne p q))) +
        piOne p q * logisticLoss (Real.log (piOne p q / (1 - piOne p q))) := by
    rw [hpi]
    have h0 := piZero_mul_one_sub_p_add_piOne_mul_q hpq
    have h1 := piZero_mul_p_add_piOne_mul_one_sub_q hpq
    rw [one_sub_piOne hpq]
    linear_combination h0 * logisticLoss (-Real.log (p / q)) + h1 * logisticLoss (Real.log (p / q))
  rw [hce, binaryCE_log_odds (piOne_mem_Ioo hp hq), marginalEntropy_def]

/-- `eStar p q` is the global minimizer of `phi p q` over `ℝ`. -/
theorem isMinOn_phi_eStar {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (phi p q) Set.univ (eStar p q) := by
  have h0 : HasDerivAt (phi p q) 0 (eStar p q) :=
    (hasDerivAt_phi hp hq (eStar p q)).congr_deriv
      (by rw [← deriv_phi hp hq, deriv_phi_eStar hp hq])
  exact (strictConvexOn_isMinOn_of_hasDerivAt_zero (strictConvexOn_phi hp hq) h0).1

/-- `eStar p q` is the unique global minimizer of `phi p q` over `ℝ`. -/
theorem phi_eq_phi_eStar_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (E : ℝ) : phi p q E = phi p q (eStar p q) ↔ E = eStar p q := by
  have h0 : HasDerivAt (phi p q) 0 (eStar p q) :=
    (hasDerivAt_phi hp hq (eStar p q)).congr_deriv
      (by rw [← deriv_phi hp hq, deriv_phi_eStar hp hq])
  exact (strictConvexOn_isMinOn_of_hasDerivAt_zero (strictConvexOn_phi hp hq) h0).2 E

/-- Exact formula for `deriv (phi p q) 0`: `piZero p q * piOne p q * (p + q - 1)`. -/
theorem deriv_phi_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (phi p q) 0 = piZero p q * piOne p q * (p + q - 1) := by
  rw [deriv_phi hp hq 0, optimalShift_zero hp hq, Real.sigmoid_def, Real.exp_neg,
    Real.exp_log (div_pos hp.1 hq.1)]
  rw [piZero_def, piOne_def]
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hq_ne : q ≠ 0 := hq.1.ne'
  have hpq_ne : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  field_simp

/-- As `E → +∞`, `deriv (phi p q) E` tends to `piZero p q * p`. -/
theorem tendsto_deriv_phi_atTop {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (deriv (phi p q)) atTop (𝓝 (piZero p q * p)) := by
  have hfn : deriv (phi p q) = fun E ↦ piZero p q * (p - (2 * (p / q)) /
      (p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))) := by
    ext E
    rw [deriv_phi hp hq E, sigmoid_optimalShift_eq hp hq E]
  rw [hfn]
  have hr : 0 < p / q := div_pos hp.1 hq.1
  have hdisc : Tendsto (fun E ↦ (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.const_mul_atTop (by positivity))
  have hsqrt : Tendsto (fun E ↦ Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))
      atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hdisc
  have hden : Tendsto (fun E ↦ p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))
      atTop atTop :=
    tendsto_const_nhds.add_atTop hsqrt
  have hsig : Tendsto (fun E ↦ (2 * (p / q)) /
      (p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using (tendsto_const_nhds.sub hsig).const_mul (piZero p q)

/-- Exact limit of `deriv (phi p q) E` as `E → -∞`. -/
theorem tendsto_deriv_phi_atBot {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (deriv (phi p q)) atBot
      (𝓝 (piZero p q * (p - (2 * (p / q)) / (p / q + 1 + |p / q - 1|)))) := by
  have hfn : deriv (phi p q) = fun E ↦ piZero p q * (p - (2 * (p / q)) /
      (p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))) := by
    ext E
    rw [deriv_phi hp hq E, sigmoid_optimalShift_eq hp hq E]
  rw [hfn]
  have hdisc : Tendsto (fun E ↦ (p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E) atBot
      (𝓝 ((p / q - 1) ^ 2)) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (4 * (p / q))).const_add ((p / q - 1) ^ 2)
  have hsqrt : Tendsto (fun E ↦ Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))
      atBot (𝓝 |p / q - 1|) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.continuous_sqrt.tendsto _).comp hdisc
  have hden : Tendsto (fun E ↦ p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E))
      atBot (𝓝 (p / q + 1 + |p / q - 1|)) :=
    tendsto_const_nhds.add hsqrt
  have hden_pos : 0 < p / q + 1 + |p / q - 1| := by
    have : 0 < p / q := div_pos hp.1 hq.1
    positivity
  have hsig : Tendsto (fun E ↦ (2 * (p / q)) /
      (p / q + 1 + Real.sqrt ((p / q - 1) ^ 2 + 4 * (p / q) * Real.exp E)))
      atBot (𝓝 ((2 * (p / q)) / (p / q + 1 + |p / q - 1|))) :=
    tendsto_const_nhds.div hden hden_pos.ne'
  exact (tendsto_const_nhds.sub hsig).const_mul (piZero p q)

/-- As `E → -∞`, `deriv (phi p q) E` tends to a strictly negative limit. -/
theorem exists_neg_tendsto_deriv_phi_atBot {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c < 0, Tendsto (deriv (phi p q)) atBot (𝓝 c) := by
  refine ⟨piZero p q * (p - (2 * (p / q)) / (p / q + 1 + |p / q - 1|)), ?_,
    tendsto_deriv_phi_atBot hp hq⟩
  refine mul_neg_of_pos_of_neg (piZero_pos hp hq) (sub_neg.mpr ?_)
  rcases le_or_gt (p / q) 1 with hle | hgt
  · have habs : |p / q - 1| = 1 - p / q := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    rw [habs]
    have hval : (2 * (p / q)) / (p / q + 1 + (1 - p / q)) = p / q := by ring
    rw [hval]
    exact lt_div_iff₀ hq.1 |>.mpr (mul_lt_of_lt_one_right hp.1 hq.2)
  · have habs : |p / q - 1| = p / q - 1 := abs_of_pos (sub_pos.mpr hgt)
    rw [habs]
    have hr_ne : p / q ≠ 0 := (div_pos hp.1 hq.1).ne'
    have hval : (2 * (p / q)) / (p / q + 1 + (p / q - 1)) = 1 := by
      field_simp
      ring
    rw [hval]
    exact hp.2

/-- Coercivity of `phi p q` as `E → +∞`. -/
theorem tendsto_phi_atTop {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (phi p q) atTop atTop := by
  set a := eStar p q + 1
  set m := deriv (phi p q) a
  have hm : 0 < m := (deriv_phi_pos_iff hp hq a).mpr (by linarith)
  have hlin : Tendsto (fun E ↦ phi p q a + m * (E - a)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -a))).const_mul_atTop hm)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_gt_atTop a] with E hE
  have hdiff : ∀ x ∈ Set.Ioo a E, DifferentiableAt ℝ (phi p q) x :=
    fun x _ ↦ (hasDerivAt_phi hp hq x).differentiableAt
  have hcont : ContinuousOn (phi p q) (Set.Icc a E) :=
    fun x _ ↦ (hasDerivAt_phi hp hq x).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (phi p q) hE hcont
    (fun x hx ↦ (hdiff x hx).differentiableWithinAt)
  have hmξ : m ≤ deriv (phi p q) ξ := (strictMono_deriv_phi hp hq).monotone hξ.1.le
  have hsub : 0 < E - a := sub_pos.mpr hE
  rw [eq_div_iff hsub.ne'] at hslope
  nlinarith

/-- Coercivity of `phi p q` as `E → -∞`. -/
theorem tendsto_phi_atBot {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (phi p q) atBot atTop := by
  set b := eStar p q - 1
  set m := deriv (phi p q) b
  have hm : m < 0 := (deriv_phi_neg_iff hp hq b).mpr (by linarith)
  have hlin : Tendsto (fun E ↦ phi p q b + (-m) * (b - E)) atBot atTop := by
    have hsub : Tendsto (fun E ↦ b - E) atBot atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_const_nhds (x := b)).add_atTop tendsto_neg_atBot_atTop
    exact tendsto_const_nhds.add_atTop (hsub.const_mul_atTop (neg_pos.mpr hm))
  refine tendsto_atTop_mono' atBot ?_ hlin
  filter_upwards [eventually_lt_atBot b] with E hE
  have hdiff : ∀ x ∈ Set.Ioo E b, DifferentiableAt ℝ (phi p q) x :=
    fun x _ ↦ (hasDerivAt_phi hp hq x).differentiableAt
  have hcont : ContinuousOn (phi p q) (Set.Icc E b) :=
    fun x _ ↦ (hasDerivAt_phi hp hq x).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (phi p q) hE hcont
    (fun x hx ↦ (hdiff x hx).differentiableWithinAt)
  have hξm : deriv (phi p q) ξ ≤ m := (strictMono_deriv_phi hp hq).monotone hξ.2.le
  have hsub : 0 < b - E := sub_pos.mpr hE
  rw [eq_div_iff hsub.ne'] at hslope
  nlinarith

end Papers.arxiv_2406_03072
