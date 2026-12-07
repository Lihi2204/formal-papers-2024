module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, Michael Gastpar, "Attention with Markov:
   A Framework for Principled Analysis of Transformers via Markov Chains", arXiv:2402.04161
   (v2), https://arxiv.org/abs/2402.04161. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovChain.KernelConvergence
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Markov Chains, Entropies, and Activations for Transformer Analysis

This module formalizes the Markovian data model and analytic helpers for single-layer transformer
loss-landscape analysis, building directly on canonical Mathlib and PaperLib primitives
(`Real.sigmoid`, `Real.relu`, `Real.binEntropy`, `Real.negMulLog`, `InformationTheory.binaryKLDiv`,
`InformationTheory.pmfShannonEntropyReal`, `ProbabilityTheory.Kernel.Invariant`, and
`ProbabilityTheory.markovChainPrefixLaw`).

## Main declarations

* `Papers.arxiv_2402_04161.binaryCrossEntropyLogit`: Binary cross-entropy loss in logit form, its
  derivative, smoothness, and second-order Taylor remainder bound.
* `Papers.arxiv_2402_04161.bitVal`: Real value in $\{0, 1\} \subset \mathbb{R}$ of `Fin 2`.
* `Papers.arxiv_2402_04161.markovKernel`, `Papers.arxiv_2402_04161.stationaryDist`,
  `Papers.arxiv_2402_04161.stationaryPMF`, `Papers.arxiv_2402_04161.markovTransitionKernel`:
  First-order binary Markov kernel $\mathbf{P}(p,q)$, stationary distribution
  $\boldsymbol{\pi}(p,q)$, and `ProbabilityTheory.Kernel.Invariant` witness.
* `Papers.arxiv_2402_04161.stationaryEntropy`, `Papers.arxiv_2402_04161.entropyRate`,
  `Papers.arxiv_2402_04161.mutualInformation`: Marginal entropy $H(\boldsymbol{\pi})$, entropy
  rate $H(x_{n+1} \mid x_n)$, and mutual information $I(x_n; x_{n+1}) \ge 0$ with
  equality iff $p + q = 1$.
* `Papers.arxiv_2402_04161.seqProb`: Stationary joint trajectory distribution on
  `Fin (m + 1) → Fin 2`, bridged to `ProbabilityTheory.markovChainPrefixLaw`, together with
  tower expectations and stationary single-time marginals.
* `Papers.arxiv_2402_04161.multiStateKernel`,
  `Papers.arxiv_2402_04161.multiStateStationaryDist`: Symmetric $S$-state Markov chain
  generalization and uniform stationary distribution.

## Source correspondence

* Section 1 (`intro.tex:81-85`): Notation for $\sigma$, $\mathrm{ReLU}$, and binary entropy $h$.
* Section 2.2 (`background.tex:38-60`, `figures/markov_model.tex`): Binary Markov chain
  $\mathbf{P}(p,q)$, switching factor $p + q$, stationary distribution $\boldsymbol{\pi}(p,q)$,
  and entropy rate $H(x_{n+1} \mid x_n)$.
* Section 4.1 (`firstorder.tex:41-44`): Optimality gap $H(x_{n+1}) - H(x_{n+1} \mid x_n) =
  I(x_n; x_{n+1}) \ge 0$ and equality characterization $p + q = 1$.
* Section 4.3 (`firstorder.tex:115-155`, `figures/markov_5state.tex`): Symmetric $S$-state
  Markov chain generalization.
* Appendix (`proofs.tex:286-292, 437-458`): Conditional expectations under the stationary
  Markov trajectory distribution and cross-entropy / KL decomposition.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_04161

open Real BigOperators InformationTheory ProbabilityTheory MeasureTheory
open scoped ENNReal

/-! ### 1. Sigmoid, Logit Cross-Entropy, and ReLU Helpers -/

private lemma one_add_exp_neg_pos (z : ℝ) : 0 < 1 + Real.exp (-z) := by
  linarith [Real.exp_pos (-z)]

/-- Explicit formula $1 - \sigma(z) = e^{-z} / (1 + e^{-z})$ for `Real.sigmoid`. -/
theorem one_sub_sigmoid (z : ℝ) :
    1 - Real.sigmoid z = Real.exp (-z) / (1 + Real.exp (-z)) := by
  have hpos : 1 + Real.exp (-z) ≠ 0 := ne_of_gt (one_add_exp_neg_pos z)
  rw [Real.sigmoid_def]
  field_simp [hpos]
  ring

/-- Evaluating `Real.sigmoid` at $\log(a / b)$ for $a, b > 0$ yields $a / (a + b)$. -/
theorem sigmoid_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sigmoid (Real.log (a / b)) = a / (a + b) := by
  have hba : 0 < b / a := div_pos hb ha
  have hlog : -Real.log (a / b) = Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  rw [Real.sigmoid_def, hlog, Real.exp_log hba]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hab_ne : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hdenom : 1 + b / a ≠ 0 := by positivity
  field_simp [ha_ne, hab_ne, hdenom]

/-- Log-odds inversion identity $\sigma(\log(p / (1 - p))) = p$ for $p \in (0, 1)$. -/
theorem sigmoid_log_div_one_sub {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Real.sigmoid (Real.log (p / (1 - p))) = p := by
  rw [sigmoid_log_div hp₀ (sub_pos.mpr hp₁)]
  ring_nf

/-- Binary cross-entropy loss
$\ell(y, \eta) = -y \log \sigma(\eta) - (1 - y) \log (1 - \sigma(\eta))$
in terms of target label $y \in \mathbb{R}$ and logit $\eta \in \mathbb{R}$. -/
noncomputable def binaryCrossEntropyLogit (y η : ℝ) : ℝ :=
  -y * Real.log (Real.sigmoid η) - (1 - y) * Real.log (1 - Real.sigmoid η)

/-- Unfolding lemma for `binaryCrossEntropyLogit`. -/
theorem binaryCrossEntropyLogit_def (y η : ℝ) :
    binaryCrossEntropyLogit y η =
      -y * Real.log (Real.sigmoid η) - (1 - y) * Real.log (1 - Real.sigmoid η) := by
  rfl

/-- Closed-form representation $\ell(y, \eta) = \log(1 + e^{-\eta}) + (1 - y)\eta$. -/
theorem binaryCrossEntropyLogit_eq (y η : ℝ) :
    binaryCrossEntropyLogit y η = Real.log (1 + Real.exp (-η)) + (1 - y) * η := by
  have hpos : 0 < 1 + Real.exp (-η) := one_add_exp_neg_pos η
  have hne : 1 + Real.exp (-η) ≠ 0 := ne_of_gt hpos
  have hexp_ne : Real.exp (-η) ≠ 0 := ne_of_gt (Real.exp_pos (-η))
  have hlog1 : Real.log (Real.sigmoid η) = -Real.log (1 + Real.exp (-η)) := by
    rw [Real.sigmoid_def, Real.log_inv]
  have hlog2 : Real.log (1 - Real.sigmoid η) = -η - Real.log (1 + Real.exp (-η)) := by
    rw [one_sub_sigmoid, Real.log_div hexp_ne hne, Real.log_exp]
  rw [binaryCrossEntropyLogit_def, hlog1, hlog2]
  ring

/-- Derivative of `binaryCrossEntropyLogit y` with respect to the logit $\eta$:
$\frac{\partial}{\partial \eta} \ell(y, \eta) = -(y - \sigma(\eta))$. -/
theorem hasDerivAt_binaryCrossEntropyLogit (y η : ℝ) :
    HasDerivAt (binaryCrossEntropyLogit y) (-(y - Real.sigmoid η)) η := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (Real.exp (-η) * (-1)) η :=
    ((hasDerivAt_id η).neg.exp).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (-x)))
      (Real.exp (-η) * (-1) / (1 + Real.exp (-η))) η :=
    h1.log (ne_of_gt (one_add_exp_neg_pos η))
  have h3 : HasDerivAt (fun x : ℝ ↦ (1 - y) * x) ((1 - y) * 1) η :=
    (hasDerivAt_id η).const_mul (1 - y)
  have h4 := h2.add h3
  have hfun : ((fun x : ℝ ↦ Real.log (1 + Real.exp (-x))) + (fun x : ℝ ↦ (1 - y) * x)) =
      binaryCrossEntropyLogit y := by
    ext x
    simp [binaryCrossEntropyLogit_eq]
  have heq : Real.exp (-η) * -1 / (1 + Real.exp (-η)) + (1 - y) * 1 =
      -(y - Real.sigmoid η) := by
    calc
      Real.exp (-η) * -1 / (1 + Real.exp (-η)) + (1 - y) * 1
        = -(Real.exp (-η) / (1 + Real.exp (-η))) + (1 - y) := by ring
      _ = -(1 - Real.sigmoid η) + (1 - y) := by rw [← one_sub_sigmoid]
      _ = -(y - Real.sigmoid η) := by ring
  rw [hfun, heq] at h4
  exact h4

/-- `binaryCrossEntropyLogit y` is differentiable on $\mathbb{R}$. -/
theorem differentiable_binaryCrossEntropyLogit (y : ℝ) :
    Differentiable ℝ (binaryCrossEntropyLogit y) :=
  fun η ↦ (hasDerivAt_binaryCrossEntropyLogit y η).differentiableAt

/-- `binaryCrossEntropyLogit y` is smooth ($C^n$) on $\mathbb{R}$. -/
theorem contDiff_binaryCrossEntropyLogit (y : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (binaryCrossEntropyLogit y) := by
  have hfun : binaryCrossEntropyLogit y =
      fun x : ℝ ↦ Real.log (1 + Real.exp (-x)) + (1 - y) * x := by
    ext x
    exact binaryCrossEntropyLogit_eq y x
  rw [hfun]
  refine (ContDiff.log ?_ (fun x ↦ ne_of_gt (one_add_exp_neg_pos x))).add
    (contDiff_const.mul contDiff_id)
  exact contDiff_const.add (Real.contDiff_exp.comp contDiff_id.neg)

private lemma abs_sigmoid_third_deriv_le (z : ℝ) :
    |Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z)| ≤ (1 / 6 : ℝ) := by
  set s := Real.sigmoid z
  have hs₀ : 0 < s := Real.sigmoid_pos z
  have hs₁ : s < 1 := Real.sigmoid_lt_one z
  rw [abs_le]
  constructor
  · by_cases h : s ≤ 1 / 2
    · have h1 : 0 ≤ s * (1 - s) := mul_nonneg (le_of_lt hs₀) (by linarith)
      have h2 : 0 ≤ 1 - 2 * s := by linarith
      linarith [mul_nonneg h1 h2]
    · have hid : 1 / 6 + s * (1 - s) * (1 - 2 * s) =
          2 * (s - 1 / 2) * (s - 3 / 4) ^ 2 + (s - 13 / 16) ^ 2 + 53 / 768 := by ring
      have hmul : 0 ≤ 2 * (s - 1 / 2) * (s - 3 / 4) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith [sq_nonneg (s - 13 / 16)]
  · by_cases h : 1 / 2 ≤ s
    · have h1 : 0 ≤ s * (1 - s) := mul_nonneg (le_of_lt hs₀) (by linarith)
      have h2 : 1 - 2 * s ≤ 0 := by linarith
      linarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
    · have hid : 1 / 6 - s * (1 - s) * (1 - 2 * s) =
          2 * (1 / 2 - s) * (1 / 4 - s) ^ 2 + (3 / 16 - s) ^ 2 + 53 / 768 := by ring
      have hmul : 0 ≤ 2 * (1 / 2 - s) * (1 / 4 - s) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith [sq_nonneg (3 / 16 - s)]

private lemma abs_le_of_hasDerivAt_pow_bound {f f' : ℝ → ℝ} {M : ℝ} {k : ℕ}
    (hM : 0 ≤ M) (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x, |f' x| ≤ M * |x| ^ k) (x : ℝ) :
    |f x| ≤ M * |x| ^ (k + 1) := by
  have hcont : Continuous f := Differentiable.continuous fun z ↦ (hd z).differentiableAt
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨c, ⟨_, hc0⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope f f' hx hcont.continuousOn (fun z _ ↦ hd z)
    have hfx : f x = f' c * x := by
      rw [hf0, zero_sub, zero_sub, div_neg, neg_div, neg_neg] at hslope
      exact ((eq_div_iff (ne_of_lt hx)).mp hslope).symm
    have hca : |c| ≤ |x| := by
      rw [abs_of_neg hc0, abs_of_neg hx]
      linarith
    calc
      |f x| = |f' c| * |x| := by rw [hfx, abs_mul]
      _ ≤ (M * |c| ^ k) * |x| := mul_le_mul_of_nonneg_right (hb c) (abs_nonneg x)
      _ ≤ (M * |x| ^ k) * |x| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hca k) hM) (abs_nonneg x)
      _ = M * |x| ^ (k + 1) := by rw [pow_succ, mul_assoc]
  · simp [hf0]
  · obtain ⟨c, ⟨hc0, _⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope f f' hx hcont.continuousOn (fun z _ ↦ hd z)
    have hfx : f x = f' c * x := by
      rw [hf0, sub_zero, sub_zero] at hslope
      exact ((eq_div_iff (ne_of_gt hx)).mp hslope).symm
    have hca : |c| ≤ |x| := by
      rw [abs_of_pos hc0, abs_of_pos hx]
      linarith
    calc
      |f x| = |f' c| * |x| := by rw [hfx, abs_mul]
      _ ≤ (M * |c| ^ k) * |x| := mul_le_mul_of_nonneg_right (hb c) (abs_nonneg x)
      _ ≤ (M * |x| ^ k) * |x| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hca k) hM) (abs_nonneg x)
      _ = M * |x| ^ (k + 1) := by rw [pow_succ, mul_assoc]

/-- Second-order Taylor remainder bound for `binaryCrossEntropyLogit` around base logit $b_0$:
$$\left|\ell(y, b_0 + \delta) - \left(\ell(y, b_0) - (y - \sigma(b_0))\delta
  + \tfrac{1}{2}\sigma(b_0)(1 - \sigma(b_0))\delta^2\right)\right| \le \tfrac{1}{6}|\delta|^3.$$ -/
theorem abs_binaryCrossEntropyLogit_taylor (y b₀ δ : ℝ) :
    |binaryCrossEntropyLogit y (b₀ + δ) -
        (binaryCrossEntropyLogit y b₀ - (y - Real.sigmoid b₀) * δ +
          2⁻¹ * (Real.sigmoid b₀ * (1 - Real.sigmoid b₀)) * δ ^ 2)| ≤
      (1 / 6 : ℝ) * |δ| ^ 3 := by
  let R : ℝ → ℝ := fun t ↦
    binaryCrossEntropyLogit y (b₀ + t) -
      (binaryCrossEntropyLogit y b₀ - (y - Real.sigmoid b₀) * t +
        2⁻¹ * (Real.sigmoid b₀ * (1 - Real.sigmoid b₀)) * t ^ 2)
  let R₁ : ℝ → ℝ := fun t ↦
    Real.sigmoid (b₀ + t) - Real.sigmoid b₀ - Real.sigmoid b₀ * (1 - Real.sigmoid b₀) * t
  let R₂ : ℝ → ℝ := fun t ↦
    Real.sigmoid (b₀ + t) * (1 - Real.sigmoid (b₀ + t)) -
      Real.sigmoid b₀ * (1 - Real.sigmoid b₀)
  let R₃ : ℝ → ℝ := fun t ↦
    Real.sigmoid (b₀ + t) * (1 - Real.sigmoid (b₀ + t)) * (1 - 2 * Real.sigmoid (b₀ + t))
  have hshift : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ b₀ + s) 1 t :=
    fun t ↦ (hasDerivAt_id t).const_add b₀
  have hdR : ∀ t : ℝ, HasDerivAt R (R₁ t) t := by
    intro t
    have h1 := (hasDerivAt_binaryCrossEntropyLogit y (b₀ + t)).comp t (hshift t)
    have h2 := (hasDerivAt_const t (binaryCrossEntropyLogit y b₀)).sub
      ((hasDerivAt_id t).const_mul (y - Real.sigmoid b₀))
    have h3 := (hasDerivAt_pow 2 t).const_mul (2⁻¹ * (Real.sigmoid b₀ * (1 - Real.sigmoid b₀)))
    convert h1.sub (h2.add h3) using 1
    · ext s; simp [R]
    · dsimp [R₁]; ring
  have hdR₁ : ∀ t : ℝ, HasDerivAt R₁ (R₂ t) t := by
    intro t
    have h1 := (Real.hasDerivAt_sigmoid (b₀ + t)).comp t (hshift t)
    have h2 := h1.sub (hasDerivAt_const t (Real.sigmoid b₀))
    have h3 := (hasDerivAt_id t).const_mul (Real.sigmoid b₀ * (1 - Real.sigmoid b₀))
    convert h2.sub h3 using 1
    · ext s; simp [R₁]
    · dsimp [R₂]; ring
  have hdR₂ : ∀ t : ℝ, HasDerivAt R₂ (R₃ t) t := by
    intro t
    have hsig := (Real.hasDerivAt_sigmoid (b₀ + t)).comp t (hshift t)
    have h1msig := (hasDerivAt_const t (1 : ℝ)).sub hsig
    convert (hsig.mul h1msig).sub
      (hasDerivAt_const t (Real.sigmoid b₀ * (1 - Real.sigmoid b₀))) using 1
    · ext s; simp [R₂]
    · dsimp [R₃]; ring
  have hb₃ : ∀ t : ℝ, |R₃ t| ≤ (1 / 6 : ℝ) * |t| ^ 0 := fun t ↦ by
    simpa [R₃] using abs_sigmoid_third_deriv_le (b₀ + t)
  have hb₂ := abs_le_of_hasDerivAt_pow_bound (by norm_num) (by simp [R₂]) hdR₂ hb₃
  have hb₁ := abs_le_of_hasDerivAt_pow_bound (by norm_num) (by simp [R₁]) hdR₁ hb₂
  exact abs_le_of_hasDerivAt_pow_bound (by norm_num) (by simp [R]) hdR hb₁ δ

/-- Simplified cubic remainder bound with unit constant for `binaryCrossEntropyLogit`. -/
theorem abs_binaryCrossEntropyLogit_taylor_le_cube (y b₀ δ : ℝ) :
    |binaryCrossEntropyLogit y (b₀ + δ) -
        (binaryCrossEntropyLogit y b₀ - (y - Real.sigmoid b₀) * δ +
          2⁻¹ * (Real.sigmoid b₀ * (1 - Real.sigmoid b₀)) * δ ^ 2)| ≤
      |δ| ^ 3 := by
  have h1 := abs_binaryCrossEntropyLogit_taylor y b₀ δ
  have h2 : 0 ≤ |δ| ^ 3 := pow_nonneg (abs_nonneg δ) 3
  linarith

/-- `Real.relu` has derivative $1$ at any strictly positive point $z > 0$. -/
theorem hasDerivAt_relu_of_pos {z : ℝ} (hz : 0 < z) : HasDerivAt Real.relu 1 z := by
  have hev : Real.relu =ᶠ[nhds z] id := by
    filter_upwards [lt_mem_nhds hz] with x hx
    exact Real.relu_of_nonneg (le_of_lt hx)
  exact (hasDerivAt_id z).congr_of_eventuallyEq hev

/-- `Real.relu` has derivative $0$ at any strictly negative point $z < 0$. -/
theorem hasDerivAt_relu_of_neg {z : ℝ} (hz : z < 0) : HasDerivAt Real.relu 0 z := by
  have hev : Real.relu =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hz] with x hx
    exact Real.relu_of_nonpos (le_of_lt hx)
  exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev

/-! ### 2. Binary Token Coercion & KL / Entropy Bridges -/

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Real value $x \in \{0, 1\} \subset \mathbb{R}$ associated with a binary token `x : Fin 2`. -/
def bitVal (x : Fin 2) : ℝ :=
  (x.val : ℝ)

/-- Unfolding lemma for `bitVal`. -/
theorem bitVal_def (x : Fin 2) : bitVal x = (x.val : ℝ) := by
  rfl

/-- `bitVal 0 = 0`. -/
@[simp]
theorem bitVal_zero : bitVal 0 = 0 := by
  simp [bitVal]

/-- `bitVal 1 = 1`. -/
@[simp]
theorem bitVal_one : bitVal 1 = 1 := by
  simp [bitVal]

/-- For every binary token $x \in \{0, 1\}$, `bitVal x` is either $0$ or $1$. -/
theorem bitVal_eq_zero_or_one (x : Fin 2) : bitVal x = 0 ∨ bitVal x = 1 := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp

/-- Idempotence of binary token values: $(\mathrm{bitVal}(x))^2 = \mathrm{bitVal}(x)$. -/
theorem bitVal_sq (x : Fin 2) : bitVal x * bitVal x = bitVal x := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp

/-- `0 ≤ bitVal x` for every binary token `x : Fin 2`. -/
theorem bitVal_nonneg (x : Fin 2) : 0 ≤ bitVal x := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp

/-- `bitVal x ≤ 1` for every binary token `x : Fin 2`. -/
theorem bitVal_le_one (x : Fin 2) : bitVal x ≤ 1 := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp

/-- Decomposition of Bernoulli cross-entropy into `InformationTheory.binaryKLDiv` plus
`Real.binEntropy`:
$-(r \log s + (1 - r) \log (1 - s)) = D_{\mathrm{KL}}(r \| s) + h(r)$ for $s \in (0, 1)$. -/
theorem bernoulliCrossEntropy_eq_binaryKLDiv_add_binEntropy {r s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    -(r * Real.log s + (1 - r) * Real.log (1 - s)) =
      binaryKLDiv r s + Real.binEntropy r := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hdiv1 : r * Real.log (r / s) = r * Real.log r - r * Real.log s := by
    by_cases hr : r = 0
    · simp [hr]
    · rw [Real.log_div hr (ne_of_gt hs₀)]; ring
  have hdiv2 : (1 - r) * Real.log ((1 - r) / (1 - s)) =
      (1 - r) * Real.log (1 - r) - (1 - r) * Real.log (1 - s) := by
    by_cases hr : 1 - r = 0
    · simp [hr]
    · rw [Real.log_div hr (ne_of_gt h1s)]; ring
  rw [binaryKLDiv_def, hdiv1, hdiv2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

/-! ### 3. First-Order Binary Markov Chain & Stationary PMF/Kernel -/

/-- The switching factor $p + q$ of a first-order binary Markov chain with flipping
probabilities $P_{01} = p$ and $P_{10} = q$. -/
def switchingFactor (p q : ℝ) : ℝ :=
  p + q

/-- Unfolding lemma for `switchingFactor`. -/
theorem switchingFactor_def (p q : ℝ) : switchingFactor p q = p + q := by
  rfl

/-- Transition probability matrix
$\mathbf{P}(p, q) = \begin{bmatrix} 1 - p & p \\ q & 1 - q \end{bmatrix}$
of a first-order binary Markov chain on `Fin 2`. -/
def markovKernel (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - p
    | 0, 1 => p
    | 1, 0 => q
    | 1, 1 => 1 - q

/-- Top-left entry $P_{00} = 1 - p$. -/
@[simp]
theorem markovKernel_zero_zero (p q : ℝ) : markovKernel p q 0 0 = 1 - p := by
  rfl

/-- Top-right entry $P_{01} = p$. -/
@[simp]
theorem markovKernel_zero_one (p q : ℝ) : markovKernel p q 0 1 = p := by
  rfl

/-- Bottom-left entry $P_{10} = q$. -/
@[simp]
theorem markovKernel_one_zero (p q : ℝ) : markovKernel p q 1 0 = q := by
  rfl

/-- Bottom-right entry $P_{11} = 1 - q$. -/
@[simp]
theorem markovKernel_one_one (p q : ℝ) : markovKernel p q 1 1 = 1 - q := by
  rfl

/-- Conditional probability of transitioning to state $1$:
$\mathbb{P}(x_{n+1} = 1 \mid x_n = x) = x(1 - p - q) + p$. -/
theorem markovKernel_apply_one (p q : ℝ) (x : Fin 2) :
    markovKernel p q x 1 = bitVal x * (1 - p - q) + p := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl
  · simp
  · simp; ring

/-- Conditional probability of transitioning to state $0$:
$\mathbb{P}(x_{n+1} = 0 \mid x_n = x) = 1 - \mathbb{P}(x_{n+1} = 1 \mid x_n = x)$. -/
theorem markovKernel_apply_zero (p q : ℝ) (x : Fin 2) :
    markovKernel p q x 0 = 1 - markovKernel p q x 1 := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp

/-- Every row of `markovKernel p q` sums to $1$. -/
theorem markovKernel_row_sum (p q : ℝ) (x : Fin 2) :
    ∑ y : Fin 2, markovKernel p q x y = 1 := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [Fin.sum_univ_two]

/-- All entries of `markovKernel p q` are strictly positive when $p, q \in (0, 1)$. -/
theorem markovKernel_pos {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (x y : Fin 2) :
    0 < markovKernel p q x y := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one y with rfl | rfl <;>
    simp <;> linarith

/-- All entries of `markovKernel p q` are strictly less than $1$ when $p, q \in (0, 1)$. -/
theorem markovKernel_lt_one {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (x y : Fin 2) :
    markovKernel p q x y < 1 := by
  rcases fin_two_eq_zero_or_one x with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one y with rfl | rfl <;>
    simp <;> linarith

/-- Stationary distribution $\boldsymbol{\pi}(p, q) = \left(\frac{q}{p + q}, \frac{p}{p + q}\right)$
of the first-order binary Markov chain $\mathbf{P}(p, q)$. -/
noncomputable def stationaryDist (p q : ℝ) : Fin 2 → ℝ
  | 0 => q / (p + q)
  | 1 => p / (p + q)

/-- Stationary probability of state $0$: $\pi_0 = q / (p + q)$. -/
@[simp]
theorem stationaryDist_zero (p q : ℝ) : stationaryDist p q 0 = q / (p + q) := by
  rfl

/-- Stationary probability of state $1$: $\pi_1 = p / (p + q)$. -/
@[simp]
theorem stationaryDist_one (p q : ℝ) : stationaryDist p q 1 = p / (p + q) := by
  rfl

/-- The stationary distribution sums to $1$ whenever $p + q \ne 0$. -/
theorem stationaryDist_sum {p q : ℝ} (hpq : p + q ≠ 0) :
    ∑ x : Fin 2, stationaryDist p q x = 1 := by
  rw [Fin.sum_univ_two, stationaryDist_zero, stationaryDist_one, ← add_div,
    add_comm q p, div_self hpq]

/-- Complement identity $1 - \pi_1 = \pi_0$. -/
theorem stationaryDist_one_sub_one {p q : ℝ} (hpq : p + q ≠ 0) :
    1 - stationaryDist p q 1 = stationaryDist p q 0 := by
  have h := stationaryDist_sum hpq
  rw [Fin.sum_univ_two] at h
  linarith

/-- Complement identity $1 - \pi_0 = \pi_1$. -/
theorem stationaryDist_one_sub_zero {p q : ℝ} (hpq : p + q ≠ 0) :
    1 - stationaryDist p q 0 = stationaryDist p q 1 := by
  have h := stationaryDist_sum hpq
  rw [Fin.sum_univ_two] at h
  linarith

/-- Both components of `stationaryDist p q` are strictly positive when $p, q > 0$. -/
theorem stationaryDist_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : Fin 2) :
    0 < stationaryDist p q x := by
  have hpq : 0 < p + q := add_pos hp hq
  rcases fin_two_eq_zero_or_one x with rfl | rfl
  · exact div_pos hq hpq
  · exact div_pos hp hpq

/-- Both components of `stationaryDist p q` are strictly less than $1$ when $p, q > 0$. -/
theorem stationaryDist_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : Fin 2) :
    stationaryDist p q x < 1 := by
  have hpq : 0 < p + q := add_pos hp hq
  rcases fin_two_eq_zero_or_one x with rfl | rfl
  · rw [stationaryDist_zero, div_lt_iff₀ hpq]; linarith
  · rw [stationaryDist_one, div_lt_iff₀ hpq]; linarith

/-- Stationarity relation $\boldsymbol{\pi} \mathbf{P} = \boldsymbol{\pi}$ for the binary
Markov chain. -/
theorem stationaryDist_vecMul_markovKernel {p q : ℝ} (hpq : p + q ≠ 0) :
    Matrix.vecMul (stationaryDist p q) (markovKernel p q) = stationaryDist p q := by
  ext j
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue,
      stationaryDist_zero, stationaryDist_one, markovKernel_zero_zero, markovKernel_one_zero]
    field_simp [hpq]; ring
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue,
      stationaryDist_zero, stationaryDist_one, markovKernel_zero_one, markovKernel_one_one]
    field_simp [hpq]; ring

/-- Stationary probability mass function $\boldsymbol{\pi}(p, q)$ as a `PMF (Fin 2)`. -/
noncomputable def stationaryPMF {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) : PMF (Fin 2) :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (stationaryDist p q s)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun s _ ↦ le_of_lt (stationaryDist_pos hp₀ hq₀ s)),
      stationaryDist_sum (ne_of_gt (add_pos hp₀ hq₀)), ENNReal.ofReal_one]

/-- Evaluation of `stationaryPMF`. -/
@[simp]
theorem stationaryPMF_apply {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (s : Fin 2) :
    stationaryPMF hp₀ hq₀ s = ENNReal.ofReal (stationaryDist p q s) := by
  rfl

/-- Stationary probability measure $\boldsymbol{\pi}(p, q)$ on `Fin 2`. -/
noncomputable def stationaryMeasure {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) :
    Measure (Fin 2) :=
  (stationaryPMF hp₀ hq₀).toMeasure

instance instIsProbabilityMeasureStationaryMeasure {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) :
    IsProbabilityMeasure (stationaryMeasure hp₀ hq₀) := by
  dsimp [stationaryMeasure]
  infer_instance

/-- Singleton mass of `stationaryMeasure`. -/
@[simp]
theorem stationaryMeasure_apply_singleton {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (s : Fin 2) :
    stationaryMeasure hp₀ hq₀ {s} = ENNReal.ofReal (stationaryDist p q s) := by
  dsimp [stationaryMeasure]
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton s), stationaryPMF_apply]

/-- Row distribution $P_{x, \cdot}$ of `markovKernel p q` as a `PMF (Fin 2)`. -/
noncomputable def markovRowPMF {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (x : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (markovKernel p q x y)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun y _ ↦ le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ x y)),
      markovKernel_row_sum p q x, ENNReal.ofReal_one]

/-- Evaluation of `markovRowPMF`. -/
@[simp]
theorem markovRowPMF_apply {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (x y : Fin 2) :
    markovRowPMF hp₀ hp₁ hq₀ hq₁ x y = ENNReal.ofReal (markovKernel p q x y) := by
  rfl

/-- Binary Markov transition kernel $\mathbf{P}(p, q)$ as a `ProbabilityTheory.Kernel`. -/
noncomputable def markovTransitionKernel {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Kernel (Fin 2) (Fin 2) :=
  Kernel.ofFunOfCountable (fun x ↦ (markovRowPMF hp₀ hp₁ hq₀ hq₁ x).toMeasure)

instance instIsMarkovKernelMarkovTransitionKernel {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsMarkovKernel (markovTransitionKernel hp₀ hp₁ hq₀ hq₁) :=
  ⟨fun x ↦ by
    change IsProbabilityMeasure (markovRowPMF hp₀ hp₁ hq₀ hq₁ x).toMeasure
    infer_instance⟩

/-- Singleton transition mass of `markovTransitionKernel`. -/
@[simp]
theorem markovTransitionKernel_apply_singleton {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (x y : Fin 2) :
    markovTransitionKernel hp₀ hp₁ hq₀ hq₁ x {y} = ENNReal.ofReal (markovKernel p q x y) := by
  change (markovRowPMF hp₀ hp₁ hq₀ hq₁ x).toMeasure {y} = _
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y), markovRowPMF_apply]

/-- `stationaryMeasure hp₀ hq₀` is invariant for `markovTransitionKernel hp₀ hp₁ hq₀ hq₁`. -/
theorem markovTransitionKernel_invariant {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Kernel.Invariant (markovTransitionKernel hp₀ hp₁ hq₀ hq₁)
      (stationaryMeasure hp₀ hq₀) := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  have hκ : AEMeasurable (markovTransitionKernel hp₀ hp₁ hq₀ hq₁)
      (stationaryMeasure hp₀ hq₀) :=
    (Kernel.measurable _).aemeasurable
  rw [Measure.bind_apply (MeasurableSet.singleton j) hκ, lintegral_fintype]
  simp only [stationaryMeasure_apply_singleton, markovTransitionKernel_apply_singleton]
  have hmul : ∀ x : Fin 2,
      ENNReal.ofReal (markovKernel p q x j) * ENNReal.ofReal (stationaryDist p q x) =
        ENNReal.ofReal (stationaryDist p q x * markovKernel p q x j) := by
    intro x
    rw [← ENNReal.ofReal_mul (le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ x j)), mul_comm]
  simp_rw [hmul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
    mul_nonneg (le_of_lt (stationaryDist_pos hp₀ hq₀ x))
      (le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ x j)))]
  have hstat := congr_fun (stationaryDist_vecMul_markovKernel (ne_of_gt (add_pos hp₀ hq₀))) j
  simpa [Matrix.vecMul, dotProduct] using congrArg ENNReal.ofReal hstat

/-- Shannon entropy $H(\boldsymbol{\pi})$ of the stationary distribution $\boldsymbol{\pi}(p, q)$.
-/
noncomputable def stationaryEntropy (p q : ℝ) : ℝ :=
  ∑ x : Fin 2, Real.negMulLog (stationaryDist p q x)

/-- Unfolding lemma for `stationaryEntropy`. -/
theorem stationaryEntropy_def (p q : ℝ) :
    stationaryEntropy p q = ∑ x : Fin 2, Real.negMulLog (stationaryDist p q x) := by
  rfl

/-- `stationaryEntropy p q` coincides with `InformationTheory.pmfShannonEntropyReal` applied to
`stationaryPMF`. -/
theorem stationaryEntropy_eq_pmfShannonEntropyReal {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) :
    stationaryEntropy p q = pmfShannonEntropyReal (stationaryPMF hp₀ hq₀) := by
  rw [stationaryEntropy_def, pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [stationaryPMF_apply, ENNReal.toReal_ofReal (le_of_lt (stationaryDist_pos hp₀ hq₀ x))]

/-- The stationary Shannon entropy $H(\boldsymbol{\pi})$ equals `Real.binEntropy π₁`. -/
theorem stationaryEntropy_eq_binEntropy {p q : ℝ} (hpq : p + q ≠ 0) :
    stationaryEntropy p q = Real.binEntropy (stationaryDist p q 1) := by
  rw [stationaryEntropy_def, Fin.sum_univ_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, stationaryDist_one_sub_one hpq, add_comm]

/-- Entropy rate $H(x_{n+1} \mid x_n) = \frac{1}{p + q}(q \, h(p) + p \, h(q))$ of the
first-order binary Markov chain $\mathbf{P}(p, q)$. -/
noncomputable def entropyRate (p q : ℝ) : ℝ :=
  (1 / (p + q)) * (q * Real.binEntropy p + p * Real.binEntropy q)

/-- Unfolding lemma for `entropyRate`. -/
theorem entropyRate_def (p q : ℝ) :
    entropyRate p q = (1 / (p + q)) * (q * Real.binEntropy p + p * Real.binEntropy q) := by
  rfl

/-- Representation of the entropy rate as the stationary expectation of the row entropies:
$H(x_{n+1} \mid x_n) = \sum_{x \in \{0, 1\}} \pi_x \, h(P_{x, 1})$. -/
theorem entropyRate_eq_sum_stationaryDist (p q : ℝ) :
    entropyRate p q =
      ∑ x : Fin 2, stationaryDist p q x * Real.binEntropy (markovKernel p q x 1) := by
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, stationaryDist_zero, stationaryDist_one,
    markovKernel_zero_one, markovKernel_one_one, Real.binEntropy_one_sub, entropyRate_def]
  ring

/-- Mutual information $I(x_n; x_{n+1}) = H(x_{n+1}) - H(x_{n+1} \mid x_n)$ between consecutive
states of the stationary binary Markov chain. -/
noncomputable def mutualInformation (p q : ℝ) : ℝ :=
  stationaryEntropy p q - entropyRate p q

/-- Unfolding lemma for `mutualInformation`. -/
theorem mutualInformation_def (p q : ℝ) :
    mutualInformation p q = stationaryEntropy p q - entropyRate p q := by
  rfl

/-- Expressing the mutual information $I(x_n; x_{n+1})$ as the expected Bernoulli KL divergence
between the transition distribution $P_{x, \cdot}$ and $\boldsymbol{\pi}$. -/
theorem mutualInformation_eq_expected_kl {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) :
    mutualInformation p q =
      ∑ x : Fin 2,
        stationaryDist p q x *
          binaryKLDiv (markovKernel p q x 1) (stationaryDist p q 1) := by
  have hpq : p + q ≠ 0 := ne_of_gt (add_pos hp₀ hq₀)
  have hpi₀ : 0 < stationaryDist p q 1 := stationaryDist_pos hp₀ hq₀ 1
  have hpi₁ : stationaryDist p q 1 < 1 := stationaryDist_lt_one hp₀ hq₀ 1
  have hkl : ∀ x : Fin 2,
      binaryKLDiv (markovKernel p q x 1) (stationaryDist p q 1) +
        Real.binEntropy (markovKernel p q x 1) =
      -(markovKernel p q x 1 * Real.log (stationaryDist p q 1) +
        (1 - markovKernel p q x 1) * Real.log (1 - stationaryDist p q 1)) :=
    fun _ ↦ (bernoulliCrossEntropy_eq_binaryKLDiv_add_binEntropy hpi₀ hpi₁).symm
  have hstat := stationaryDist_vecMul_markovKernel hpq
  have hstat0 : stationaryDist p q 0 * (1 - p) + stationaryDist p q 1 * q =
      1 - stationaryDist p q 1 := by
    have h0 := congr_fun hstat 0
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      ← stationaryDist_one_sub_one hpq] using h0
  have hstat1 : stationaryDist p q 0 * p + stationaryDist p q 1 * (1 - q) =
      stationaryDist p q 1 := by
    have h1 := congr_fun hstat 1
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h1
  have hkl0 := hkl 0
  have hkl1 := hkl 1
  simp only [Fin.isValue, markovKernel_zero_one, markovKernel_one_one] at hkl0 hkl1
  have hm0 := congr_arg (stationaryDist p q 0 * ·) hkl0
  have hm1 := congr_arg (stationaryDist p q 1 * ·) hkl1
  have hs0 := congr_arg (· * Real.log (1 - stationaryDist p q 1)) hstat0
  have hs1 := congr_arg (· * Real.log (stationaryDist p q 1)) hstat1
  rw [mutualInformation_def, stationaryEntropy_eq_binEntropy hpq,
    entropyRate_eq_sum_stationaryDist, Fin.sum_univ_two, Fin.sum_univ_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  simp only [Fin.isValue, markovKernel_zero_one, markovKernel_one_one]
  linarith

/-- Nonnegativity of mutual information: $I(x_n; x_{n+1}) \ge 0$ for all $p, q \in (0, 1)$. -/
theorem mutualInformation_nonneg {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 ≤ mutualInformation p q := by
  rw [mutualInformation_eq_expected_kl hp₀ hq₀]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  refine mul_nonneg (le_of_lt (stationaryDist_pos hp₀ hq₀ x)) ?_
  exact binaryKLDiv_nonneg
    ⟨le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ x 1),
      le_of_lt (markovKernel_lt_one hp₀ hp₁ hq₀ hq₁ x 1)⟩
    ⟨stationaryDist_pos hp₀ hq₀ 1, stationaryDist_lt_one hp₀ hq₀ 1⟩

/-- The mutual information $I(x_n; x_{n+1})$ vanishes if and only if $p + q = 1$. -/
theorem mutualInformation_eq_zero_iff {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    mutualInformation p q = 0 ↔ p + q = 1 := by
  have hpq : p + q ≠ 0 := ne_of_gt (add_pos hp₀ hq₀)
  have hpi₀ : 0 < stationaryDist p q 1 := stationaryDist_pos hp₀ hq₀ 1
  have hpi₁ : stationaryDist p q 1 < 1 := stationaryDist_lt_one hp₀ hq₀ 1
  rw [mutualInformation_eq_expected_kl hp₀ hq₀, Fin.sum_univ_two]
  have h0_nonneg : 0 ≤ stationaryDist p q 0 *
      binaryKLDiv (markovKernel p q 0 1) (stationaryDist p q 1) :=
    mul_nonneg (le_of_lt (stationaryDist_pos hp₀ hq₀ 0))
      (binaryKLDiv_nonneg
        ⟨le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ 0 1),
          le_of_lt (markovKernel_lt_one hp₀ hp₁ hq₀ hq₁ 0 1)⟩ ⟨hpi₀, hpi₁⟩)
  have h1_nonneg : 0 ≤ stationaryDist p q 1 *
      binaryKLDiv (markovKernel p q 1 1) (stationaryDist p q 1) :=
    mul_nonneg (le_of_lt (stationaryDist_pos hp₀ hq₀ 1))
      (binaryKLDiv_nonneg
        ⟨le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ 1 1),
          le_of_lt (markovKernel_lt_one hp₀ hp₁ hq₀ hq₁ 1 1)⟩ ⟨hpi₀, hpi₁⟩)
  constructor
  · intro hsum
    have hterm0 : stationaryDist p q 0 *
        binaryKLDiv (markovKernel p q 0 1) (stationaryDist p q 1) = 0 := by linarith
    have hkl0 : binaryKLDiv (markovKernel p q 0 1) (stationaryDist p q 1) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (stationaryDist_pos hp₀ hq₀ 0))
    have heq : markovKernel p q 0 1 = stationaryDist p q 1 :=
      (binaryKLDiv_eq_zero_iff
        ⟨le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ 0 1),
          le_of_lt (markovKernel_lt_one hp₀ hp₁ hq₀ hq₁ 0 1)⟩ ⟨hpi₀, hpi₁⟩).mp hkl0
    simp only [markovKernel_zero_one, stationaryDist_one] at heq
    have hmul : p * (p + q) = p := (eq_div_iff hpq).mp heq
    exact mul_left_cancel₀ (ne_of_gt hp₀) (hmul.trans (mul_one p).symm)
  · intro hpq1
    have h0eq : markovKernel p q 0 1 = stationaryDist p q 1 := by simp [hpq1]
    have h1eq : markovKernel p q 1 1 = stationaryDist p q 1 := by
      simp only [markovKernel_one_one, stationaryDist_one, hpq1, div_one]; linarith
    simp [h0eq, h1eq]

/-- When $p + q \ne 1$, $H(x_{n+1} \mid x_n) < H(\boldsymbol{\pi})$. -/
theorem entropyRate_lt_stationaryEntropy_of_ne_one {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : p + q ≠ 1) :
    entropyRate p q < stationaryEntropy p q := by
  have hge : 0 ≤ mutualInformation p q := mutualInformation_nonneg hp₀ hp₁ hq₀ hq₁
  have hne : mutualInformation p q ≠ 0 :=
    mt (mutualInformation_eq_zero_iff hp₀ hp₁ hq₀ hq₁).mp hpq
  have hpos : 0 < mutualInformation p q := lt_of_le_of_ne hge (Ne.symm hne)
  rw [mutualInformation_def] at hpos
  linarith

/-- When $p + q > 1$, the unigram loss $H(\boldsymbol{\pi})$ strictly exceeds $H(x_{n+1} \mid x_n)$.
-/
theorem entropyRate_lt_stationaryEntropy_of_one_lt {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q) :
    entropyRate p q < stationaryEntropy p q :=
  entropyRate_lt_stationaryEntropy_of_ne_one hp₀ hp₁ hq₀ hq₁ (ne_of_gt hpq)

/-! ### 4. Stationary Joint Trajectory Distribution `seqProb` -/

/-- Stationary joint probability
$\mathbb{P}(x_0, \dots, x_m) = \pi_{x_0} \prod_{t=0}^{m-1} P_{x_t, x_{t+1}}$
of a finite trajectory `x : Fin (m + 1) → Fin 2` under
$(\boldsymbol{\pi}(p, q), \mathbf{P}(p, q))$. -/
noncomputable def seqProb (p q : ℝ) {m : ℕ} (x : Fin (m + 1) → Fin 2) : ℝ :=
  stationaryDist p q (x 0) * ∏ t : Fin m, markovKernel p q (x t.castSucc) (x t.succ)

/-- Unfolding lemma for `seqProb`. -/
theorem seqProb_def (p q : ℝ) {m : ℕ} (x : Fin (m + 1) → Fin 2) :
    seqProb p q x =
      stationaryDist p q (x 0) * ∏ t : Fin m, markovKernel p q (x t.castSucc) (x t.succ) := by
  rfl

/-- Prefix restriction $(x_0, \dots, x_{m-1})$ of a sequence $(x_0, \dots, x_m)$. -/
def initSeq {m : ℕ} (x : Fin (m + 1) → Fin 2) : Fin m → Fin 2 :=
  fun i ↦ x i.castSucc

/-- Tail restriction $(x_1, \dots, x_m)$ of a sequence $(x_0, \dots, x_m)$. -/
def tailSeq {m : ℕ} (x : Fin (m + 1) → Fin 2) : Fin m → Fin 2 :=
  fun i ↦ x i.succ

/-- Evaluation of `initSeq`. -/
@[simp]
theorem initSeq_apply {m : ℕ} (x : Fin (m + 1) → Fin 2) (i : Fin m) :
    initSeq x i = x i.castSucc := by
  rfl

/-- Evaluation of `tailSeq`. -/
@[simp]
theorem tailSeq_apply {m : ℕ} (x : Fin (m + 1) → Fin 2) (i : Fin m) :
    tailSeq x i = x i.succ := by
  rfl

/-- For a single-token trajectory `x : Fin 1 → Fin 2`, `seqProb` is $\pi_{x_0}$. -/
theorem seqProb_zero (p q : ℝ) (x : Fin 1 → Fin 2) :
    seqProb p q x = stationaryDist p q (x 0) := by
  simp [seqProb]

/-- Recursive factorization of `seqProb` at the final transition step $m \to m + 1$. -/
theorem seqProb_succ (p q : ℝ) {m : ℕ} (x : Fin (m + 2) → Fin 2) :
    seqProb p q x =
      seqProb p q (initSeq x) *
        markovKernel p q (x (Fin.castSucc (Fin.last m))) (x (Fin.last (m + 1))) := by
  rw [seqProb_def, seqProb_def, Fin.prod_univ_castSucc]
  simp only [initSeq_apply, Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
  ring

/-- Every trajectory has strictly positive probability when $p, q \in (0, 1)$. -/
theorem seqProb_pos {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {m : ℕ} (x : Fin (m + 1) → Fin 2) :
    0 < seqProb p q x := by
  rw [seqProb_def]
  exact mul_pos (stationaryDist_pos hp₀ hq₀ (x 0))
    (Finset.prod_pos fun t _ ↦ markovKernel_pos hp₀ hp₁ hq₀ hq₁ (x t.castSucc) (x t.succ))

/-- Bridge connecting `seqProb` with the canonical `ProbabilityTheory.markovChainPrefixLaw`. -/
theorem seqProb_eq_markovChainPrefixLaw {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {m : ℕ} (x : Fin (m + 1) → Fin 2) :
    ENNReal.ofReal (seqProb p q x) =
      markovChainPrefixLaw (stationaryMeasure hp₀ hq₀)
        (markovTransitionKernel hp₀ hp₁ hq₀ hq₁) m {x} := by
  rw [markovChainPrefixLaw_apply_singleton, stationaryMeasure_apply_singleton]
  simp_rw [markovTransitionKernel_apply_singleton]
  rw [seqProb_def, ENNReal.ofReal_mul (le_of_lt (stationaryDist_pos hp₀ hq₀ (x 0))),
    ENNReal.ofReal_prod_of_nonneg (fun t _ ↦
      le_of_lt (markovKernel_pos hp₀ hp₁ hq₀ hq₁ (x t.castSucc) (x t.succ)))]

private def snocSeqEquiv (m : ℕ) :
    ((Fin (m + 1) → Fin 2) × Fin 2) ≃ (Fin (m + 2) → Fin 2) where
  toFun ys := Fin.snoc ys.1 ys.2
  invFun x := (initSeq x, x (Fin.last (m + 1)))
  left_inv := by
    rintro ⟨y, s⟩
    ext i
    · simp [initSeq, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv := by
    intro x
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      simp [initSeq, Fin.snoc_castSucc]

/-- Marginalization of the last step $x_{m+1}$ of a stationary Markov trajectory. -/
theorem sum_seqProb_last (p q : ℝ) {m : ℕ}
    (g : (Fin (m + 1) → Fin 2) → ℝ) (f : Fin 2 → ℝ) :
    ∑ x : Fin (m + 2) → Fin 2,
        seqProb p q x * (g (initSeq x) * f (x (Fin.last (m + 1)))) =
      ∑ y : Fin (m + 1) → Fin 2,
        seqProb p q y *
          (g y * ∑ s : Fin 2, markovKernel p q (y (Fin.last m)) s * f s) := by
  rw [← (snocSeqEquiv m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hstep : ∀ s : Fin 2,
      seqProb p q (snocSeqEquiv m (y, s)) *
        (g (initSeq (snocSeqEquiv m (y, s))) *
          f (snocSeqEquiv m (y, s) (Fin.last (m + 1)))) =
      seqProb p q y * (g y * (markovKernel p q (y (Fin.last m)) s * f s)) := by
    intro s
    have hinit : initSeq (Fin.snoc y s) = y := by
      ext i; simp [initSeq, Fin.snoc_castSucc]
    dsimp [snocSeqEquiv]
    rw [seqProb_succ, hinit, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  simp_rw [hstep, ← Finset.mul_sum]

/-- Summing a function of `initSeq x` against `seqProb` marginalizes out $x_{m+1}$. -/
theorem sum_seqProb_initSeq (p q : ℝ) {m : ℕ}
    (g : (Fin (m + 1) → Fin 2) → ℝ) :
    ∑ x : Fin (m + 2) → Fin 2, seqProb p q x * g (initSeq x) =
      ∑ y : Fin (m + 1) → Fin 2, seqProb p q y * g y := by
  have h := sum_seqProb_last p q g (fun _ ↦ (1 : ℝ))
  simp only [mul_one, markovKernel_row_sum] at h
  exact h

/-- Tower property: for any prefix function $G$ depending only on coordinates $i \le n$,
$\mathbb{E}[G(x_1^N) f(x_{n+1})] = \mathbb{E}[G(x_1^N) \sum_s P_{x_n, s} f(s)]$. -/
theorem expect_prefix_mul_next (p q : ℝ) {N : ℕ} (n : Fin N)
    (G : (Fin N → Fin 2) → ℝ)
    (hG : ∀ x y : Fin N → Fin 2, (∀ i ≤ n, x i = y i) → G x = G y)
    (f : Fin 2 → ℝ) :
    ∑ x : Fin (N + 1) → Fin 2, seqProb p q x * (G (initSeq x) * f (x n.succ)) =
      ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          (G (initSeq x) * ∑ s : Fin 2, markovKernel p q (x n.castSucc) s * f s) := by
  induction N with
  | zero => exact Fin.elim0 n
  | succ m ih =>
    revert G hG
    refine Fin.lastCases ?_ ?_ n
    · intro G _hG
      have hlhs := sum_seqProb_last p q G f
      have hrhs := sum_seqProb_initSeq p q
        (fun y : Fin (m + 1) → Fin 2 ↦
          G y * ∑ s : Fin 2, markovKernel p q (y (Fin.last m)) s * f s)
      simp_rw [initSeq_apply] at hrhs
      rw [Fin.succ_last]
      exact hlhs.trans hrhs.symm
    · intro k G hG
      have hlhs :
          ∑ x : Fin (m + 2) → Fin 2,
              seqProb p q x * (G (initSeq x) * f (x k.castSucc.succ)) =
            ∑ y : Fin (m + 1) → Fin 2,
              seqProb p q y * (G y * f (y k.succ)) := by
        have h := sum_seqProb_initSeq p q
          (fun y : Fin (m + 1) → Fin 2 ↦ G y * f (y k.succ))
        simp_rw [initSeq_apply] at h
        rw [Fin.succ_castSucc]
        exact h
      have hrhs :
          ∑ x : Fin (m + 2) → Fin 2,
              seqProb p q x *
                (G (initSeq x) *
                  ∑ s : Fin 2, markovKernel p q (x k.castSucc.castSucc) s * f s) =
            ∑ y : Fin (m + 1) → Fin 2,
              seqProb p q y *
                (G y * ∑ s : Fin 2, markovKernel p q (y k.castSucc) s * f s) := by
        have h := sum_seqProb_initSeq p q
          (fun y : Fin (m + 1) → Fin 2 ↦
            G y * ∑ s : Fin 2, markovKernel p q (y k.castSucc) s * f s)
        simp_rw [initSeq_apply] at h
        exact h
      rw [hlhs, hrhs]
      let G' : (Fin m → Fin 2) → ℝ := fun z ↦ G (Fin.snoc z 0)
      have hG_eq : ∀ y : Fin (m + 1) → Fin 2, G y = G' (initSeq y) := by
        intro y
        apply hG
        intro i
        refine Fin.lastCases ?_ ?_ i
        · intro hi; exfalso; exact not_lt_of_ge hi (Fin.castSucc_lt_last k)
        · intro j _; simp [initSeq, Fin.snoc_castSucc]
      have hG' : ∀ z₁ z₂ : Fin m → Fin 2, (∀ j ≤ k, z₁ j = z₂ j) → G' z₁ = G' z₂ := by
        intro z₁ z₂ hz
        apply hG
        intro i
        refine Fin.lastCases ?_ ?_ i
        · intro hi; exfalso; exact not_lt_of_ge hi (Fin.castSucc_lt_last k)
        · intro j hj
          simp only [Fin.snoc_castSucc]
          exact hz j (Fin.castSucc_le_castSucc_iff.mp hj)
      have hstep := ih k G' hG'
      simp_rw [hG_eq]
      exact hstep

private def finOneFunEquiv : Fin 2 ≃ (Fin 1 → Fin 2) where
  toFun s _ := s
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; rw [Fin.eq_zero i]

/-- Stationarity of single-time marginals: for every time index $t \in \{0, \dots, m\}$, the
marginal distribution of $x_t$ under `seqProb` is $\boldsymbol{\pi}(p, q)$. -/
theorem expect_single_time {p q : ℝ} (hpq : p + q ≠ 0) {m : ℕ}
    (t : Fin (m + 1)) (f : Fin 2 → ℝ) :
    ∑ x : Fin (m + 1) → Fin 2, seqProb p q x * f (x t) =
      ∑ s : Fin 2, stationaryDist p q s * f s := by
  induction m generalizing f with
  | zero =>
    rw [Fin.eq_zero t, ← finOneFunEquiv.sum_comp]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [finOneFunEquiv, seqProb_zero]
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ t
    · have hlast := sum_seqProb_last p q (fun _ : Fin (m + 1) → Fin 2 ↦ (1 : ℝ)) f
      simp only [one_mul] at hlast
      rw [hlast, ih (Fin.last m) (fun r ↦ ∑ s : Fin 2, markovKernel p q r s * f s)]
      have hstat := stationaryDist_vecMul_markovKernel hpq
      have hstat0 : stationaryDist p q 0 * (1 - p) + stationaryDist p q 1 * q =
          stationaryDist p q 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun hstat 0
      have hstat1 : stationaryDist p q 0 * p + stationaryDist p q 1 * (1 - q) =
          stationaryDist p q 1 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun hstat 1
      simp only [Fin.sum_univ_two, Fin.isValue, markovKernel_zero_zero,
        markovKernel_zero_one, markovKernel_one_zero, markovKernel_one_one]
      have hm0 := congr_arg (· * f 0) hstat0
      have hm1 := congr_arg (· * f 1) hstat1
      linarith
    · intro k
      have hinit := sum_seqProb_initSeq p q (fun y : Fin (m + 1) → Fin 2 ↦ f (y k))
      simp_rw [initSeq_apply] at hinit
      exact hinit.trans (ih k f)

/-- `seqProb` sums to $1$ on `Fin (m + 1) → Fin 2`. -/
theorem sum_seqProb_eq_one {p q : ℝ} (hpq : p + q ≠ 0) {m : ℕ} :
    ∑ x : Fin (m + 1) → Fin 2, seqProb p q x = 1 := by
  have h := expect_single_time hpq (0 : Fin (m + 1)) (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  exact h.trans (stationaryDist_sum hpq)

/-- Expectation of token $x_t$ at any time $t$ equals $\pi_1$. -/
theorem expect_bitVal_eq_stationaryDist_one {p q : ℝ} (hpq : p + q ≠ 0) {m : ℕ}
    (t : Fin (m + 1)) :
    ∑ x : Fin (m + 1) → Fin 2, seqProb p q x * bitVal (x t) =
      stationaryDist p q 1 := by
  rw [expect_single_time hpq t bitVal, Fin.sum_univ_two]
  simp

/-- Centered next-token expectation identity $\mathbb{E}[x_{n+1} - \pi_1] = 0$. -/
theorem expect_next_sub_stationary_eq_zero {p q : ℝ} (hpq : p + q ≠ 0) {N : ℕ}
    (n : Fin N) :
    ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (bitVal (x n.succ) - stationaryDist p q 1) = 0 := by
  rw [expect_single_time hpq n.succ (fun s ↦ bitVal s - stationaryDist p q 1), Fin.sum_univ_two]
  simp only [Fin.isValue, bitVal_zero, bitVal_one, stationaryDist_one_sub_one hpq]
  ring

/-- Second-order correlation identity $\mathbb{E}[(x_{n+1} - \pi_1) x_n] = -\pi_0 \pi_1 (p + q - 1)$
used in the Hessian calculation at the unigram critical point. -/
theorem expect_next_sub_stationary_mul_curr {p q : ℝ} (hpq : p + q ≠ 0) {N : ℕ}
    (n : Fin N) :
    ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * ((bitVal (x n.succ) - stationaryDist p q 1) * bitVal (x n.castSucc)) =
      -stationaryDist p q 0 * stationaryDist p q 1 * (p + q - 1) := by
  have hcomm :
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * ((bitVal (x n.succ) - stationaryDist p q 1) * bitVal (x n.castSucc))) =
      ∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x * (bitVal (initSeq x n) * (bitVal (x n.succ) - stationaryDist p q 1)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [initSeq_apply]; ring
  rw [hcomm, expect_prefix_mul_next p q n
    (fun y : Fin N → Fin 2 ↦ bitVal (y n))
    (fun _ _ h ↦ by rw [h n le_rfl])
    (fun s : Fin 2 ↦ bitVal s - stationaryDist p q 1)]
  have hsingle := expect_single_time hpq n.castSucc
    (fun r : Fin 2 ↦
      bitVal r * ∑ s : Fin 2, markovKernel p q r s * (bitVal s - stationaryDist p q 1))
  have hmatch :
      (∑ x : Fin (N + 1) → Fin 2,
        seqProb p q x *
          (bitVal (initSeq x n) *
            ∑ s : Fin 2, markovKernel p q (x n.castSucc) s *
              (bitVal s - stationaryDist p q 1))) =
      ∑ s : Fin 2,
        stationaryDist p q s *
          (bitVal s * ∑ s' : Fin 2, markovKernel p q s s' *
            (bitVal s' - stationaryDist p q 1)) := by
    simpa [initSeq_apply] using hsingle
  rw [hmatch]
  simp only [Fin.sum_univ_two, Fin.isValue, bitVal_zero, bitVal_one,
    markovKernel_one_zero, markovKernel_one_one, stationaryDist_zero, stationaryDist_one]
  field_simp [hpq]
  ring

/-! ### 5. Multi-State Symmetric Markov Chain -/

/-- Symmetric $S$-state Markov transition matrix on `Fin S`:
$P_{i, i} = 1 - p$ and $P_{i, j} = p / (S - 1)$ for $i \ne j$. -/
noncomputable def multiStateKernel (S : ℕ) (p : ℝ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - p else p / ((S : ℝ) - 1)

/-- Uniform stationary distribution $\pi_i = 1 / S$ on `Fin S`. -/
noncomputable def multiStateStationaryDist (S : ℕ) : Fin S → ℝ :=
  fun _ ↦ 1 / (S : ℝ)

/-- Every row of the symmetric $S$-state Markov kernel sums to $1$ when $S \ge 2$. -/
theorem multiStateKernel_row_sum {S : ℕ} (hS : 2 ≤ S) (p : ℝ) (i : Fin S) :
    ∑ j : Fin S, multiStateKernel S p i j = 1 := by
  have hS_cast : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS1 : (S : ℝ) - 1 ≠ 0 := by linarith
  have hcard : ((Finset.univ.erase i).card : ℝ) = (S : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ S), Nat.cast_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : multiStateKernel S p i i = 1 - p := by simp [multiStateKernel]
  have hoff : ∑ j ∈ Finset.univ.erase i, multiStateKernel S p i j = p := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, multiStateKernel S p i j =
        ∑ _j ∈ Finset.univ.erase i, (p / ((S : ℝ) - 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [multiStateKernel, (Finset.ne_of_mem_erase hj).symm]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ hS1]
  linarith

/-- All entries of the symmetric $S$-state Markov kernel are strictly positive for
$S \ge 2$ and $p \in (0, 1)$. -/
theorem multiStateKernel_pos {S : ℕ} (hS : 2 ≤ S) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (i j : Fin S) :
    0 < multiStateKernel S p i j := by
  dsimp [multiStateKernel]
  split_ifs
  · linarith
  · refine div_pos hp₀ ?_
    have : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith

/-- The uniform distribution $\pi_i = 1 / S$ is stationary for `multiStateKernel S p`
when $S \ge 2$. -/
theorem multiStateStationaryDist_vecMul_kernel {S : ℕ} (hS : 2 ≤ S) (p : ℝ) :
    Matrix.vecMul (multiStateStationaryDist S) (multiStateKernel S p) =
      multiStateStationaryDist S := by
  ext j
  have hsymm : ∀ i : Fin S, multiStateKernel S p i j = multiStateKernel S p j i := fun i ↦ by
    dsimp [multiStateKernel]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [Matrix.vecMul, dotProduct, multiStateStationaryDist, hsymm, ← Finset.mul_sum]
  rw [multiStateKernel_row_sum hS p j, mul_one]

/-- When $S = 2$, `multiStateKernel 2 p` coincides with `markovKernel p p`. -/
theorem multiStateKernel_two_eq_markovKernel (p : ℝ) :
    multiStateKernel 2 p = markovKernel p p := by
  ext i j
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
    norm_num [multiStateKernel, markovKernel]

end Papers.arxiv_2402_04161
