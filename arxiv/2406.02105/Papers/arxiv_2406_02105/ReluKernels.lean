module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v1),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02105.LimitingKernels
public import Papers.arxiv_2406_02105.GenericExpectations
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# 1D ReLU Kernels, Two-Class Moments, and Gaussian Sign-Violation Tail Bounds

Formalizes the 1D zero-bias $\mathrm{ReLU}$ kernel evaluations, sign-separated proportionality
between NTK and NNGP kernels, two-class kernel moments, and Gaussian sign-violation tail bounds
for Section 5.3 (`subsec:1d_2c_gmm`) and Appendix D.1–D.2 (`app:thm:exp_nc_nngp_1d_relu`,
`app:relative_nc1_ntk_relu`) of Vignesh Kothapalli and Tom Tirer, *"Can Kernel Methods Explain How
the Data Affects Neural Collapse?"* (`arXiv:2406.02105v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_02105.embedFinOne`, `Papers.arxiv_2406_02105.relu1DKernel`,
  `Papers.arxiv_2406_02105.ntkRelu1DKernel`: 1D embedded inputs and zero-bias ($\sigma_b = 0$)
  limiting $\mathrm{ReLU}$ NNGP and NTK kernels, with same-sign (`*_of_mul_pos`) and opposite-sign
  (`*_of_mul_neg`) closed forms.
* `Papers.arxiv_2406_02105.IsSignSeparated1D`,
  `Papers.arxiv_2406_02105.ntkRelu1DKernel_eq_mul_relu1DKernel_of_signSeparated`,
  `Papers.arxiv_2406_02105.kernelNc1_ntkRelu1D_eq_relu1D`,
  `Papers.arxiv_2406_02105.integral_kernelNc1_ntkRelu1D_eq_relu1D`: sign separation and
  unconditional pointwise/expected equality of $\mathcal{N}\mathcal{C}_1$ between $\mathrm{ReLU}$
  NTK and NNGP kernels.
* `Papers.arxiv_2406_02105.reluSignSeparatedKernel`,
  `Papers.arxiv_2406_02105.hasTwoClassKernelMoments_reluSignSeparated_gaussian`,
  `Papers.arxiv_2406_02105.hasTwoClassKernelMoments_relu1D_of_signSeparated`,
  `Papers.arxiv_2406_02105.hasTwoClassKernelMoments_ntkRelu1D_of_signSeparated`: two-class
  kernel moment structure ($V_1(c) = \frac{\sigma_w^2}{2}(\sigma_c^2 + \mu_c^2)$,
  $V_2(c) = \frac{\sigma_w^2}{2}\mu_c^2$, $V_3 = 0$).
* `Papers.arxiv_2406_02105.gaussianReal_nonneg_tail_le_erfc`,
  `Papers.arxiv_2406_02105.tendsto_gaussianReal_sign_flip_zero`,
  `Papers.arxiv_2406_02105.measureReal_not_isSignSeparated1D_gaussian_le`,
  `Papers.arxiv_2406_02105.not_ae_isSignSeparated1D_gaussian`: Gaussian sign-violation tail
  bounds via `TauCeti.Real.erfc`, decay as $\sigma_c / |\mu_c| \to 0$, and refutation of
  almost-sure sign separation under non-degenerate untruncated product Gaussians.

## Source correspondence

* Section 5.3 (`subsec:1d_2c_gmm`): `IsSignSeparated1D`, `not_ae_isSignSeparated1D_gaussian`.
* Appendix D.1–D.2 (`app:thm:exp_nc_nngp_1d_relu`, `app:relative_nc1_ntk_relu`): `embedFinOne`,
  `relu1DKernel`, `ntkRelu1DKernel`, `reluSignSeparatedKernel`,
  `hasTwoClassKernelMoments_reluSignSeparated_gaussian`, `kernelNc1_ntkRelu1D_eq_relu1D`,
  `integral_kernelNc1_ntkRelu1D_eq_relu1D`, `gaussianReal_nonneg_tail_le_erfc`,
  `measureReal_not_isSignSeparated1D_gaussian_le`.

## Formalization Notes

* Section 5.3 (`subsec:1d_2c_gmm`, Assumption 1): non-degenerate untruncated Gaussian laws
  $\mathcal{N}(\mu_c, \sigma_c^2)$ ($\sigma_c \ne 0$) assign strictly positive mass to both
  half-lines, so exact product Gaussians fail almost-sure sign separation
  (`not_ae_isSignSeparated1D_gaussian`), while the sign-violation probability decays rapidly
  as $\sigma_c / |\mu_c| \to 0$ (`measureReal_not_isSignSeparated1D_gaussian_le`,
  `tendsto_gaussianReal_sign_flip_zero`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace Papers.arxiv_2406_02105

/-! ### Section 1: 1D Embedded Inputs and Pointwise Sign-Separated Kernel Identities -/

/-- Embed $x \in \mathbb{R}$ as a $1$-dimensional vector in `EuclideanSpace ℝ (Fin 1)`. -/
def embedFinOne (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]

@[simp] theorem embedFinOne_apply (x : ℝ) : embedFinOne x 0 = x := rfl

theorem nngpPreKernel_fin_one_embed (σ_w σ_b x x' : ℝ) :
    nngpPreKernel σ_w σ_b (embedFinOne x) (embedFinOne x') = σ_b ^ 2 + σ_w ^ 2 * (x * x') := by
  simp [nngpPreKernel_fin_one]

/-- Zero-bias ($\sigma_b = 0$) $1$-dimensional limiting $\mathrm{ReLU}$ NNGP kernel. -/
def relu1DKernel (σ_w : ℝ) (x x' : ℝ) : ℝ :=
  nngpPostKernelRelu σ_w 0 (embedFinOne x) (embedFinOne x')

theorem relu1DKernel_def (σ_w x x' : ℝ) :
    relu1DKernel σ_w x x' = nngpPostKernelRelu σ_w 0 (embedFinOne x) (embedFinOne x') := rfl

theorem relu1DKernel_comm (σ_w x x' : ℝ) : relu1DKernel σ_w x x' = relu1DKernel σ_w x' x :=
  nngpPostKernelRelu_comm σ_w 0 (embedFinOne x) (embedFinOne x')

theorem relu1DKernel_nonneg (σ_w x x' : ℝ) : 0 ≤ relu1DKernel σ_w x x' :=
  nngpPostKernelRelu_nonneg σ_w 0 (embedFinOne x) (embedFinOne x')

/-- Zero-bias ($\sigma_b = 0$) $1$-dimensional limiting $\mathrm{ReLU}$ NTK kernel. -/
def ntkRelu1DKernel (σ_w : ℝ) (x x' : ℝ) : ℝ :=
  ntkKernelRelu σ_w 0 (embedFinOne x) (embedFinOne x')

theorem ntkRelu1DKernel_def (σ_w x x' : ℝ) :
    ntkRelu1DKernel σ_w x x' = ntkKernelRelu σ_w 0 (embedFinOne x) (embedFinOne x') := rfl

theorem ntkRelu1DKernel_comm (σ_w x x' : ℝ) :
    ntkRelu1DKernel σ_w x x' = ntkRelu1DKernel σ_w x' x :=
  ntkKernelRelu_comm σ_w 0 (embedFinOne x) (embedFinOne x')

private lemma nngpPreKernel_fin_one_diag_mul (σ_w x x' : ℝ) :
    nngpPreKernel σ_w 0 (embedFinOne x) (embedFinOne x) *
      nngpPreKernel σ_w 0 (embedFinOne x') (embedFinOne x') = (σ_w ^ 2 * (x * x')) ^ 2 := by
  simp only [nngpPreKernel_fin_one_embed]; ring

/-- For $\sigma_w \neq 0$, $\sigma_b = 0$, and $x x' > 0$, $\theta(x, x') = 0$. -/
theorem nngpAngle_fin_one_of_mul_pos {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : 0 < x * x') :
    nngpAngle σ_w 0 (embedFinOne x) (embedFinOne x') = 0 := by
  have hc : 0 < σ_w ^ 2 * (x * x') := mul_pos (sq_pos_of_ne_zero hσ) hxx
  rw [nngpAngle_eq_arccos, nngpPreKernel_fin_one_diag_mul, Real.sqrt_sq hc.le,
    nngpPreKernel_fin_one_embed, zero_pow two_ne_zero, zero_add, div_self hc.ne', Real.arccos_one]

/-- For $\sigma_w \neq 0$, $\sigma_b = 0$, and $x x' > 0$,
$Q_{GP-ReLU}^{(1)}(x, x') = \frac{\sigma_w^2}{2} x x'$. -/
theorem relu1DKernel_of_mul_pos {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : 0 < x * x') :
    relu1DKernel σ_w x x' = (σ_w ^ 2 / 2) * (x * x') := by
  have hc : 0 < σ_w ^ 2 * (x * x') := mul_pos (sq_pos_of_ne_zero hσ) hxx
  rw [relu1DKernel_def, nngpPostKernelRelu_eq_angle, nngpAngle_fin_one_of_mul_pos hσ hxx,
    nngpPreKernel_fin_one_diag_mul, Real.sqrt_sq hc.le, Real.sin_zero, Real.cos_zero]
  field_simp [Real.pi_ne_zero]; ring

/-- For $\sigma_w \neq 0$, $\sigma_b = 0$, and $x x' > 0$, the derivative kernel equals $1 / 2$. -/
theorem nngpDerivKernelRelu_fin_one_of_mul_pos {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : 0 < x * x') :
    nngpDerivKernelRelu σ_w 0 (embedFinOne x) (embedFinOne x') = 1 / 2 := by
  rw [nngpDerivKernelRelu_eq_angle, nngpAngle_fin_one_of_mul_pos hσ hxx, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- For $\sigma_w \neq 0$, $\sigma_b = 0$, and $x x' > 0$,
$\Theta_{NTK-ReLU}^{(2)}(x, x') = \bigl(\frac{\sigma_w^4}{2} + \frac{\sigma_w^2}{2}\bigr) x x'$. -/
theorem ntkRelu1DKernel_of_mul_pos {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : 0 < x * x') :
    ntkRelu1DKernel σ_w x x' = (σ_w ^ 4 / 2 + σ_w ^ 2 / 2) * (x * x') := by
  rw [ntkRelu1DKernel_def, ntkKernelRelu_def, nngpLayerTwoKernel_def, ← relu1DKernel_def,
    relu1DKernel_of_mul_pos hσ hxx, nngpPreKernel_fin_one_embed,
    nngpDerivKernelRelu_fin_one_of_mul_pos hσ hxx]; ring

theorem ntkRelu1DKernel_eq_mul_of_mul_pos {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : 0 < x * x') :
    ntkRelu1DKernel σ_w x x' = (1 + σ_w ^ 2) * relu1DKernel σ_w x x' := by
  rw [ntkRelu1DKernel_of_mul_pos hσ hxx, relu1DKernel_of_mul_pos hσ hxx]; ring

/-- For $\sigma_w \neq 0$, $\sigma_b = 0$, and $x x' < 0$, $\theta(x, x') = \pi$. -/
theorem nngpAngle_fin_one_of_mul_neg {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : x * x' < 0) :
    nngpAngle σ_w 0 (embedFinOne x) (embedFinOne x') = Real.pi := by
  have hc_neg : σ_w ^ 2 * (x * x') < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ) hxx
  have ht_pos : 0 < -(σ_w ^ 2 * (x * x')) := neg_pos.mpr hc_neg
  have hprod : (σ_w ^ 2 * (x * x')) ^ 2 = (-(σ_w ^ 2 * (x * x'))) ^ 2 := by ring
  rw [nngpAngle_eq_arccos, nngpPreKernel_fin_one_diag_mul, hprod, Real.sqrt_sq ht_pos.le,
    nngpPreKernel_fin_one_embed, zero_pow two_ne_zero, zero_add, div_neg, div_self hc_neg.ne,
    Real.arccos_neg_one]

/-- For $\sigma_w \neq 0$, $\sigma_b = 0$, and $x x' < 0$, $Q_{GP-ReLU}^{(1)}(x, x') = 0$. -/
theorem relu1DKernel_of_mul_neg {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : x * x' < 0) :
    relu1DKernel σ_w x x' = 0 := by
  rw [relu1DKernel_def, nngpPostKernelRelu_eq_angle, nngpAngle_fin_one_of_mul_neg hσ hxx,
    Real.sin_pi, sub_self, zero_mul, add_zero, mul_zero]

/-- For $\sigma_w \neq 0$, $\sigma_b = 0$, and $x x' < 0$, the derivative kernel vanishes. -/
theorem nngpDerivKernelRelu_fin_one_of_mul_neg {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : x * x' < 0) :
    nngpDerivKernelRelu σ_w 0 (embedFinOne x) (embedFinOne x') = 0 := by
  rw [nngpDerivKernelRelu_eq_angle, nngpAngle_fin_one_of_mul_neg hσ hxx, sub_self, mul_zero]

/-- For $\sigma_w \neq 0$, $\sigma_b = 0$, and $x x' < 0$, $\Theta_{NTK-ReLU}^{(2)}(x, x') = 0$. -/
theorem ntkRelu1DKernel_of_mul_neg {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : x * x' < 0) :
    ntkRelu1DKernel σ_w x x' = 0 := by
  rw [ntkRelu1DKernel_def, ntkKernelRelu_def, nngpLayerTwoKernel_def, ← relu1DKernel_def,
    relu1DKernel_of_mul_neg hσ hxx, nngpDerivKernelRelu_fin_one_of_mul_neg hσ hxx]; ring

theorem ntkRelu1DKernel_eq_mul_of_mul_neg {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hxx : x * x' < 0) :
    ntkRelu1DKernel σ_w x x' = (1 + σ_w ^ 2) * relu1DKernel σ_w x x' := by
  rw [ntkRelu1DKernel_of_mul_neg hσ hxx, relu1DKernel_of_mul_neg hσ hxx, mul_zero]

/-- Unconditional proportionality $\Theta_{NTK-ReLU}^{(2)}(x, x') = (1 + \sigma_w^2)
Q_{GP-ReLU}^{(1)}(x, x')$ at $\sigma_b = 0$ for all $x, x' \in \mathbb{R}$. -/
theorem ntkRelu1DKernel_eq_mul_relu1DKernel (σ_w x x' : ℝ) :
    ntkRelu1DKernel σ_w x x' = (1 + σ_w ^ 2) * relu1DKernel σ_w x x' := by
  by_cases hσ : σ_w = 0
  · subst hσ; rw [ntkRelu1DKernel_def, ntkKernelRelu_def, nngpLayerTwoKernel_def,
      relu1DKernel_def, nngpPostKernelRelu_eq_angle]; simp
  · by_cases hxx0 : x * x' = 0
    · have hprod : nngpPreKernel σ_w 0 (embedFinOne x) (embedFinOne x) *
          nngpPreKernel σ_w 0 (embedFinOne x') (embedFinOne x') = 0 := by
        rw [nngpPreKernel_fin_one_diag_mul]; calc _ = σ_w ^ 4 * ((x * x') * (x * x')) := by ring
          _ = 0 := by rw [hxx0]; ring
      rw [ntkRelu1DKernel_def, ntkKernelRelu_def, nngpLayerTwoKernel_def, relu1DKernel_def,
        nngpPostKernelRelu_eq_angle, hprod]; simp [hxx0]
    · rcases lt_trichotomy (x * x') 0 with hneg | heq | hpos
      · exact ntkRelu1DKernel_eq_mul_of_mul_neg hσ hneg
      · exact absurd heq hxx0
      · exact ntkRelu1DKernel_eq_mul_of_mul_pos hσ hpos

/-- Sign-separation predicate for a two-class $1$-dimensional dataset: class `0` is strictly
negative and class `1` is strictly positive. -/
def IsSignSeparated1D {n : Fin 2 → ℕ} (X : ((c : Fin 2) × Fin (n c)) → ℝ) : Prop :=
  (∀ i : Fin (n 0), X ⟨0, i⟩ < 0) ∧ (∀ j : Fin (n 1), 0 < X ⟨1, j⟩)

theorem isSignSeparated1D_def {n : Fin 2 → ℕ} (X : ((c : Fin 2) × Fin (n c)) → ℝ) :
    IsSignSeparated1D X ↔ (∀ i : Fin (n 0), X ⟨0, i⟩ < 0) ∧ (∀ j : Fin (n 1), 0 < X ⟨1, j⟩) :=
  Iff.rfl

theorem IsSignSeparated1D.mul_pos_of_fst_eq {n : Fin 2 → ℕ}
    {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X)
    {p q : (c : Fin 2) × Fin (n c)} (hpq : p.1 = q.1) : 0 < X p * X q := by
  rcases p with ⟨c, i⟩; rcases q with ⟨c', j⟩; dsimp only at hpq; subst hpq
  fin_cases c
  · exact mul_pos_of_neg_of_neg (hsep.1 i) (hsep.1 j)
  · exact mul_pos (hsep.2 i) (hsep.2 j)

theorem IsSignSeparated1D.mul_neg_of_fst_ne {n : Fin 2 → ℕ}
    {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X)
    {p q : (c : Fin 2) × Fin (n c)} (hpq : p.1 ≠ q.1) : X p * X q < 0 := by
  rcases p with ⟨c, i⟩; rcases q with ⟨c', j⟩; dsimp only at hpq
  fin_cases c <;> fin_cases c'
  · exact absurd rfl hpq
  · exact mul_neg_of_neg_of_pos (hsep.1 i) (hsep.2 j)
  · exact mul_neg_of_pos_of_neg (hsep.2 i) (hsep.1 j)
  · exact absurd rfl hpq

/-- On any sign-separated dataset with $\sigma_w \neq 0$, `ntkRelu1DKernel` equals
$(1 + \sigma_w^2)$ times `relu1DKernel`. -/
theorem ntkRelu1DKernel_eq_mul_relu1DKernel_of_signSeparated {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {n : Fin 2 → ℕ} {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X)
    (p q : (c : Fin 2) × Fin (n c)) :
    ntkRelu1DKernel σ_w (X p) (X q) = (1 + σ_w ^ 2) * relu1DKernel σ_w (X p) (X q) := by
  by_cases hpq : p.1 = q.1
  · exact ntkRelu1DKernel_eq_mul_of_mul_pos hσ (hsep.mul_pos_of_fst_eq hpq)
  · exact ntkRelu1DKernel_eq_mul_of_mul_neg hσ (hsep.mul_neg_of_fst_ne hpq)

private theorem kernelTraceWithin_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceWithin n Q X = (1 / (totalSamples n : ℝ)) * (∑ p, Q (X p) (X p)) -
      (1 / (totalSamples n : ℝ)) * ∑ c : Fin C, (1 / (n c : ℝ)) *
        ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩) := rfl

private theorem kernelTraceBetween_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelTraceBetween n Q X = (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
        ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
      (2 / ((C : ℝ) * (totalSamples n : ℝ))) *
        (∑ c : Fin C, (1 / (n c : ℝ)) * ∑ i : Fin (n c), ∑ p, Q (X ⟨c, i⟩) (X p)) +
      (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) := rfl

private theorem paperKernelTraceWithin_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    paperKernelTraceWithin n Q X = (1 / (totalSamples n : ℝ)) * (∑ p, Q (X p) (X p)) -
      (1 / (C : ℝ)) * ∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
        ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩) := rfl

private theorem paperKernelTraceBetween_eq {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    paperKernelTraceBetween n Q X = (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
        ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
      (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) := rfl

/-- Unconditional pointwise equality $\mathcal{N}\mathcal{C}_1(\mathbf{H}_{NTK}) =
\mathcal{N}\mathcal{C}_1(\mathbf{H}_{GP})$ for zero-bias 1D $\mathrm{ReLU}$ kernels on any
two-class dataset $X$ (without requiring sign separation or $\sigma_w \ne 0$), since
$\Theta_{NTK-ReLU}^{(2)} = (1 + \sigma_w^2) Q_{GP-ReLU}^{(1)}$ identically and $1 + \sigma_w^2 > 0$.
-/
theorem kernelNc1_ntkRelu1D_eq_relu1D (σ_w : ℝ) {n : Fin 2 → ℕ}
    (X : ((c : Fin 2) × Fin (n c)) → ℝ) :
    kernelNc1 n (ntkRelu1DKernel σ_w) X = kernelNc1 n (relu1DKernel σ_w) X := by
  have hQ : ∀ x y : ℝ, ntkRelu1DKernel σ_w x y = (1 + σ_w ^ 2) * relu1DKernel σ_w x y :=
    ntkRelu1DKernel_eq_mul_relu1DKernel σ_w
  have hw : kernelTraceWithin n (ntkRelu1DKernel σ_w) X =
      kernelTraceWithin n (fun x y => (1 + σ_w ^ 2) * relu1DKernel σ_w x y) X := by
    simp only [kernelTraceWithin_eq, hQ]
  have hb : kernelTraceBetween n (ntkRelu1DKernel σ_w) X =
      kernelTraceBetween n (fun x y => (1 + σ_w ^ 2) * relu1DKernel σ_w x y) X := by
    simp only [kernelTraceBetween_eq, hQ]
  rw [kernelNc1_def, hw, hb, ← kernelNc1_def]
  exact kernelNc1_smul n (relu1DKernel σ_w) X (by positivity)

/-- Unconditional equality of expected $\mathcal{N}\mathcal{C}_1$ between zero-bias 1D
$\mathrm{ReLU}$ NTK and NNGP kernels under any measure (including untruncated product Gaussian
measures). -/
theorem integral_kernelNc1_ntkRelu1D_eq_relu1D {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σ_w : ℝ) {n : Fin 2 → ℕ} (X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ) :
    (∫ ω, kernelNc1 n (ntkRelu1DKernel σ_w) (fun p => X p ω) ∂P) =
      ∫ ω, kernelNc1 n (relu1DKernel σ_w) (fun p => X p ω) ∂P := by
  congr 1; funext ω; exact kernelNc1_ntkRelu1D_eq_relu1D σ_w (fun p => X p ω)

/-- Exact pointwise equality of `paperKernelTraceWithin / paperKernelTraceBetween` between
`ntkRelu1DKernel` and `relu1DKernel` on any sign-separated dataset when $\sigma_w \neq 0$. -/
theorem paperKernelTrace_ratio_ntkRelu1D_eq_relu1D_of_signSeparated {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {n : Fin 2 → ℕ} {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X) :
    paperKernelTraceWithin n (ntkRelu1DKernel σ_w) X /
        paperKernelTraceBetween n (ntkRelu1DKernel σ_w) X =
      paperKernelTraceWithin n (relu1DKernel σ_w) X /
        paperKernelTraceBetween n (relu1DKernel σ_w) X := by
  have hQ := ntkRelu1DKernel_eq_mul_relu1DKernel_of_signSeparated hσ hsep
  have hw : paperKernelTraceWithin n (ntkRelu1DKernel σ_w) X =
      (1 + σ_w ^ 2) * paperKernelTraceWithin n (relu1DKernel σ_w) X := by
    simp only [paperKernelTraceWithin_eq, hQ, ← Finset.mul_sum, mul_left_comm _ (1 + σ_w ^ 2)]
    ring
  have hb : paperKernelTraceBetween n (ntkRelu1DKernel σ_w) X =
      (1 + σ_w ^ 2) * paperKernelTraceBetween n (relu1DKernel σ_w) X := by
    simp only [paperKernelTraceBetween_eq, hQ, ← Finset.mul_sum, mul_left_comm _ (1 + σ_w ^ 2)]
    ring
  rw [hw, hb]; exact mul_div_mul_left _ _ (by positivity)

/-! ### Section 2: Two-Class Kernel Moments and Gaussian Sign-Violation Tail Bounds -/

/-- Sign-separated piecewise kernel matching $Q_{GP-ReLU}^{(1)}$ at $\sigma_b = 0$:
$\frac{\sigma_w^2}{2} x x'$ when $c = c'$ and $0$ when $c \neq c'$. -/
def reluSignSeparatedKernel (σ_w : ℝ) (p q : (_ : Fin 2) × ℕ) (x x' : ℝ) : ℝ :=
  if p.1 = q.1 then (σ_w ^ 2 / 2) * (x * x') else 0

theorem reluSignSeparatedKernel_def (σ_w : ℝ) (p q : (_ : Fin 2) × ℕ) (x x' : ℝ) :
    reluSignSeparatedKernel σ_w p q x x' =
      if p.1 = q.1 then (σ_w ^ 2 / 2) * (x * x') else 0 := rfl

@[simp] theorem reluSignSeparatedKernel_mk (σ_w : ℝ) (c c' : Fin 2) (i j : ℕ) (x x' : ℝ) :
    reluSignSeparatedKernel σ_w ⟨c, i⟩ ⟨c', j⟩ x x' =
      if c = c' then (σ_w ^ 2 / 2) * (x * x') else 0 := rfl

theorem reluSignSeparatedKernel_of_fst_eq (σ_w : ℝ) {p q : (_ : Fin 2) × ℕ} (hpq : p.1 = q.1)
    (x x' : ℝ) : reluSignSeparatedKernel σ_w p q x x' = (σ_w ^ 2 / 2) * (x * x') := by
  simp [reluSignSeparatedKernel, hpq]

theorem reluSignSeparatedKernel_of_fst_ne (σ_w : ℝ) {p q : (_ : Fin 2) × ℕ} (hpq : p.1 ≠ q.1)
    (x x' : ℝ) : reluSignSeparatedKernel σ_w p q x x' = 0 := by
  simp [reluSignSeparatedKernel, hpq]

/-- On any sign-separated dataset with $\sigma_w \neq 0$, `relu1DKernel` agrees entrywise with
`reluSignSeparatedKernel`. -/
theorem relu1DKernel_eq_signSeparated_of_signSeparated {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {n : Fin 2 → ℕ} {X : ((c : Fin 2) × Fin (n c)) → ℝ} (hsep : IsSignSeparated1D X)
    (p q : (c : Fin 2) × Fin (n c)) :
    relu1DKernel σ_w (X p) (X q) =
      reluSignSeparatedKernel σ_w ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ (X p) (X q) := by
  by_cases hpq : p.1 = q.1
  · rw [relu1DKernel_of_mul_pos hσ (hsep.mul_pos_of_fst_eq hpq),
      reluSignSeparatedKernel_of_fst_eq σ_w hpq]
  · rw [relu1DKernel_of_mul_neg hσ (hsep.mul_neg_of_fst_ne hpq),
      reluSignSeparatedKernel_of_fst_ne σ_w hpq]

private lemma integral_sq_eq_var_add_mean_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) {m s : ℝ} (hm : (∫ ω, Y ω ∂P) = m) (hv : variance Y P = s ^ 2) :
    (∫ ω, Y ω ^ 2 ∂P) = s ^ 2 + m ^ 2 := by
  have hsub := variance_eq_sub hY
  change variance Y P = (∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 at hsub
  rw [hv, hm] at hsub; linarith

private lemma integral_mul_eq_mul_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hind : Y ⟂ᵢ[P] Z)
    {m₁ m₂ : ℝ} (hm₁ : (∫ ω, Y ω ∂P) = m₁) (hm₂ : (∫ ω, Z ω ∂P) = m₂) :
    (∫ ω, Y ω * Z ω ∂P) = m₁ * m₂ := by
  have hcov0 : covariance Y Z P = 0 := hind.covariance_eq_zero hY hZ
  have hcov_sub := covariance_eq_sub hY hZ
  change covariance Y Z P = (∫ ω, Y ω * Z ω ∂P) - (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P) at hcov_sub
  rw [hcov0, hm₁, hm₂] at hcov_sub; linarith

private theorem hasTwoClassKernelMoments_reluSignSeparated_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (σ_w : ℝ) {n : Fin 2 → ℕ} {μ σ : Fin 2 → ℝ}
    (X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ)
    (hindep : iIndepFun (fun p ω => X p ω) P)
    (hmem2 : ∀ p, MemLp (X p) 2 P)
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, X ⟨c, i⟩ ω ∂P) = μ c)
    (hvar : ∀ (c : Fin 2) (i : Fin (n c)), variance (fun ω => X ⟨c, i⟩ ω) P = σ c ^ 2) :
    HasTwoClassKernelMoments P n
      (fun a b : ((_ : Fin 2) × ℕ) × ℝ => reluSignSeparatedKernel σ_w a.1 b.1 a.2 b.2)
      (fun p ω => (⟨p.1, p.2.1⟩, X p ω))
      (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
      (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0 := by
  refine ⟨fun p q => ?_, fun c i => ?_, fun c i j hij => ?_, fun c c' hcc i j => ?_⟩
  · by_cases hpq : p.1 = q.1
    · rw [show (fun ω => reluSignSeparatedKernel σ_w ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ (X p ω) (X q ω)) =
        fun ω => (σ_w ^ 2 / 2) * (X p ω * X q ω) from funext fun ω =>
          reluSignSeparatedKernel_of_fst_eq σ_w (p := ⟨p.1, p.2.1⟩) (q := ⟨q.1, q.2.1⟩) hpq _ _]
      exact ((hmem2 p).integrable_mul (hmem2 q)).const_mul _
    · rw [show (fun ω => reluSignSeparatedKernel σ_w ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ (X p ω) (X q ω)) =
        fun _ => 0 from funext fun ω =>
          reluSignSeparatedKernel_of_fst_ne σ_w (p := ⟨p.1, p.2.1⟩) (q := ⟨q.1, q.2.1⟩) hpq _ _]
      exact integrable_const 0
  · simp only [reluSignSeparatedKernel_mk, ite_true, integral_const_mul]
    have hsq : (∫ ω, X ⟨c, i⟩ ω * X ⟨c, i⟩ ω ∂P) = σ c ^ 2 + μ c ^ 2 := by
      simp_rw [← sq]; exact integral_sq_eq_var_add_mean_sq (hmem2 ⟨c, i⟩) (hmean c i) (hvar c i)
    rw [hsq]
  · simp only [reluSignSeparatedKernel_mk, ite_true, integral_const_mul]
    have hpij : (⟨c, i⟩ : (c : Fin 2) × Fin (n c)) ≠ ⟨c, j⟩ :=
      fun h => hij (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rw [integral_mul_eq_mul_of_indep (hmem2 ⟨c, i⟩) (hmem2 ⟨c, j⟩)
      (hindep.indepFun hpij) (hmean c i) (hmean c j)]; ring
  · simp only [reluSignSeparatedKernel_mk, hcc, ite_false, integral_zero]

/-- Under the independent two-class $1$-dimensional Gaussian product measure,
`reluSignSeparatedKernel` satisfies `HasTwoClassKernelMoments`. -/
theorem hasTwoClassKernelMoments_reluSignSeparated_gaussian
    (σ_w : ℝ) (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ) :
    HasTwoClassKernelMoments
      (Measure.pi (fun p : (c : Fin 2) × Fin (n c) =>
        gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1)))))
      n
      (fun a b : ((_ : Fin 2) × ℕ) × ℝ => reluSignSeparatedKernel σ_w a.1 b.1 a.2 b.2)
      (fun p ω => (⟨p.1, p.2.1⟩, ω p))
      (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
      (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0 := by
  set P_coord : ((c : Fin 2) × Fin (n c)) → Measure ℝ :=
    fun p => gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1)))
  set P := Measure.pi P_coord
  have hmp (p : (c : Fin 2) × Fin (n c)) : MeasurePreserving (fun ω => ω p) P (P_coord p) :=
    measurePreserving_eval P_coord p
  refine hasTwoClassKernelMoments_reluSignSeparated_of_indep σ_w
    (fun p (ω : ((c : Fin 2) × Fin (n c)) → ℝ) => ω p)
    (iIndepFun_pi (μ := P_coord) (X := fun _ => id) fun _ => aemeasurable_id)
    (fun p => (memLp_id_gaussianReal 2).comp_measurePreserving (hmp p))
    (fun c i => ?_) (fun c i => ?_)
  · calc (∫ ω, ω ⟨c, i⟩ ∂P) = ∫ x, id x ∂(P.map (fun ω => ω ⟨c, i⟩)) :=
          (integral_map (hmp ⟨c, i⟩).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, id x ∂(P_coord ⟨c, i⟩) := by rw [(hmp ⟨c, i⟩).map_eq]
      _ = μ c := integral_id_gaussianReal
  · change variance (fun ω : ((c : Fin 2) × Fin (n c)) → ℝ => id (ω ⟨c, i⟩)) P = σ c ^ 2
    rw [(hmp ⟨c, i⟩).variance_fun_comp aemeasurable_id]
    change variance (fun x : ℝ => x) (P_coord ⟨c, i⟩) = σ c ^ 2
    rw [variance_fun_id_gaussianReal, NNReal.coe_mk]

private theorem hasTwoClassKernelMoments_congr_ae {Ω α β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : Fin 2 → ℕ} {Q₁ : α → α → ℝ} {X₁ : ((c : Fin 2) × Fin (n c)) → Ω → α}
    {Q₂ : β → β → ℝ} {X₂ : ((c : Fin 2) × Fin (n c)) → Ω → β} {V₁ V₂ : Fin 2 → ℝ} {V₃ : ℝ}
    (hm : HasTwoClassKernelMoments P n Q₂ X₂ V₁ V₂ V₃)
    (hae : ∀ p q, (fun ω => Q₁ (X₁ p ω) (X₁ q ω)) =ᵐ[P] fun ω => Q₂ (X₂ p ω) (X₂ q ω)) :
    HasTwoClassKernelMoments P n Q₁ X₁ V₁ V₂ V₃ :=
  ⟨fun p q => (hm.1 p q).congr (hae p q).symm,
   fun c i => (integral_congr_ae (hae ⟨c, i⟩ ⟨c, i⟩)).trans (hm.2.1 c i),
   fun c i j hij => (integral_congr_ae (hae ⟨c, i⟩ ⟨c, j⟩)).trans (hm.2.2.1 c i j hij),
   fun c c' hcc i j => (integral_congr_ae (hae ⟨c, i⟩ ⟨c', j⟩)).trans (hm.2.2.2 c c' hcc i j)⟩

theorem hasTwoClassKernelMoments_relu1D_of_signSeparated_rv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {n : Fin 2 → ℕ} {μ σ : Fin 2 → ℝ}
    (X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ)
    (hindep : iIndepFun (fun p ω => X p ω) P)
    (hsep : ∀ᵐ ω ∂P, IsSignSeparated1D (fun p => X p ω))
    (hmem2 : ∀ p, MemLp (X p) 2 P)
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, X ⟨c, i⟩ ω ∂P) = μ c)
    (hvar : ∀ (c : Fin 2) (i : Fin (n c)), variance (fun ω => X ⟨c, i⟩ ω) P = σ c ^ 2) :
    HasTwoClassKernelMoments P n (relu1DKernel σ_w) (fun p ω => X p ω)
      (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
      (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0 :=
  hasTwoClassKernelMoments_congr_ae
    (hasTwoClassKernelMoments_reluSignSeparated_of_indep σ_w X hindep hmem2 hmean hvar)
    fun p q => hsep.mono fun _ hω => relu1DKernel_eq_signSeparated_of_signSeparated hσ_w hω p q

/-- For any probability measure on $1$-dimensional two-class datasets with independent samples,
almost-sure sign separation, class means $\mu_c$, and class variances $\sigma_c^2$, `relu1DKernel`
($\sigma_w \neq 0$) satisfies `HasTwoClassKernelMoments`. -/
theorem hasTwoClassKernelMoments_relu1D_of_signSeparated
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {n : Fin 2 → ℕ} {μ σ : Fin 2 → ℝ}
    {P : Measure (((c : Fin 2) × Fin (n c)) → ℝ)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun p (ω : ((c : Fin 2) × Fin (n c)) → ℝ) => ω p) P)
    (hsep : ∀ᵐ ω ∂P, IsSignSeparated1D (fun p => ω p))
    (hmem2 : ∀ p, MemLp (fun ω : ((c : Fin 2) × Fin (n c)) → ℝ => ω p) 2 P)
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, ω ⟨c, i⟩ ∂P) = μ c)
    (hvar : ∀ (c : Fin 2) (i : Fin (n c)),
      variance (fun ω : ((c : Fin 2) × Fin (n c)) → ℝ => ω ⟨c, i⟩) P = σ c ^ 2) :
    HasTwoClassKernelMoments P n (relu1DKernel σ_w) (fun p ω => ω p)
      (fun c => (σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2))
      (fun c => (σ_w ^ 2 / 2) * μ c ^ 2) 0 :=
  hasTwoClassKernelMoments_relu1D_of_signSeparated_rv hσ_w
    (fun p (ω : ((c : Fin 2) × Fin (n c)) → ℝ) => ω p) hindep hsep hmem2 hmean hvar

/-- Under the same hypotheses, `ntkRelu1DKernel` satisfies `HasTwoClassKernelMoments` with
moments scaled by $1 + \sigma_w^2$. -/
theorem hasTwoClassKernelMoments_ntkRelu1D_of_signSeparated
    {σ_w : ℝ} (hσ_w : σ_w ≠ 0) {n : Fin 2 → ℕ} {μ σ : Fin 2 → ℝ}
    {P : Measure (((c : Fin 2) × Fin (n c)) → ℝ)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun p (ω : ((c : Fin 2) × Fin (n c)) → ℝ) => ω p) P)
    (hsep : ∀ᵐ ω ∂P, IsSignSeparated1D (fun p => ω p))
    (hmem2 : ∀ p, MemLp (fun ω : ((c : Fin 2) × Fin (n c)) → ℝ => ω p) 2 P)
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, ω ⟨c, i⟩ ∂P) = μ c)
    (hvar : ∀ (c : Fin 2) (i : Fin (n c)),
      variance (fun ω : ((c : Fin 2) × Fin (n c)) → ℝ => ω ⟨c, i⟩) P = σ c ^ 2) :
    HasTwoClassKernelMoments P n (ntkRelu1DKernel σ_w) (fun p ω => ω p)
      (fun c => (1 + σ_w ^ 2) * ((σ_w ^ 2 / 2) * (σ c ^ 2 + μ c ^ 2)))
      (fun c => (1 + σ_w ^ 2) * ((σ_w ^ 2 / 2) * μ c ^ 2)) 0 := by
  have hrelu := hasTwoClassKernelMoments_relu1D_of_signSeparated hσ_w hindep hsep hmem2 hmean hvar
  have heq (p q : (c : Fin 2) × Fin (n c)) :
      (fun ω : ((c : Fin 2) × Fin (n c)) → ℝ => ntkRelu1DKernel σ_w (ω p) (ω q)) =
        fun ω => (1 + σ_w ^ 2) * relu1DKernel σ_w (ω p) (ω q) :=
    funext fun ω => ntkRelu1DKernel_eq_mul_relu1DKernel σ_w (ω p) (ω q)
  refine ⟨fun p q => ?_, fun c i => ?_, fun c i j hij => ?_, fun c c' hcc i j => ?_⟩
  · rw [heq p q]; exact (hrelu.1 p q).const_mul (1 + σ_w ^ 2)
  · rw [heq ⟨c, i⟩ ⟨c, i⟩, integral_const_mul, hrelu.2.1 c i]
  · rw [heq ⟨c, i⟩ ⟨c, j⟩, integral_const_mul, hrelu.2.2.1 c i j hij]
  · rw [heq ⟨c, i⟩ ⟨c', j⟩, integral_const_mul, hrelu.2.2.2 c c' hcc i j, mul_zero]

/-! ### Gaussian Sign-Violation Tail Bounds -/

private lemma nnreal_sq_ne_zero {s : ℝ} (hs : s ≠ 0) : NNReal.mk (s ^ 2) (sq_nonneg s) ≠ 0 := by
  intro h; have hcoe : ((NNReal.mk (s ^ 2) (sq_nonneg s) : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
  rw [NNReal.coe_mk, sq_eq_zero_iff] at hcoe; exact hs hcoe

private lemma sqrt_two_mul_nnreal_sq (s : ℝ) :
    Real.sqrt (2 * ((NNReal.mk (s ^ 2) (sq_nonneg s) : ℝ≥0) : ℝ)) = Real.sqrt 2 * |s| := by
  rw [NNReal.coe_mk, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]

/-- Exact complementary error function expression for $\mathbb{P}(X \ge 0)$ when
$X \sim \mathcal{N}(m, s^2)$ with $s \neq 0$. -/
theorem gaussianReal_nonneg_tail_eq_erfc {m s : ℝ} (hs : s ≠ 0) :
    (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))).real (Set.Ici 0) =
      TauCeti.Real.erfc (-m / (Real.sqrt 2 * |s|)) / 2 := by
  set v : ℝ≥0 := NNReal.mk (s ^ 2) (sq_nonneg s)
  have hv : v ≠ 0 := nnreal_sq_ne_zero hs
  have hnull : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hici : (gaussianReal m v).real (Set.Ici 0) = (gaussianReal m v).real (Set.Ioi 0) := by
    rw [← Set.Ioi_union_left, measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton 0)]; simp [measureReal_def, measure_singleton]
  have harg : (m - 0) / Real.sqrt (v : ℝ) / Real.sqrt 2 = -(-m / (Real.sqrt 2 * |s|)) := by
    rw [sub_zero, div_div, mul_comm (Real.sqrt (v : ℝ)) (Real.sqrt 2),
      ← Real.sqrt_mul zero_le_two, sqrt_two_mul_nnreal_sq s]; ring
  rw [hici, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv 0,
    TauCeti.Probability.cdf_gaussianReal_zero_one, harg, TauCeti.Real.erf_neg,
    TauCeti.Real.erfc_def]; ring

/-- Upper bound on $\mathbb{P}(X \ge 0)$ for $X \sim \mathcal{N}(m, s^2)$ with $m < 0$. -/
theorem gaussianReal_nonneg_tail_le_erfc {m s : ℝ} (hm : m < 0) :
    (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))).real (Set.Ici 0) ≤
      TauCeti.Real.erfc (-m / (Real.sqrt 2 * |s|)) / 2 := by
  by_cases hs : s = 0
  · subst hs; have hv0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by ext; simp
    rw [hv0, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (Set.notMem_Ici.mpr hm)]; simp [TauCeti.Real.erfc_zero]
  · exact (gaussianReal_nonneg_tail_eq_erfc hs).le

/-- Upper bound on $\mathbb{P}(X \le 0)$ for $X \sim \mathcal{N}(m, s^2)$ with $m > 0$. -/
theorem gaussianReal_nonpos_tail_le_erfc {m s : ℝ} (hm : 0 < m) :
    (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))).real (Set.Iic 0) ≤
      TauCeti.Real.erfc (m / (Real.sqrt 2 * |s|)) / 2 := by
  by_cases hs : s = 0
  · subst hs; have hv0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by ext; simp
    rw [hv0, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (Set.notMem_Iic.mpr hm)]; simp [TauCeti.Real.erfc_zero]
  · set v : ℝ≥0 := NNReal.mk (s ^ 2) (sq_nonneg s)
    have hv : v ≠ 0 := nnreal_sq_ne_zero hs
    have harg : (0 - m) / Real.sqrt (2 * (v : ℝ)) = -(m / (Real.sqrt 2 * |s|)) := by
      rw [zero_sub, sqrt_two_mul_nnreal_sq s, neg_div]
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq m hv 0, harg,
      TauCeti.Real.erf_neg, TauCeti.Real.erfc_def]; linarith

/-- Standard Chernoff-type upper bound $\mathrm{erfc}(t) \le e^{-t^2}$ for $t \ge 0$. -/
theorem erfc_le_exp_neg_sq {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.Real.erfc t ≤ Real.exp (-t ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x ^ 2) - TauCeti.Real.erfc x
  let c : ℝ := 1 / Real.sqrt Real.pi
  have hderiv (x : ℝ) : HasDerivAt f (2 * (c - x) * Real.exp (-x ^ 2)) x := by
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2) (-2 * x) x := by
      convert (hasDerivAt_pow 2 x).neg using 1; ring
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) ((-2 * x) * Real.exp (-x ^ 2)) x := by
      convert h1.exp using 1; ring
    convert h2.sub (TauCeti.Real.hasDerivAt_erfc x) using 1; dsimp only [c]; ring
  have hf_diff : Differentiable ℝ f := fun x => (hderiv x).differentiableAt
  have hmono : MonotoneOn f (Set.Icc 0 c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn fun x hx => by
        rw [interior_Icc] at hx; rw [(hderiv x).deriv]
        have hcx : 0 ≤ c - x := sub_nonneg.mpr hx.2.le; positivity
  have hanti : AntitoneOn f (Set.Ici c) :=
    antitoneOn_of_deriv_nonpos (convex_Ici c) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn fun x hx => by
        rw [interior_Ici] at hx; rw [(hderiv x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos two_pos.le (sub_nonpos.mpr hx.le)) (Real.exp_pos _).le
  have htend_f : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))).sub
      TauCeti.Real.tendsto_erfc_atTop
  have hf_nonneg : 0 ≤ f t := by
    rcases le_or_gt t c with htc | hct
    · have hf0 : f 0 = 0 := by simp [f, TauCeti.Real.erfc_zero]
      rw [← hf0]; exact hmono ⟨le_rfl, by dsimp only [c]; positivity⟩ ⟨ht, htc⟩ ht
    · exact le_of_tendsto htend_f
        ((eventually_ge_atTop t).mono fun y hy => hanti hct.le (hct.le.trans hy) hy)
  dsimp only [f] at hf_nonneg; linarith

/-- Exponential sign-violation upper bound $\mathbb{P}(X \ge 0) \le \frac{1}{2}
\exp\bigl(-\frac{m^2}{2 s^2}\bigr)$ for $X \sim \mathcal{N}(m, s^2)$ with $m < 0$ and $s \neq 0$. -/
theorem gaussianReal_nonneg_tail_le_exp {m s : ℝ} (hm : m < 0) (hs : s ≠ 0) :
    (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))).real (Set.Ici 0) ≤
      Real.exp (-m ^ 2 / (2 * s ^ 2)) / 2 := by
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hm_pos : 0 < -m := neg_pos.mpr hm
  have hsq : -(-m / (Real.sqrt 2 * |s|)) ^ 2 = -m ^ 2 / (2 * s ^ 2) := by
    rw [div_pow, neg_sq, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring
  calc (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))).real (Set.Ici 0)
      ≤ TauCeti.Real.erfc (-m / (Real.sqrt 2 * |s|)) / 2 := gaussianReal_nonneg_tail_le_erfc hm
    _ ≤ Real.exp (-(-m / (Real.sqrt 2 * |s|)) ^ 2) / 2 :=
        div_le_div_of_nonneg_right (erfc_le_exp_neg_sq (by positivity)) zero_le_two
    _ = Real.exp (-m ^ 2 / (2 * s ^ 2)) / 2 := by rw [hsq]

/-- Exponential sign-violation upper bound $\mathbb{P}(X \le 0) \le \frac{1}{2}
\exp\bigl(-\frac{m^2}{2 s^2}\bigr)$ for $X \sim \mathcal{N}(m, s^2)$ with $m > 0$ and $s \neq 0$. -/
theorem gaussianReal_nonpos_tail_le_exp {m s : ℝ} (hm : 0 < m) (hs : s ≠ 0) :
    (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))).real (Set.Iic 0) ≤
      Real.exp (-m ^ 2 / (2 * s ^ 2)) / 2 := by
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hsq : -(m / (Real.sqrt 2 * |s|)) ^ 2 = -m ^ 2 / (2 * s ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring
  calc (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))).real (Set.Iic 0)
      ≤ TauCeti.Real.erfc (m / (Real.sqrt 2 * |s|)) / 2 := gaussianReal_nonpos_tail_le_erfc hm
    _ ≤ Real.exp (-(m / (Real.sqrt 2 * |s|)) ^ 2) / 2 :=
        div_le_div_of_nonneg_right (erfc_le_exp_neg_sq (by positivity)) zero_le_two
    _ = Real.exp (-m ^ 2 / (2 * s ^ 2)) / 2 := by rw [hsq]

private lemma tendsto_erfc_inv_snr_zero {a b : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (h : Tendsto (fun k => b k / a k) atTop (𝓝 0)) :
    Tendsto (fun k => TauCeti.Real.erfc (a k / (Real.sqrt 2 * b k)) / 2) atTop (𝓝 0) := by
  have harg_eq (k : ℕ) : a k / (Real.sqrt 2 * b k) = (Real.sqrt 2 * (b k / a k))⁻¹ := by
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, (ha k).ne', (hb k).ne']
  have harg_top : Tendsto (fun k => a k / (Real.sqrt 2 * b k)) atTop atTop :=
    (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using h.const_mul (Real.sqrt 2))
      (Eventually.of_forall fun k => mul_pos (Real.sqrt_pos.mpr zero_lt_two)
        (div_pos (hb k) (ha k))))).congr fun k => (harg_eq k).symm
  simpa using (TauCeti.Real.tendsto_erfc_atTop.comp harg_top).div_const 2

/-- As $|s_k| / |m_k| \to 0$ with $m_k < 0$ and $s_k \neq 0$,
$\mathbb{P}_{X \sim \mathcal{N}(m_k, s_k^2)}(X \ge 0) \to 0$. -/
theorem tendsto_gaussianReal_sign_flip_zero {m s : ℕ → ℝ}
    (hm : ∀ k, m k < 0) (hs : ∀ k, s k ≠ 0)
    (hsnr : Tendsto (fun k => |s k| / |m k|) atTop (𝓝 0)) :
    Tendsto (fun k =>
      (gaussianReal (m k) (NNReal.mk (s k ^ 2) (sq_nonneg (s k)))).real (Set.Ici 0))
      atTop (𝓝 0) := by
  have hsnr' : Tendsto (fun k => |s k| / (-m k)) atTop (𝓝 0) := by
    simpa only [abs_of_neg (hm _)] using hsnr
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun k => gaussianReal_nonneg_tail_le_erfc (hm k))
    (tendsto_erfc_inv_snr_zero (fun k => neg_pos.mpr (hm k)) (fun k => abs_pos.mpr (hs k)) hsnr')

/-- As $|s_k| / |m_k| \to 0$ with $m_k > 0$ and $s_k \neq 0$,
$\mathbb{P}_{X \sim \mathcal{N}(m_k, s_k^2)}(X \le 0) \to 0$. -/
theorem tendsto_gaussianReal_pos_class_sign_flip_zero {m s : ℕ → ℝ}
    (hm : ∀ k, 0 < m k) (hs : ∀ k, s k ≠ 0)
    (hsnr : Tendsto (fun k => |s k| / |m k|) atTop (𝓝 0)) :
    Tendsto (fun k =>
      (gaussianReal (m k) (NNReal.mk (s k ^ 2) (sq_nonneg (s k)))).real (Set.Iic 0))
      atTop (𝓝 0) := by
  have hsnr' : Tendsto (fun k => |s k| / m k) atTop (𝓝 0) := by
    simpa only [abs_of_pos (hm _)] using hsnr
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun k => gaussianReal_nonpos_tail_le_erfc (hm k))
    (tendsto_erfc_inv_snr_zero hm (fun k => abs_pos.mpr (hs k)) hsnr')

/-- Union-bound upper estimate on the probability that an independent two-class $1$-dimensional
Gaussian dataset fails to be sign-separated when $\mu_0 < 0 < \mu_1$. -/
theorem measureReal_not_isSignSeparated1D_gaussian_le
    (n : Fin 2 → ℕ) {μ σ : Fin 2 → ℝ} (hμ0 : μ 0 < 0) (hμ1 : 0 < μ 1) :
    (Measure.pi (fun p : (c : Fin 2) × Fin (n c) =>
        gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1))))).real
      {ω | ¬ IsSignSeparated1D (fun p => ω p)} ≤
      (n 0 : ℝ) * (TauCeti.Real.erfc (-μ 0 / (Real.sqrt 2 * |σ 0|)) / 2) +
        (n 1 : ℝ) * (TauCeti.Real.erfc (μ 1 / (Real.sqrt 2 * |σ 1|)) / 2) := by
  set P_coord : ((c : Fin 2) × Fin (n c)) → Measure ℝ :=
    fun p => gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1)))
  set P := Measure.pi P_coord
  have hsub :
      {ω : ((c : Fin 2) × Fin (n c)) → ℝ | ¬ IsSignSeparated1D (fun p => ω p)} ⊆
        (⋃ i : Fin (n 0), {ω | 0 ≤ ω ⟨0, i⟩}) ∪ (⋃ j : Fin (n 1), {ω | ω ⟨1, j⟩ ≤ 0}) := by
    intro ω hω; rw [Set.mem_ofPred_eq, isSignSeparated1D_def] at hω
    by_cases h0 : ∀ i : Fin (n 0), ω ⟨0, i⟩ < 0
    · right; rw [Set.mem_iUnion]; by_contra h1; push Not at h1
      simp only [Set.mem_ofPred_eq, not_le] at h1; exact hω ⟨h0, h1⟩
    · left; rw [Set.mem_iUnion]; push Not at h0; exact h0
  have heval (p : (c : Fin 2) × Fin (n c)) (S : Set ℝ) (hS : MeasurableSet S) :
      P.real {ω | ω p ∈ S} = (P_coord p).real S := by
    change P.real ((fun ω => ω p) ⁻¹' S) = (P_coord p).real S
    rw [measureReal_def, measureReal_def,
      (measurePreserving_eval P_coord p).measure_preimage hS.nullMeasurableSet]
  calc P.real {ω | ¬ IsSignSeparated1D (fun p => ω p)}
      ≤ P.real ((⋃ i : Fin (n 0), {ω | 0 ≤ ω ⟨0, i⟩}) ∪
          (⋃ j : Fin (n 1), {ω | ω ⟨1, j⟩ ≤ 0})) := measureReal_mono hsub
    _ ≤ P.real (⋃ i : Fin (n 0), {ω | 0 ≤ ω ⟨0, i⟩}) +
          P.real (⋃ j : Fin (n 1), {ω | ω ⟨1, j⟩ ≤ 0}) := measureReal_union_le _ _
    _ ≤ (∑ i : Fin (n 0), P.real {ω | 0 ≤ ω ⟨0, i⟩}) +
          (∑ j : Fin (n 1), P.real {ω | ω ⟨1, j⟩ ≤ 0}) :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ = (n 0 : ℝ) * (gaussianReal (μ 0) (NNReal.mk (σ 0 ^ 2) (sq_nonneg (σ 0)))).real (Set.Ici 0) +
          (n 1 : ℝ) *
            (gaussianReal (μ 1) (NNReal.mk (σ 1 ^ 2) (sq_nonneg (σ 1)))).real (Set.Iic 0) := by
        have h0 (i : Fin (n 0)) : P.real {ω | 0 ≤ ω ⟨0, i⟩} =
            (gaussianReal (μ 0) (NNReal.mk (σ 0 ^ 2) (sq_nonneg (σ 0)))).real (Set.Ici 0) :=
          heval ⟨0, i⟩ (Set.Ici 0) measurableSet_Ici
        have h1 (j : Fin (n 1)) : P.real {ω | ω ⟨1, j⟩ ≤ 0} =
            (gaussianReal (μ 1) (NNReal.mk (σ 1 ^ 2) (sq_nonneg (σ 1)))).real (Set.Iic 0) :=
          heval ⟨1, j⟩ (Set.Iic 0) measurableSet_Iic
        simp_rw [h0, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n 0 : ℝ) * (TauCeti.Real.erfc (-μ 0 / (Real.sqrt 2 * |σ 0|)) / 2) +
          (n 1 : ℝ) * (TauCeti.Real.erfc (μ 1 / (Real.sqrt 2 * |σ 1|)) / 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (gaussianReal_nonneg_tail_le_erfc hμ0) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (gaussianReal_nonpos_tail_le_erfc hμ1) (Nat.cast_nonneg _))

/-- Exact complementary error function expression for $\mathbb{P}(X \le 0)$ when
$X \sim \mathcal{N}(m, s^2)$ with $s \neq 0$. -/
theorem gaussianReal_nonpos_tail_eq_erfc {m s : ℝ} (hs : s ≠ 0) :
    (gaussianReal m (NNReal.mk (s ^ 2) (sq_nonneg s))).real (Set.Iic 0) =
      TauCeti.Real.erfc (m / (Real.sqrt 2 * |s|)) / 2 := by
  set v : ℝ≥0 := NNReal.mk (s ^ 2) (sq_nonneg s)
  have hv : v ≠ 0 := nnreal_sq_ne_zero hs
  have harg : (0 - m) / Real.sqrt (2 * (v : ℝ)) = -(m / (Real.sqrt 2 * |s|)) := by
    rw [zero_sub, sqrt_two_mul_nnreal_sq s, neg_div]
  rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq m hv 0, harg,
    TauCeti.Real.erf_neg, TauCeti.Real.erfc_def]
  ring

/-- Refutation of almost-sure sign separation under untruncated non-degenerate $1$-dimensional
product Gaussian measures: whenever at least one class is nonempty with nonzero standard
deviation, `IsSignSeparated1D` fails on a set of strictly positive probability. -/
theorem not_ae_isSignSeparated1D_gaussian
    (n : Fin 2 → ℕ) (μ σ : Fin 2 → ℝ)
    (hnondeg : (0 < n 0 ∧ σ 0 ≠ 0) ∨ (0 < n 1 ∧ σ 1 ≠ 0)) :
    ¬ (∀ᵐ ω ∂(Measure.pi (fun p : (c : Fin 2) × Fin (n c) =>
        gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1))))),
      IsSignSeparated1D (fun p => ω p)) := by
  set P_coord : ((c : Fin 2) × Fin (n c)) → Measure ℝ :=
    fun p => gaussianReal (μ p.1) (NNReal.mk (σ p.1 ^ 2) (sq_nonneg (σ p.1)))
  set P := Measure.pi P_coord
  intro hae
  rcases hnondeg with ⟨hn0, hσ0⟩ | ⟨hn1, hσ1⟩
  · let i0 : Fin (n 0) := ⟨0, hn0⟩
    have hzero_ae : ∀ᵐ ω ∂P, ω ⟨0, i0⟩ < 0 := hae.mono fun _ hω => hω.1 i0
    have hmeas0 : P {ω | 0 ≤ ω ⟨0, i0⟩} = 0 := by
      have hcompl : {ω : ((c : Fin 2) × Fin (n c)) → ℝ | 0 ≤ ω ⟨0, i0⟩} =
          {ω | ω ⟨0, i0⟩ < 0}ᶜ := by ext ω; simp
      rw [hcompl]
      exact ae_iff.mp hzero_ae
    have hreal0 : P.real {ω | 0 ≤ ω ⟨0, i0⟩} = 0 := by simp [measureReal_def, hmeas0]
    have heval : P.real {ω | 0 ≤ ω ⟨0, i0⟩} = (P_coord ⟨0, i0⟩).real (Set.Ici 0) := by
      change P.real ((fun ω => ω ⟨0, i0⟩) ⁻¹' Set.Ici 0) = (P_coord ⟨0, i0⟩).real (Set.Ici 0)
      rw [measureReal_def, measureReal_def,
        (measurePreserving_eval P_coord ⟨0, i0⟩).measure_preimage
          measurableSet_Ici.nullMeasurableSet]
    have hpos : 0 < (P_coord ⟨0, i0⟩).real (Set.Ici 0) := by
      dsimp only [P_coord]
      rw [gaussianReal_nonneg_tail_eq_erfc hσ0]
      exact half_pos (TauCeti.Real.erfc_pos _)
    linarith
  · let j0 : Fin (n 1) := ⟨0, hn1⟩
    have hzero_ae : ∀ᵐ ω ∂P, 0 < ω ⟨1, j0⟩ := hae.mono fun _ hω => hω.2 j0
    have hmeas0 : P {ω | ω ⟨1, j0⟩ ≤ 0} = 0 := by
      have hcompl : {ω : ((c : Fin 2) × Fin (n c)) → ℝ | ω ⟨1, j0⟩ ≤ 0} =
          {ω | 0 < ω ⟨1, j0⟩}ᶜ := by ext ω; simp
      rw [hcompl]
      exact ae_iff.mp hzero_ae
    have hreal0 : P.real {ω | ω ⟨1, j0⟩ ≤ 0} = 0 := by simp [measureReal_def, hmeas0]
    have heval : P.real {ω | ω ⟨1, j0⟩ ≤ 0} = (P_coord ⟨1, j0⟩).real (Set.Iic 0) := by
      change P.real ((fun ω => ω ⟨1, j0⟩) ⁻¹' Set.Iic 0) = (P_coord ⟨1, j0⟩).real (Set.Iic 0)
      rw [measureReal_def, measureReal_def,
        (measurePreserving_eval P_coord ⟨1, j0⟩).measure_preimage
          measurableSet_Iic.nullMeasurableSet]
    have hpos : 0 < (P_coord ⟨1, j0⟩).real (Set.Iic 0) := by
      dsimp only [P_coord]
      rw [gaussianReal_nonpos_tail_eq_erfc hσ1]
      exact half_pos (TauCeti.Real.erfc_pos _)
    linarith

end Papers.arxiv_2406_02105
