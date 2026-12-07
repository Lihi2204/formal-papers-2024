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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2406_03072.MarkovTransformer

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Linear-Attention Canonical Parameterization, Optimal Bias, and Exact Gradients

This module formalizes under standard Lean axioms the canonical low-rank parameterization of a
single-layer single-head causal transformer with linear attention, the forward-pass reduction to
four scalar parameters $(e, w, b, a)$, the 4D and optimal-bias 3D population cross-entropy losses
on a stationary binary Markov chain, real-analyticity off $\{w = 0\}$ and on the $\{w = 0\}$
plane, and the closed-form 3D gradient formulas.

## Main declarations

- `Papers.arxiv_2406_03072.linearAttnEnergy`, `linearAttnShiftAbs`, `linearAttnLogit`,
  `linearAttnWeight`, `linearAttnOut`, `linearAttnFfnOut`, `linearAttnForwardLogit`: canonical
  4-parameter linear-attention energy, non-smooth shift, scalar logit, and transformer forward
  pass.
- `Papers.arxiv_2406_03072.linearAttnForwardLogit_eq_of_rankOne`,
  `linearAttnForwardLogit_eq_of_scaled_q`, `linearAttnForwardLogit_eq_of_d_cubed`,
  `exists_transformerParams_linearAttnForwardLogit`,
  `exists_transformerParams_linearAttnForwardLogit_all_e`,
  `linearAttnForwardLogit_attnScalar_counterexample`: forward-pass reduction theorems, global
  realization for all $(e, w, b, a) \in \mathbb{R}^4$, and concrete scaling counterexample.
- `Papers.arxiv_2406_03072.linearAttnLoss4D`, `linearAttnOptimalBias`, `linearAttnLoss3D`,
  `linearAttnLoss3D_eq_phi`, `analyticOnNhd_linearAttnLoss3D_off_w_zero`,
  `analyticOnNhd_linearAttnLoss3D_eaPlane`: 4D and 3D losses, closed-form optimal bias,
  cancellation of the non-smooth shift, and real-analyticity.
- `Papers.arxiv_2406_03072.attnPhiOne`, `attnPhiZero`, `attnF1`, `attnF2`,
  `piOne_mul_attnF1_add_attnF2`, `neg_integral_attnF_eq_deriv_phi`, `linearAttnEnergyGrad`,
  `hasGradientAt_linearAttnEnergy`, `hasGradientAt_linearAttnLoss3D_phi`,
  `hasGradientAt_linearAttnLoss3D`, `differentiable_linearAttnLoss3D`: exact 3D gradient
  computation and global differentiability.

## Source correspondence

- `arXiv:2406.03072v2`, `gf_analysis_linear_attn.tex`.
- `arXiv:2406.03072v2`, `proofs_gf_analysis_attention.tex`.

## Formalization Notes

- In `gf_analysis_linear_attn.tex` (`\label{eq:assump_linear}`,
  `arXiv:2406.03072v2`), a unit direction $\boldsymbol{\alpha} \in \{\pm 1\}^d / \sqrt{d}$ has
  $\|\boldsymbol{\alpha}\|_2^2 = 1$ rather than $\|\boldsymbol{\alpha}\|_2^2 = d$; hence
  $\mathbf{W}_Q^\top \mathbf{W}_K = (q^2 d)\,\boldsymbol{\alpha}\boldsymbol{\alpha}^\top$ yields
  attention scalar $a = \langle \mathbf{v}, \boldsymbol{\alpha}\rangle q^2 \sqrt{d} / 4$
  (`linearAttnForwardLogit_eq_of_scaled_q`, witnessed against $d^{5/2}/4$ on $d = 2, N = 1$ by
  `linearAttnForwardLogit_attnScalar_counterexample`), whereas the scaling
  $\mathbf{W}_Q^\top \mathbf{W}_K = (q^2 d^3)\,\boldsymbol{\alpha}\boldsymbol{\alpha}^\top$
  recovers $a = \langle \mathbf{v}, \boldsymbol{\alpha}\rangle q^2 d^{5/2} / 4$
  (`linearAttnForwardLogit_eq_of_d_cubed`).
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology Matrix

/-! ### Private Markov expectation and derivative helpers -/

private lemma markovPathLaw_eq_tauceti {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (f : Fin 2 × Fin 2 → ℝ) :
    ∫ ω : ℕ → Fin 2, f (ω n, ω (n + 1)) ∂(markovPathLaw p q hp hq) =
      piZero p q * ((1 - p) * f (0, 0) + p * f (0, 1)) +
        piOne p q * (q * f (1, 0) + (1 - q) * f (1, 1)) := by
  have hm : Measurable (fun ω : ℕ → Fin 2 ↦ (ω n, ω (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  rw [← integral_map hm.aemeasurable
      (Measurable.aestronglyMeasurable (measurable_of_countable _)),
    markovPathLaw_map_pair_succ, Measure.integral_compProd Integrable.of_finite,
    integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  have h0 : ∫ b : Fin 2, f (0, b) ∂(binaryMarkovKernel p q hp hq 0) =
      (1 - p) * f (0, 0) + p * f (0, 1) := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp [smul_eq_mul]
  have h1 : ∫ b : Fin 2, f (1, b) ∂(binaryMarkovKernel p q hp hq 1) =
      q * f (1, 0) + (1 - q) * f (1, 1) := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp [smul_eq_mul]
  simp only [Fin.isValue, smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one]
  rw [h0, h1, piZero_def, piOne_def]

private lemma hasDerivAt_mul_abs (w : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |w|) w := by
  rcases lt_trichotomy w 0 with hlt | rfl | hgt
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 w] fun t : ℝ ↦ -(t ^ 2) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      rw [abs_of_neg ht]; ring
    refine ((hasDerivAt_pow 2 w).neg.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hlt]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, mul_zero, sub_zero, smul_eq_mul]
    have hlo : (fun h : ℝ ↦ h ^ 2) =o[𝓝 0] fun h ↦ h := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (Asymptotics.isLittleO_norm_pow_id (E' := ℝ) (by norm_num : 1 < 2))
    exact (Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun h ↦ by
      simp [Real.norm_eq_abs, sq]⟩).trans_isLittleO hlo
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 w] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      rw [abs_of_pos ht, sq]
    refine ((hasDerivAt_pow 2 w).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hgt]; ring

/-! ### Section 1: Linear-attention canonical parameterization and forward-pass bridge -/

/-- Canonical scalar energy $E(e, w, a) = e^2 (1 + a e^2) (1 + 2 w |w|)$. -/
noncomputable def linearAttnEnergy (e w a : ℝ) : ℝ :=
  e ^ 2 * (1 + a * e ^ 2) * (1 + 2 * w * |w|)

/-- Unfolding identity for `linearAttnEnergy`. -/
theorem linearAttnEnergy_def (e w a : ℝ) :
    linearAttnEnergy e w a = e ^ 2 * (1 + a * e ^ 2) * (1 + 2 * w * |w|) := rfl

/-- At `e = 0`, `linearAttnEnergy` vanishes. -/
@[simp] theorem linearAttnEnergy_zero_e (w a : ℝ) : linearAttnEnergy 0 w a = 0 := by
  rw [linearAttnEnergy_def]; ring

/-- At `a = 0`, `linearAttnEnergy` reduces to $e^2 (1 + 2 w |w|)$. -/
@[simp] theorem linearAttnEnergy_zero_a (e w : ℝ) :
    linearAttnEnergy e w 0 = e ^ 2 * (1 + 2 * w * |w|) := by
  rw [linearAttnEnergy_def]; ring

/-- `linearAttnEnergy` is even in `e`. -/
@[simp] theorem linearAttnEnergy_neg_e (e w a : ℝ) :
    linearAttnEnergy (-e) w a = linearAttnEnergy e w a := by
  rw [linearAttnEnergy_def, linearAttnEnergy_def]; ring

/-- Canonical absolute-value shift $e^2 w |w (1 + a e^2)|$. -/
noncomputable def linearAttnShiftAbs (e w a : ℝ) : ℝ :=
  e ^ 2 * w * |w * (1 + a * e ^ 2)|

/-- Unfolding identity for `linearAttnShiftAbs`. -/
theorem linearAttnShiftAbs_def (e w a : ℝ) :
    linearAttnShiftAbs e w a = e ^ 2 * w * |w * (1 + a * e ^ 2)| := rfl

/-- At `e = 0`, `linearAttnShiftAbs` vanishes. -/
@[simp] theorem linearAttnShiftAbs_zero_e (w a : ℝ) : linearAttnShiftAbs 0 w a = 0 := by
  rw [linearAttnShiftAbs_def]; ring

/-- At `w = 0`, `linearAttnShiftAbs` vanishes. -/
@[simp] theorem linearAttnShiftAbs_zero_w (e a : ℝ) : linearAttnShiftAbs e 0 a = 0 := by
  rw [linearAttnShiftAbs_def]; ring

/-- `linearAttnShiftAbs` is even in `e`. -/
@[simp] theorem linearAttnShiftAbs_neg_e (e w a : ℝ) :
    linearAttnShiftAbs (-e) w a = linearAttnShiftAbs e w a := by
  rw [linearAttnShiftAbs_def, linearAttnShiftAbs_def, neg_sq]

/-- Scalar logit `logit_n(e, w, b, a)` for token `x : Fin 2`. -/
noncomputable def linearAttnLogit (e w b a : ℝ) (x : Fin 2) : ℝ :=
  linearAttnEnergy e w a * ((x.val : ℝ) - 1 / 2) + linearAttnShiftAbs e w a + b

/-- Unfolding identity for `linearAttnLogit`. -/
theorem linearAttnLogit_def (e w b a : ℝ) (x : Fin 2) :
    linearAttnLogit e w b a x =
      linearAttnEnergy e w a * ((x.val : ℝ) - 1 / 2) + linearAttnShiftAbs e w a + b := rfl

/-- Linear-attention logit evaluated at token `0`. -/
theorem linearAttnLogit_zero (e w b a : ℝ) :
    linearAttnLogit e w b a 0 = -linearAttnEnergy e w a / 2 + linearAttnShiftAbs e w a + b := by
  rw [linearAttnLogit_def]; simp; ring

/-- Linear-attention logit evaluated at token `1`. -/
theorem linearAttnLogit_one (e w b a : ℝ) :
    linearAttnLogit e w b a 1 = linearAttnEnergy e w a / 2 + linearAttnShiftAbs e w a + b := by
  rw [linearAttnLogit_def]; simp; ring

/-- `linearAttnLogit` is even in `e`. -/
@[simp] theorem linearAttnLogit_neg_e (e w b a : ℝ) (x : Fin 2) :
    linearAttnLogit (-e) w b a x = linearAttnLogit e w b a x := by
  rw [linearAttnLogit_def, linearAttnLogit_def, linearAttnEnergy_neg_e, linearAttnShiftAbs_neg_e]

/-- Normalized causal linear-attention weights
$\mathrm{att}_{n, i} = \langle q_n, k_i \rangle / ((n + 1)\sqrt{d})$. -/
noncomputable def linearAttnWeight {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) (i : Fin (n.1 + 1)) : ℝ :=
  let qn := matVec θ.wQ (embedVec θ n (seq (Fin.last n.1)))
  ⟪qn, matVec θ.wK (embedVec θ (prefixIdx n i) (seq i))⟫_ℝ /
    ((n.1 + 1 : ℝ) * Real.sqrt d)

/-- Unfolding identity for `linearAttnWeight`. -/
theorem linearAttnWeight_def {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) (i : Fin (n.1 + 1)) :
    linearAttnWeight θ n seq i =
      ⟪matVec θ.wQ (embedVec θ n (seq (Fin.last n.1))),
        matVec θ.wK (embedVec θ (prefixIdx n i) (seq i))⟫_ℝ /
        ((n.1 + 1 : ℝ) * Real.sqrt d) := rfl

/-- Residual single-head causal linear-attention output $y_n$. -/
noncomputable def linearAttnOut {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) : EuclideanSpace ℝ (Fin d) :=
  embedVec θ n (seq (Fin.last n.1)) +
    ∑ i : Fin (n.1 + 1),
      linearAttnWeight θ n seq i • matVec θ.wV (embedVec θ (prefixIdx n i) (seq i))

/-- Unfolding identity for `linearAttnOut`. -/
theorem linearAttnOut_def {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    linearAttnOut θ n seq = embedVec θ n (seq (Fin.last n.1)) + ∑ i : Fin (n.1 + 1),
      linearAttnWeight θ n seq i • matVec θ.wV (embedVec θ (prefixIdx n i) (seq i)) := rfl

/-- Residual ReLU feed-forward output $z_n$ applied after `linearAttnOut`. -/
noncomputable def linearAttnFfnOut {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) : EuclideanSpace ℝ (Fin d) :=
  let y := linearAttnOut θ n seq
  y + matVec θ.w2 (reluVec (matVec θ.w1 y))

/-- Unfolding identity for `linearAttnFfnOut`. -/
theorem linearAttnFfnOut_def {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    linearAttnFfnOut θ n seq =
      linearAttnOut θ n seq + matVec θ.w2 (reluVec (matVec θ.w1 (linearAttnOut θ n seq))) := rfl

/-- Next-token logit $\langle e, z_n \rangle + b$ of the weight-tied linear-attention single-layer
transformer parameterized by `TransformerParams`. -/
noncomputable def linearAttnForwardLogit {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) : ℝ :=
  ⟪θ.e, linearAttnFfnOut θ n seq⟫_ℝ + θ.b

/-- Unfolding identity for `linearAttnForwardLogit`. -/
theorem linearAttnForwardLogit_def {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    linearAttnForwardLogit θ n seq = ⟪θ.e, linearAttnFfnOut θ n seq⟫_ℝ + θ.b := rfl

private lemma inner_matVec_matVec_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪matVec A x, matVec B y⟫_ℝ = ⟪x, matVec (Aᵀ * B) y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ k : Fin d, (∑ j : Fin d, B k j * y j) * (∑ i : Fin d, A k i * x i)
      = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, A k i * B k j * y j * x i :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin d, (∑ j : Fin d, (∑ k : Fin d, A k i * B k j) * y j) * x i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma sum_sq_of_norm_eq_one {d : ℕ} {α : EuclideanSpace ℝ (Fin d)} (hα : ‖α‖ = 1) :
    ∑ i : Fin d, α i * α i = 1 := by
  have h := real_inner_self_eq_norm_sq α
  rw [hα, one_pow] at h
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h

/-- General low-rank forward-pass bridge: when `0 ≤ e`, `‖α‖ = 1`, `W_Qᵀ W_K = cQK α αᵀ`,
`W_V = α vᵀ`, and `W_1, W_2` follow the rank-one FFN parameterization, `linearAttnForwardLogit`
reduces to `linearAttnLogit e w b a (seq (Fin.last n))` with `a = ⟨v, α⟩ * cQK / (4 √d)`. -/
theorem linearAttnForwardLogit_eq_of_rankOne {d N : ℕ} (hd : 1 ≤ d)
    (θ : TransformerParams d N (4 * d)) (α v : EuclideanSpace ℝ (Fin d)) (hα : ‖α‖ = 1)
    {e w b cQK : ℝ} (he : 0 ≤ e) (hθe : θ.e = e • α) (hθpos : ∀ m, θ.pos m = (-e / 2) • α)
    (hθQK : θ.wQᵀ * θ.wK = Matrix.of fun i j ↦ cQK * (α i * α j))
    (hθV : θ.wV = Matrix.of fun i j ↦ α i * v j)
    (hθw1 : θ.w1 = Matrix.of fun (_ : Fin (4 * d)) j ↦ (|w| / Real.sqrt d) * α j)
    (hθw2 : θ.w2 = Matrix.of fun i (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α i)
    (hθb : θ.b = b) (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    linearAttnForwardLogit θ n seq =
      linearAttnLogit e w b (⟪v, α⟫_ℝ * cQK / (4 * Real.sqrt d)) (seq (Fin.last n.1)) := by
  set a := ⟪v, α⟫_ℝ * cQK / (4 * Real.sqrt d)
  have hαα := sum_sq_of_norm_eq_one hα
  have hα_inner : ⟪α, α⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hα, one_pow]
  have hvα : ∑ j : Fin d, α j * v j = ⟪v, α⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hn_pos : (0 : ℝ) < (n.1 + 1 : ℝ) := by positivity
  have hembed : ∀ (m : Fin N) (bit : Fin 2),
      embedVec θ m bit = (e * ((bit.val : ℝ) - 1 / 2)) • α := fun m bit ↦ by
    change (bit.val : ℝ) • θ.e + θ.pos m = _
    rw [hθe, hθpos m, smul_smul, ← add_smul]; congr 1; ring
  have hwV_smul : ∀ s : ℝ, matVec θ.wV (s • α) = (s * ⟪v, α⟫_ℝ) • α := fun s ↦ by
    ext i; rw [matVec_apply, PiLp.smul_apply, smul_eq_mul, hθV]
    simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show ∑ j : Fin d, α i * v j * (s * α j) = s * α i * ∑ j : Fin d, α j * v j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hvα]; ring
  have hwt : ∀ i : Fin (n.1 + 1), linearAttnWeight θ n seq i =
      (cQK * e ^ 2 / ((n.1 + 1 : ℝ) * Real.sqrt d)) *
        ((seq (Fin.last n.1)).val - 1 / 2) * ((seq i).val - 1 / 2) := fun i ↦ by
    rw [linearAttnWeight_def, inner_matVec_matVec_eq,
      hembed n (seq (Fin.last n.1)), hembed (prefixIdx n i) (seq i)]
    have hmat : matVec (θ.wQᵀ * θ.wK) ((e * ((seq i).val - 1 / 2)) • α) =
        (cQK * (e * ((seq i).val - 1 / 2))) • α := by
      ext k; rw [matVec_apply, PiLp.smul_apply, smul_eq_mul, hθQK]
      simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show ∑ j : Fin d, cQK * (α k * α j) * (e * ((seq i).val - 1 / 2) * α j) =
          cQK * (e * ((seq i).val - 1 / 2)) * α k * ∑ j : Fin d, α j * α j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hαα, mul_one]
    rw [hmat, real_inner_smul_left, real_inner_smul_right, hα_inner]; ring
  have hbit_sq : ∀ i : Fin (n.1 + 1), (((seq i).val : ℝ) - 1 / 2) ^ 2 = 1 / 4 := fun i ↦ by
    rcases (by omega : seq i = 0 ∨ seq i = 1) with hi | hi <;> simp [hi] <;> ring
  have hy_out : linearAttnOut θ n seq =
      (e * ((seq (Fin.last n.1)).val - 1 / 2) * (1 + a * e ^ 2)) • α := by
    rw [linearAttnOut_def, hembed n (seq (Fin.last n.1))]
    have hsum_attn : ∑ i : Fin (n.1 + 1),
        linearAttnWeight θ n seq i • matVec θ.wV (embedVec θ (prefixIdx n i) (seq i)) =
        (a * e ^ 3 * ((seq (Fin.last n.1)).val - 1 / 2)) • α := by
      have hterm : ∀ i : Fin (n.1 + 1),
          linearAttnWeight θ n seq i • matVec θ.wV (embedVec θ (prefixIdx n i) (seq i)) =
            (a * e ^ 3 * ((seq (Fin.last n.1)).val - 1 / 2) / (n.1 + 1 : ℝ)) • α := fun i ↦ by
        rw [hwt i, hembed (prefixIdx n i) (seq i), hwV_smul, smul_smul]; congr 1; dsimp [a]
        calc (cQK * e ^ 2 / ((n.1 + 1 : ℝ) * Real.sqrt d)) *
              ((seq (Fin.last n.1)).val - 1 / 2) * ((seq i).val - 1 / 2) *
              (e * ((seq i).val - 1 / 2) * ⟪v, α⟫_ℝ)
            = (⟪v, α⟫_ℝ * cQK * e ^ 3 * ((seq (Fin.last n.1)).val - 1 / 2) /
                ((n.1 + 1 : ℝ) * Real.sqrt d)) * (((seq i).val : ℝ) - 1 / 2) ^ 2 := by ring
          _ = _ := by rw [hbit_sq i]; field_simp [hn_pos.ne', hsqrt_pos.ne']
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      push_cast; congr 1; field_simp [hn_pos.ne']
    rw [hsum_attn, ← add_smul]; congr 1; ring
  set s := e * ((seq (Fin.last n.1)).val - 1 / 2) * (1 + a * e ^ 2)
  have hw1 : ∀ k : Fin (4 * d),
      matVec θ.w1 (linearAttnOut θ n seq) k = (|w| / Real.sqrt d) * s := by
    intro k; rw [hy_out, matVec_apply, hθw1]
    simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show ∑ j : Fin d, |w| / Real.sqrt d * α j * (s * α j) =
        (|w| / Real.sqrt d * s) * ∑ j : Fin d, α j * α j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hαα, mul_one]
  have hw2 : matVec θ.w2 (reluVec (matVec θ.w1 (linearAttnOut θ n seq))) =
      (4 * w * |w| * max s 0) • α := by
    ext i; rw [matVec_apply, PiLp.smul_apply, smul_eq_mul, hθw2]
    have hrelu : max (|w| / Real.sqrt d * s) 0 = (|w| / Real.sqrt d) * max s 0 := by
      rw [mul_max_of_nonneg s 0 (div_nonneg (abs_nonneg _) hsqrt_pos.le), mul_zero]
    have hterm : ∀ k : Fin (4 * d),
        Matrix.of (fun i (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α i) i k *
          reluVec (matVec θ.w1 (linearAttnOut θ n seq)) k =
          w * |w| / d * max s 0 * α i := fun k ↦ by
      rw [reluVec_apply, hw1 k, Matrix.of_apply, hrelu]
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      calc w / Real.sqrt d * α i * (|w| / Real.sqrt d * max s 0)
          = w * |w| / (Real.sqrt d * Real.sqrt d) * max s 0 * α i := by ring
        _ = w * |w| / d * max s 0 * α i := by rw [hsq]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hd_pos.ne']
  have hrelu_s : 4 * w * |w| * max s 0 = e * (2 * w * |w| * ((seq (Fin.last n.1)).val - 1 / 2) *
      (1 + a * e ^ 2) + w * |w * (1 + a * e ^ 2)|) := by
    have hmax_e :
        max s 0 = e * max (((seq (Fin.last n.1)).val - 1 / 2) * (1 + a * e ^ 2)) 0 := by
      dsimp [s]; rw [mul_assoc, mul_max_of_nonneg _ 0 he, mul_zero]
    rw [hmax_e]
    rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with hl | hl
    · simp only [hl, Fin.val_zero, CharP.cast_eq_zero, zero_sub]
      have hm : max (-(1 / 2 : ℝ) * (1 + a * e ^ 2)) 0 =
          (-(1 + a * e ^ 2) + |1 + a * e ^ 2|) / 4 := by
        rw [max_def_lt]; split_ifs <;>
          [rw [abs_of_pos (by linarith)]; rw [abs_of_nonpos (by linarith)]] <;> ring
      rw [hm, abs_mul]; ring
    · simp only [hl, Fin.val_one, Nat.cast_one]
      have hm : max ((1 - 1 / 2 : ℝ) * (1 + a * e ^ 2)) 0 =
          ((1 + a * e ^ 2) + |1 + a * e ^ 2|) / 4 := by
        rw [max_def_lt]; split_ifs <;>
          [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> ring
      rw [hm, abs_mul]; ring
  rw [linearAttnForwardLogit_def, linearAttnFfnOut_def, hw2, hy_out, ← add_smul, hθe, hθb,
    real_inner_smul_left, real_inner_smul_right, hα_inner, mul_one]
  dsimp [s]; rw [hrelu_s, linearAttnLogit_def, linearAttnEnergy_def, linearAttnShiftAbs_def]; ring

/-- Forward-pass reduction with `W_Qᵀ W_K = (qScore^2 d) α αᵀ` and unit `α` (`‖α‖ = 1`),
yielding `a = ⟨v, α⟩ qScore^2 √d / 4`. -/
theorem linearAttnForwardLogit_eq_of_scaled_q {d N : ℕ} (hd : 1 ≤ d)
    (θ : TransformerParams d N (4 * d)) (α v : EuclideanSpace ℝ (Fin d)) (hα : ‖α‖ = 1)
    {e w b qScore : ℝ} (he : 0 ≤ e) (hθe : θ.e = e • α) (hθpos : ∀ m, θ.pos m = (-e / 2) • α)
    (hθQK : θ.wQᵀ * θ.wK = Matrix.of fun i j ↦ (qScore ^ 2 * d) * (α i * α j))
    (hθV : θ.wV = Matrix.of fun i j ↦ α i * v j)
    (hθw1 : θ.w1 = Matrix.of fun (_ : Fin (4 * d)) j ↦ (|w| / Real.sqrt d) * α j)
    (hθw2 : θ.w2 = Matrix.of fun i (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α i)
    (hθb : θ.b = b) (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    linearAttnForwardLogit θ n seq =
      linearAttnLogit e w b (⟪v, α⟫_ℝ * qScore ^ 2 * Real.sqrt d / 4) (seq (Fin.last n.1)) := by
  have hmain :=
    linearAttnForwardLogit_eq_of_rankOne hd θ α v hα he hθe hθpos hθQK hθV hθw1 hθw2 hθb n seq
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  convert hmain using 2
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Forward-pass reduction matching `a = ⟨v, α⟩ qScore^2 d^(5/2) / 4` when `‖α‖ = 1` and
`W_Qᵀ W_K = (qScore^2 d^3) α αᵀ`. -/
theorem linearAttnForwardLogit_eq_of_d_cubed {d N : ℕ} (hd : 1 ≤ d)
    (θ : TransformerParams d N (4 * d)) (α v : EuclideanSpace ℝ (Fin d)) (hα : ‖α‖ = 1)
    {e w b qScore : ℝ} (he : 0 ≤ e) (hθe : θ.e = e • α) (hθpos : ∀ m, θ.pos m = (-e / 2) • α)
    (hθQK : θ.wQᵀ * θ.wK = Matrix.of fun i j ↦ (qScore ^ 2 * (d : ℝ) ^ 3) * (α i * α j))
    (hθV : θ.wV = Matrix.of fun i j ↦ α i * v j)
    (hθw1 : θ.w1 = Matrix.of fun (_ : Fin (4 * d)) j ↦ (|w| / Real.sqrt d) * α j)
    (hθw2 : θ.w2 = Matrix.of fun i (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α i)
    (hθb : θ.b = b) (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    linearAttnForwardLogit θ n seq =
      linearAttnLogit e w b (⟪v, α⟫_ℝ * qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) / 4)
        (seq (Fin.last n.1)) := by
  have hmain :=
    linearAttnForwardLogit_eq_of_rankOne hd θ α v hα he hθe hθpos hθQK hθV hθw1 hθw2 hθb n seq
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hrpow : (d : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt d = (d : ℝ) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; norm_num
  rw [hmain]; congr 1
  calc ⟪v, α⟫_ℝ * (qScore ^ 2 * (d : ℝ) ^ 3) / (4 * Real.sqrt d)
      = ⟪v, α⟫_ℝ * qScore ^ 2 * ((d : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt d) / (4 * Real.sqrt d) := by
        rw [hrpow]; ring
    _ = ⟪v, α⟫_ℝ * qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) / 4 := by
        field_simp [hsqrt_ne]

/-- Non-vacuity witness for the forward-pass bridge: every `(e, w, b, a)` with `0 ≤ e` and
`1 ≤ d` is realized by an explicit `TransformerParams d N (4 * d)` configuration. -/
theorem exists_transformerParams_linearAttnForwardLogit {d N : ℕ} (hd : 1 ≤ d)
    {e w b a : ℝ} (he : 0 ≤ e) :
    ∃ θ : TransformerParams d N (4 * d), ∀ (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2),
      linearAttnForwardLogit θ n seq = linearAttnLogit e w b a (seq (Fin.last n.1)) := by
  set α : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hα : ‖α‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hαα := sum_sq_of_norm_eq_one hα
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  set v : EuclideanSpace ℝ (Fin d) := (4 * Real.sqrt d * a) • α
  let θ : TransformerParams d N (4 * d) :=
    { e := e • α, pos := fun _ ↦ (-e / 2) • α
      wQ := Matrix.of fun i j ↦ α i * α j, wK := Matrix.of fun i j ↦ α i * α j
      wV := Matrix.of fun i j ↦ α i * v j
      w1 := Matrix.of fun (_ : Fin (4 * d)) j ↦ (|w| / Real.sqrt d) * α j
      w2 := Matrix.of fun i (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α i, b := b }
  refine ⟨θ, fun n seq ↦ ?_⟩
  have hQK : θ.wQᵀ * θ.wK = Matrix.of fun i j ↦ (1 : ℝ) * (α i * α j) := by
    ext i j; simp only [θ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    calc ∑ k : Fin d, α k * α i * (α k * α j)
        = (α i * α j) * ∑ k : Fin d, α k * α k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 1 * (α i * α j) := by rw [hαα]; ring
  have hmain :=
    linearAttnForwardLogit_eq_of_rankOne hd θ α v hα he rfl (fun _ ↦ rfl) hQK rfl rfl rfl rfl n seq
  have hva : ⟪v, α⟫_ℝ * 1 / (4 * Real.sqrt d) = a := by
    dsimp [v]
    rw [real_inner_smul_left, show ⟪α, α⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hα, one_pow]]
    field_simp [hsqrt_pos.ne']
  rwa [hva] at hmain

/-- Global forward-pass realization for all `e, w, b, a : ℝ` (without sign restriction on `e`)
when `1 ≤ d`, obtained via the signed unit vector `α_e = (if 0 ≤ e then 1 else -1) • e₀` so
`e • e₀ = |e| • α_e` with `0 ≤ |e|` and evenness `linearAttnLogit (-e) = linearAttnLogit e`. -/
theorem exists_transformerParams_linearAttnForwardLogit_all_e {d N : ℕ} (hd : 1 ≤ d)
    (e w b a : ℝ) :
    ∃ θ : TransformerParams d N (4 * d), ∀ (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2),
      linearAttnForwardLogit θ n seq = linearAttnLogit e w b a (seq (Fin.last n.1)) := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  set s : ℝ := if 0 ≤ e then 1 else -1
  set α : EuclideanSpace ℝ (Fin d) := s • e₀
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hα : ‖α‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul, PiLp.norm_single, norm_one]
  have he_smul : e • e₀ = |e| • α := by
    dsimp [α, s]; rw [smul_smul]; congr 1
    split_ifs with he
    · rw [abs_of_nonneg he, mul_one]
    · rw [abs_of_neg (not_le.mp he)]; ring
  have hpos_smul : (-e / 2) • e₀ = (-|e| / 2) • α := by
    dsimp [α, s]; rw [smul_smul]; congr 1
    split_ifs with he
    · rw [abs_of_nonneg he, mul_one]
    · rw [abs_of_neg (not_le.mp he)]; ring
  have hαα := sum_sq_of_norm_eq_one hα
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  set v : EuclideanSpace ℝ (Fin d) := (4 * Real.sqrt d * a) • α
  let θ : TransformerParams d N (4 * d) :=
    { e := e • e₀, pos := fun _ ↦ (-e / 2) • e₀
      wQ := Matrix.of fun i j ↦ α i * α j, wK := Matrix.of fun i j ↦ α i * α j
      wV := Matrix.of fun i j ↦ α i * v j
      w1 := Matrix.of fun (_ : Fin (4 * d)) j ↦ (|w| / Real.sqrt d) * α j
      w2 := Matrix.of fun i (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α i, b := b }
  refine ⟨θ, fun n seq ↦ ?_⟩
  have hQK : θ.wQᵀ * θ.wK = Matrix.of fun i j ↦ (1 : ℝ) * (α i * α j) := by
    ext i j; simp only [θ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    calc ∑ k : Fin d, α k * α i * (α k * α j)
        = (α i * α j) * ∑ k : Fin d, α k * α k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 1 * (α i * α j) := by rw [hαα]; ring
  have hmain := linearAttnForwardLogit_eq_of_rankOne hd θ α v hα (abs_nonneg e)
    he_smul (fun _ ↦ hpos_smul) hQK rfl rfl rfl rfl n seq
  have hva : ⟪v, α⟫_ℝ * 1 / (4 * Real.sqrt d) = a := by
    dsimp [v]
    rw [real_inner_smul_left, show ⟪α, α⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hα, one_pow]]
    field_simp [hsqrt_pos.ne']
  rw [hva] at hmain
  rw [hmain]
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
  · rw [abs_of_neg he, linearAttnLogit_neg_e]

/-- Concrete scaling counterexample on `d = 2, N = 1` with unit vector `α = (1/√2, 1/√2)`
(`α_i ∈ {±1}/√d`), `v = α`, `qScore = 1`, `e = 1, w = 0, b = 0`, and
`W_Qᵀ W_K = (qScore^2 d) α αᵀ`: `linearAttnForwardLogit` at `seq = ![1]` equals
`linearAttnLogit 1 0 0 (√2 / 4) 1` and is strictly unequal to
`linearAttnLogit 1 0 0 (2^(5/2) / 4) 1`. -/
theorem linearAttnForwardLogit_attnScalar_counterexample :
    let α : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let v : EuclideanSpace ℝ (Fin 2) := α
    let θ : TransformerParams 2 1 (4 * 2) :=
      { e := (1 : ℝ) • α, pos := fun _ ↦ (-(1 : ℝ) / 2) • α
        wQ := Matrix.of fun i j ↦ Real.sqrt 2 * (α i * α j)
        wK := Matrix.of fun i j ↦ Real.sqrt 2 * (α i * α j)
        wV := Matrix.of fun i j ↦ α i * v j
        w1 := Matrix.of fun (_ : Fin (4 * 2)) j ↦ (|(0 : ℝ)| / Real.sqrt 2) * α j
        w2 := Matrix.of fun i (_ : Fin (4 * 2)) ↦ ((0 : ℝ) / Real.sqrt 2) * α i
        b := 0 }
    ‖α‖ = 1 ∧
      (∀ i : Fin 2, α i = 1 / Real.sqrt 2 ∨ α i = -1 / Real.sqrt 2) ∧
      θ.wQᵀ * θ.wK = Matrix.of (fun i j ↦ ((1 : ℝ) ^ 2 * (2 : ℝ)) * (α i * α j)) ∧
      linearAttnForwardLogit θ 0 ![1] = linearAttnLogit 1 0 0 (Real.sqrt 2 / 4) 1 ∧
      linearAttnForwardLogit θ 0 ![1] ≠
        linearAttnLogit 1 0 0 ((2 : ℝ) ^ (5 / 2 : ℝ) / 4)
          ((![1] : Fin 1 → Fin 2) (Fin.last 0)) := by
  intro α v θ
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hα_sum : ∑ k : Fin 2, α k * α k = 1 := by
    rw [Fin.sum_univ_two]
    change (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1
    field_simp [hsqrt2_pos.ne']; linarith
  have hα_norm : ‖α‖ = 1 := by
    have hns : ‖α‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using hα_sum
    nlinarith [norm_nonneg α]
  have hα_pm : ∀ i : Fin 2, α i = 1 / Real.sqrt 2 ∨ α i = -1 / Real.sqrt 2 := by
    intro i; fin_cases i <;> exact Or.inl rfl
  have hQK : θ.wQᵀ * θ.wK = Matrix.of (fun i j ↦ ((1 : ℝ) ^ 2 * (2 : ℝ)) * (α i * α j)) := by
    ext i j
    simp only [θ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    calc ∑ k : Fin 2, Real.sqrt 2 * (α k * α i) * (Real.sqrt 2 * (α k * α j))
        = (Real.sqrt 2 * Real.sqrt 2) * (α i * α j) * ∑ k : Fin 2, α k * α k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((1 : ℝ) ^ 2 * (2 : ℝ)) * (α i * α j) := by rw [hsq2, hα_sum]; ring
  have hQK_cast : θ.wQᵀ * θ.wK =
      Matrix.of (fun i j ↦ ((1 : ℝ) ^ 2 * ((2 : ℕ) : ℝ)) * (α i * α j)) := by
    simpa using hQK
  have hfwd : linearAttnForwardLogit θ 0 ![1] = linearAttnLogit 1 0 0 (Real.sqrt 2 / 4) 1 := by
    have hm := linearAttnForwardLogit_eq_of_scaled_q (by omega : 1 ≤ 2) θ α v hα_norm
      (e := 1) (w := 0) (b := 0) (qScore := 1) (by norm_num) rfl (fun _ ↦ rfl)
      hQK_cast rfl (by ext; simp [θ]) (by ext; simp [θ]) rfl 0 ![1]
    have hvα : ⟪v, α⟫_ℝ = 1 := by dsimp [v]; rw [real_inner_self_eq_norm_sq, hα_norm, one_pow]
    simpa [hvα] using hm
  refine ⟨hα_norm, hα_pm, hQK, hfwd, ?_⟩
  rw [hfwd]
  change linearAttnLogit 1 0 0 (Real.sqrt 2 / 4) 1 ≠
    linearAttnLogit 1 0 0 ((2 : ℝ) ^ (5 / 2 : ℝ) / 4) 1
  rw [linearAttnLogit_one, linearAttnLogit_one, linearAttnShiftAbs_zero_w,
    linearAttnShiftAbs_zero_w, linearAttnEnergy_def, linearAttnEnergy_def]
  have hrpow : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_ofNat, ← Real.sqrt_eq_rpow]
    norm_num
  rw [hrpow]
  intro heq
  linarith

/-! ### Section 2: 4D and 3D population losses, optimal bias, and analyticity -/

/-- Population cross-entropy loss $L(e, w, b, a)$ over `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def linearAttnLoss4D (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (γ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
    logisticLoss ((2 * ((ω (n.1 + 1)).val : ℝ) - 1) *
      linearAttnLogit (γ 0) (γ 1) (γ 2) (γ 3) (ω n.1)) ∂(markovPathLaw p q hp hq)

/-- Unfolding identity for `linearAttnLoss4D`. -/
theorem linearAttnLoss4D_def (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (γ : EuclideanSpace ℝ (Fin 4)) :
    linearAttnLoss4D p q hp hq N γ =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
        logisticLoss ((2 * ((ω (n.1 + 1)).val : ℝ) - 1) *
          linearAttnLogit (γ 0) (γ 1) (γ 2) (γ 3) (ω n.1)) ∂(markovPathLaw p q hp hq) := rfl

/-- Equivalence of `linearAttnLoss4D` with the binary cross-entropy of `Real.sigmoid ∘ logit`. -/
theorem linearAttnLoss4D_eq_crossEntropy (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (γ : EuclideanSpace ℝ (Fin 4)) :
    linearAttnLoss4D p q hp hq N γ =
      -(1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
        (((ω (n.1 + 1)).val : ℝ) *
            Real.log (Real.sigmoid (linearAttnLogit (γ 0) (γ 1) (γ 2) (γ 3) (ω n.1))) +
          (1 - ((ω (n.1 + 1)).val : ℝ)) *
            Real.log (1 - Real.sigmoid (linearAttnLogit (γ 0) (γ 1) (γ 2) (γ 3) (ω n.1))))
        ∂(markovPathLaw p q hp hq) := by
  rw [linearAttnLoss4D_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hy : ((ω (n.1 + 1)).val : ℝ) = 0 ∨ ((ω (n.1 + 1)).val : ℝ) = 1 := by
    rcases (by omega : ω (n.1 + 1) = 0 ∨ ω (n.1 + 1) = 1) with h | h <;> simp [h]
  exact (crossEntropy_sigmoid_eq_logisticLoss hy).symm

/-- When `1 ≤ N`, `linearAttnLoss4D` reduces to `psi`. -/
theorem linearAttnLoss4D_eq_psi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 4)) :
    linearAttnLoss4D p q hp hq N γ =
      psi p q (linearAttnEnergy (γ 0) (γ 1) (γ 3))
        (γ 2 + linearAttnShiftAbs (γ 0) (γ 1) (γ 3) -
          linearAttnEnergy (γ 0) (γ 1) (γ 3) / 2) := by
  rw [linearAttnLoss4D_def]
  set E := linearAttnEnergy (γ 0) (γ 1) (γ 3)
  set S := linearAttnShiftAbs (γ 0) (γ 1) (γ 3)
  set B := γ 2 + S - E / 2
  have hterm : ∀ n : Fin N, ∫ ω : ℕ → Fin 2,
      logisticLoss ((2 * ((ω (n.1 + 1)).val : ℝ) - 1) *
        linearAttnLogit (γ 0) (γ 1) (γ 2) (γ 3) (ω n.1)) ∂(markovPathLaw p q hp hq) =
      psi p q E B := fun n ↦ by
    let F : Fin 2 × Fin 2 → ℝ := fun z ↦
      logisticLoss ((2 * (z.2.val : ℝ) - 1) * linearAttnLogit (γ 0) (γ 1) (γ 2) (γ 3) z.1)
    change ∫ ω : ℕ → Fin 2, F (ω n.1, ω (n.1 + 1)) ∂(markovPathLaw p q hp hq) = psi p q E B
    rw [markovPathLaw_eq_tauceti hp hq n.1 F, psi_def]
    have h00 : F (0, 0) = logisticLoss (-B) := by
      dsimp [F]; rw [linearAttnLogit_zero]; congr 1; dsimp [E, S, B]; ring
    have h01 : F (0, 1) = logisticLoss B := by
      dsimp [F]; rw [linearAttnLogit_zero]; congr 1; dsimp [E, S, B]; ring
    have h10 : F (1, 0) = logisticLoss (-(E + B)) := by
      dsimp [F]; rw [linearAttnLogit_one]; congr 1; dsimp [E, S, B]; ring
    have h11 : F (1, 1) = logisticLoss (E + B) := by
      dsimp [F]; rw [linearAttnLogit_one]; congr 1; dsimp [E, S, B]; ring
    rw [h00, h01, h10, h11]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-- Closed-form optimal bias $b_\ast(e, w, a)$. -/
noncomputable def linearAttnOptimalBias (p q e w a : ℝ) : ℝ :=
  optimalShift p q (linearAttnEnergy e w a) + linearAttnEnergy e w a / 2 - linearAttnShiftAbs e w a

/-- Unfolding identity for `linearAttnOptimalBias`. -/
theorem linearAttnOptimalBias_def (p q e w a : ℝ) :
    linearAttnOptimalBias p q e w a =
      optimalShift p q (linearAttnEnergy e w a) +
        linearAttnEnergy e w a / 2 - linearAttnShiftAbs e w a := rfl

/-- At `a = 0`, `linearAttnOptimalBias` reduces to `optimalBias2D`. -/
theorem linearAttnOptimalBias_zero_a (p q e w : ℝ) :
    linearAttnOptimalBias p q e w 0 = optimalBias2D p q e w := by
  rw [linearAttnOptimalBias_def, optimalBias2D_def, linearAttnEnergy_zero_a, linearAttnShiftAbs_def]
  rw [show e ^ 2 * w * |w * (1 + 0 * e ^ 2)| = e ^ 2 * w * |w| by ring_nf]; ring

/-- At `e = 0`, `linearAttnOptimalBias` equals `Real.log (p / q)`. -/
theorem linearAttnOptimalBias_zero_e {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (w a : ℝ) :
    linearAttnOptimalBias p q 0 w a = Real.log (p / q) := by
  rw [linearAttnOptimalBias_def, linearAttnEnergy_zero_e, linearAttnShiftAbs_zero_e,
    optimalShift_zero hp hq]; ring

/-- For fixed `(e, w, a)` and `1 ≤ N`, `linearAttnOptimalBias` globally minimizes `b ↦ L_4D`. -/
theorem isMinOn_linearAttnLoss4D_bias {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (e w a : ℝ) :
    IsMinOn (fun b : ℝ ↦ linearAttnLoss4D p q hp hq N !₂[e, w, b, a]) Set.univ
      (linearAttnOptimalBias p q e w a) := by
  intro b _
  change linearAttnLoss4D p q hp hq N !₂[e, w, linearAttnOptimalBias p q e w a, a] ≤
    linearAttnLoss4D p q hp hq N !₂[e, w, b, a]
  rw [linearAttnLoss4D_eq_psi hp hq hN, linearAttnLoss4D_eq_psi hp hq hN]
  change psi p q (linearAttnEnergy e w a)
      (linearAttnOptimalBias p q e w a + linearAttnShiftAbs e w a - linearAttnEnergy e w a / 2) ≤
    psi p q (linearAttnEnergy e w a) (b + linearAttnShiftAbs e w a - linearAttnEnergy e w a / 2)
  rw [show linearAttnOptimalBias p q e w a + linearAttnShiftAbs e w a - linearAttnEnergy e w a / 2 =
      optimalShift p q (linearAttnEnergy e w a) by rw [linearAttnOptimalBias_def]; ring]
  exact isMinOn_psi_optimalShift hp hq (linearAttnEnergy e w a) (Set.mem_univ _)

/-- Uniqueness of the optimal bias for `linearAttnLoss4D` when `1 ≤ N`. -/
theorem linearAttnLoss4D_eq_optimalBias_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (e w b a : ℝ) :
    linearAttnLoss4D p q hp hq N !₂[e, w, b, a] =
        linearAttnLoss4D p q hp hq N !₂[e, w, linearAttnOptimalBias p q e w a, a] ↔
      b = linearAttnOptimalBias p q e w a := by
  rw [linearAttnLoss4D_eq_psi hp hq hN, linearAttnLoss4D_eq_psi hp hq hN]
  change psi p q (linearAttnEnergy e w a)
      (b + linearAttnShiftAbs e w a - linearAttnEnergy e w a / 2) =
      psi p q (linearAttnEnergy e w a)
        (linearAttnOptimalBias p q e w a + linearAttnShiftAbs e w a -
          linearAttnEnergy e w a / 2) ↔
    b = linearAttnOptimalBias p q e w a
  rw [show linearAttnOptimalBias p q e w a + linearAttnShiftAbs e w a - linearAttnEnergy e w a / 2 =
      optimalShift p q (linearAttnEnergy e w a) by rw [linearAttnOptimalBias_def]; ring,
    psi_eq_optimalShift_iff hp hq (linearAttnEnergy e w a), linearAttnOptimalBias_def]
  constructor <;> intro h <;> linarith

/-- Reduced 3D population loss $L(e, w, a) = L(e, w, b_\ast(e, w, a), a)$. -/
noncomputable def linearAttnLoss3D (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  linearAttnLoss4D p q hp hq N !₂[θ 0, θ 1, linearAttnOptimalBias p q (θ 0) (θ 1) (θ 2), θ 2]

/-- Unfolding identity for `linearAttnLoss3D`. -/
theorem linearAttnLoss3D_def (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (θ : EuclideanSpace ℝ (Fin 3)) :
    linearAttnLoss3D p q hp hq N θ =
      linearAttnLoss4D p q hp hq N
        !₂[θ 0, θ 1, linearAttnOptimalBias p q (θ 0) (θ 1) (θ 2), θ 2] := rfl

/-- Cancellation of the non-smooth shift: `linearAttnLoss3D = phi ∘ linearAttnEnergy`. -/
theorem linearAttnLoss3D_eq_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 3)) :
    linearAttnLoss3D p q hp hq N θ = phi p q (linearAttnEnergy (θ 0) (θ 1) (θ 2)) := by
  rw [linearAttnLoss3D_def, linearAttnLoss4D_eq_psi hp hq hN, phi_def]
  change psi p q (linearAttnEnergy (θ 0) (θ 1) (θ 2))
      (linearAttnOptimalBias p q (θ 0) (θ 1) (θ 2) +
        linearAttnShiftAbs (θ 0) (θ 1) (θ 2) - linearAttnEnergy (θ 0) (θ 1) (θ 2) / 2) = _
  rw [linearAttnOptimalBias_def]; ring_nf

/-- `linearAttnLoss3D` is real-analytic on the complement of `{w = 0}`. -/
theorem analyticOnNhd_linearAttnLoss3D_off_w_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    AnalyticOnNhd ℝ (linearAttnLoss3D p q hp hq N) {θ : EuclideanSpace ℝ (Fin 3) | θ 1 ≠ 0} := by
  by_cases hN : 1 ≤ N
  · intro θ hθ
    have hc : ∀ i : Fin 3, AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) θ := fun i ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).analyticAt θ
    have hE_an : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
        linearAttnEnergy (x 0) (x 1) (x 2)) θ := by
      rcases lt_or_gt_of_ne hθ with hneg | hpos
      · have hev : (fun x : EuclideanSpace ℝ (Fin 3) ↦ linearAttnEnergy (x 0) (x 1) (x 2)) =ᶠ[𝓝 θ]
            fun x ↦ x 0 ^ 2 * (1 + x 2 * x 0 ^ 2) * (1 - 2 * x 1 ^ 2) := by
          filter_upwards [(hc 1).continuousAt.eventually (gt_mem_nhds hneg)] with x hx
          rw [linearAttnEnergy_def, abs_of_neg hx]; ring
        exact ((((hc 0).pow 2).mul (analyticAt_const.add ((hc 2).mul ((hc 0).pow 2)))).mul
          (analyticAt_const.sub (analyticAt_const.mul ((hc 1).pow 2)))).congr hev.symm
      · have hev : (fun x : EuclideanSpace ℝ (Fin 3) ↦ linearAttnEnergy (x 0) (x 1) (x 2)) =ᶠ[𝓝 θ]
            fun x ↦ x 0 ^ 2 * (1 + x 2 * x 0 ^ 2) * (1 + 2 * x 1 ^ 2) := by
          filter_upwards [(hc 1).continuousAt.eventually (lt_mem_nhds hpos)] with x hx
          rw [linearAttnEnergy_def, abs_of_pos hx]; ring
        exact ((((hc 0).pow 2).mul (analyticAt_const.add ((hc 2).mul ((hc 0).pow 2)))).mul
          (analyticAt_const.add (analyticAt_const.mul ((hc 1).pow 2)))).congr hev.symm
    exact ((analyticOnNhd_phi hp hq _ (Set.mem_univ _)).comp hE_an).congr
      (Filter.Eventually.of_forall fun x ↦ (linearAttnLoss3D_eq_phi hp hq hN x).symm)
  · have hN0 : N = 0 := by omega
    subst hN0; intro θ _
    rw [show linearAttnLoss3D p q hp hq 0 = fun _ ↦ 0 by
      ext x; simp [linearAttnLoss3D_def, linearAttnLoss4D_def]]
    exact analyticAt_const

/-- On the 2D `ea`-plane (`w = 0`), `(e, a) ↦ linearAttnLoss3D p q hp hq N !₂[e, 0, a]` is
globally real-analytic on `Set.univ : Set (EuclideanSpace ℝ (Fin 2))`. -/
theorem analyticOnNhd_linearAttnLoss3D_eaPlane {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    AnalyticOnNhd ℝ
      (fun ea : EuclideanSpace ℝ (Fin 2) ↦ linearAttnLoss3D p q hp hq N !₂[ea 0, 0, ea 1])
      Set.univ := by
  by_cases hN : 1 ≤ N
  · intro ea _
    have hc : ∀ i : Fin 2, AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ea := fun i ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt ea
    have hE_an : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x 0 ^ 2 * (1 + x 1 * x 0 ^ 2)) ea :=
      ((hc 0).pow 2).mul (analyticAt_const.add ((hc 1).mul ((hc 0).pow 2)))
    refine ((analyticOnNhd_phi hp hq _ (Set.mem_univ _)).comp hE_an).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change phi p q (x 0 ^ 2 * (1 + x 1 * x 0 ^ 2)) = linearAttnLoss3D p q hp hq N !₂[x 0, 0, x 1]
    rw [linearAttnLoss3D_eq_phi hp hq hN]; congr 1
    change _ = linearAttnEnergy (x 0) 0 (x 1); rw [linearAttnEnergy_def]; ring
  · have hN0 : N = 0 := by omega
    subst hN0; intro ea _
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        linearAttnLoss3D p q hp hq 0 !₂[x 0, 0, x 1]) = fun _ ↦ 0 by
      ext x; simp [linearAttnLoss3D_def, linearAttnLoss4D_def]]
    exact analyticAt_const

/-! ### Section 3: Exact 3D gradient computation and global differentiability -/

/-- Predicted conditional probability $\phi_1 = \sigma(\mathrm{logit}_1)$ at the optimal bias. -/
noncomputable def attnPhiOne (p q e w a : ℝ) : ℝ :=
  Real.sigmoid (linearAttnLogit e w (linearAttnOptimalBias p q e w a) a 1)

/-- Predicted conditional probability $\phi_0 = \sigma(\mathrm{logit}_0)$ at the optimal bias. -/
noncomputable def attnPhiZero (p q e w a : ℝ) : ℝ :=
  Real.sigmoid (linearAttnLogit e w (linearAttnOptimalBias p q e w a) a 0)

/-- Residual linear slope $f_1 = 1 - p - q - \phi_1 + \phi_0$ at the optimal bias. -/
noncomputable def attnF1 (p q e w a : ℝ) : ℝ :=
  1 - p - q - attnPhiOne p q e w a + attnPhiZero p q e w a

/-- Residual offset $f_2 = p - \phi_0$ at the optimal bias. -/
noncomputable def attnF2 (p q e w a : ℝ) : ℝ :=
  p - attnPhiZero p q e w a

/-- Simplified form of `attnPhiOne` in terms of `linearAttnEnergy` and `optimalShift`. -/
theorem attnPhiOne_eq (p q e w a : ℝ) :
    attnPhiOne p q e w a =
      Real.sigmoid (linearAttnEnergy e w a + optimalShift p q (linearAttnEnergy e w a)) := by
  rw [attnPhiOne, linearAttnLogit_one, linearAttnOptimalBias_def]; congr 1; ring

/-- Simplified form of `attnPhiZero` in terms of `optimalShift`. -/
theorem attnPhiZero_eq (p q e w a : ℝ) :
    attnPhiZero p q e w a = Real.sigmoid (optimalShift p q (linearAttnEnergy e w a)) := by
  rw [attnPhiZero, linearAttnLogit_zero, linearAttnOptimalBias_def]; congr 1; ring

/-- First-order optimal-bias identity $\pi_1 f_1 + f_2 = 0$. -/
theorem piOne_mul_attnF1_add_attnF2 {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w a : ℝ) :
    piOne p q * attnF1 p q e w a + attnF2 p q e w a = 0 := by
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq (linearAttnEnergy e w a)
  rw [deriv_psi_shift, ← attnPhiZero_eq p q e w a, ← attnPhiOne_eq p q e w a] at hopt
  dsimp [attnF1, attnF2]; simp only [piZero_def, piOne_def] at hopt ⊢
  field_simp at hopt ⊢; linear_combination -hopt

/-- Identity relating $-\mathbb{E}[(f_1 X + f_2)(X - 1/2)]$ to `deriv (phi p q) E`. -/
theorem neg_integral_attnF_eq_deriv_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w a : ℝ) :
    -(∫ x : Fin 2, (attnF1 p q e w a * (x.val : ℝ) + attnF2 p q e w a) *
        ((x.val : ℝ) - 1 / 2) ∂(stationaryMeasure p q hp hq)) =
      deriv (phi p q) (linearAttnEnergy e w a) := by
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hsum := piZero_add_piOne hpq
  have hstat := piOne_mul_attnF1_add_attnF2 hp hq e w a
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [Fin.isValue, smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one,
    Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add, zero_sub, Fin.val_one, Nat.cast_one,
    mul_one]
  rw [← piZero_def, ← piOne_def, deriv_phi hp hq (linearAttnEnergy e w a), ← attnPhiZero_eq]
  dsimp [attnF2] at hstat ⊢
  linear_combination (-(1 / 2 : ℝ)) * hstat - ((1 / 2 : ℝ) * (p - attnPhiZero p q e w a)) * hsum

/-- Explicit gradient vector $\nabla E(e, w, a)$ of `linearAttnEnergy`. -/
noncomputable def linearAttnEnergyGrad (e w a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * e * (1 + 2 * a * e ^ 2) * (1 + 2 * w * |w|),
    4 * e ^ 2 * (1 + a * e ^ 2) * |w|,
    e ^ 4 * (1 + 2 * w * |w|)]

/-- Unfolding identity for `linearAttnEnergyGrad`. -/
theorem linearAttnEnergyGrad_def (e w a : ℝ) :
    linearAttnEnergyGrad e w a =
      !₂[2 * e * (1 + 2 * a * e ^ 2) * (1 + 2 * w * |w|),
        4 * e ^ 2 * (1 + a * e ^ 2) * |w|, e ^ 4 * (1 + 2 * w * |w|)] := rfl

/-- `linearAttnEnergy` has gradient `linearAttnEnergyGrad` everywhere on `ℝ^3`. -/
theorem hasGradientAt_linearAttnEnergy (θ : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ linearAttnEnergy (x 0) (x 1) (x 2))
      (linearAttnEnergyGrad (θ 0) (θ 1) (θ 2)) θ := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) p0 θ := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) p1 θ := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) p2 θ := p2.hasFDerivAt
  have hsq0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2) ((2 * θ 0) • p0) θ :=
    (hp0.pow 2).congr_fderiv (by apply ContinuousLinearMap.ext; intro v; simp [pow_one])
  have h1a : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + x 2 * x 0 ^ 2)
      ((θ 0 ^ 2) • p2 + (θ 2 * (2 * θ 0)) • p0) θ :=
    ((hasFDerivAt_const (1 : ℝ) θ).add (hp2.mul hsq0)).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; simp; ring)
  have h2w : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + 2 * (x 1 * |x 1|))
      ((4 * |θ 1|) • p1) θ := by
    have hmul := ((hasDerivAt_mul_abs (θ 1)).comp_hasFDerivAt θ hp1).const_mul (2 : ℝ)
    exact ((hasFDerivAt_const (1 : ℝ) θ).add hmul).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; simp; ring)
  have htot : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      x 0 ^ 2 * (1 + x 2 * x 0 ^ 2) * (1 + 2 * (x 1 * |x 1|)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (linearAttnEnergyGrad (θ 0) (θ 1) (θ 2))) θ := by
    refine ((hsq0.mul h1a).mul h2w).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
      p0, p1, p2, PiLp.proj_apply, linearAttnEnergyGrad_def]
    change _ = v 0 * (2 * θ 0 * (1 + 2 * θ 2 * θ 0 ^ 2) * (1 + 2 * θ 1 * |θ 1|)) +
        v 1 * (4 * θ 0 ^ 2 * (1 + θ 2 * θ 0 ^ 2) * |θ 1|) +
        v 2 * (θ 0 ^ 4 * (1 + 2 * θ 1 * |θ 1|))
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [linearAttnEnergy_def]; ring

/-- Gradient of `linearAttnLoss3D` in envelope-derivative form `Φ'(E) • ∇E`. -/
theorem hasGradientAt_linearAttnLoss3D_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (linearAttnLoss3D p q hp hq N)
      (deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2)) •
        linearAttnEnergyGrad (θ 0) (θ 1) (θ 2)) θ := by
  have hphi := (hasDerivAt_phi hp hq (linearAttnEnergy (θ 0) (θ 1) (θ 2))).congr_deriv
    (deriv_phi hp hq (linearAttnEnergy (θ 0) (θ 1) (θ 2))).symm
  have hchain := hphi.comp_hasFDerivAt θ (hasGradientAt_linearAttnEnergy θ).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hchain.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ linearAttnLoss3D_eq_phi hp hq hN x)

/-- Exact closed-form gradient of `linearAttnLoss3D` matching the Bernoulli expectation
representation in terms of `attnF1` and `attnF2`. -/
theorem hasGradientAt_linearAttnLoss3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 3)) :
    let e := θ 0; let w := θ 1; let a := θ 2
    let m := -(∫ x : Fin 2, (attnF1 p q e w a * (x.val : ℝ) + attnF2 p q e w a) *
      ((x.val : ℝ) - 1 / 2) ∂(stationaryMeasure p q hp hq))
    HasGradientAt (linearAttnLoss3D p q hp hq N)
      !₂[m * (2 * e * (1 + a * e ^ 2) * (1 + 2 * w * |w|)) +
          m * (2 * e ^ 3 * a * (1 + 2 * w * |w|)),
        m * (2 * e ^ 2 * (1 + a * e ^ 2) * (|w| + Real.sign w * w)),
        m * (e ^ 4 * (1 + 2 * w * |w|))] θ := by
  intro e w a m
  have hm : m = deriv (phi p q) (linearAttnEnergy e w a) :=
    neg_integral_attnF_eq_deriv_phi hp hq e w a
  have hsign : |w| + Real.sign w * w = 2 * |w| := by
    rcases lt_trichotomy w 0 with hlt | hw0 | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · simp [hw0]
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  convert hasGradientAt_linearAttnLoss3D_phi hp hq hN θ using 1
  ext i; fin_cases i
  · change m * (2 * e * (1 + a * e ^ 2) * (1 + 2 * w * |w|)) +
        m * (2 * e ^ 3 * a * (1 + 2 * w * |w|)) =
      deriv (phi p q) (linearAttnEnergy e w a) * (2 * e * (1 + 2 * a * e ^ 2) * (1 + 2 * w * |w|))
    rw [hm]; ring
  · change m * (2 * e ^ 2 * (1 + a * e ^ 2) * (|w| + Real.sign w * w)) =
      deriv (phi p q) (linearAttnEnergy e w a) * (4 * e ^ 2 * (1 + a * e ^ 2) * |w|)
    rw [hm, hsign]; ring
  · change m * (e ^ 4 * (1 + 2 * w * |w|)) =
      deriv (phi p q) (linearAttnEnergy e w a) * (e ^ 4 * (1 + 2 * w * |w|))
    rw [hm]

/-- `linearAttnLoss3D` is globally Fréchet differentiable on `ℝ^3`. -/
theorem differentiable_linearAttnLoss3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    Differentiable ℝ (linearAttnLoss3D p q hp hq N) := by
  by_cases hN : 1 ≤ N
  · exact fun θ ↦ (hasGradientAt_linearAttnLoss3D_phi hp hq hN θ).differentiableAt
  · have hN0 : N = 0 := by omega
    subst hN0
    rw [show linearAttnLoss3D p q hp hq 0 = fun _ ↦ 0 by
      ext x; simp [linearAttnLoss3D_def, linearAttnLoss4D_def]]
    exact differentiable_const 0

end Papers.arxiv_2406_03072
