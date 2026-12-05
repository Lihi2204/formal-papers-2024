module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2411_01420.LowMemoryBounds
public import Papers.arxiv_2411_01420.MainAlgorithm
public import Papers.arxiv_2411_01420.SampleComplexity

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Log

/-!
# Appendix A Low-Memory Perturbation Analysis, Theorem A.2, and Implementation Tradeoffs

Formalizes the perturbation and concentration analysis of Algorithm 2 (`the_algorithm_low_mem`,
Appendix A, `main.tex:785-873`) of Pulkit Sinha, *Dimension Independent and Computationally
Efficient Shadow Tomography* (`arXiv:2411.01420`):

- **Exact projector second-order bound (repairing `main.tex:791`)**: using the exact projector
  exponential $e^{-i \theta P} = I + (e^{-i\theta} - 1) P$, we prove
  $\|e^{i\theta P} B e^{-i\theta P} - B - i\theta [P, B]\| \le 2 \theta^2 \|B\|$ for **all**
  $\theta \in \mathbb{R}$, without requiring $\|(\lambda_j / n) M_j\| \le 1$.
- **Fourier MGF martingale & sum-of-squares bounds (`main.tex:815-853`)**: elementary symmetric
  MGF bound $\sum_l f(l) e^{t l} \le e^{t^2 K^2}$, recursive martingale concentration, and
  sum-of-squares Markov tail.
- **Theorem A.2 (`thm_smpl_cmpl_low_mem`, `main.tex:796-855`)** and **Simultaneous Corollary
  (`cor_low_mem`, `main.tex:857`)**: $O(\frac{\sqrt{m}}{\epsilon^2} \log \frac{m}{\delta})$
  sample complexity for Algorithm 2 with $O(m \log n)$ read-once ancilla memory.
- **Section A.3 (`main.tex:859-873`)**: complexity formulas and explicit MSB bit-flip
  non-robustness theorem (`algo2Estimate_msb_flip_jump`).

## Main results

- `algo2PhaseKickbackUnitary_projector_eq`, `norm_exp_conj_projector_sub_le`,
  `expectVal_algo2PhaseKickback_sub_bound`, `algo2PerturbedState_expectVal_sub_le`:
  unconditional projector perturbation bounds for all $\theta \in \mathbb{R}$.
- `fourier_mgf_le`, `algo2_first_order_martingale_tail`, `algo2_second_order_sum_sq_tail`:
  Fourier MGF martingale and sum-of-squares concentration.
- `thm_smpl_cmpl_low_mem`, `cor_low_mem`: Theorem A.2 and simultaneous corollary.
- `algo2Estimate_msb_flip_jump`: explicit MSB measurement-noise non-robustness theorem.
-/

public section

noncomputable section

open Cslib.Quantum Cslib.Probability.PMF Matrix TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2411_01420

/-! ### Unconditional Projector Second-Order Bound (Repairing `main.tex:791`) -/

section ProjectorPerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact closed form of `exp((-i * θ) • P)` for an orthogonal projector `P`:
$e^{-i\theta P} = I + (e^{-i\theta} - 1) P$. -/
theorem algo2PhaseKickbackUnitary_projector_eq {P : Matrix ι ι ℂ} (hP : IsProjector P) (θ : ℝ) :
    algo2PhaseKickbackUnitary P θ = 1 + (Complex.exp (-Complex.I * (θ : ℂ)) - 1) • P := by
  set c : ℂ := -Complex.I * (θ : ℂ)
  have hpow : ∀ k : ℕ, (c • P) ^ (k + 1) = (c ^ (k + 1)) • P := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, hP.mul_self, ← pow_succ]
  have hC : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : Matrix ι ι ℂ) (k : ℕ), ‖Y ^ k‖ ≤ C * ‖Y‖ ^ k := by
    refine ⟨max 1 ‖(1 : Matrix ι ι ℂ)‖, le_max_left _ _, fun Y k ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
      calc
        ‖Y ^ (k + 1)‖ ≤ ‖Y‖ ^ (k + 1) := norm_pow_le' Y (Nat.succ_pos k)
        _ = 1 * ‖Y‖ ^ (k + 1) := (one_mul _).symm
        _ ≤ max 1 ‖(1 : Matrix ι ι ℂ)‖ * ‖Y‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hsummM : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (c • P) ^ k := by
    obtain ⟨C, _, hC_le⟩ := hC
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial ‖c • P‖).mul_left C))
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc
      (k.factorial : ℝ)⁻¹ * ‖(c • P) ^ k‖
        ≤ (k.factorial : ℝ)⁻¹ * (C * ‖c • P‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hC_le _ k) (by positivity)
      _ = C * (‖c • P‖ ^ k / (k.factorial : ℝ)) := by ring
  have hsummC : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * c ^ k := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial ‖c‖))
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, inv_mul_eq_div]
  have hexpM : NormedSpace.exp (c • P) =
      1 + ∑' k : ℕ, ((((k + 1).factorial : ℂ)⁻¹) * c ^ (k + 1)) • P := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    rw [hsummM.tsum_eq_zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, hpow, smul_smul]
  have hexpC : Complex.exp c - 1 = ∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have h1 := hsummC.tsum_eq_zero_add
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul] at h1 ⊢
    rw [h1, add_sub_cancel_left]
  rw [algo2PhaseKickbackUnitary_eq_exp, hexpM, hexpC]
  congr 1
  ext i j
  have hs1 : Summable fun k : ℕ ↦ ((((k + 1).factorial : ℂ)⁻¹) * c ^ (k + 1)) • P := by
    have h := hsummM.comp_injective Nat.succ_injective
    exact h.congr fun k ↦ by simp [hpow, smul_smul]
  let evL : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev := evL.toContinuousLinearMap.map_tsum hs1
  have hev' : (∑' k : ℕ, ((((k + 1).factorial : ℂ)⁻¹) * c ^ (k + 1)) • P) i j =
      ∑' k : ℕ, ((((k + 1).factorial : ℂ)⁻¹) * c ^ (k + 1)) * P i j := hev
  rw [hev', Matrix.smul_apply, smul_eq_mul, tsum_mul_right]

/-- Elementary complex-exponential Taylor bounds holding for **all** real $\theta \in \mathbb{R}$:
$\|e^{i\theta} - 1\| \le |\theta|$ and $\|e^{i\theta} - 1 - i\theta\| \le \theta^2 / 2$. -/
private lemma norm_exp_I_sub_bounds (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| ∧
      ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦ by
    have hmono : MonotoneOn (fun x : ℝ ↦ x - Real.sin x) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_sin).continuousOn
        ((differentiable_id.sub Real.differentiable_sin).differentiableOn)
        (fun x _ ↦ by
          have hd : HasDerivAt (fun x : ℝ ↦ x - Real.sin x) (1 - Real.cos x) x :=
            (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
          rw [hd.deriv]; linarith [Real.cos_le_one x])
    simpa using hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) ht ht
  have h2 : ∀ t : ℝ, 0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ t ^ 2 / 2 := fun t ↦ by
    refine ⟨by linarith [Real.cos_le_one t], ?_⟩
    suffices hnn : ∀ u : ℝ, 0 ≤ u → 1 - Real.cos u ≤ u ^ 2 / 2 by
      by_cases ht : 0 ≤ t
      · exact hnn t ht
      · have := hnn (-t) (by linarith)
        simpa [Real.cos_neg, neg_sq] using this
    intro u hu
    have hmono : MonotoneOn (fun x : ℝ ↦ x ^ 2 / 2 - (1 - Real.cos x)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_pow 2).div_const 2).sub
          (continuous_const.sub Real.continuous_cos)).continuousOn
        ((((differentiable_pow 2).div_const 2).sub
          (differentiable_const 1 |>.sub Real.differentiable_cos)).differentiableOn)
        (fun x hx ↦ by
          have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
          have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - (1 - Real.cos x)) (x - Real.sin x) x := by
            have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
              have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
              convert this using 1; ring
            have hd2 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - Real.cos x) (Real.sin x) x := by
              have := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
              convert this using 1; ring
            exact hd1.sub hd2
          rw [hd.deriv]
          exact h1 x hx0)
    have h0 := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hu hu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.cos_zero,
      sub_self] at h0
    linarith
  have heuler : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  constructor
  · have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
      rw [heuler, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add,
        Complex.one_im, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hle := (h2 θ).2
      nlinarith
    exact le_of_sq_le_sq hsq (abs_nonneg θ)
  · have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ^ 2 ≤
        (θ ^ 2 / 2) ^ 2 := by
      rw [heuler, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add,
        Complex.one_im, zero_mul, sub_self, add_zero, one_mul]
      suffices hnn : ∀ u : ℝ, 0 ≤ u →
          (Real.cos u - 1) * (Real.cos u - 1) + (Real.sin u - u) * (Real.sin u - u) ≤
            (u ^ 2 / 2) ^ 2 by
        by_cases hθ : 0 ≤ θ
        · exact hnn θ hθ
        · have := hnn (-θ) (by linarith)
          simp only [Real.cos_neg, Real.sin_neg, neg_sq] at this
          linarith
      intro u hu
      have hmono : MonotoneOn
          (fun x : ℝ ↦ x ^ 4 / 4 - ((Real.cos x - 1) ^ 2 + (Real.sin x - x) ^ 2)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          ((((continuous_pow 4).div_const 4).sub
            (((Real.continuous_cos.sub continuous_const).pow 2).add
              ((Real.continuous_sin.sub continuous_id).pow 2)))).continuousOn
          ((((differentiable_pow 4).div_const 4).sub
            (((Real.differentiable_cos.sub (differentiable_const 1)).pow 2).add
              ((Real.differentiable_sin.sub differentiable_id).pow 2)))).differentiableOn
          (fun x hx ↦ by
            have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
            have hd : HasDerivAt
                (fun x : ℝ ↦ x ^ 4 / 4 - ((Real.cos x - 1) ^ 2 + (Real.sin x - x) ^ 2))
                (x ^ 3 - 2 * x * (1 - Real.cos x)) x := by
              have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) (x ^ 3) x := by
                have := (hasDerivAt_pow 4 x).div_const (4 : ℝ)
                convert this using 1; ring
              have hd2_in : HasDerivAt (fun x : ℝ ↦ Real.cos x - 1) (-Real.sin x) x :=
                (Real.hasDerivAt_cos x).sub_const (1 : ℝ)
              have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.cos x - 1) ^ 2)
                  (2 * (Real.cos x - 1) * (-Real.sin x)) x := by
                have := hd2_in.pow 2
                convert this using 1; ring
              have hd3_in : HasDerivAt (fun x : ℝ ↦ Real.sin x - x) (Real.cos x - 1) x :=
                (Real.hasDerivAt_sin x).sub (hasDerivAt_id x)
              have hd3 : HasDerivAt (fun x : ℝ ↦ (Real.sin x - x) ^ 2)
                  (2 * (Real.sin x - x) * (Real.cos x - 1)) x := by
                have := hd3_in.pow 2
                convert this using 1; ring
              convert hd1.sub (hd2.add hd3) using 1
              ring
            rw [hd.deriv]
            have := (h2 x).2
            nlinarith)
      have h0 := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hu hu
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.cos_zero,
        sub_self, Real.sin_zero, add_zero] at h0
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)

/-- **Unconditional projector second-order bound (repairing `main.tex:791`)**: for any orthogonal
projector `P`, any matrix `B`, and **any** real angle $\theta \in \mathbb{R}$ (with no
$|\theta| \le 1$ restriction),
$\|e^{i\theta P} B e^{-i\theta P} - B - i\theta [P, B]\| \le 2 \theta^2 \|B\|$. -/
theorem norm_exp_conj_projector_sub_le {P : Matrix ι ι ℂ} (hP : IsProjector P)
    (B : Matrix ι ι ℂ) (θ : ℝ) :
    ‖(algo2PhaseKickbackUnitary P θ)ᴴ * B * algo2PhaseKickbackUnitary P θ - B -
        (Complex.I * (θ : ℂ)) • commutator P B‖ ≤ 2 * θ ^ 2 * ‖B‖ := by
  set u : ℂ := Complex.exp (-Complex.I * (θ : ℂ)) - 1
  have hU : algo2PhaseKickbackUnitary P θ = 1 + u • P :=
    algo2PhaseKickbackUnitary_projector_eq hP θ
  have hUh : (algo2PhaseKickbackUnitary P θ)ᴴ = 1 + (star u) • P := by
    rw [hU, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hP.isHermitian.eq]
  have hstar_u : star u = Complex.exp (Complex.I * (θ : ℂ)) - 1 := by
    simp only [u, star_sub, star_one, Complex.star_def, ← Complex.exp_conj]
    simp
  have hdecomp : (algo2PhaseKickbackUnitary P θ)ᴴ * B * algo2PhaseKickbackUnitary P θ - B -
        (Complex.I * (θ : ℂ)) • commutator P B =
      (star u - Complex.I * (θ : ℂ)) • (P * B) +
        (u + Complex.I * (θ : ℂ)) • (B * P) +
        (star u * u) • (P * B * P) := by
    rw [hUh, hU, commutator_eq]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_add, sub_smul, add_smul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm u (star u)]
    abel
  have hP_norm : ‖P‖ ≤ 1 := l2_opNorm_le_one_of_isPOVMElement hP.isPOVMElement
  obtain ⟨hb1, hb2⟩ := norm_exp_I_sub_bounds θ
  have hsu1 : ‖star u‖ ≤ |θ| := by rwa [hstar_u]
  have hu1 : ‖u‖ ≤ |θ| := by rw [← norm_star]; exact hsu1
  have hsu2 : ‖star u - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by rwa [hstar_u]
  have hu2 : ‖u + Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
    have hst : star (u + Complex.I * (θ : ℂ)) = star u - Complex.I * (θ : ℂ) := by
      simp [sub_eq_add_neg]
    rw [← norm_star, hst]
    exact hsu2
  have hPB : ‖P * B‖ ≤ ‖B‖ := (norm_mul_le P B).trans (by nlinarith [norm_nonneg B])
  have hBP : ‖B * P‖ ≤ ‖B‖ := (norm_mul_le B P).trans (by nlinarith [norm_nonneg B])
  have hPBP : ‖P * B * P‖ ≤ ‖B‖ :=
    (norm_mul_le (P * B) P).trans
      ((mul_le_mul_of_nonneg_right hPB (norm_nonneg P)).trans (by nlinarith [norm_nonneg B]))
  rw [hdecomp]
  calc
    ‖(star u - Complex.I * (θ : ℂ)) • (P * B) + (u + Complex.I * (θ : ℂ)) • (B * P) +
        (star u * u) • (P * B * P)‖
      ≤ ‖(star u - Complex.I * (θ : ℂ)) • (P * B) + (u + Complex.I * (θ : ℂ)) • (B * P)‖ +
          ‖(star u * u) • (P * B * P)‖ := norm_add_le _ _
    _ ≤ ‖(star u - Complex.I * (θ : ℂ)) • (P * B)‖ + ‖(u + Complex.I * (θ : ℂ)) • (B * P)‖ +
          ‖(star u * u) • (P * B * P)‖ := by gcongr; exact norm_add_le _ _
    _ = ‖star u - Complex.I * (θ : ℂ)‖ * ‖P * B‖ + ‖u + Complex.I * (θ : ℂ)‖ * ‖B * P‖ +
          ‖star u‖ * ‖u‖ * ‖P * B * P‖ := by
        simp only [norm_smul, norm_mul]
    _ ≤ (θ ^ 2 / 2) * ‖B‖ + (θ ^ 2 / 2) * ‖B‖ + (|θ| * |θ|) * ‖B‖ := by gcongr
    _ = 2 * θ ^ 2 * ‖B‖ := by
        have : |θ| * |θ| = θ ^ 2 := by rw [← sq, sq_abs]
        rw [this]; ring

/-- Single-step expectation perturbation for Algorithm 2 (`main.tex:787-791`), valid for **all**
$\theta \in \mathbb{R}$. -/
theorem expectVal_algo2PhaseKickback_sub_bound {ρ P B : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hP : IsProjector P) (hB : IsPOVMElement B) (θ : ℝ) :
    |expectVal (algo2PhaseKickback P θ ρ) B - expectVal ρ B -
        θ * firstOrderCoeff P B ρ| ≤ 2 * θ ^ 2 := by
  let U := algo2PhaseKickbackUnitary P θ
  let R := Uᴴ * B * U - B - (Complex.I * (θ : ℂ)) • commutator P B
  have htr_eq : (R * ρ).trace =
      ((expectVal (algo2PhaseKickback P θ ρ) B - expectVal ρ B -
        θ * firstOrderCoeff P B ρ : ℝ) : ℂ) := by
    have hρ' := isDensityMatrix_algo2PhaseKickback hρ hP.isHermitian θ
    have h1 : (Uᴴ * B * U * ρ).trace = (expectVal (algo2PhaseKickback P θ ρ) B : ℂ) := by
      rw [← trace_mul_eq_ofReal_expectVal hρ'.posSemidef.isHermitian hB.isHermitian,
        algo2PhaseKickback_eq_conj]
      simp only [U, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (algo2PhaseKickbackUnitary P θ)ᴴ]
      simp only [Matrix.mul_assoc]
    have h2 : (B * ρ).trace = (expectVal ρ B : ℂ) :=
      trace_mul_eq_ofReal_expectVal hρ.posSemidef.isHermitian hB.isHermitian
    have h3 : (((Complex.I * (θ : ℂ)) • commutator P B) * ρ).trace =
        ((θ * firstOrderCoeff P B ρ : ℝ) : ℂ) := by
      have hcomm_herm := isHermitian_I_smul_commutator hP.isHermitian hB.isHermitian
      have him : ((Complex.I • commutator P B) * ρ).trace.im = 0 :=
        trace_mul_im_eq_zero hcomm_herm hρ.posSemidef.isHermitian
      have hre : ((Complex.I • commutator P B) * ρ).trace = (firstOrderCoeff P B ρ : ℂ) := by
        apply Complex.ext
        · rw [firstOrderCoeff_eq_re_trace]; simp
        · rw [Complex.ofReal_im]; exact him
      have hsm : ((Complex.I * (θ : ℂ)) • commutator P B) * ρ =
          (θ : ℂ) • ((Complex.I • commutator P B) * ρ) := by
        rw [mul_comm Complex.I (θ : ℂ), mul_smul, Matrix.smul_mul]
      rw [hsm, Matrix.trace_smul, hre, smul_eq_mul, Complex.ofReal_mul]
    simp only [R, sub_mul, Matrix.trace_sub, h1, h2, h3, Complex.ofReal_sub]
  have hnorm_le : ‖(R * ρ).trace‖ ≤ ‖R‖ := norm_trace_mul_le_of_isDensityMatrix hρ R
  have hR_le : ‖R‖ ≤ 2 * θ ^ 2 * ‖B‖ := norm_exp_conj_projector_sub_le hP B θ
  have hB_le : ‖B‖ ≤ 1 := l2_opNorm_le_one_of_isPOVMElement hB
  rw [htr_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm_le
  exact hnorm_le.trans (hR_le.trans (by nlinarith [sq_nonneg θ]))

/-- Prefix truncation for Fourier outcome sequences `Fin t → Fin (2 * N)`. -/
def takePrefixFourier {N a b : ℕ} (hab : a ≤ b) (l : Fin b → Fin (2 * N)) :
    Fin a → Fin (2 * N) :=
  fun r ↦ l ⟨r.1, lt_of_lt_of_le r.2 hab⟩

/-- Telescoping perturbation bound for Algorithm 2 (`main.tex:813`): for any `i : Fin m` and
prior Fourier outcomes `l : Fin i.1 → Fin (2 * N)`,
$|\mathrm{Tr}[M_i \rho_i] - \mathrm{Tr}[M_i \rho]| \le
\left|\sum_{j < i} \theta_{l_j} q_j\right| + 2 \sum_{j < i} \theta_{l_j}^2$. -/
theorem algo2PerturbedState_expectVal_sub_le {m : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, IsProjector (M j)) (N : ℕ) (i : Fin m)
    (l : Fin i.1 → Fin (2 * N)) :
    |expectVal (algo2PerturbedState ρ M N i.2.le l) (M i) - expectVal ρ (M i)| ≤
      |∑ j : Fin i.1, genTEigenval N (l j) *
          firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
            (algo2PerturbedState ρ M N (le_of_lt (lt_trans j.2 i.2))
              (takePrefixFourier j.2.le l))| +
        2 * ∑ j : Fin i.1, (genTEigenval N (l j)) ^ 2 := by
  suffices hgen : ∀ (t : ℕ) (ht : t ≤ i.1) (u : Fin t → Fin (2 * N)),
      |expectVal (algo2PerturbedState ρ M N (le_trans ht i.2.le) u) (M i) - expectVal ρ (M i) -
          ∑ j : Fin t, genTEigenval N (u j) *
            firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht) i.2⟩) (M i)
              (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht) i.2))
                (takePrefixFourier j.2.le u))| ≤
        2 * ∑ j : Fin t, (genTEigenval N (u j)) ^ 2 by
    have h := hgen i.1 le_rfl l
    have htri := abs_sub_abs_le_abs_sub
      (expectVal (algo2PerturbedState ρ M N i.2.le l) (M i) - expectVal ρ (M i))
      (∑ j : Fin i.1, genTEigenval N (l j) *
        firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
          (algo2PerturbedState ρ M N (le_of_lt (lt_trans j.2 i.2))
            (takePrefixFourier j.2.le l)))
    linarith
  intro t
  induction t with
  | zero =>
    intro ht u
    simp [algo2PerturbedState_zero]
  | succ t ih =>
    intro ht u
    let u' : Fin t → Fin (2 * N) := fun j ↦ u j.castSucc
    have ht' : t ≤ i.1 := Nat.le_of_succ_le ht
    have hih := ih ht' u'
    have hρt := isDensityMatrix_algo2PerturbedState hρ (fun j ↦ (hM j).isHermitian) N
      (le_trans ht' i.2.le) u'
    have hstep := expectVal_algo2PhaseKickback_sub_bound hρt
      (hM ⟨t, lt_of_le_of_lt ht' i.2⟩) (hM i).isPOVMElement (genTEigenval N (u (Fin.last t)))
    rw [algo2PerturbedState_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hpref_last : takePrefixFourier (Fin.last t).2.le u = u' := rfl
    have hpref_cast : ∀ j : Fin t,
        takePrefixFourier (j.castSucc).2.le u = takePrefixFourier j.2.le u' := fun _ ↦ rfl
    simp only [Fin.val_castSucc, Fin.val_last, hpref_last, hpref_cast]
    have hsplit : expectVal (algo2PhaseKickback (M ⟨t, lt_of_le_of_lt ht' i.2⟩)
            (genTEigenval N (u (Fin.last t)))
            (algo2PerturbedState ρ M N (le_trans ht' i.2.le) u')) (M i) -
          expectVal ρ (M i) -
          ((∑ j : Fin t, genTEigenval N (u' j) *
            firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht') i.2⟩) (M i)
              (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht') i.2))
                (takePrefixFourier j.2.le u'))) +
            genTEigenval N (u (Fin.last t)) *
              firstOrderCoeff (M ⟨t, lt_of_le_of_lt ht' i.2⟩) (M i)
                (algo2PerturbedState ρ M N (le_trans ht' i.2.le) u')) =
        (expectVal (algo2PhaseKickback (M ⟨t, lt_of_le_of_lt ht' i.2⟩)
              (genTEigenval N (u (Fin.last t)))
              (algo2PerturbedState ρ M N (le_trans ht' i.2.le) u')) (M i) -
            expectVal (algo2PerturbedState ρ M N (le_trans ht' i.2.le) u') (M i) -
            genTEigenval N (u (Fin.last t)) *
              firstOrderCoeff (M ⟨t, lt_of_le_of_lt ht' i.2⟩) (M i)
                (algo2PerturbedState ρ M N (le_trans ht' i.2.le) u')) +
        (expectVal (algo2PerturbedState ρ M N (le_trans ht' i.2.le) u') (M i) -
            expectVal ρ (M i) -
            ∑ j : Fin t, genTEigenval N (u' j) *
              firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht') i.2⟩) (M i)
                (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht') i.2))
                  (takePrefixFourier j.2.le u'))) := by ring
    change |expectVal (algo2PhaseKickback (M ⟨t, lt_of_le_of_lt ht' i.2⟩)
            (genTEigenval N (u (Fin.last t)))
            (algo2PerturbedState ρ M N (le_trans ht' i.2.le) u')) (M i) -
          expectVal ρ (M i) -
          ((∑ j : Fin t, genTEigenval N (u' j) *
            firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht') i.2⟩) (M i)
              (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht') i.2))
                (takePrefixFourier j.2.le u'))) +
            genTEigenval N (u (Fin.last t)) *
              firstOrderCoeff (M ⟨t, lt_of_le_of_lt ht' i.2⟩) (M i)
                (algo2PerturbedState ρ M N (le_trans ht' i.2.le) u'))| ≤ _
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)

end ProjectorPerturbation

/-! ### Fourier MGF Martingale, Sum-of-Squares Bound, Theorem A.2, and Section A.3 -/

section TheoremA2

/-- Elementary MGF bound for the symmetric Fourier distribution `fourierProb N p`
(`main.tex:821-822`, Proposition 2.5.2(v) of Vershynin): for all $0 < p < N$ and
$t \in \mathbb{R}$, $\sum_{l \in R} f(l) e^{t l} \le e^{t^2 K^2}$ with
$K = \frac{12 N}{\pi \sqrt{p}}$. -/
theorem fourier_mgf_le {N p : ℕ} (hp : 0 < p) (hpN : p < N) (t : ℝ) :
    let K : ℝ := 12 * (N : ℝ) / (Real.pi * Real.sqrt (p : ℝ))
    ∑ l : Fin (2 * N), fourierProb N p l * Real.exp (t * (centeredInt N l : ℝ)) ≤
      Real.exp (t ^ 2 * K ^ 2) := by
  intro K
  have hN : 0 < N := by omega
  have hK_pos : 0 < K := by positivity
  have horlicz : ∑ l : Fin (2 * N), fourierProb N p l *
      Real.exp (((centeredInt N l : ℝ) / K) ^ 2) ≤ 2 := fourier_exp_sq_avg_le_two hp hpN
  by_cases hsmall : t ^ 2 * K ^ 2 / 2 ≤ 1
  · have hsym_sum : (∑ l : Fin (2 * N),
          fourierProb N p l * Real.exp (-(t * (centeredInt N l : ℝ)))) =
        ∑ l : Fin (2 * N), fourierProb N p l * Real.exp (t * (centeredInt N l : ℝ)) := by
      let σ : Fin (2 * N) ≃ Fin (2 * N) :=
        { toFun := fun l ↦ if h : 0 < l.1 then ⟨2 * N - l.1, by omega⟩ else ⟨0, by omega⟩
          invFun := fun l ↦ if h : 0 < l.1 then ⟨2 * N - l.1, by omega⟩ else ⟨0, by omega⟩
          left_inv := fun l ↦ by
            by_cases h : 0 < l.1
            · simp only [h, ↓reduceDIte]
              have h2 : 0 < 2 * N - l.1 := by omega
              simp only [h2, ↓reduceDIte]
              exact Fin.ext (by dsimp only; omega)
            · simp only [h, ↓reduceDIte, lt_self_iff_false]
              exact Fin.ext (by dsimp only; omega)
          right_inv := fun l ↦ by
            by_cases h : 0 < l.1
            · simp only [h, ↓reduceDIte]
              have h2 : 0 < 2 * N - l.1 := by omega
              simp only [h2, ↓reduceDIte]
              exact Fin.ext (by dsimp only; omega)
            · simp only [h, ↓reduceDIte, lt_self_iff_false]
              exact Fin.ext (by dsimp only; omega) }
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : 0 < l.1
      · simp only [σ, Equiv.coe_fn_mk, hl, ↓reduceDIte, fourierProb_symm l hl]
        have hneg : (centeredInt N ⟨2 * N - l.1, by omega⟩ : ℝ) = -(centeredInt N l : ℝ) := by
          have hz : centeredInt N ⟨2 * N - l.1, by omega⟩ = -centeredInt N l := by
            rw [centeredInt_eq, centeredInt_eq]; dsimp only; omega
          exact_mod_cast hz
        rw [hneg, mul_neg, neg_neg]
      · have hl0 : l = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hl0]
        simp [σ, fourierProb_zero_eq_zero hN hp]
    have hcosh : (∑ l : Fin (2 * N),
          fourierProb N p l * Real.exp (t * (centeredInt N l : ℝ))) =
        ∑ l : Fin (2 * N), fourierProb N p l * Real.cosh (t * (centeredInt N l : ℝ)) := by
      have h2 : 2 * (∑ l : Fin (2 * N),
            fourierProb N p l * Real.cosh (t * (centeredInt N l : ℝ))) =
          (∑ l : Fin (2 * N), fourierProb N p l * Real.exp (t * (centeredInt N l : ℝ))) +
            (∑ l : Fin (2 * N), fourierProb N p l * Real.exp (-(t * (centeredInt N l : ℝ)))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Real.cosh_eq]; ring
      linarith
    rw [hcosh]
    set α : ℝ := t ^ 2 * K ^ 2 / 2
    have hα0 : 0 ≤ α := by positivity
    calc
      (∑ l : Fin (2 * N), fourierProb N p l * Real.cosh (t * (centeredInt N l : ℝ)))
        ≤ ∑ l : Fin (2 * N),
            fourierProb N p l * Real.exp (α * ((centeredInt N l : ℝ) / K) ^ 2) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (fourierProb_nonneg N p l)
          refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
          have : α * ((centeredInt N l : ℝ) / K) ^ 2 = (t * (centeredInt N l : ℝ)) ^ 2 / 2 := by
            simp only [α]; field_simp [hK_pos.ne']
          linarith
      _ ≤ ∑ l : Fin (2 * N),
            fourierProb N p l * ((1 - α) + α * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (fourierProb_nonneg N p l)
          have hconv : Real.exp ((1 - α) * 0 + α * ((centeredInt N l : ℝ) / K) ^ 2) ≤
              (1 - α) * Real.exp 0 + α * Real.exp (((centeredInt N l : ℝ) / K) ^ 2) :=
            convexOn_exp.2 (Set.mem_univ (0 : ℝ))
              (Set.mem_univ (((centeredInt N l : ℝ) / K) ^ 2))
              (by linarith : 0 ≤ 1 - α) hα0 (by ring : (1 - α) + α = 1)
          simpa [Real.exp_zero] using hconv
      _ = (1 - α) * (∑ l : Fin (2 * N), fourierProb N p l) +
            α * (∑ l : Fin (2 * N),
              fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ (1 - α) * 1 + α * 2 := by
          rw [sum_fourierProb hpN]
          linarith [mul_le_mul_of_nonneg_left horlicz hα0]
      _ = 1 + α := by ring
      _ ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
      _ ≤ Real.exp (t ^ 2 * K ^ 2) := Real.exp_le_exp.mpr (by simp only [α]; nlinarith)
  · push Not at hsmall
    calc
      (∑ l : Fin (2 * N), fourierProb N p l * Real.exp (t * (centeredInt N l : ℝ)))
        ≤ ∑ l : Fin (2 * N), fourierProb N p l *
            (Real.exp (t ^ 2 * K ^ 2 / 4) * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (fourierProb_nonneg N p l)
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq : 0 ≤ (t * K / 2 - (centeredInt N l : ℝ) / K) ^ 2 := sq_nonneg _
          have hexp : (t * K / 2 - (centeredInt N l : ℝ) / K) ^ 2 =
              t ^ 2 * K ^ 2 / 4 + ((centeredInt N l : ℝ) / K) ^ 2 -
                t * (centeredInt N l : ℝ) := by
            field_simp [hK_pos.ne']; ring
          linarith
      _ = Real.exp (t ^ 2 * K ^ 2 / 4) *
            ∑ l : Fin (2 * N), fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ Real.exp (t ^ 2 * K ^ 2 / 4) * 2 :=
          mul_le_mul_of_nonneg_left horlicz (Real.exp_nonneg _)
      _ ≤ Real.exp (t ^ 2 * K ^ 2 / 4) * Real.exp (t ^ 2 * K ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
          calc
            (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (t ^ 2 * K ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (3 * t ^ 2 * K ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (t ^ 2 * K ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-order Fourier martingale tail bound for Algorithm 2 (`main.tex:818-836`):
with $|q_j| \le 1$, for all $0 < p < N$ and $\gamma > 0$,
$\Pr[\gamma \le |\sum_{j < i} \theta_{l_j} q_j|] \le 2 \exp(-p \gamma^2 / (576 m))$. -/
theorem algo2_first_order_martingale_tail {m : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, IsProjector (M j)) {N p : ℕ} (hp : 0 < p)
    (hpN : p < N) (i : Fin m) {γ : ℝ} (hγ : 0 < γ) :
    ((fourierPiPMF hpN i.1).toOuterMeasure
      {l | γ ≤ |∑ j : Fin i.1, genTEigenval N (l j) *
        firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
          (algo2PerturbedState ρ M N (le_of_lt (lt_trans j.2 i.2))
            (takePrefixFourier j.2.le l))|}).toReal ≤
      2 * Real.exp (-((p : ℝ) * γ ^ 2 / (576 * (m : ℝ)))) := by
  have hN : 0 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.2)
  set K : ℝ := 12 * (N : ℝ) / (Real.pi * Real.sqrt (p : ℝ))
  have hK_pos : 0 < K := by positivity
  have hmgf : ∀ (t : ℕ) (ht : t ≤ i.1) (α : ℝ),
      ∑ l : Fin t → Fin (2 * N), (∏ j : Fin t, fourierProb N p (l j)) *
          Real.exp (α * ∑ j : Fin t, genTEigenval N (l j) *
            firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht) i.2⟩) (M i)
              (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht) i.2))
                (takePrefixFourier j.2.le l))) ≤
        Real.exp ((t : ℝ) * α ^ 2 * (144 / (p : ℝ))) := by
    intro t
    induction t with
    | zero =>
      intro ht α
      have huniq : ∀ l : Fin 0 → Fin (2 * N), l = Fin.elim0 := fun l ↦ funext fun r ↦ Fin.elim0 r
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro l _ hl; exact (hl (huniq l)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ t ih =>
      intro ht α
      have ht' : t ≤ i.1 := Nat.le_of_succ_le ht
      let e : (Fin (t + 1) → Fin (2 * N)) ≃ (Fin t → Fin (2 * N)) × Fin (2 * N) :=
        { toFun := fun l ↦ (fun j ↦ l j.castSucc, l (Fin.last t))
          invFun := fun q ↦ Fin.snoc q.1 q.2
          left_inv := fun l ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
          right_inv := fun ⟨l', lt⟩ ↦ by ext <;> simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hinner : ∀ l' : Fin t → Fin (2 * N),
          (∑ lt : Fin (2 * N), (∏ j : Fin (t + 1), fourierProb N p (e.symm (l', lt) j)) *
            Real.exp (α * ∑ j : Fin (t + 1), genTEigenval N (e.symm (l', lt) j) *
              firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht) i.2⟩) (M i)
                (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht) i.2))
                  (takePrefixFourier j.2.le (e.symm (l', lt)))))) ≤
          ((∏ j : Fin t, fourierProb N p (l' j)) *
            Real.exp (α * ∑ j : Fin t, genTEigenval N (l' j) *
              firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht') i.2⟩) (M i)
                (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht') i.2))
                  (takePrefixFourier j.2.le l')))) *
            Real.exp (α ^ 2 * (144 / (p : ℝ))) := fun l' ↦ by
        set q_t : ℝ := firstOrderCoeff (M ⟨t, lt_of_le_of_lt ht' i.2⟩) (M i)
          (algo2PerturbedState ρ M N (le_trans ht' i.2.le) l')
        have hqt_le : |q_t| ≤ 1 := by
          have hρt := isDensityMatrix_algo2PerturbedState hρ (fun r ↦ (hM r).isHermitian) N
            (le_trans ht' i.2.le) l'
          have h1 := (abs_firstOrderCoeff_le hρt).trans
            (l2_opNorm_commutator_le_half_of_isPOVMElement
              (hM ⟨t, lt_of_le_of_lt ht' i.2⟩).isPOVMElement (hM i).isPOVMElement)
          linarith
        have hfac : ∀ lt : Fin (2 * N),
            (∏ j : Fin (t + 1), fourierProb N p (e.symm (l', lt) j)) *
              Real.exp (α * ∑ j : Fin (t + 1), genTEigenval N (e.symm (l', lt) j) *
                firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht) i.2⟩) (M i)
                  (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht) i.2))
                    (takePrefixFourier j.2.le (e.symm (l', lt))))) =
            ((∏ j : Fin t, fourierProb N p (l' j)) *
              Real.exp (α * ∑ j : Fin t, genTEigenval N (l' j) *
                firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht') i.2⟩) (M i)
                  (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht') i.2))
                    (takePrefixFourier j.2.le l')))) *
              (fourierProb N p lt *
                Real.exp ((α * q_t * (Real.pi / (N : ℝ))) * (centeredInt N lt : ℝ))) := fun lt ↦ by
          rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
          have he_cast : ∀ j : Fin t, e.symm (l', lt) j.castSucc = l' j := fun j ↦ by simp [e]
          have he_last : e.symm (l', lt) (Fin.last t) = lt := by simp [e]
          have htp_last : takePrefixFourier (Fin.last t).2.le (e.symm (l', lt)) = l' := by
            funext j
            exact he_cast j
          have htp_cast : ∀ j : Fin t,
              takePrefixFourier (j.castSucc).2.le (e.symm (l', lt)) =
                takePrefixFourier j.2.le l' := fun j ↦ by
            funext r
            exact he_cast ⟨r.1, lt_trans r.2 j.2⟩
          simp only [Fin.val_castSucc, Fin.val_last, he_cast, he_last, htp_last, htp_cast,
            mul_add, Real.exp_add, genTEigenval_eq]
          have hlast_arg : α * (Real.pi * (centeredInt N lt : ℝ) / (N : ℝ) * q_t) =
              α * q_t * (Real.pi / (N : ℝ)) * (centeredInt N lt : ℝ) := by ring
          rw [hlast_arg]
          ring
        simp_rw [hfac, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (Finset.prod_nonneg fun j _ ↦ fourierProb_nonneg N p (l' j))
            (Real.exp_nonneg _))
        refine (fourier_mgf_le hp hpN (α * q_t * (Real.pi / (N : ℝ)))).trans
          (Real.exp_le_exp.mpr ?_)
        have hsimp : (α * q_t * (Real.pi / (N : ℝ))) ^ 2 * K ^ 2 =
            α ^ 2 * q_t ^ 2 * (144 / (p : ℝ)) := by
          simp only [K]
          rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]
          field_simp [hN_pos.ne', Real.pi_ne_zero, hp_pos.ne']
          ring
        rw [hsimp]
        have hqt_sq : q_t ^ 2 ≤ 1 := by
          calc
            q_t ^ 2 = |q_t| ^ 2 := (sq_abs q_t).symm
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hqt_le 2
            _ = 1 := one_pow 2
        calc
          α ^ 2 * q_t ^ 2 * (144 / (p : ℝ))
            ≤ α ^ 2 * 1 * (144 / (p : ℝ)) := by gcongr
          _ = α ^ 2 * (144 / (p : ℝ)) := by ring
      calc
        _ ≤ ∑ l' : Fin t → Fin (2 * N),
              ((∏ j : Fin t, fourierProb N p (l' j)) *
                Real.exp (α * ∑ j : Fin t, genTEigenval N (l' j) *
                  firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht') i.2⟩) (M i)
                    (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht') i.2))
                      (takePrefixFourier j.2.le l')))) *
                Real.exp (α ^ 2 * (144 / (p : ℝ))) := Finset.sum_le_sum fun l' _ ↦ hinner l'
        _ = (∑ l' : Fin t → Fin (2 * N),
              (∏ j : Fin t, fourierProb N p (l' j)) *
                Real.exp (α * ∑ j : Fin t, genTEigenval N (l' j) *
                  firstOrderCoeff (M ⟨j.1, lt_trans (lt_of_lt_of_le j.2 ht') i.2⟩) (M i)
                    (algo2PerturbedState ρ M N (le_of_lt (lt_trans (lt_of_lt_of_le j.2 ht') i.2))
                      (takePrefixFourier j.2.le l')))) *
              Real.exp (α ^ 2 * (144 / (p : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp ((t : ℝ) * α ^ 2 * (144 / (p : ℝ))) *
              Real.exp (α ^ 2 * (144 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_right (ih ht' α) (Real.exp_nonneg _)
        _ = Real.exp (((t + 1 : ℕ) : ℝ) * α ^ 2 * (144 / (p : ℝ))) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  let S : (Fin i.1 → Fin (2 * N)) → ℝ := fun l ↦
    ∑ j : Fin i.1, genTEigenval N (l j) *
      firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
        (algo2PerturbedState ρ M N (le_of_lt (lt_trans j.2 i.2)) (takePrefixFourier j.2.le l))
  set α : ℝ := (p : ℝ) * γ / (288 * (m : ℝ))
  have hα_pos : 0 < α := by positivity
  have hside : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      (∑ l : Fin i.1 → Fin (2 * N),
          Set.indicator {l | γ ≤ sgn * S l} (fun l ↦ (fourierPiPMF hpN i.1 l).toReal) l) ≤
        Real.exp (-((p : ℝ) * γ ^ 2 / (576 * (m : ℝ)))) := fun sgn hsgn ↦ by
    have hmarkov : (∑ l : Fin i.1 → Fin (2 * N),
          Set.indicator {l | γ ≤ sgn * S l} (fun l ↦ (fourierPiPMF hpN i.1 l).toReal) l) ≤
        Real.exp (-(α * γ)) *
          ∑ l : Fin i.1 → Fin (2 * N), (∏ j : Fin i.1, fourierProb N p (l j)) *
            Real.exp ((sgn * α) * S l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      by_cases hl : γ ≤ sgn * S l
      · have hl' : l ∈ {l | γ ≤ sgn * S l} := hl
        simp only [Set.indicator_of_mem hl', fourierPiPMF_toReal]
        have h1 : (1 : ℝ) ≤ Real.exp (-(α * γ)) * Real.exp ((sgn * α) * S l) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have : -(α * γ) + sgn * α * S l = α * (sgn * S l - γ) := by ring
          rw [this]
          exact mul_nonneg hα_pos.le (sub_nonneg.mpr hl)
        calc
          (∏ j : Fin i.1, fourierProb N p (l j))
            = (∏ j : Fin i.1, fourierProb N p (l j)) * 1 := (mul_one _).symm
          _ ≤ (∏ j : Fin i.1, fourierProb N p (l j)) *
                (Real.exp (-(α * γ)) * Real.exp ((sgn * α) * S l)) :=
              mul_le_mul_of_nonneg_left h1
                (Finset.prod_nonneg fun j _ ↦ fourierProb_nonneg N p (l j))
          _ = Real.exp (-(α * γ)) *
                ((∏ j : Fin i.1, fourierProb N p (l j)) * Real.exp ((sgn * α) * S l)) := by ring
      · have hl' : l ∉ {l | γ ≤ sgn * S l} := hl
        simp only [Set.indicator_of_notMem hl']
        exact mul_nonneg (Real.exp_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun j _ ↦ fourierProb_nonneg N p (l j))
            (Real.exp_nonneg _))
    refine hmarkov.trans ?_
    calc
      Real.exp (-(α * γ)) *
          ∑ l : Fin i.1 → Fin (2 * N), (∏ j : Fin i.1, fourierProb N p (l j)) *
            Real.exp ((sgn * α) * S l)
        ≤ Real.exp (-(α * γ)) * Real.exp ((i.1 : ℝ) * (sgn * α) ^ 2 * (144 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmgf i.1 le_rfl (sgn * α)) (Real.exp_nonneg _)
      _ = Real.exp (-(α * γ) + (i.1 : ℝ) * α ^ 2 * (144 / (p : ℝ))) := by
          rw [← Real.exp_add, mul_pow, hsgn, one_mul]
      _ ≤ Real.exp (-(α * γ) + (m : ℝ) * α ^ 2 * (144 / (p : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hi_le : (i.1 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr i.2.le
          have : 0 ≤ α ^ 2 * (144 / (p : ℝ)) := by positivity
          nlinarith
      _ = Real.exp (-((p : ℝ) * γ ^ 2 / (576 * (m : ℝ)))) := by
          congr 1; simp only [α]; field_simp [hm_pos.ne', hp_pos.ne']; ring
  rw [pmf_toOuterMeasure_toReal_eq_sum]
  have hpos_s := hside 1 (by norm_num)
  have hneg_s := hside (-1) (by norm_num)
  have hsum_le : (∑ l : Fin i.1 → Fin (2 * N),
        Set.indicator {l | γ ≤ |S l|} (fun l ↦ (fourierPiPMF hpN i.1 l).toReal) l) ≤
      (∑ l : Fin i.1 → Fin (2 * N),
        Set.indicator {l | γ ≤ 1 * S l} (fun l ↦ (fourierPiPMF hpN i.1 l).toReal) l) +
      (∑ l : Fin i.1 → Fin (2 * N),
        Set.indicator {l | γ ≤ (-1) * S l} (fun l ↦ (fourierPiPMF hpN i.1 l).toReal) l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases h : γ ≤ |S l|
    · have h' : l ∈ {l | γ ≤ |S l|} := h
      simp only [Set.indicator_of_mem h']
      rcases le_or_gt 0 (S l) with hS | hS
      · have h1 : l ∈ {l | γ ≤ 1 * S l} := by simpa [abs_of_nonneg hS] using h
        simp only [Set.indicator_of_mem h1]
        have : 0 ≤ Set.indicator {l | γ ≤ (-1) * S l}
            (fun l ↦ (fourierPiPMF hpN i.1 l).toReal) l :=
          Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) l
        linarith
      · have h2 : l ∈ {l | γ ≤ (-1) * S l} := by simpa [abs_of_neg hS] using h
        simp only [Set.indicator_of_mem h2]
        have : 0 ≤ Set.indicator {l | γ ≤ 1 * S l}
            (fun l ↦ (fourierPiPMF hpN i.1 l).toReal) l :=
          Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) l
        linarith
    · have h' : l ∉ {l | γ ≤ |S l|} := h
      simp only [Set.indicator_of_notMem h']
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) l)
        (Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) l)
  linarith

/-- Second-order sum-of-squares Markov tail bound for Algorithm 2 (`main.tex:841-851`):
for all $0 < p < N$ and $\gamma > 0$,
$\Pr[\gamma \le 2 \sum_{j < i} \theta_{l_j}^2] \le 2^m \exp(-p \gamma / 288)$. -/
theorem algo2_second_order_sum_sq_tail {m N p : ℕ} (hp : 0 < p) (hpN : p < N)
    (i : Fin m) {γ : ℝ} :
    ((fourierPiPMF hpN i.1).toOuterMeasure
      {l | γ ≤ 2 * ∑ j : Fin i.1, (genTEigenval N (l j)) ^ 2}).toReal ≤
      (2 : ℝ) ^ m * Real.exp (-((p : ℝ) * γ / 288)) := by
  have hN : 0 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set K : ℝ := 12 * (N : ℝ) / (Real.pi * Real.sqrt (p : ℝ))
  have hK_pos : 0 < K := by positivity
  rw [pmf_toOuterMeasure_toReal_eq_sum]
  have hmarkov : (∑ l : Fin i.1 → Fin (2 * N),
        Set.indicator {l | γ ≤ 2 * ∑ j : Fin i.1, (genTEigenval N (l j)) ^ 2}
          (fun l ↦ (fourierPiPMF hpN i.1 l).toReal) l) ≤
      Real.exp (-((p : ℝ) * γ / 288)) *
        ∑ l : Fin i.1 → Fin (2 * N), (∏ j : Fin i.1, fourierProb N p (l j)) *
          Real.exp (∑ j : Fin i.1, ((centeredInt N (l j) : ℝ) / K) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hl : γ ≤ 2 * ∑ j : Fin i.1, (genTEigenval N (l j)) ^ 2
    · have hl' : l ∈ {l | γ ≤ 2 * ∑ j : Fin i.1, (genTEigenval N (l j)) ^ 2} := hl
      simp only [Set.indicator_of_mem hl', fourierPiPMF_toReal]
      have hscale : (p : ℝ) / 288 * (2 * ∑ j : Fin i.1, (genTEigenval N (l j)) ^ 2) =
          ∑ j : Fin i.1, ((centeredInt N (l j) : ℝ) / K) ^ 2 := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [genTEigenval_eq]
        simp only [K]
        rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]
        field_simp [hN_pos.ne', Real.pi_ne_zero, hp_pos.ne']
        ring
      have h1 : (1 : ℝ) ≤ Real.exp (-((p : ℝ) * γ / 288)) *
          Real.exp (∑ j : Fin i.1, ((centeredInt N (l j) : ℝ) / K) ^ 2) := by
        rw [← Real.exp_add, Real.one_le_exp_iff, ← hscale]
        have hmul := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ (p : ℝ) / 288)
        linarith
      calc
        (∏ j : Fin i.1, fourierProb N p (l j))
          = (∏ j : Fin i.1, fourierProb N p (l j)) * 1 := (mul_one _).symm
        _ ≤ (∏ j : Fin i.1, fourierProb N p (l j)) *
              (Real.exp (-((p : ℝ) * γ / 288)) *
                Real.exp (∑ j : Fin i.1, ((centeredInt N (l j) : ℝ) / K) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1
              (Finset.prod_nonneg fun j _ ↦ fourierProb_nonneg N p (l j))
        _ = Real.exp (-((p : ℝ) * γ / 288)) *
              ((∏ j : Fin i.1, fourierProb N p (l j)) *
                Real.exp (∑ j : Fin i.1, ((centeredInt N (l j) : ℝ) / K) ^ 2)) := by ring
    · have hl' : l ∉ {l | γ ≤ 2 * ∑ j : Fin i.1, (genTEigenval N (l j)) ^ 2} := hl
      simp only [Set.indicator_of_notMem hl']
      exact mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (Finset.prod_nonneg fun j _ ↦ fourierProb_nonneg N p (l j))
          (Real.exp_nonneg _))
  have hprod_eq : (∑ l : Fin i.1 → Fin (2 * N),
        (∏ j : Fin i.1, fourierProb N p (l j)) *
          Real.exp (∑ j : Fin i.1, ((centeredInt N (l j) : ℝ) / K) ^ 2)) =
      ∏ _j : Fin i.1, ∑ x : Fin (2 * N),
        fourierProb N p x * Real.exp (((centeredInt N x : ℝ) / K) ^ 2) := by
    have hterm : ∀ l : Fin i.1 → Fin (2 * N),
        (∏ j : Fin i.1, fourierProb N p (l j)) *
          Real.exp (∑ j : Fin i.1, ((centeredInt N (l j) : ℝ) / K) ^ 2) =
        ∏ j : Fin i.1, (fourierProb N p (l j) * Real.exp (((centeredInt N (l j) : ℝ) / K) ^ 2)) :=
      fun l ↦ by rw [Real.exp_sum, Finset.prod_mul_distrib]
    simp_rw [hterm]
    exact (Fintype.prod_sum fun (_ : Fin i.1) (x : Fin (2 * N)) ↦
      fourierProb N p x * Real.exp (((centeredInt N x : ℝ) / K) ^ 2)).symm
  have hprod_le : (∏ _j : Fin i.1, ∑ x : Fin (2 * N),
        fourierProb N p x * Real.exp (((centeredInt N x : ℝ) / K) ^ 2)) ≤ (2 : ℝ) ^ m := by
    calc
      (∏ _j : Fin i.1, ∑ x : Fin (2 * N),
          fourierProb N p x * Real.exp (((centeredInt N x : ℝ) / K) ^ 2))
        = (∑ x : Fin (2 * N),
            fourierProb N p x * Real.exp (((centeredInt N x : ℝ) / K) ^ 2)) ^ i.1 := by simp
      _ ≤ (2 : ℝ) ^ i.1 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun x _ ↦
            mul_nonneg (fourierProb_nonneg N p x) (Real.exp_nonneg _))
            (fourier_exp_sq_avg_le_two hp hpN) i.1
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) i.2.le
  refine hmarkov.trans ?_
  rw [hprod_eq, mul_comm ((2 : ℝ) ^ m)]
  exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)

/-- **Theorem A.2 (`thm_smpl_cmpl_low_mem`, `main.tex:796-855`)**: Algorithm 2 outputs, for each
individual projector $M_i$ ($i \in [m]$), an estimate of $\mathbb{E}_\rho[M_i]$ with additive
error at most $\epsilon$ and probability at least $1 - \delta$ whenever:
1. $n \ge 100 \frac{1}{\epsilon^2} \log(1/\delta)$,
2. $p \le \frac{1}{180} \frac{n^2 \epsilon^2}{\log(1/\delta)}$,
3. $p \ge 21000 \frac{m \log(1/\delta)}{\epsilon^2}$,
4. $p \ge 3000 \frac{\log(1/\delta)}{\epsilon} + 1000 \frac{m}{\epsilon}$
(setting $N = 2 n^2$; no power-of-2 restriction on $n$ is required for the statistical
guarantee). -/
theorem thm_smpl_cmpl_low_mem {m : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, IsProjector (M j))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {n p : ℕ}
    (hn : 100 * (1 / ε ^ 2) * Real.log (1 / δ) ≤ (n : ℝ))
    (hp_upper : (p : ℝ) ≤ (1 / 180) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)))
    (hp_lower1 : 21000 * (m : ℝ) * (1 / ε ^ 2) * Real.log (1 / δ) ≤ (p : ℝ))
    (hp_lower2 : 3000 * Real.log (1 / δ) / ε + 1000 * (m : ℝ) / ε ≤ (p : ℝ))
    (i : Fin m) :
    let N := 2 * n ^ 2
    have hpN : p < N := by
      have hlog_ge : Real.log 2 ≤ Real.log (1 / δ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
      have hlog2 : (0.69 : ℝ) < Real.log (1 / δ) :=
        lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) hlog_ge
      have hεsq : 4 ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
      have hprod_ge : (2 : ℝ) < (1 / ε ^ 2) * Real.log (1 / δ) := by nlinarith
      have hn_gt : (200 : ℝ) < n := by nlinarith
      have hp_lt : (p : ℝ) < (n : ℝ) ^ 2 := by
        have h1 : ε ^ 2 / Real.log (1 / δ) ≤ (1 / 4) / 0.69 :=
          div_le_div₀ (by norm_num) (by nlinarith) (by norm_num) hlog2.le
        have h2 : (p : ℝ) ≤ (1 / 180) * ((n : ℝ) ^ 2 * ((1 / 4) / 0.69)) := by
          calc
            (p : ℝ) ≤ (1 / 180) * ((n : ℝ) ^ 2 * (ε ^ 2 / Real.log (1 / δ))) := by
              simpa [mul_div_assoc] using hp_upper
            _ ≤ (1 / 180) * ((n : ℝ) ^ 2 * ((1 / 4) / 0.69)) := by gcongr
        nlinarith
      have hR : (p : ℝ) < (2 * n ^ 2 : ℕ) := by push_cast; nlinarith
      exact Nat.cast_lt.mp hR
    ((algo2PMF ρ hρ M hM n hpN).toOuterMeasure
      {μ | ε < |algo2Estimate n N (μ i) - expectVal ρ (M i)|}).toReal ≤ δ := by
  intro N hpN
  have hm_pos_N : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_N
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos_N
  have hlog_ge : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog2_gt : (0.69 : ℝ) < Real.log (1 / δ) :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) hlog_ge
  have hlog_pos : 0 < Real.log (1 / δ) := lt_trans (by norm_num) hlog2_gt
  have hεsq : 4 ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
  have hprod_ge : (2 : ℝ) < (1 / ε ^ 2) * Real.log (1 / δ) := by nlinarith
  have hn_gt : (200 : ℝ) < n := by nlinarith
  have hn_pos : 0 < n := Nat.cast_pos (α := ℝ).mp (by linarith)
  have hp_pos_R : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp_lower1
  have hp_pos : 0 < p := Nat.cast_pos.mp hp_pos_R
  have hpn : p + n < N := by
    have h1 : ε ^ 2 / Real.log (1 / δ) ≤ (1 / 4) / 0.69 :=
      div_le_div₀ (by norm_num) (by nlinarith) (by norm_num) hlog2_gt.le
    have h2 : (p : ℝ) ≤ (1 / 180) * ((n : ℝ) ^ 2 * ((1 / 4) / 0.69)) := by
      calc
        (p : ℝ) ≤ (1 / 180) * ((n : ℝ) ^ 2 * (ε ^ 2 / Real.log (1 / δ))) := by
          simpa [mul_div_assoc] using hp_upper
        _ ≤ (1 / 180) * ((n : ℝ) ^ 2 * ((1 / 4) / 0.69)) := by gcongr
    have hR : ((p + n : ℕ) : ℝ) < (2 * n ^ 2 : ℕ) := by push_cast; nlinarith
    exact Nat.cast_lt.mp hR
  have hmap_eq : ((algo2PMF ρ hρ M hM n hpN).toOuterMeasure
        {μ | ε < |algo2Estimate n N (μ i) - expectVal ρ (M i)|}).toReal =
      (((algo2PMF ρ hρ M hM n hpN).map (fun μ ↦ μ i)).toOuterMeasure
        {μi | ε < |algo2Estimate n N μi - expectVal ρ (M i)|}).toReal := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [hmap_eq, algo2PMF_map_eval]
  set E_bad : Set (Fin i.1 → Fin (2 * N)) :=
    {l | (2 / 3) * ε < |expectVal (algo2PerturbedState ρ M N i.2.le l) (M i) - expectVal ρ (M i)|}
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (fourierPiPMF hpN i.1)
    (fun l ↦ algo2SinglePMF (algo2PerturbedState ρ M N i.2.le l)
      (isDensityMatrix_algo2PerturbedState hρ (fun j ↦ (hM j).isHermitian) N i.2.le l)
      (M i) (hM i).isHermitian n hpN)
    E_badᶜ
    {μi | ε < |algo2Estimate n N μi - expectVal ρ (M i)|}
    (by positivity : (0 : ℝ) ≤ δ / 4)
    (fun l _ hl ↦ by
      have hl_le : |expectVal (algo2PerturbedState ρ M N i.2.le l) (M i) - expectVal ρ (M i)| ≤
          (2 / 3) * ε := le_of_not_gt hl
      have hsub : {μi : Fin (2 * N) | ε < |algo2Estimate n N μi - expectVal ρ (M i)|} ⊆
          {μi : Fin (2 * N) | ε / 3 < |algo2Estimate n N μi -
            expectVal (algo2PerturbedState ρ M N i.2.le l) (M i)|} := by
        intro μi hμi
        simp only [Set.mem_ofPred_eq] at hμi ⊢
        have htri : |algo2Estimate n N μi - expectVal ρ (M i)| ≤
            |algo2Estimate n N μi - expectVal (algo2PerturbedState ρ M N i.2.le l) (M i)| +
              |expectVal (algo2PerturbedState ρ M N i.2.le l) (M i) - expectVal ρ (M i)| :=
          abs_sub_le _ _ _
        linarith
      have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((algo2SinglePMF (algo2PerturbedState ρ M N i.2.le l)
          (isDensityMatrix_algo2PerturbedState hρ (fun j ↦ (hM j).isHermitian) N i.2.le l)
          (M i) (hM i).isHermitian n hpN).toOuterMeasure.mono hsub)
      refine hmono.trans ?_
      have hlog16 : Real.log (4 / (δ / 4)) ≤ 5 * Real.log (1 / δ) := by
        rw [show (4 : ℝ) / (δ / 4) = 2 ^ 4 * (1 / δ) by field_simp [hδ0.ne']; ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; linarith
      refine lem_low_mem_single
        (isDensityMatrix_algo2PerturbedState hρ (fun j ↦ (hM j).isHermitian) N i.2.le l)
        (hM i) (by positivity : 0 < ε / 3) (by positivity : 0 < δ / 4)
        (by linarith : δ / 4 ≤ 1) hp_pos hpn ?_ ?_
      · have h1 : 2 * (1 / (ε / 3) ^ 2) * Real.log (4 / (δ / 4)) ≤
            90 * (1 / ε ^ 2) * Real.log (1 / δ) := by
          rw [show 2 * (1 / (ε / 3) ^ 2) = 18 * (1 / ε ^ 2) by ring]
          have := mul_le_mul_of_nonneg_left hlog16 (by positivity : (0 : ℝ) ≤ 18 * (1 / ε ^ 2))
          linarith
        linarith
      · have h2 : (1 / 180) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)) ≤
            (n : ℝ) ^ 2 * (ε / 3) ^ 2 / (4 * Real.log (4 / (δ / 4))) := by
          have hlog16_pos : 0 < Real.log (4 / (δ / 4)) :=
            Real.log_pos (by rw [one_lt_div (by positivity)]; linarith)
          rw [show (n : ℝ) ^ 2 * (ε / 3) ^ 2 = (n : ℝ) ^ 2 * ε ^ 2 / 9 by ring,
            div_div, show (1 / 180) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)) =
              (n : ℝ) ^ 2 * ε ^ 2 / (180 * Real.log (1 / δ)) by ring]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          linarith
        exact hp_upper.trans h2)
  rw [compl_compl] at hbind
  set E1 : Set (Fin i.1 → Fin (2 * N)) :=
    {l | ε / 3 ≤ |∑ j : Fin i.1, genTEigenval N (l j) *
      firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
        (algo2PerturbedState ρ M N (le_of_lt (lt_trans j.2 i.2))
          (takePrefixFourier j.2.le l))|}
  set E2 : Set (Fin i.1 → Fin (2 * N)) :=
    {l | ε / 3 ≤ 2 * ∑ j : Fin i.1, (genTEigenval N (l j)) ^ 2}
  have hsubE : E_bad ⊆ E1 ∪ E2 := by
    intro l hl
    simp only [E_bad, Set.mem_ofPred_eq] at hl
    have htel := algo2PerturbedState_expectVal_sub_le hρ hM N i l
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [E1, E2, Set.mem_ofPred_eq, not_le] at hnot
    linarith
  have hE_le : ((fourierPiPMF hpN i.1).toOuterMeasure E_bad).toReal ≤
      ((fourierPiPMF hpN i.1).toOuterMeasure E1).toReal +
        ((fourierPiPMF hpN i.1).toOuterMeasure E2).toReal := by
    have h1 : (fourierPiPMF hpN i.1).toOuterMeasure E_bad ≤
        (fourierPiPMF hpN i.1).toOuterMeasure E1 + (fourierPiPMF hpN i.1).toOuterMeasure E2 :=
      (MeasureTheory.measure_mono hsubE).trans (MeasureTheory.measure_union_le E1 E2)
    exact ENNReal.toReal_le_add h1 (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  have hE1 : ((fourierPiPMF hpN i.1).toOuterMeasure E1).toReal ≤ δ / 4 := by
    refine (algo2_first_order_martingale_tail hρ hM hp_pos hpN i (by positivity)).trans ?_
    have hlog8 : Real.log (8 / δ) ≤ 4 * Real.log (1 / δ) := by
      rw [show (8 : ℝ) / δ = 2 ^ 3 * (1 / δ) by field_simp [hδ0.ne']; ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; linarith
    have harg : -((p : ℝ) * (ε / 3) ^ 2 / (576 * (m : ℝ))) ≤ Real.log (δ / 8) := by
      rw [show δ / 8 = (8 / δ)⁻¹ by field_simp [hδ0.ne'], Real.log_inv]
      have hmul := mul_le_mul_of_nonneg_right hp_lower1
        (by positivity : (0 : ℝ) ≤ ε ^ 2 / (5184 * m))
      have hL : 21000 * (m : ℝ) * (1 / ε ^ 2) * Real.log (1 / δ) * (ε ^ 2 / (5184 * (m : ℝ))) =
          (21000 / 5184) * Real.log (1 / δ) := by
        field_simp [hm_pos.ne', hε0.ne']
      have hR : (p : ℝ) * (ε / 3) ^ 2 / (576 * (m : ℝ)) =
          (p : ℝ) * (ε ^ 2 / (5184 * (m : ℝ))) := by ring
      rw [hL] at hmul
      rw [hR]
      linarith
    calc
      2 * Real.exp (-((p : ℝ) * (ε / 3) ^ 2 / (576 * (m : ℝ))))
        ≤ 2 * Real.exp (Real.log (δ / 8)) := by gcongr
      _ = 2 * (δ / 8) := by rw [Real.exp_log (by positivity)]
      _ = δ / 4 := by ring
  have hE2 : ((fourierPiPMF hpN i.1).toOuterMeasure E2).toReal ≤ δ / 4 := by
    refine (algo2_second_order_sum_sq_tail hp_pos hpN i).trans ?_
    have h2m : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rw [h2m, ← Real.exp_add]
    have hlog4 : Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
      rw [show (4 : ℝ) / δ = 2 ^ 2 * (1 / δ) by field_simp [hδ0.ne']; ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; linarith
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have harg : (m : ℝ) * Real.log 2 + -((p : ℝ) * (ε / 3) / 288) ≤ Real.log (δ / 4) := by
      rw [show δ / 4 = (4 / δ)⁻¹ by field_simp [hδ0.ne'], Real.log_inv]
      have hmul := mul_le_mul_of_nonneg_right hp_lower2 (by positivity : (0 : ℝ) ≤ ε / 864)
      have hL : (3000 * Real.log (1 / δ) / ε + 1000 * (m : ℝ) / ε) * (ε / 864) =
          (3000 / 864) * Real.log (1 / δ) + (1000 / 864) * (m : ℝ) := by
        field_simp [hε0.ne']
      have hR : (p : ℝ) * (ε / 3) / 288 = (p : ℝ) * (ε / 864) := by ring
      rw [hL] at hmul
      rw [hR]
      nlinarith
    calc
      Real.exp ((m : ℝ) * Real.log 2 + -((p : ℝ) * (ε / 3) / 288))
        ≤ Real.exp (Real.log (δ / 4)) := Real.exp_le_exp.mpr harg
      _ = δ / 4 := Real.exp_log (by positivity)
  linarith

/-- **Simultaneous Low-Memory Shadow Tomography Corollary (`main.tex:857`)**:
by union bounding Theorem A.2 over all $m$ projectors with failure parameter $\delta / m$,
Algorithm 2 estimates **all** $m$ expectations $\mathbb{E}_\rho[M_i]$ simultaneously within
additive error $\epsilon$ and joint probability at least $1 - \delta$ using
$n \ge 2300 \frac{\sqrt{m}}{\epsilon^2} \log(m / \delta)$ copies of $\rho$ and
$p = \lceil 26000 \frac{m}{\epsilon^2} \log(m / \delta) \rceil$. -/
theorem cor_low_mem {m : ℕ} (hm : 0 < m) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, IsProjector (M j))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {n : ℕ} (hn : 2300 * Real.sqrt (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤ (n : ℝ)) :
    let p := Nat.ceil (26000 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ))
    let N := 2 * n ^ 2
    have hpN : p < N := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      have hlog_ge : Real.log 2 ≤ Real.log ((m : ℝ) / δ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; nlinarith)
      have hlog_gt : (0.69 : ℝ) < Real.log ((m : ℝ) / δ) :=
        lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) hlog_ge
      have hεsq : 4 ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
      have hge2 : (2 : ℝ) ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by nlinarith
      have hbase : (2 : ℝ) ≤ (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
        have := mul_le_mul_of_nonneg_right hm1
          (by positivity : 0 ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ))
        linarith
      have hp_le : (p : ℝ) ≤ 26001 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
        have hceil := Nat.ceil_lt_add_one
          (by positivity : 0 ≤ 26000 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ))
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hn 2
      have hL : (2300 * Real.sqrt (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) ^ 2 =
          5290000 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
      rw [hL] at hsq
      have h1 : (p : ℝ) < (n : ℝ) ^ 2 := by nlinarith
      have hR : (p : ℝ) < (2 * n ^ 2 : ℕ) := by push_cast; nlinarith
      exact Nat.cast_lt.mp hR
    ((algo2PMF ρ hρ M hM n hpN).toOuterMeasure
      {μ | ∃ i : Fin m, ε < |algo2Estimate n N (μ i) - expectVal ρ (M i)|}).toReal ≤ δ := by
  intro p N hpN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  set δ' : ℝ := δ / (m : ℝ)
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr (by nlinarith)
  have hinvδ' : 1 / δ' = (m : ℝ) / δ := by simp only [δ']; field_simp [hm_pos.ne', hδ0.ne']
  have hlog_ge : Real.log 2 ≤ Real.log ((m : ℝ) / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hlog_gt : (0.69 : ℝ) < Real.log ((m : ℝ) / δ) :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) hlog_ge
  have hlog_pos : 0 < Real.log ((m : ℝ) / δ) := lt_trans (by norm_num) hlog_gt
  have hεsq : 4 ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
  have hp_ge : 26000 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤ (p : ℝ) := Nat.le_ceil _
  have hp_le : (p : ℝ) ≤ 26001 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
    have hceil := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 26000 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ))
    have hge2 : (2 : ℝ) ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by nlinarith
    have hbase : (2 : ℝ) ≤ (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
      have := mul_le_mul_of_nonneg_right hm1
        (by positivity : 0 ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ))
      linarith
    linarith
  have hsqrtm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
  have hn1 : 100 * (1 / ε ^ 2) * Real.log (1 / δ') ≤ (n : ℝ) := by
    rw [hinvδ']
    have hpos : 0 ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by positivity
    nlinarith
  have hp_up : (p : ℝ) ≤ (1 / 180) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ')) := by
    rw [hinvδ']
    have hsq := pow_le_pow_left₀ (by positivity) hn 2
    have hL : (2300 * Real.sqrt (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) ^ 2 =
        5290000 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    rw [hL] at hsq
    have h1 : 180 * (p : ℝ) * Real.log ((m : ℝ) / δ) ≤ (n : ℝ) ^ 2 * ε ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
      have hsimp : 5290000 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 * ε ^ 2 =
          5290000 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ^ 2 := by
        field_simp [hε0.ne']
      rw [hsimp] at hmul
      have hp_mul : 180 * (p : ℝ) * Real.log ((m : ℝ) / δ) ≤
          4680180 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hp_le
          (by positivity : 0 ≤ 180 * Real.log ((m : ℝ) / δ))
        linarith
      have hpos : 0 ≤ (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ^ 2 := by positivity
      linarith
    rw [show (1 / 180) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log ((m : ℝ) / δ)) =
      (n : ℝ) ^ 2 * ε ^ 2 / (180 * Real.log ((m : ℝ) / δ)) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  have hp_lo1 : 21000 * (m : ℝ) * (1 / ε ^ 2) * Real.log (1 / δ') ≤ (p : ℝ) := by
    rw [hinvδ']
    have hpos : 0 ≤ (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by positivity
    linarith
  have hp_lo2 : 3000 * Real.log (1 / δ') / ε + 1000 * (m : ℝ) / ε ≤ (p : ℝ) := by
    rw [hinvδ']
    have hinv_le : 1 / ε ≤ 1 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith
    have hterm1 : 3000 * Real.log ((m : ℝ) / δ) / ε ≤
        3000 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
      have : 3000 * Real.log ((m : ℝ) / δ) / ε =
          3000 * (1 / ε) * Real.log ((m : ℝ) / δ) := by ring
      rw [this]
      have h1 : 1 / ε ≤ (m : ℝ) * (1 / ε ^ 2) := by
        nlinarith [show (0 : ℝ) < 1 / ε ^ 2 by positivity]
      have := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      linarith
    have hterm2 : 1000 * (m : ℝ) / ε ≤
        2000 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
      have : 1000 * (m : ℝ) / ε = 1000 * (m : ℝ) * (1 / ε) := by ring
      rw [this]
      have h1 : 1000 * (1 / ε) ≤ 2000 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by nlinarith
      nlinarith
    linarith
  have hunion := toOuterMeasure_exists_le_sum (algo2PMF ρ hρ M hM n hpN)
    (fun i ↦ {μ | ε < |algo2Estimate n N (μ i) - expectVal ρ (M i)|})
  calc
    ((algo2PMF ρ hρ M hM n hpN).toOuterMeasure
        {μ | ∃ i : Fin m, ε < |algo2Estimate n N (μ i) - expectVal ρ (M i)|}).toReal
      ≤ ∑ i : Fin m, ((algo2PMF ρ hρ M hM n hpN).toOuterMeasure
          {μ | ε < |algo2Estimate n N (μ i) - expectVal ρ (M i)|}).toReal := hunion
    _ ≤ ∑ _i : Fin m, δ' := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact thm_smpl_cmpl_low_mem hρ hM hε0 hε1 hδ'0 hδ'1 hn1 hp_up hp_lo1 hp_lo2 i
    _ = (m : ℝ) * δ' := by simp
    _ = δ := by simp only [δ']; field_simp [hm_pos.ne']

/-! ### Section A.3 Implementation Complexity and MSB Non-Robustness (`main.tex:859-873`) -/

/-- Number of qubits in register $B$ of Algorithm 2: $2 \lfloor \log_2 n \rfloor + 2$
(`main.tex:658,716`). -/
def lowMemRegisterBits (n : ℕ) : ℕ :=
  2 * Nat.log 2 n + 2

/-- For any power of two $n = 2^r$, `2 * (2 * n^2) = 2 ^ lowMemRegisterBits n` (`main.tex:658`). -/
theorem two_mul_two_mul_sq_eq_pow_lowMemRegisterBits (r : ℕ) :
    2 * (2 * (2 ^ r) ^ 2) = 2 ^ lowMemRegisterBits (2 ^ r) := by
  rw [lowMemRegisterBits, Nat.log_pow one_lt_two]
  ring

/-- Read-once working ancilla memory of Algorithm 2: $m \cdot (2 \lfloor \log_2 n \rfloor + 2) + 1$
qubits, achieving $O(m \log n)$ working memory (`main.tex:869`). -/
def lowMemReadOnceAncilla (m n : ℕ) : ℕ :=
  m * lowMemRegisterBits n + 1

/-- Gate complexity of Algorithm 2 (excluding $|\psi_p\rangle$ state preparation):
$n \sum_{i=1}^m (2 S_i + 2 \lfloor \log_2 n \rfloor + 2)$ (`main.tex:867`). -/
def lowMemGateCount {m : ℕ} (n : ℕ) (S : Fin m → ℕ) : ℕ :=
  n * ∑ i : Fin m, (2 * S i + lowMemRegisterBits n)

/-- **MSB measurement-noise non-robustness of Algorithm 2 (`main.tex:866`)**:
flipping the most significant bit of the $2N$-state register $B$ (with $N = 2 n^2$), modeled as
$\mu' = (\mu + N) \bmod 2N$, changes `algo2Estimate n (2 * n^2) μ` by **exactly** $2n$ —
demonstrating why Algorithm 2 is NOT robust against single-qubit measurement errors. -/
theorem algo2Estimate_msb_flip_jump {n : ℕ} (hn : 0 < n) (μ : Fin (2 * (2 * n ^ 2))) :
    let N := 2 * n ^ 2
    let μ' : Fin (2 * N) := ⟨(μ.1 + N) % (2 * N), Nat.mod_lt _ (by positivity)⟩
    |algo2Estimate n N μ' - algo2Estimate n N μ| = 2 * (n : ℝ) := by
  intro N μ'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_pos : 0 < N := by positivity
  rw [algo2Estimate_eq, algo2Estimate_eq, ← sub_div, abs_div, abs_of_pos hn_pos,
    centeredInt_eq, centeredInt_eq]
  have hdiff : |(((μ'.1 : ℤ) - (N : ℤ) : ℤ) : ℝ) - (((μ.1 : ℤ) - (N : ℤ) : ℤ) : ℝ)| =
      (N : ℝ) := by
    by_cases hlt : μ.1 < N
    · have hmod : μ'.1 = μ.1 + N := by
        simp only [μ']; exact Nat.mod_eq_of_lt (by omega)
      have hz : ((μ'.1 : ℤ) - (N : ℤ)) - ((μ.1 : ℤ) - (N : ℤ)) = (N : ℤ) := by omega
      have hR : (((μ'.1 : ℤ) - (N : ℤ) : ℤ) : ℝ) -
          (((μ.1 : ℤ) - (N : ℤ) : ℤ) : ℝ) = (N : ℝ) := by
        exact_mod_cast hz
      rw [hR, abs_of_pos (Nat.cast_pos.mpr hN_pos)]
    · have hge : N ≤ μ.1 := Nat.le_of_not_lt hlt
      have hmod : μ'.1 = μ.1 - N := by
        simp only [μ']
        have h1 : μ.1 + N = 2 * N + (μ.1 - N) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hz : ((μ'.1 : ℤ) - (N : ℤ)) - ((μ.1 : ℤ) - (N : ℤ)) = -(N : ℤ) := by omega
      have hR : (((μ'.1 : ℤ) - (N : ℤ) : ℤ) : ℝ) -
          (((μ.1 : ℤ) - (N : ℤ) : ℤ) : ℝ) = -(N : ℝ) := by
        exact_mod_cast hz
      rw [hR, abs_neg, abs_of_pos (Nat.cast_pos.mpr hN_pos)]
  rw [hdiff]
  simp only [N]
  push_cast
  field_simp [hn_pos.ne']

end TheoremA2

end Papers.arxiv_2411_01420
