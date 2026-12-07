module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov, "Effective Method with
Compression for Distributed and Federated Cocoercive Variational Inequalities",
arXiv:2412.14935 (arXiv:2412.14935v1), https://arxiv.org/abs/2412.14935v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.Compression.RandK
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2412_14935.InnerBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# MARINA for Cocoercive Variational Inequalities: Convergence and Communication Complexity

Formalization of the outer-epoch linear convergence guarantee, total per-worker communication
complexity bounds, asymptotic big-$\mathcal{O}$ scaling as $\varepsilon \to 0^+$, balanced
variance-compression specialization ($\alpha = n$, $\delta \le 1 / \alpha$), and concrete
$\mathrm{Rand}\text{-}K$ coordinate-sparsification instantiation for `MARINA` on cocoercive
strongly monotone distributed variational inequalities.

## Main declarations

- **Epoch contraction and main linear convergence**:
  `Papers.arxiv_2412_14935.epoch_norm_finiteSumOp_sq_le`,
  `Papers.arxiv_2412_14935.theorem_1`,
  `Papers.arxiv_2412_14935.theorem_1_of_pos`,
  `Papers.arxiv_2412_14935.theorem_1_iter`.
- **Communication complexity definitions and API**:
  `Papers.arxiv_2412_14935.workerCommCost`,
  `Papers.arxiv_2412_14935.workerCommCost_def`,
  `Papers.arxiv_2412_14935.workerCommCost_zero_left`,
  `Papers.arxiv_2412_14935.workerCommCost_one_right`,
  `Papers.arxiv_2412_14935.outerEpochsForAccuracy`,
  `Papers.arxiv_2412_14935.outerEpochsForAccuracy_def`,
  `Papers.arxiv_2412_14935.outerEpochsForAccuracy_eq_zero_of_le`,
  `Papers.arxiv_2412_14935.outerEpochsForAccuracy_eq_ceil_of_lt`,
  `Papers.arxiv_2412_14935.innerStepsChoice`,
  `Papers.arxiv_2412_14935.innerStepsChoice_def`,
  `Papers.arxiv_2412_14935.le_innerStepsChoice`.
- **Accuracy and communication complexity bounds**:
  `Papers.arxiv_2412_14935.corollary_1_accuracy`,
  `Papers.arxiv_2412_14935.corollary_1_comm_bound`,
  `Papers.arxiv_2412_14935.corollary_1_isBigO`.
- **Balanced variance-compression regime and $\mathrm{Rand}\text{-}K$ instantiation**:
  `Papers.arxiv_2412_14935.remark_1`,
  `Papers.arxiv_2412_14935.remark_1_randK_instantiation`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2412.14935v1`):

- Theorem 1 (`arxiv.tex:473-497`, per-epoch second-moment contraction by $1 / 2$):
  `Papers.arxiv_2412_14935.epoch_norm_finiteSumOp_sq_le`,
  `Papers.arxiv_2412_14935.theorem_1`,
  `Papers.arxiv_2412_14935.theorem_1_of_pos`,
  `Papers.arxiv_2412_14935.theorem_1_iter`.
- Corollary 1 (`arxiv.tex:499-519`, $\varepsilon$-accuracy guarantee and per-worker gradient
  transmission complexity):
  `Papers.arxiv_2412_14935.workerCommCost`,
  `Papers.arxiv_2412_14935.outerEpochsForAccuracy`,
  `Papers.arxiv_2412_14935.innerStepsChoice`,
  `Papers.arxiv_2412_14935.corollary_1_accuracy`,
  `Papers.arxiv_2412_14935.corollary_1_comm_bound`,
  `Papers.arxiv_2412_14935.corollary_1_isBigO`.
- Remark 1 (`arxiv.tex:520-525`, communication complexity under $\alpha = n$ and
  $\delta \le 1 / \alpha$, with concrete $\mathrm{Rand}\text{-}K$ realization):
  `Papers.arxiv_2412_14935.remark_1`,
  `Papers.arxiv_2412_14935.remark_1_randK_instantiation`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2412_14935

/-! ### Private Norm, Measure, and Exponential Helpers -/

section PrivateHelpers

private lemma norm_sq_le_two_mul_sub_add_two_mul {H : Type*} [SeminormedAddCommGroup H]
    (a b : H) :
    ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a - b) b
  have hsq : ‖a‖ ^ 2 ≤ (‖a - b‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg a) htri 2
  nlinarith [sq_nonneg (‖a - b‖ - ‖b‖)]

private lemma integrable_sq_norm_of_memLp {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {ν : Measure Ω} {f : Ω → H} (hf : MemLp f 2 ν) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integral_norm_sq_comp_measurePreserving {α β H : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup H] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {f : β → H} (hf : MemLp f 2 ν) :
    ∫ y, ‖f y‖ ^ 2 ∂ν = ∫ x, ‖f (φ x)‖ ^ 2 ∂μ := by
  have hae : AEStronglyMeasurable (fun y ↦ ‖f y‖ ^ 2) ν := (hf.aestronglyMeasurable.norm).pow 2
  rw [← hφ.map_eq]
  exact integral_map hφ.measurable.aemeasurable (hφ.map_eq ▸ hae)

private lemma integral_norm_sq_eq_zero_of_not_nontrivial {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] (hnt : ¬ Nontrivial H) (ν : Measure Ω) (f : Ω → H) :
    ∫ ω, ‖f ω‖ ^ 2 ∂ν = 0 := by
  have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
  have hzero : ∀ ω, ‖f ω‖ ^ 2 = 0 := fun ω ↦ by
    rw [Subsingleton.elim (f ω) 0, norm_zero, zero_pow two_ne_zero]
  simp_rw [hzero, integral_zero]

private lemma two_div_seven_add_two_exp_neg_five_halves_le_half :
    2 * (1 / 7 : ℝ) + 2 * Real.exp (-(5 / 2 : ℝ)) ≤ (2⁻¹ : ℝ) := by
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow5 : (27 / 10 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
  have hexp5_lhs : (Real.exp 1) ^ 5 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp5_rhs : (Real.exp (5 / 2 : ℝ)) ^ 2 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (28 / 3 : ℝ) ^ 2 < (27 / 10 : ℝ) ^ 5 := by
    norm_num
  have hsq : (28 / 3 : ℝ) ^ 2 < (Real.exp (5 / 2 : ℝ)) ^ 2 := by
    linarith
  have hle_exp : (28 / 3 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
    by_contra! hlt
    have hbad : (Real.exp (5 / 2 : ℝ)) ^ 2 < (28 / 3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos _).le two_ne_zero
    linarith
  have hmul :=
    mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos (-(5 / 2 : ℝ))).le
  have hprod : Real.exp (-(5 / 2 : ℝ)) * Real.exp (5 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma marina_stepsize_properties {ℓ μ α n γ : ℝ} (hℓ : 0 < ℓ)
    (hμℓ : μ ≤ ℓ) (hn : 0 < n) (hα : 0 ≤ α)
    (hγ : γ = 1 / (8 * ℓ * (1 + α / n))) :
    0 < γ ∧
      γ ≤ 1 / (2 * ℓ * (1 + α / n)) ∧
      γ < 1 / (ℓ * (1 + α / n)) ∧
      (γ * ℓ * (1 + α / n)) / (1 - γ * ℓ * (1 + α / n)) = (1 / 7 : ℝ) ∧
      0 ≤ 1 - 2 * γ * μ / 3 := by
  have hc_pos : 0 < 1 + α / n := by positivity
  have hB_pos : 0 < ℓ * (1 + α / n) := mul_pos hℓ hc_pos
  have hγ_pos : 0 < γ := by
    rw [hγ]
    positivity
  have hθ : γ * ℓ * (1 + α / n) = (1 / 8 : ℝ) := by
    rw [hγ]
    field_simp [hℓ.ne', hc_pos.ne']
  have hγ_le : γ ≤ 1 / (2 * ℓ * (1 + α / n)) := by
    rw [hγ, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hγ_lt : γ < 1 / (ℓ * (1 + α / n)) := by
    rw [hγ, div_lt_div_iff₀ (by positivity) hB_pos]
    linarith
  have hratio : (γ * ℓ * (1 + α / n)) / (1 - γ * ℓ * (1 + α / n)) = (1 / 7 : ℝ) := by
    rw [hθ]
    norm_num
  have h1_nonneg : 0 ≤ 1 - 2 * γ * μ / 3 := by
    have hαn : 0 ≤ α / n := div_nonneg hα hn.le
    have hμB : μ ≤ ℓ * (1 + α / n) := by nlinarith
    have hγμ : γ * μ ≤ 1 / 8 := by
      calc γ * μ
          ≤ γ * (ℓ * (1 + α / n)) := mul_le_mul_of_nonneg_left hμB hγ_pos.le
        _ = 1 / 8 := by linarith [hθ]
    linarith
  exact ⟨hγ_pos, hγ_le, hγ_lt, hratio, h1_nonneg⟩

private lemma pow_one_sub_le_exp_neg_five_halves {ℓ μ α n γ : ℝ} {K : ℕ}
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) (hn : 0 < n) (hα : 0 ≤ α)
    (hγ : γ = 1 / (8 * ℓ * (1 + α / n)))
    (hK : 30 * ℓ * (1 + α / n) / μ ≤ (K : ℝ)) :
    (1 - 2 * γ * μ / 3) ^ K ≤ Real.exp (-(5 / 2 : ℝ)) := by
  obtain ⟨hγ_pos, -, -, -, h1_nonneg⟩ :=
    marina_stepsize_properties hℓ hμℓ hn hα hγ
  have hc_pos : 0 < 1 + α / n := by positivity
  have hbase_le : 1 - 2 * γ * μ / 3 ≤ Real.exp (-(2 * γ * μ / 3)) := by
    linarith [Real.add_one_le_exp (-(2 * γ * μ / 3))]
  have hpow_le : (1 - 2 * γ * μ / 3) ^ K ≤ Real.exp ((K : ℝ) * (-(2 * γ * μ / 3))) := by
    calc (1 - 2 * γ * μ / 3) ^ K
        ≤ (Real.exp (-(2 * γ * μ / 3))) ^ K := pow_le_pow_left₀ h1_nonneg hbase_le K
      _ = Real.exp ((K : ℝ) * (-(2 * γ * μ / 3))) := (Real.exp_nat_mul _ K).symm
  have hrate_pos : 0 < 2 * γ * μ / 3 := by positivity
  have hprod_ge : (5 / 2 : ℝ) ≤ (K : ℝ) * (2 * γ * μ / 3) := by
    have hmul := mul_le_mul_of_nonneg_right hK hrate_pos.le
    have hlhs : (30 * ℓ * (1 + α / n) / μ) * (2 * γ * μ / 3) = (5 / 2 : ℝ) := by
      rw [hγ]
      field_simp [hμ.ne', hℓ.ne', hc_pos.ne']
      ring
    linarith
  exact hpow_le.trans (Real.exp_le_exp.mpr (by linarith))

private lemma inv_two_pow_ceil_logb_mul_le {a b : ℝ} (hb : 0 < b) (hlt : b < a) :
    (2⁻¹ : ℝ) ^ Nat.ceil (Real.logb 2 (a / b)) * a ≤ b := by
  have hdiv_pos : 0 < a / b := div_pos (hb.trans hlt) hb
  let S := Nat.ceil (Real.logb 2 (a / b))
  have hrpow : (2 : ℝ) ^ Real.logb 2 (a / b) ≤ (2 : ℝ) ^ (S : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
  rw [Real.rpow_logb zero_lt_two (by norm_num : (2 : ℝ) ≠ 1) hdiv_pos,
    Real.rpow_natCast] at hrpow
  have ha_le : a ≤ (2 : ℝ) ^ S * b := (div_le_iff₀ hb).mp hrpow
  calc (2⁻¹ : ℝ) ^ S * a
      ≤ (2⁻¹ : ℝ) ^ S * ((2 : ℝ) ^ S * b) :=
        mul_le_mul_of_nonneg_left ha_le (by positivity)
    _ = ((2⁻¹ : ℝ) * 2) ^ S * b := by
        rw [mul_pow]
        ring
    _ = b := by norm_num

private lemma one_le_logb_two_of_two_mul_le {a b : ℝ} (hb : 0 < b) (hle : 2 * b ≤ a) :
    1 ≤ Real.logb 2 (a / b) := by
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two two_pos ((le_div_iff₀ hb).mpr hle)

end PrivateHelpers

/-! ### Inner Epoch Operator Contraction and Outer Epoch Linear Convergence -/

section Theorem1Section

/-- **Single-epoch operator-norm second-moment contraction** for `marinaEpoch`: under
$\ell$-cocoercivity of each local operator $F_i$, $\mu$-strong monotonicity of `finiteSumOp F`
($\mu > 0$), an unbiased $\alpha$-compressor, stepsize
$\gamma = \frac{1}{8 \ell (1 + \alpha / n)}$, and inner epoch length
$K \ge \frac{30 \ell (1 + \alpha / n)}{\mu}$, any $L^2(P_0)$ initial iterate $z_0$ satisfies
$\mathbb{E}\|F(z^K)\|^2 \le \frac{1}{2} \mathbb{E}\|F(z_0)\|^2$. -/
theorem epoch_norm_finiteSumOp_sq_le
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {ℓ μ α : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {γ : ℝ} (hγ : γ = 1 / (8 * ℓ * (1 + α / (n : ℝ))))
    {K : ℕ} (hK : 30 * ℓ * (1 + α / (n : ℝ)) / μ ≤ (K : ℝ))
    {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) :
    ∫ p : Ω₀ × ((ℕ × Fin n) → Ξ),
        ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).fst‖ ^ 2
      ∂(P₀.prod (marinaEpochMeasure μC n)) ≤
      (2⁻¹ : ℝ) * ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ := by
  by_cases hnt : Nontrivial H
  · obtain ⟨hℓ, hμℓ⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
    have hn : 0 < n := pos_of_isStronglyMonotone_finiteSumOp hμ hstrong
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hα : 0 ≤ α := hC.nonneg
    have hFcoc : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i) :=
      fun i ↦ (isCocoercive_inv_iff hℓ).mpr (hF i)
    obtain ⟨hγ_pos, hγ_le, hγ_lt, hratio, -⟩ :=
      marina_stepsize_properties hℓ hμℓ hn_pos hα hγ
    let P_prod := P₀.prod (marinaEpochMeasure μC n)
    obtain ⟨-, hg_mem, hF_mem, -⟩ := memLp_marinaEpoch hℓ hFcoc hC hC_meas γ hz₀ K
    have herr_mem :
        MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
            finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).fst -
              (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).snd)
          2 P_prod :=
      hF_mem.sub hg_mem
    have hint_F := integrable_sq_norm_of_memLp hF_mem
    have hint_err := integrable_sq_norm_of_memLp herr_mem
    have hint_g := integrable_sq_norm_of_memLp hg_mem
    have hsplit :
        ∫ p, ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).fst‖ ^ 2
            ∂P_prod ≤
          2 * ∫ p, ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).fst -
              (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).snd‖ ^ 2 ∂P_prod +
            2 * ∫ p, ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).snd‖ ^ 2 ∂P_prod := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_err.const_mul 2) (hint_g.const_mul 2)]
      exact integral_mono hint_F ((hint_err.const_mul 2).add (hint_g.const_mul 2)) fun p ↦
        norm_sq_le_two_mul_sub_add_two_mul _ _
    have hlem2 := lemma_2 hμ hF hstrong hC hC_meas hγ_pos hγ_lt hz₀ K
    rw [hratio] at hlem2
    have hlem1 := lemma_1 hμ hF hstrong hC hC_meas hγ_pos hγ_le hz₀ K
    have hpow := pow_one_sub_le_exp_neg_five_halves hℓ hμ hμℓ hn_pos hα hγ hK
    have hI0_nonneg : 0 ≤ ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hg_exp :
        ∫ p, ‖(marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).snd‖ ^ 2 ∂P_prod ≤
          Real.exp (-(5 / 2 : ℝ)) * ∫ ω, ‖finiteSumOp F (z₀ ω)‖ ^ 2 ∂P₀ :=
      hlem1.trans (mul_le_mul_of_nonneg_right hpow hI0_nonneg)
    have hnum :=
      mul_le_mul_of_nonneg_right two_div_seven_add_two_exp_neg_five_halves_le_half hI0_nonneg
    dsimp only [P_prod] at hsplit hg_exp ⊢
    linarith
  · rw [integral_norm_sq_eq_zero_of_not_nontrivial hnt,
      integral_norm_sq_eq_zero_of_not_nontrivial hnt, mul_zero]

/-- **Per-epoch linear contraction of `MARINA`** across outer epochs `s ↦ s + 1`: under
$\ell$-cocoercivity of each local operator $F_i$, $\mu$-strong monotonicity of `finiteSumOp F`
($\mu > 0$), an unbiased $\alpha$-compressor, $\gamma = \frac{1}{8 \ell (1 + \alpha / n)}$, and
$K \ge \frac{30 \ell (1 + \alpha / n)}{\mu}$, the outer trajectory satisfies
$\mathbb{E}\|F(\tilde{z}^{s+1})\|^2 \le \frac{1}{2} \mathbb{E}\|F(\tilde{z}^s)\|^2$. -/
theorem theorem_1
    {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {ℓ μ α : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {γ : ℝ} (hγ : γ = 1 / (8 * ℓ * (1 + α / (n : ℝ))))
    {K : ℕ} (hK : 30 * ℓ * (1 + α / (n : ℝ)) / μ ≤ (K : ℝ))
    (zInit : H) (s : ℕ) :
    ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
        ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) (s + 1))‖ ^ 2
      ∂(marinaMeasure μC n) ≤
      (2⁻¹ : ℝ) *
        ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
            ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s)‖ ^ 2
          ∂(marinaMeasure μC n) := by
  by_cases hnt : Nontrivial H
  · obtain ⟨hℓ, -⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
    have hFcoc : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i) :=
      fun i ↦ (isCocoercive_inv_iff hℓ).mpr (hF i)
    let P₀ := (marinaMeasure μC n).map (outerPrefixProj s n)
    let z₀ : (Fin s × ℕ × Fin n → Ξ) → H := marinaOuterPrefix F C γ K zInit s
    have hz₀ : MemLp z₀ 2 P₀ := memLp_marinaOuterPrefix hℓ hFcoc hC hC_meas γ K zInit s
    have hepoch := epoch_norm_finiteSumOp_sq_le hμ hF hstrong hC hC_meas hγ hK hz₀
    have hmp_split := measurePreserving_outerEpochSplit μC s n
    have hF_epoch_mem := memLp_marinaEpoch_finiteSumOp hℓ hFcoc hC hC_meas γ hz₀ K
    have hlhs :
        ∫ p : (Fin s × ℕ × Fin n → Ξ) × ((ℕ × Fin n) → Ξ),
            ‖finiteSumOp F (marinaEpoch F C γ (z₀ p.fst) (Function.curry p.snd) K).fst‖ ^ 2
          ∂(P₀.prod (marinaEpochMeasure μC n)) =
          ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
              ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) (s + 1))‖ ^ 2
            ∂(marinaMeasure μC n) := by
      rw [integral_norm_sq_comp_measurePreserving hmp_split hF_epoch_mem]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [z₀]
      rw [outerEpochSplit_apply, ← marinaOuter_succ_eq_outerEpochSplit]
    have hmp_pref : MeasurePreserving (outerPrefixProj (Ξ := Ξ) s n) (marinaMeasure μC n) P₀ :=
      ⟨measurable_outerPrefixProj s n, rfl⟩
    have hFz₀_mem : MemLp (fun η ↦ finiteSumOp F (z₀ η)) 2 P₀ := by
      have hlip := finiteSumOp_lipschitzWith hℓ hF
      have hae : AEStronglyMeasurable (fun η ↦ finiteSumOp F (z₀ η)) P₀ :=
        hlip.continuous.comp_aestronglyMeasurable hz₀.aestronglyMeasurable
      refine ((hz₀.norm.const_smul ℓ).add (memLp_const ‖finiteSumOp F 0‖)).mono' hae
        (ae_of_all _ fun η ↦ ?_)
      calc ‖finiteSumOp F (z₀ η)‖
          ≤ ‖finiteSumOp F (z₀ η) - finiteSumOp F 0‖ + ‖finiteSumOp F 0‖ :=
            norm_le_norm_sub_add _ _
        _ ≤ ℓ * ‖z₀ η‖ + ‖finiteSumOp F 0‖ := by
            gcongr
            have hd := hlip.dist_le_mul (z₀ η) 0
            rwa [dist_eq_norm, dist_zero_right, Real.coe_toNNReal ℓ hℓ.le] at hd
    have hrhs :
        ∫ η, ‖finiteSumOp F (z₀ η)‖ ^ 2 ∂P₀ =
          ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
              ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s)‖ ^ 2
            ∂(marinaMeasure μC n) := by
      rw [integral_norm_sq_comp_measurePreserving hmp_pref hFz₀_mem]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [z₀]
      rw [← marinaOuter_eq_marinaOuterPrefix]
    rwa [hlhs, hrhs] at hepoch
  · rw [integral_norm_sq_eq_zero_of_not_nontrivial hnt,
      integral_norm_sq_eq_zero_of_not_nontrivial hnt, mul_zero]

/-- One-indexed epoch contraction form $\mathbb{E}\|F(\tilde{z}^s)\|^2 \le
\frac{1}{2} \mathbb{E}\|F(\tilde{z}^{s-1})\|^2$ for `1 ≤ s`. -/
theorem theorem_1_of_pos
    {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {ℓ μ α : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {γ : ℝ} (hγ : γ = 1 / (8 * ℓ * (1 + α / (n : ℝ))))
    {K : ℕ} (hK : 30 * ℓ * (1 + α / (n : ℝ)) / μ ≤ (K : ℝ))
    (zInit : H) {s : ℕ} (hs : 1 ≤ s) :
    ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
        ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s)‖ ^ 2
      ∂(marinaMeasure μC n) ≤
      (2⁻¹ : ℝ) *
        ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
            ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) (s - 1))‖ ^ 2
          ∂(marinaMeasure μC n) := by
  conv_lhs => rw [← Nat.sub_add_cancel hs]
  exact theorem_1 hμ hF hstrong hC hC_meas hγ hK zInit (s - 1)

/-- **Multi-epoch geometric convergence of `MARINA`**: after `S` outer epochs under the stepsize
and inner-epoch-length conditions of `Papers.arxiv_2412_14935.theorem_1`,
$\mathbb{E}\|F(\tilde{z}^S)\|^2 \le (1 / 2)^S \|F(z_{\mathrm{init}})\|^2$. -/
theorem theorem_1_iter
    {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {ℓ μ α : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {γ : ℝ} (hγ : γ = 1 / (8 * ℓ * (1 + α / (n : ℝ))))
    {K : ℕ} (hK : 30 * ℓ * (1 + α / (n : ℝ)) / μ ≤ (K : ℝ))
    (zInit : H) (S : ℕ) :
    ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
        ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) S)‖ ^ 2
      ∂(marinaMeasure μC n) ≤
      (2⁻¹ : ℝ) ^ S * ‖finiteSumOp F zInit‖ ^ 2 := by
  induction S with
  | zero =>
      simp_rw [marinaOuter_zero]
      rw [integral_const, probReal_univ, one_smul, pow_zero, one_mul]
  | succ s ih =>
      calc
        ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
            ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) (s + 1))‖ ^ 2
          ∂(marinaMeasure μC n)
          ≤ (2⁻¹ : ℝ) *
              ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
                  ‖finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s)‖ ^ 2
                ∂(marinaMeasure μC n) :=
            theorem_1 hμ hF hstrong hC hC_meas hγ hK zInit s
        _ ≤ (2⁻¹ : ℝ) * ((2⁻¹ : ℝ) ^ s * ‖finiteSumOp F zInit‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2⁻¹ : ℝ) ^ (s + 1) * ‖finiteSumOp F zInit‖ ^ 2 := by
            rw [pow_succ']
            ring

end Theorem1Section

/-! ### Communication Complexity Definitions and API -/

section ComplexityDefs

/-- Per-worker full-operator-equivalent communication cost across `S` outer epochs of length `K`
when each compressed message transmits a fraction `δ` of a full operator evaluation:
`S * (1 + δ * (K - 1))`. -/
@[expose]
noncomputable def workerCommCost (S K : ℕ) (δ : ℝ) : ℝ :=
  (S : ℝ) * (1 + δ * ((K : ℝ) - 1))

/-- Definitional unfolding of `Papers.arxiv_2412_14935.workerCommCost`. -/
theorem workerCommCost_def (S K : ℕ) (δ : ℝ) :
    workerCommCost S K δ = (S : ℝ) * (1 + δ * ((K : ℝ) - 1)) :=
  rfl

/-- Zero outer epochs incur zero per-worker communication cost. -/
@[simp, grind =]
theorem workerCommCost_zero_left (K : ℕ) (δ : ℝ) :
    workerCommCost 0 K δ = 0 := by
  rw [workerCommCost_def, Nat.cast_zero, zero_mul]

/-- An inner epoch of length `1` incurs `S` full-operator transmissions per worker. -/
@[simp, grind =]
theorem workerCommCost_one_right (S : ℕ) (δ : ℝ) :
    workerCommCost S 1 δ = (S : ℝ) := by
  rw [workerCommCost_def, Nat.cast_one, sub_self, mul_zero, add_zero, mul_one]

/-- Number of outer epochs sufficient to guarantee $\mathbb{E}\|F(\tilde{z}^S)\|^2 \le
\varepsilon^2$: `0` when `‖finiteSumOp F zInit‖ ^ 2 ≤ ε ^ 2`, and
`⌈log₂ (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)⌉₊` otherwise. -/
@[expose]
noncomputable def outerEpochsForAccuracy {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} (F : Fin n → H → H) (zInit : H) (ε : ℝ) : ℕ :=
  if ‖finiteSumOp F zInit‖ ^ 2 ≤ ε ^ 2 then 0
  else Nat.ceil (Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2412_14935.outerEpochsForAccuracy`. -/
theorem outerEpochsForAccuracy_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (zInit : H) (ε : ℝ) :
    outerEpochsForAccuracy F zInit ε =
      if ‖finiteSumOp F zInit‖ ^ 2 ≤ ε ^ 2 then 0
      else Nat.ceil (Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)) :=
  rfl

/-- When the initial operator norm already satisfies `‖finiteSumOp F zInit‖ ^ 2 ≤ ε ^ 2`,
`outerEpochsForAccuracy` is `0`. -/
theorem outerEpochsForAccuracy_eq_zero_of_le {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} {F : Fin n → H → H} {zInit : H} {ε : ℝ}
    (h : ‖finiteSumOp F zInit‖ ^ 2 ≤ ε ^ 2) :
    outerEpochsForAccuracy F zInit ε = 0 := by
  rw [outerEpochsForAccuracy_def, ite_eq_left h]

/-- When `ε ^ 2 < ‖finiteSumOp F zInit‖ ^ 2`, `outerEpochsForAccuracy` equals
`Nat.ceil (Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2))`. -/
theorem outerEpochsForAccuracy_eq_ceil_of_lt {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} {F : Fin n → H → H} {zInit : H} {ε : ℝ}
    (h : ε ^ 2 < ‖finiteSumOp F zInit‖ ^ 2) :
    outerEpochsForAccuracy F zInit ε =
      Nat.ceil (Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)) := by
  rw [outerEpochsForAccuracy_def, ite_eq_right (not_le.mpr h)]

/-- Canonical integer inner-epoch length `⌈30 * ℓ * (1 + α / n) / μ⌉₊` for `MARINA`. -/
@[expose]
noncomputable def innerStepsChoice (ℓ α μ : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (30 * ℓ * (1 + α / (n : ℝ)) / μ)

/-- Definitional unfolding of `Papers.arxiv_2412_14935.innerStepsChoice`. -/
theorem innerStepsChoice_def (ℓ α μ : ℝ) (n : ℕ) :
    innerStepsChoice ℓ α μ n = Nat.ceil (30 * ℓ * (1 + α / (n : ℝ)) / μ) :=
  rfl

/-- `Papers.arxiv_2412_14935.innerStepsChoice` satisfies the inner-epoch threshold
`30 * ℓ * (1 + α / n) / μ ≤ innerStepsChoice ℓ α μ n`. -/
theorem le_innerStepsChoice (ℓ α μ : ℝ) (n : ℕ) :
    30 * ℓ * (1 + α / (n : ℝ)) / μ ≤ (innerStepsChoice ℓ α μ n : ℝ) := by
  rw [innerStepsChoice_def]
  exact Nat.le_ceil _

end ComplexityDefs

/-! ### Accuracy Guarantee and Communication Complexity Bounds -/

section Corollary1Section

/-- **Target $\varepsilon$-accuracy guarantee for `MARINA`**: with stepsize
$\gamma = \frac{1}{8 \ell (1 + \alpha / n)}$, inner epoch length `innerStepsChoice ℓ α μ n`, and
outer epoch count `outerEpochsForAccuracy F zInit ε`, every $\varepsilon > 0$ achieves
$\mathbb{E}\|F(\tilde{z}^S)\|^2 \le \varepsilon^2$. -/
theorem corollary_1_accuracy
    {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {ℓ μ α : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (zInit : H) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
        ‖finiteSumOp F
          (marinaOuter F C (1 / (8 * ℓ * (1 + α / (n : ℝ)))) (innerStepsChoice ℓ α μ n) zInit
            (fun s' k i ↦ ω (s', k, i)) (outerEpochsForAccuracy F zInit ε))‖ ^ 2
      ∂(marinaMeasure μC n) ≤ ε ^ 2 := by
  have hiter := theorem_1_iter hμ hF hstrong hC hC_meas rfl (le_innerStepsChoice ℓ α μ n) zInit
    (outerEpochsForAccuracy F zInit ε)
  refine hiter.trans ?_
  by_cases hle : ‖finiteSumOp F zInit‖ ^ 2 ≤ ε ^ 2
  · rw [outerEpochsForAccuracy_eq_zero_of_le hle, pow_zero, one_mul]
    exact hle
  · rw [outerEpochsForAccuracy_eq_ceil_of_lt (lt_of_not_ge hle)]
    exact inv_two_pow_ceil_logb_mul_le (sq_pos_of_pos hε) (lt_of_not_ge hle)

/-- **Explicit non-asymptotic per-worker communication complexity bound**: when the compressor
retains fraction $\delta \in (0, 1]$ and $0 < \varepsilon$ satisfies
$2 \varepsilon^2 \le \|F(z_{\mathrm{init}})\|^2$, the per-worker communication cost of `MARINA` is
at most $60 (1 + \delta (\ell / \mu) (1 + \alpha / n)) \log_2 (\|F(z_{\mathrm{init}})\|^2 /
\varepsilon^2)$. -/
theorem corollary_1_comm_bound
    {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ} {ℓ μ α δ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    {zInit : H} {ε : ℝ} (hε_pos : 0 < ε) (hε_le : 2 * ε ^ 2 ≤ ‖finiteSumOp F zInit‖ ^ 2) :
    workerCommCost (outerEpochsForAccuracy F zInit ε) (innerStepsChoice ℓ α μ n) δ ≤
      60 * (1 + δ * (ℓ / μ) * (1 + α / (n : ℝ))) *
        Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hf_pos : 0 < ‖finiteSumOp F zInit‖ ^ 2 := by linarith
  have hf_ne : finiteSumOp F zInit ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hf_pos
    exact lt_irrefl 0 hf_pos
  have hnt : Nontrivial H := ⟨⟨finiteSumOp F zInit, 0, hf_ne⟩⟩
  obtain ⟨hℓ, -⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
  have hn : 0 < n := pos_of_isStronglyMonotone_finiteSumOp hμ hstrong
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα : 0 ≤ α := hC.nonneg
  have hδ_pos : 0 < δ := hδ.1
  let L := Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)
  have hL_ge_one : 1 ≤ L := one_le_logb_two_of_two_mul_le hε2_pos hε_le
  have hS_le : (outerEpochsForAccuracy F zInit ε : ℝ) ≤ 2 * L := by
    have hlt : ε ^ 2 < ‖finiteSumOp F zInit‖ ^ 2 := by linarith
    rw [outerEpochsForAccuracy_eq_ceil_of_lt hlt]
    have hceil : (Nat.ceil L : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  let X := 30 * ℓ * (1 + α / (n : ℝ)) / μ
  have hX_pos : 0 < X := by positivity
  have hK_sub_le : (innerStepsChoice ℓ α μ n : ℝ) - 1 ≤ X := by
    rw [innerStepsChoice_def]
    linarith [Nat.ceil_lt_add_one hX_pos.le]
  have hinner_le :
      1 + δ * ((innerStepsChoice ℓ α μ n : ℝ) - 1) ≤
        30 * (1 + δ * (ℓ / μ) * (1 + α / (n : ℝ))) := by
    have hδK : δ * ((innerStepsChoice ℓ α μ n : ℝ) - 1) ≤ δ * X :=
      mul_le_mul_of_nonneg_left hK_sub_le hδ_pos.le
    have hδX : δ * X = 30 * (δ * (ℓ / μ) * (1 + α / (n : ℝ))) := by
      dsimp only [X]
      ring
    linarith
  rw [workerCommCost_def]
  calc (outerEpochsForAccuracy F zInit ε : ℝ) *
        (1 + δ * ((innerStepsChoice ℓ α μ n : ℝ) - 1))
      ≤ (2 * L) * (30 * (1 + δ * (ℓ / μ) * (1 + α / (n : ℝ)))) :=
        mul_le_mul hS_le hinner_le
          (by
            have hK_ge : (1 : ℝ) ≤ (innerStepsChoice ℓ α μ n : ℝ) := by
              rw [innerStepsChoice_def]
              exact_mod_cast Nat.ceil_pos.mpr hX_pos
            nlinarith)
          (by linarith)
    _ = 60 * (1 + δ * (ℓ / μ) * (1 + α / (n : ℝ))) * L := by ring

/-- **Joint $\varepsilon$-accuracy and asymptotic $\mathcal{O}(\cdot)$ communication complexity** as
$\varepsilon \to 0^+$: for any initial point with $F(z_{\mathrm{init}}) \neq 0$, `MARINA` achieves
$\mathbb{E}\|F(\tilde{z}^S)\|^2 \le \varepsilon^2$ for all $\varepsilon > 0$ with per-worker
communication cost $\mathcal{O}((1 + \delta (\ell / \mu) (1 + \alpha / n)) \log_2
(\|F(z_{\mathrm{init}})\|^2 / \varepsilon^2))$. -/
theorem corollary_1_isBigO
    {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {ℓ μ α δ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    {zInit : H} (hf0 : finiteSumOp F zInit ≠ 0) :
    (∀ ε : ℝ, 0 < ε →
        ∫ ω : (ℕ × ℕ × Fin n) → Ξ,
            ‖finiteSumOp F
              (marinaOuter F C (1 / (8 * ℓ * (1 + α / (n : ℝ)))) (innerStepsChoice ℓ α μ n) zInit
                (fun s' k i ↦ ω (s', k, i)) (outerEpochsForAccuracy F zInit ε))‖ ^ 2
          ∂(marinaMeasure μC n) ≤ ε ^ 2) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun ε ↦ workerCommCost (outerEpochsForAccuracy F zInit ε) (innerStepsChoice ℓ α μ n) δ)
        (fun ε ↦ (1 + δ * (ℓ / μ) * (1 + α / (n : ℝ))) *
          Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)) := by
  refine ⟨fun ε hε ↦ corollary_1_accuracy hμ hF hstrong hC hC_meas zInit hε, ?_⟩
  have hnt : Nontrivial H := ⟨⟨finiteSumOp F zInit, 0, hf0⟩⟩
  obtain ⟨hℓ, -⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
  have hn : 0 < n := pos_of_isStronglyMonotone_finiteSumOp hμ hstrong
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα : 0 ≤ α := hC.nonneg
  have hδ_pos : 0 < δ := hδ.1
  have hf_norm_pos : 0 < ‖finiteSumOp F zInit‖ := norm_pos_iff.mpr hf0
  have hr_pos : 0 < ‖finiteSumOp F zInit‖ / 2 := half_pos hf_norm_pos
  refine Asymptotics.IsBigO.of_bound 60 ?_
  have hev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε < ‖finiteSumOp F zInit‖ / 2 ∧ 0 < ε :=
    Filter.Eventually.and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hr_pos))
      self_mem_nhdsWithin
  filter_upwards [hev] with ε ⟨hε_lt, hε_pos⟩
  have hε_le : 2 * ε ^ 2 ≤ ‖finiteSumOp F zInit‖ ^ 2 := by
    nlinarith
  have hX_pos : 0 < 30 * ℓ * (1 + α / (n : ℝ)) / μ := by positivity
  have hK_ge : (1 : ℝ) ≤ (innerStepsChoice ℓ α μ n : ℝ) := by
    rw [innerStepsChoice_def]
    exact_mod_cast Nat.ceil_pos.mpr hX_pos
  have hcost_nonneg :
      0 ≤ workerCommCost (outerEpochsForAccuracy F zInit ε) (innerStepsChoice ℓ α μ n) δ := by
    rw [workerCommCost_def]
    exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have hL_ge_one : 1 ≤ Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2) :=
    one_le_logb_two_of_two_mul_le (sq_pos_of_pos hε_pos) hε_le
  have hrhs_nonneg :
      0 ≤ (1 + δ * (ℓ / μ) * (1 + α / (n : ℝ))) *
          Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  rw [Real.norm_of_nonneg hcost_nonneg, Real.norm_of_nonneg hrhs_nonneg, ← mul_assoc]
  exact corollary_1_comm_bound hμ hF hstrong hC hδ hε_pos hε_le

end Corollary1Section

/-! ### Balanced Variance-Compression Regime and $\mathrm{Rand}\text{-}K$ Instantiation -/

section Remark1Section

/-- **Balanced variance-compression communication complexity** ($\alpha = n$,
$\delta \le 1 / \alpha$): the per-epoch complexity factor satisfies
$1 + \delta (\ell / \mu) (1 + \alpha / n) \le 2 (1 + \ell / (\mu n))$, yielding the explicit
$120 (1 + \ell / (\mu n)) \log_2 (\|F(z_{\mathrm{init}})\|^2 / \varepsilon^2)$ bound for
$2 \varepsilon^2 \le \|F(z_{\mathrm{init}})\|^2$ and asymptotic
$\mathcal{O}((1 + \ell / (\mu n)) \log_2 (\|F(z_{\mathrm{init}})\|^2 / \varepsilon^2))$ scaling as
$\varepsilon \to 0^+$. -/
theorem remark_1
    {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μC : Measure Ξ}
    [IsProbabilityMeasure μC] {ℓ μ α δ : ℝ}
    (hμ : 0 < μ)
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ)
    (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hC : IsUnbiasedCompressor C μC α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hα_eq : α = (n : ℝ)) (hδ_le : δ ≤ 1 / α)
    {zInit : H} (hf0 : finiteSumOp F zInit ≠ 0) :
    1 + δ * (ℓ / μ) * (1 + α / (n : ℝ)) ≤ 2 * (1 + ℓ / (μ * (n : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → 2 * ε ^ 2 ≤ ‖finiteSumOp F zInit‖ ^ 2 →
        workerCommCost (outerEpochsForAccuracy F zInit ε) (innerStepsChoice ℓ α μ n) δ ≤
          120 * (1 + ℓ / (μ * (n : ℝ))) *
            Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun ε ↦ workerCommCost (outerEpochsForAccuracy F zInit ε) (innerStepsChoice ℓ α μ n) δ)
        (fun ε ↦ (1 + ℓ / (μ * (n : ℝ))) *
          Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)) := by
  have hnt : Nontrivial H := ⟨⟨finiteSumOp F zInit, 0, hf0⟩⟩
  obtain ⟨hℓ, -⟩ := pos_and_le_of_isStronglyMonotone_finiteSumOp hμ hstrong hF
  have hn : 0 < n := pos_of_isStronglyMonotone_finiteSumOp hμ hstrong
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfactor : 1 + δ * (ℓ / μ) * (1 + α / (n : ℝ)) ≤ 2 * (1 + ℓ / (μ * (n : ℝ))) := by
    have h1 : 1 + α / (n : ℝ) = 2 := by
      rw [hα_eq, div_self hn_pos.ne']
      norm_num
    have hδn : δ ≤ 1 / (n : ℝ) := hα_eq ▸ hδ_le
    have hmul : δ * ((ℓ / μ) * 2) ≤ (1 / (n : ℝ)) * ((ℓ / μ) * 2) :=
      mul_le_mul_of_nonneg_right hδn (by positivity)
    have hdiv_eq : (1 / (n : ℝ)) * ((ℓ / μ) * 2) = 2 * (ℓ / (μ * (n : ℝ))) := by
      field_simp [hμ.ne', hn_pos.ne']
    rw [h1]
    linarith
  have hbound :
      ∀ ε : ℝ, 0 < ε → 2 * ε ^ 2 ≤ ‖finiteSumOp F zInit‖ ^ 2 →
        workerCommCost (outerEpochsForAccuracy F zInit ε) (innerStepsChoice ℓ α μ n) δ ≤
          120 * (1 + ℓ / (μ * (n : ℝ))) *
            Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2) := by
    intro ε hε_pos hε_le
    have hcor := corollary_1_comm_bound hμ hF hstrong hC hδ hε_pos hε_le
    have hL_ge_one : 1 ≤ Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2) :=
      one_le_logb_two_of_two_mul_le (sq_pos_of_pos hε_pos) hε_le
    have hscale :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfactor (by norm_num : (0 : ℝ) ≤ 60))
        (by linarith : (0 : ℝ) ≤ Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2))
    linarith
  have hbigO_cor := (corollary_1_isBigO hμ hF hstrong hC hC_meas hδ hf0).right
  have hbigO_fac :
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun ε : ℝ ↦ (1 + δ * (ℓ / μ) * (1 + α / (n : ℝ))) *
          Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2))
        (fun ε : ℝ ↦ (1 + ℓ / (μ * (n : ℝ))) *
          Real.logb 2 (‖finiteSumOp F zInit‖ ^ 2 / ε ^ 2)) := by
    refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun ε ↦ ?_)
    have hc1 : 0 ≤ 1 + δ * (ℓ / μ) * (1 + α / (n : ℝ)) := by
      rw [hα_eq]
      have hδ_pos : 0 < δ := hδ.1
      positivity
    have hc2 : 0 ≤ 1 + ℓ / (μ * (n : ℝ)) := by positivity
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
  exact ⟨hfactor, hbound, hbigO_cor.trans hbigO_fac⟩

/-- **Concrete $\mathrm{Rand}\text{-}K$ instantiation of the balanced variance-compression
regime** on `EuclideanSpace ℝ (Fin d)`: when `0 < n`, `1 ≤ k`, and `d = (n + 1) * k`, the
coordinate-sparsification operator `Optimization.randKApply (Fin d) k` under
`Optimization.randKMeasure` is a jointly strongly measurable unbiased compressor with exact
variance parameter `α = n` and compression ratio `δ = k / d ∈ (0, 1]` satisfying `δ ≤ 1 / n`. -/
theorem remark_1_randK_instantiation {n k d : ℕ} (hn : 0 < n) (hk_pos : 1 ≤ k)
    (hd : d = (n + 1) * k) :
    let hk : k ≤ Fintype.card (Fin d) :=
      (Fintype.card_fin d).symm ▸ hd.symm ▸ Nat.le_mul_of_pos_left k (Nat.succ_pos n)
    IsUnbiasedCompressor (randKApply (Fin d) k) (randKMeasure (Fin d) hk) (n : ℝ) ∧
      StronglyMeasurable (Function.uncurry (randKApply (Fin d) k)) ∧
      randKRatio (Fin d) k ∈ Set.Ioc (0 : ℝ) 1 ∧
      randKRatio (Fin d) k ≤ 1 / (n : ℝ) := by
  intro hk
  have hk_lt : k < Fintype.card (Fin d) := by
    rw [Fintype.card_fin, hd, Nat.add_one_mul]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos hn hk_pos)
  have hvar_eq : (Fintype.card (Fin d) : ℝ) / (k : ℝ) - 1 = (n : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Fintype.card_fin, hd]
    push_cast
    field_simp [hk_ne]
    ring
  refine ⟨?_, stronglyMeasurable_uncurry_randKApply (Fin d) k,
    randKRatio_mem_Ioc hk_pos hk, ?_⟩
  · rw [← hvar_eq]
    exact isUnbiasedCompressor_randK hk_pos hk
  · rw [← hvar_eq]
    exact randKRatio_le_inv_variance hk_pos hk_lt

end Remark1Section

end Papers.arxiv_2412_14935
