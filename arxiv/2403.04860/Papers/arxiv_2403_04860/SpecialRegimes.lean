module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v1), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2403_04860.ExtrapolationDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2403_04860.ParameterClasses
import Papers.arxiv_2403_04860.RavineGradientRate
import Papers.arxiv_2403_04860.StochasticNesterov
import Papers.arxiv_2403_04860.StochasticRavine
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Special Extrapolation Regimes (`arxiv-2403.04860`)

Specializations of the stochastic Ravine convergence theorems to the three parameter regimes of
Section 5 (`α_k = 1 - α / k`, Nesterov variant `α_k = k / (k + α)`, `α_k = 1 - α / k^r` for
`r ∈ (0, 1)`, and constant `α_k ≡ α ∈ [0, 1)`), from Section 5 of Hedy Attouch, Jalal Fadili, and
Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated gradient method with general
extrapolation coefficients"* (`arXiv:2403.04860v1`).

## Main declarations

- **Regime 1 (`α_k = 1 - α / k` and `α_k = k / (k + α)`, `α > 3`)**:
  - `Papers.«arxiv-2403.04860».srag_linear_extrap_rates`: general linear-weight rate and
    gradient-summability theorem on an arbitrary real Hilbert space.
  - `Papers.«arxiv-2403.04860».srag_cor_one_sub_div`: Corollary 5.3 for `α_k = 1 - α / k`.
  - `Papers.«arxiv-2403.04860».srag_cor_div_add`: Nesterov-parameter variant `α_k = k / (k + α)`.
- **Regime 2 (`α_k = 1 - α / k^r`, `α > 0`, `r ∈ (0, 1)`)**:
  - `Papers.«arxiv-2403.04860».srag_cor_one_sub_div_rpow_rates`,
    `Papers.«arxiv-2403.04860».srag_cor_one_sub_div_rpow`: Corollary 5.4.
- **Regime 3 (`α_k ≡ α ∈ [0, 1)`)**:
  - `Papers.«arxiv-2403.04860».srag_cor_const_rates`,
    `Papers.«arxiv-2403.04860».srag_cor_const`: Corollary 5.5.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v1`):
- Corollary 5.3 (`\label{co.alpha_k=1-alpha/k}`, lines 1662–1678) and variant (`k / (k + α)`,
  line 1680): `srag_linear_extrap_rates`, `srag_cor_one_sub_div`, `srag_cor_div_add`.
- Corollary 5.4 (`\label{co.alpha_k=1-alpha/k^r}`, lines 1693–1708):
  `srag_cor_one_sub_div_rpow`.
- Corollary 5.5 (`\label{co.alpha_k_non-increasing}`, lines 1715–1727): `srag_cor_const`.

-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2403_04860

/-! ### Private comparison helpers -/

section Helpers

private lemma isLittleO_one_div_of_le_mul {K₀ : ℕ} {u a b : ℕ → ℝ} {C : ℝ}
    (ha_pos : ∀ k ≥ K₀, 0 < a k) (hb_pos : ∀ k ≥ K₀, 0 < b k)
    (hba : ∀ k ≥ K₀, b k ≤ C * a k)
    (ho : u =o[atTop] (fun k ↦ 1 / a k)) :
    u =o[atTop] (fun k ↦ 1 / b k) := by
  refine ho.trans_isBigO (IsBigO.of_bound (max C 0) ?_)
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have ha : 0 < a k := ha_pos k hk
  have hb : 0 < b k := hb_pos k hk
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr ha.le),
    Real.norm_of_nonneg (one_div_nonneg.mpr hb.le)]
  have hba' : b k ≤ max C 0 * a k :=
    (hba k hk).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) ha.le)
  have h1 : 1 / a k = b k / (a k * b k) := by field_simp
  have h2 : max C 0 * (1 / b k) = (max C 0 * a k) / (a k * b k) := by field_simp
  rw [h1, h2]
  exact div_le_div_of_nonneg_right hba' (mul_nonneg ha.le hb.le)

private lemma summable_of_le_mul_from {K₀ : ℕ} {u v : ℕ → ℝ} (C : ℝ)
    (hv : Summable v) (hu_nn : ∀ k ≥ K₀, 0 ≤ u k) (huv : ∀ k ≥ K₀, u k ≤ C * v k) :
    Summable u :=
  (summable_nat_add_iff K₀).mp
    (Summable.of_nonneg_of_le (fun n ↦ hu_nn _ (Nat.le_add_left K₀ n))
      (fun n ↦ huv _ (Nat.le_add_left K₀ n)) ((summable_nat_add_iff K₀).mpr (hv.mul_left C)))

private lemma grad_isLittleO_of_summable_sq_mul {K₀ : ℕ} {g d : ℕ → ℝ}
    (hg_nn : ∀ k, 0 ≤ g k) (hd_pos : ∀ k ≥ K₀, 0 < d k)
    (hsum : Summable fun k ↦ d k ^ 2 * g k ^ 2) :
    g =o[atTop] (fun k ↦ 1 / d k) := by
  have hsq0 : Tendsto (fun k ↦ (d k * g k) ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero.congr fun k ↦ by ring
  have hmul0 : Tendsto (fun k ↦ d k * g k) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    exact Real.sqrt_sq (mul_nonneg (hd_pos k hk).le (hg_nn k))
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop K₀, (tendsto_order.mp hmul0).2 c hc] with k hk hlt
  rw [Real.norm_of_nonneg (hg_nn k), Real.norm_of_nonneg (one_div_nonneg.mpr (hd_pos k hk).le),
    mul_one_div, le_div_iff₀ (hd_pos k hk), mul_comm]
  exact hlt.le

end Helpers

/-! ### 1. Regime 1: `α_k = 1 - α / k` and Nesterov variant `α_k = k / (k + α)` (`α > 3`) -/

section RegimeOne

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- General linear-growth rate and gradient-summability theorem for `(SRAG)` on an arbitrary
real Hilbert space whenever `extrapWeight α_seq k` satisfies two-sided linear bounds
`c_lo * k ≤ extrapWeight α_seq k ≤ c_hi * k` and `c_lo * k ≤ extrapWeight α_seq (k + 1)` from a
threshold `K₀ ≥ 1`. -/
theorem srag_linear_extrap_rates {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α_seq : ℕ → ℝ} (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hα_mem : ∀ k ≥ K₀, α_seq k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0From K₀ α_seq) {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α_seq)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hwt_k : ∀ k ≥ K₀, c_lo * (k : ℝ) ≤ extrapWeight α_seq k ∧ extrapWeight α_seq k ≤ c_hi * k)
    (hwt_succ : ∀ k ≥ K₀, c_lo * (k : ℝ) ≤ extrapWeight α_seq (k + 1))
    {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hlp : IsAdaptedLpSummable ℱ μ 1 (fun (k : ℕ) ω ↦ (k : ℝ) * s k * condNoiseStd ℱ μ e k ω)) :
    (∀ᵐ ω ∂μ, (fun k ↦ f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ ‖sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k -
          sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) (k - 1)‖) =o[atTop]
        (fun k ↦ 1 / (k : ℝ))) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) * s k *
        (f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) * ‖sragIterY f s α_seq (fun n ↦ e n ω)
        (y₀ ω) k - sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) (k - 1)‖ ^ 2) ∧
      (0 < ⨅ k, s k →
        (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ 2 *
          ‖gradient f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k)‖ ^ 2) ∧
        (∀ᵐ ω ∂μ, (fun k ↦
          ‖gradient f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k)‖) =o[atTop]
            (fun k ↦ 1 / (k : ℝ)))) := by
  have hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α_seq e :=
    satisfiesK2PlusFrom_of_le_mul (w := fun k ↦ (k : ℝ) * s k) (C := c_hi) hmd
      (fun k hk ↦ mul_nonneg (hs_mem k).1.le
        ((mul_nonneg hc_lo.le (Nat.cast_nonneg k)).trans (hwt_k k hk).1))
      (fun k hk ↦ (mul_le_mul_of_nonneg_left (hwt_k k hk).2 (hs_mem k).1.le).trans_eq (by ring))
      hlp
  obtain ⟨hsub, hosub, hdiff, hodiff⟩ := srag_convergence_from hf hy₀_sm hy₀_L2 hs_mem hs_anti
    hK₀ hα_mem hk0 hk1p hk2p
  have ht_pos : ∀ k ≥ K₀, 0 < extrapWeight α_seq k := fun k hk ↦
    lt_of_lt_of_le (mul_pos hc_lo (Nat.cast_pos.mpr (hK₀.trans hk))) (hwt_k k hk).1
  refine ⟨?_, ?_, ?_, ?_, fun hs_inf ↦ ?_⟩
  · filter_upwards [hosub] with ω hω
    refine isLittleO_one_div_of_le_mul (K₀ := K₀) (C := (1 / c_lo) ^ 2)
      (fun k hk ↦ mul_pos (hs_mem k).1 (pow_pos (ht_pos k hk) 2))
      (fun k hk ↦ mul_pos (hs_mem k).1 (pow_pos (Nat.cast_pos.mpr (hK₀.trans hk)) 2))
      (fun k hk ↦ ?_) hω
    have hk_le : (k : ℝ) ≤ (1 / c_lo) * extrapWeight α_seq k := by
      have := (hwt_k k hk).1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_lo, mul_comm]; exact this
    have hlo : (k : ℝ) ^ 2 ≤ (1 / c_lo) ^ 2 * extrapWeight α_seq k ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hlo (hs_mem k).1.le).trans_eq (by ring)
  · filter_upwards [hodiff] with ω hω
    refine isLittleO_one_div_of_le_mul (K₀ := K₀) (C := 1 / c_lo) ht_pos
      (fun k hk ↦ Nat.cast_pos.mpr (hK₀.trans hk)) (fun k hk ↦ ?_) hω
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_lo, mul_comm]; exact (hwt_k k hk).1
  · filter_upwards [hsub] with ω hω
    refine summable_of_le_mul_from (K₀ := K₀) (1 / c_lo) hω
      (fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hs_mem k).1.le)
        (hf.sub_iInf_nonneg _)) fun k hk ↦ ?_
    have hk_le : (k : ℝ) ≤ (1 / c_lo) * extrapWeight α_seq (k + 1) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_lo, mul_comm]; exact hwt_succ k hk
    have hmul := mul_le_mul_of_nonneg_right hk_le
      (mul_nonneg (hs_mem k).1.le
        (hf.sub_iInf_nonneg (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k)))
    exact hmul.trans_eq' (by ring) |>.trans_eq (by ring)
  · filter_upwards [hdiff] with ω hω
    refine summable_of_le_mul_from (K₀ := K₀) (1 / c_lo) hω
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)) fun k hk ↦ ?_
    have hk_le : (k : ℝ) ≤ (1 / c_lo) * extrapWeight α_seq k := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_lo, mul_comm]; exact (hwt_k k hk).1
    exact (mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)).trans_eq (by ring)
  · have hgrad := srag_ae_summable_extrapWeight_sq_norm_gradient_sq_from hf hy₀_sm hy₀_L2
      hs_mem hs_anti hs_inf hK₀ hα_mem hk0 hk1p hk2p
    have hsum_sq : ∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ 2 *
        ‖gradient f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k)‖ ^ 2 := by
      filter_upwards [hgrad] with ω hω
      refine summable_of_le_mul_from (K₀ := K₀) ((1 / c_lo) ^ 2) hω
        (fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun k hk ↦ ?_
      have hk_le : (k : ℝ) ≤ (1 / c_lo) * extrapWeight α_seq (k + 1) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_lo, mul_comm]; exact hwt_succ k hk
      have hsq : (k : ℝ) ^ 2 ≤ (1 / c_lo) ^ 2 * extrapWeight α_seq (k + 1) ^ 2 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
    refine ⟨hsum_sq, ?_⟩
    filter_upwards [hsum_sq] with ω hω
    exact grad_isLittleO_of_summable_sq_mul (K₀ := 1) (fun _ ↦ norm_nonneg _)
      (fun k hk ↦ Nat.cast_pos.mpr hk) hω

private lemma one_sub_div_regime_setup {α : ℝ} (hα : 3 < α) :
    let K₀ := Nat.ceil α + 1
    let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ)
    1 ≤ K₀ ∧ (∀ k ≥ K₀, α_seq k ∈ Set.Icc 0 1) ∧ SatisfiesK0From K₀ α_seq ∧
      SatisfiesK1PlusFrom K₀ (2 / (α - 1)) α_seq ∧
      (∀ k ≥ K₀, (1 / (2 * (α - 1))) * (k : ℝ) ≤ extrapWeight α_seq k ∧
        extrapWeight α_seq k ≤ (1 / (α - 1)) * (k : ℝ)) ∧
      ∀ k ≥ K₀, (1 / (2 * (α - 1))) * (k : ℝ) ≤ extrapWeight α_seq (k + 1) := by
  intro K₀ α_seq
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hK₀_ge2 : 2 ≤ K₀ := by
    have : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα0
    dsimp [K₀]; omega
  refine ⟨by omega, fun k hk ↦ ?_,
    satisfiesK0From_iff.mpr fun k hk ↦
      satisfiesK0_iff.mp (satisfiesK0_one_sub_div (by linarith)) k (by omega),
    satisfiesK1PlusFrom_iff.mpr
      ⟨(satisfiesK1Plus_iff.mp (satisfiesK1Plus_one_sub_div hα)).1,
        fun k hk ↦ (satisfiesK1Plus_iff.mp (satisfiesK1Plus_one_sub_div hα)).2 k (by omega)⟩,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk_gt : α < (k : ℝ) := by
      have hceil : (Nat.ceil α : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [Nat.le_ceil α]
    exact ⟨by linarith [(div_le_one (hα0.trans hk_gt)).mpr hk_gt.le],
      by linarith [div_pos hα0 (hα0.trans hk_gt)]⟩
  · have hk1 : 1 ≤ k := by omega
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hwt : extrapWeight α_seq k = ((k - 1 : ℕ) : ℝ) / (α - 1) := by
      conv_lhs => rw [hk_eq]
      exact extrapWeight_one_sub_div_succ (by linarith) (k - 1)
    rw [hwt]
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hk_le_two : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
      have : k ≤ 2 * (k - 1) := by omega
      exact_mod_cast this
    refine ⟨?_, (div_le_div_of_nonneg_right hkm1_le hα1.le).trans_eq (by ring)⟩
    rw [show (1 / (2 * (α - 1))) * (k : ℝ) = ((k : ℝ) / 2) / (α - 1) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hα1.le
  · rw [extrapWeight_one_sub_div_succ (by linarith) k]
    rw [show (1 / (2 * (α - 1))) * (k : ℝ) = ((k : ℝ) / 2) / (α - 1) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hα1.le

/-- Corollary 5.3 (`\label{co.alpha_k=1-alpha/k}`, full statement including weak convergence on a
separable Borel real Hilbert space) for `(SRAG)_{\alpha_{k+1}}` with `α_k = 1 - α / k`
(`α > 3`). -/
theorem srag_cor_one_sub_div [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s : ℕ → ℝ}
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {α : ℝ} (hα : 3 < α) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hlp : IsAdaptedLpSummable ℱ μ 1 (fun (k : ℕ) ω ↦ (k : ℝ) * s k * condNoiseStd ℱ μ e k ω)) :
    let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ)
    let Y := fun k ω ↦ sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop] (fun k ↦ 1 / (k : ℝ))) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) * s k * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (0 < ⨅ k, s k →
        (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ 2 * ‖gradient f (Y k ω)‖ ^ 2) ∧
        (∀ᵐ ω ∂μ, (fun k ↦ ‖gradient f (Y k ω)‖) =o[atTop] (fun k ↦ 1 / (k : ℝ))) ∧
        ∃ y_inf : Ω → H, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
          ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ H (Y k ω)) atTop
            (𝓝 (toWeakSpace ℝ H (y_inf ω)))) := by
  intro α_seq Y
  obtain ⟨hK₀, hα_mem, hk0, hk1p, hwt_k, hwt_succ⟩ := one_sub_div_regime_setup hα
  have hα1 : 0 < α - 1 := by linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := srag_linear_extrap_rates hf hs_mem hs_anti hK₀ hα_mem hk0 hk1p
    (by positivity) hwt_k hwt_succ hy₀_sm hy₀_L2 hmd hlp
  refine ⟨h1, h2, h3, h4, fun hs_inf ↦ ?_⟩
  obtain ⟨h5a, h5b⟩ := h5 hs_inf
  have hk2p : SatisfiesK2PlusFrom (Nat.ceil α + 1) ℱ μ s α_seq e :=
    satisfiesK2PlusFrom_of_le_mul (w := fun k ↦ (k : ℝ) * s k) (C := 1 / (α - 1)) hmd
      (fun k hk ↦ mul_nonneg (hs_mem k).1.le
        ((mul_nonneg (by positivity) (Nat.cast_nonneg k)).trans (hwt_k k hk).1))
      (fun k hk ↦ (mul_le_mul_of_nonneg_left (hwt_k k hk).2 (hs_mem k).1.le).trans_eq (by ring))
      hlp
  exact ⟨h5a, h5b, srag_ae_tendsto_toWeakSpace_from hf hy₀_sm hy₀_L2 hs_mem hs_anti hs_inf
    hK₀ hα_mem hk0 hk1p hk2p⟩

private lemma div_add_regime_setup {α : ℝ} (hα : 3 < α) :
    let α_seq : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + α)
    (∀ k ≥ 1, α_seq k ∈ Set.Icc 0 1) ∧ SatisfiesK0 α_seq ∧
      SatisfiesK1Plus (2 / (α - 1)) α_seq ∧
      (∀ k : ℕ, 1 ≤ k →
        (1 / (α - 1)) * (k : ℝ) ≤ extrapWeight α_seq k ∧
          extrapWeight α_seq k ≤ ((1 + α) / (α - 1)) * (k : ℝ)) ∧
      ∀ k : ℕ, 1 ≤ k → (1 / (α - 1)) * (k : ℝ) ≤ extrapWeight α_seq (k + 1) := by
  intro α_seq
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  refine ⟨fun k _ ↦ ?_, satisfiesK0_div_add (by linarith), satisfiesK1Plus_div_add hα,
    fun k hk ↦ ?_, fun k _ ↦ ?_⟩
  · have hden : 0 < (k : ℝ) + α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hα0
    exact ⟨div_nonneg (Nat.cast_nonneg k) hden.le, (div_le_one hden).mpr (by linarith)⟩
  · have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hwt : extrapWeight α_seq k = (((k - 1 : ℕ) : ℝ) + α) / (α - 1) := by
      conv_lhs => rw [hk_eq]
      exact extrapWeight_div_add_succ (by linarith) (k - 1)
    rw [hwt]
    have hkm1_ge : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + α := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      linarith
    have hk_le : ((k - 1 : ℕ) : ℝ) + α ≤ (1 + α) * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      nlinarith
    refine ⟨(div_le_div_of_nonneg_right hkm1_ge hα1.le).trans_eq' (by ring), ?_⟩
    exact (div_le_div_of_nonneg_right hk_le hα1.le).trans_eq (by ring)
  · rw [extrapWeight_div_add_succ (by linarith) k]
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right hα0.le : (k : ℝ) ≤ (k : ℝ) + α)
      hα1.le).trans_eq' (by ring)

/-- Nesterov-coefficient variant of Corollary 5.3 (`main.tex` line 1680, full statement including
weak convergence on a separable Borel real Hilbert space) for `(SRAG)_{\alpha_{k+1}}` with
`α_k = k / (k + α)` (`α > 3`). -/
theorem srag_cor_div_add [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s : ℕ → ℝ}
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {α : ℝ} (hα : 3 < α) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hlp : IsAdaptedLpSummable ℱ μ 1 (fun (k : ℕ) ω ↦ (k : ℝ) * s k * condNoiseStd ℱ μ e k ω)) :
    let α_seq : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + α)
    let Y := fun k ω ↦ sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop] (fun k ↦ 1 / (k : ℝ))) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) * s k * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (0 < ⨅ k, s k →
        (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ 2 * ‖gradient f (Y k ω)‖ ^ 2) ∧
        (∀ᵐ ω ∂μ, (fun k ↦ ‖gradient f (Y k ω)‖) =o[atTop] (fun k ↦ 1 / (k : ℝ))) ∧
        ∃ y_inf : Ω → H, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
          ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ H (Y k ω)) atTop
            (𝓝 (toWeakSpace ℝ H (y_inf ω)))) := by
  intro α_seq Y
  obtain ⟨hα_mem, hk0, hk1p, hwt_k, hwt_succ⟩ := div_add_regime_setup hα
  have hα1 : 0 < α - 1 := by linarith
  have hk0' : SatisfiesK0From 1 α_seq := satisfiesK0From_iff.mpr (satisfiesK0_iff.mp hk0)
  have hk1p' : SatisfiesK1PlusFrom 1 (2 / (α - 1)) α_seq :=
    satisfiesK1PlusFrom_iff.mpr (satisfiesK1Plus_iff.mp hk1p)
  obtain ⟨h1, h2, h3, h4, h5⟩ := srag_linear_extrap_rates hf hs_mem hs_anti le_rfl hα_mem hk0' hk1p'
    (by positivity) hwt_k hwt_succ hy₀_sm hy₀_L2 hmd hlp
  refine ⟨h1, h2, h3, h4, fun hs_inf ↦ ?_⟩
  obtain ⟨h5a, h5b⟩ := h5 hs_inf
  have hk2p : SatisfiesK2Plus ℱ μ s α_seq e :=
    satisfiesK2Plus_of_le_mul (w := fun k ↦ (k : ℝ) * s k) (C := (1 + α) / (α - 1)) hmd
      (by simp [(hs_mem 0).1.le])
      (fun k hk ↦ mul_nonneg (hs_mem k).1.le
        ((mul_nonneg (by positivity) (Nat.cast_nonneg k)).trans (hwt_k k hk).1))
      (fun k hk ↦ (mul_le_mul_of_nonneg_left (hwt_k k hk).2 (hs_mem k).1.le).trans_eq (by ring))
      hlp
  exact ⟨h5a, h5b, srag_ae_tendsto_toWeakSpace hf hy₀_sm hy₀_L2 hs_mem hs_anti hs_inf
    hα_mem hk0 hk1p hk2p⟩

end RegimeOne

/-! ### 2. Regime 2: `α_k = 1 - α / k^r` (`α > 0`, `r ∈ (0, 1)`) -/

section RegimeTwo

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma rpow_regime_setup {α r : ℝ} (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) :
    let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ) ^ r
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ (∀ k ≥ K₀, α_seq k ∈ Set.Icc 0 1) ∧ SatisfiesK0From K₀ α_seq ∧
      SatisfiesK1PlusFrom K₀ (1 / 2) α_seq ∧
      ∀ k : ℕ, K₀ ≤ k → (k : ℝ) ^ r / (2 * α) ≤ extrapWeight α_seq k ∧
        extrapWeight α_seq k ≤ 2 * ((k : ℝ) ^ r / α) ∧
        (k : ℝ) ^ r / (2 * α) ≤ extrapWeight α_seq (k + 1) := by
  intro α_seq
  obtain ⟨K₀, hK₀, hmem₀, hk0₀, hk1p₀⟩ := exists_satisfiesK1PlusFrom_one_sub_div_rpow hα hr
  have hbnd : ∀ {u : ℕ → ℝ},
      u ~[atTop] (fun k ↦ (k : ℝ) ^ r / α) →
      ∀ᶠ (k : ℕ) in atTop, (k : ℝ) ^ r / (2 * α) ≤ u k ∧ u k ≤ 2 * ((k : ℝ) ^ r / α) := by
    intro u heq
    have hlo := (heq.bound (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop 1)
    filter_upwards [hlo] with k ⟨hbk, hk1⟩
    have hv_pos : 0 < (k : ℝ) ^ r / α :=
      div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) r) hα
    rw [Real.norm_of_nonneg hv_pos.le, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hbk
    have h1 := (abs_le.mp hbk).1
    have h2 := (abs_le.mp hbk).2
    refine ⟨?_, by linarith⟩
    rw [show (k : ℝ) ^ r / (2 * α) = (1 / 2 : ℝ) * ((k : ℝ) ^ r / α) by ring]
    linarith
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((hbnd (extrapWeight_isEquivalent_one_sub_div_rpow hα hr)).and
      (hbnd (extrapWeight_succ_isEquivalent_one_sub_div_rpow hα hr)))
  let K : ℕ := max K₀ K₁
  refine ⟨K, hK₀.trans (le_max_left K₀ K₁),
    fun k hk ↦ ⟨(hmem₀ k ((le_max_left K₀ K₁).trans hk)).1,
      (hmem₀ k ((le_max_left K₀ K₁).trans hk)).2.le⟩,
    satisfiesK0From_iff.mpr fun k hk ↦
      satisfiesK0From_iff.mp hk0₀ k ((le_max_left K₀ K₁).trans hk),
    satisfiesK1PlusFrom_iff.mpr ⟨(satisfiesK1PlusFrom_iff.mp hk1p₀).1,
      fun k hk ↦ (satisfiesK1PlusFrom_iff.mp hk1p₀).2 k ((le_max_left K₀ K₁).trans hk)⟩,
    fun k hk ↦ ?_⟩
  obtain ⟨⟨hlo, hhi⟩, ⟨hlo_succ, _⟩⟩ := hK₁ k ((le_max_right K₀ K₁).trans hk)
  exact ⟨hlo, hhi, hlo_succ⟩

/-- Corollary 5.4 (`\label{co.alpha_k=1-alpha/k^r}`, rates and gradient summability) for
`(SRAG)_{\alpha_{k+1}}` with `α_k = 1 - α / k^r` (`α > 0`, `r ∈ (0, 1)`) on a general real Hilbert
space. -/
theorem srag_cor_one_sub_div_rpow_rates {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s : ℕ → ℝ} (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {α r : ℝ} (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hlp : IsAdaptedLpSummable ℱ μ 1
      (fun (k : ℕ) ω ↦ (k : ℝ) ^ r * s k * condNoiseStd ℱ μ e k ω)) :
    let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ) ^ r
    let Y := fun k ω ↦ sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * (k : ℝ) ^ (2 * r)))) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop] (fun k ↦ 1 / (k : ℝ) ^ r)) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ r * s k * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ r * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (0 < ⨅ k, s k →
        (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ (2 * r) * ‖gradient f (Y k ω)‖ ^ 2) ∧
        (∀ᵐ ω ∂μ, (fun k ↦ ‖gradient f (Y k ω)‖) =o[atTop] (fun k ↦ 1 / (k : ℝ) ^ r))) := by
  intro α_seq Y
  obtain ⟨K₀, hK₀, hα_mem, hk0, hk1p, hwt⟩ := rpow_regime_setup hα hr
  have hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α_seq e :=
    satisfiesK2PlusFrom_of_le_mul (w := fun k ↦ (k : ℝ) ^ r * s k) (C := 2 / α) hmd
      (fun k hk ↦ mul_nonneg (hs_mem k).1.le
        ((div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) r) (by positivity)).trans
          (hwt k hk).1))
      (fun k hk ↦ (mul_le_mul_of_nonneg_left (hwt k hk).2.1 (hs_mem k).1.le).trans_eq (by ring))
      hlp
  obtain ⟨hsub, hosub, hdiff, hodiff⟩ := srag_convergence_from hf hy₀_sm hy₀_L2 hs_mem hs_anti
    hK₀ hα_mem hk0 hk1p hk2p
  have hrpow_sq : ∀ k : ℕ, ((k : ℝ) ^ r) ^ 2 = (k : ℝ) ^ (2 * r) := fun k ↦ by
    rw [← Real.rpow_natCast ((k : ℝ) ^ r) 2, ← Real.rpow_mul (Nat.cast_nonneg k),
      show r * (2 : ℕ) = 2 * r by norm_num; ring]
  have ht_pos : ∀ k ≥ K₀, 0 < extrapWeight α_seq k := fun k hk ↦
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hK₀.trans hk)) r)
      (by positivity)) (hwt k hk).1
  refine ⟨?_, ?_, ?_, ?_, fun hs_inf ↦ ?_⟩
  · filter_upwards [hosub] with ω hω
    refine isLittleO_one_div_of_le_mul (K₀ := K₀) (C := 4 * α ^ 2)
      (fun k hk ↦ mul_pos (hs_mem k).1 (pow_pos (ht_pos k hk) 2))
      (fun k hk ↦ mul_pos (hs_mem k).1
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hK₀.trans hk)) _))
      (fun k hk ↦ ?_) hω
    have hlo : (k : ℝ) ^ (2 * r) ≤ 4 * α ^ 2 * extrapWeight α_seq k ^ 2 := by
      rw [← hrpow_sq]
      have h1 : (k : ℝ) ^ r ≤ 2 * α * extrapWeight α_seq k :=
        (div_le_iff₀' (by positivity : 0 < 2 * α)).mp (hwt k hk).1
      exact (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg k) r) h1 2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hlo (hs_mem k).1.le).trans_eq (by ring)
  · filter_upwards [hodiff] with ω hω
    refine isLittleO_one_div_of_le_mul (K₀ := K₀) (C := 2 * α) ht_pos
      (fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hK₀.trans hk)) r)
      (fun k hk ↦ (div_le_iff₀' (by positivity : 0 < 2 * α)).mp (hwt k hk).1) hω
  · filter_upwards [hsub] with ω hω
    refine summable_of_le_mul_from (K₀ := K₀) (2 * α) hω
      (fun k _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (hs_mem k).1.le)
        (hf.sub_iInf_nonneg _))
      fun k hk ↦ ?_
    have hlo : (k : ℝ) ^ r ≤ 2 * α * extrapWeight α_seq (k + 1) :=
      (div_le_iff₀' (by positivity : 0 < 2 * α)).mp (hwt k hk).2.2
    dsimp only [Y]
    calc (k : ℝ) ^ r * s k *
          (f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k) - ⨅ z, f z)
        = (k : ℝ) ^ r *
            (s k * (f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k) - ⨅ z, f z)) := by ring
      _ ≤ 2 * α * extrapWeight α_seq (k + 1) *
            (s k * (f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k) - ⨅ z, f z)) :=
          mul_le_mul_of_nonneg_right hlo
            (mul_nonneg (hs_mem k).1.le (hf.sub_iInf_nonneg (Y k ω)))
      _ = 2 * α * (s k * extrapWeight α_seq (k + 1) *
            (f (sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k) - ⨅ z, f z)) := by ring
  · filter_upwards [hdiff] with ω hω
    refine summable_of_le_mul_from (K₀ := K₀) (2 * α) hω
      (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (sq_nonneg _))
      fun k hk ↦ ?_
    exact (mul_le_mul_of_nonneg_right
      ((div_le_iff₀' (by positivity : 0 < 2 * α)).mp (hwt k hk).1) (sq_nonneg _)).trans_eq (by ring)
  · have hgrad := srag_ae_summable_extrapWeight_sq_norm_gradient_sq_from hf hy₀_sm hy₀_L2
      hs_mem hs_anti hs_inf hK₀ hα_mem hk0 hk1p hk2p
    have hsum_sq :
        ∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ (2 * r) * ‖gradient f (Y k ω)‖ ^ 2 := by
      filter_upwards [hgrad] with ω hω
      refine summable_of_le_mul_from (K₀ := K₀) (4 * α ^ 2) hω
        (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (sq_nonneg _))
        fun k hk ↦ ?_
      have hsq : (k : ℝ) ^ (2 * r) ≤ 4 * α ^ 2 * extrapWeight α_seq (k + 1) ^ 2 := by
        rw [← hrpow_sq]
        have h1 : (k : ℝ) ^ r ≤ 2 * α * extrapWeight α_seq (k + 1) :=
          (div_le_iff₀' (by positivity : 0 < 2 * α)).mp (hwt k hk).2.2
        exact (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg k) r) h1 2).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
    refine ⟨hsum_sq, ?_⟩
    filter_upwards [hsum_sq] with ω hω
    refine grad_isLittleO_of_summable_sq_mul (K₀ := 1) (fun _ ↦ norm_nonneg _)
      (fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) r) (hω.congr fun k ↦ ?_)
    rw [hrpow_sq]

/-- Corollary 5.4 (`\label{co.alpha_k=1-alpha/k^r}`, full statement including weak convergence on a
separable Borel real Hilbert space) for `(SRAG)_{\alpha_{k+1}}` with `α_k = 1 - α / k^r`
(`α > 0`, `r ∈ (0, 1)`). -/
theorem srag_cor_one_sub_div_rpow [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s : ℕ → ℝ}
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {α r : ℝ} (hα : 0 < α) (hr : r ∈ Set.Ioo 0 1) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hlp : IsAdaptedLpSummable ℱ μ 1
      (fun (k : ℕ) ω ↦ (k : ℝ) ^ r * s k * condNoiseStd ℱ μ e k ω)) :
    let α_seq : ℕ → ℝ := fun k ↦ 1 - α / (k : ℝ) ^ r
    let Y := fun k ω ↦ sragIterY f s α_seq (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * (k : ℝ) ^ (2 * r)))) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop] (fun k ↦ 1 / (k : ℝ) ^ r)) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ r * s k * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ r * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (0 < ⨅ k, s k →
        (∀ᵐ ω ∂μ, Summable fun (k : ℕ) ↦ (k : ℝ) ^ (2 * r) * ‖gradient f (Y k ω)‖ ^ 2) ∧
        (∀ᵐ ω ∂μ, (fun k ↦ ‖gradient f (Y k ω)‖) =o[atTop] (fun k ↦ 1 / (k : ℝ) ^ r)) ∧
        ∃ y_inf : Ω → H, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
          ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ H (Y k ω)) atTop
            (𝓝 (toWeakSpace ℝ H (y_inf ω)))) := by
  intro α_seq Y
  obtain ⟨h1, h2, h3, h4, h5⟩ := srag_cor_one_sub_div_rpow_rates hf hs_mem hs_anti hα hr hy₀_sm
    hy₀_L2 hmd hlp
  refine ⟨h1, h2, h3, h4, fun hs_inf ↦ ?_⟩
  obtain ⟨h5a, h5b⟩ := h5 hs_inf
  obtain ⟨K₀, hK₀, hα_mem, hk0, hk1p, hwt⟩ := rpow_regime_setup hα hr
  have hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α_seq e :=
    satisfiesK2PlusFrom_of_le_mul (w := fun k ↦ (k : ℝ) ^ r * s k) (C := 2 / α) hmd
      (fun k hk ↦ mul_nonneg (hs_mem k).1.le
        ((div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) r) (by positivity)).trans
          (hwt k hk).1))
      (fun k hk ↦ (mul_le_mul_of_nonneg_left (hwt k hk).2.1 (hs_mem k).1.le).trans_eq (by ring))
      hlp
  exact ⟨h5a, h5b, srag_ae_tendsto_toWeakSpace_from hf hy₀_sm hy₀_L2 hs_mem hs_anti hs_inf
    hK₀ hα_mem hk0 hk1p hk2p⟩

end RegimeTwo

/-! ### 3. Regime 3: Constant extrapolation `α_k ≡ α ∈ [0, 1)` -/

section RegimeThree

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma const_regime_k2p {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {s : ℕ → ℝ}
    (hs_mem : ∀ k, 0 ≤ s k) {α : ℝ} (hα : α ∈ Set.Ico 0 1) {e : ℕ → Ω → H}
    (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hlp : IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ s k * condNoiseStd ℱ μ e k ω)) :
    SatisfiesK2Plus ℱ μ s (fun _ ↦ α) e :=
  satisfiesK2Plus_of_le_mul (w := s) (C := 1 / (1 - α)) hmd
    (by simp [hs_mem 0])
    (fun k hk ↦ by
      rw [extrapWeight_const_of_one_le hα hk]
      exact mul_nonneg (hs_mem k) (div_nonneg zero_le_one (sub_pos.mpr hα.2).le))
    (fun k hk ↦ by
      rw [extrapWeight_const_of_one_le hα hk, mul_comm (1 / (1 - α)) (s k)])
    hlp

/-- Corollary 5.5 (`\label{co.alpha_k_non-increasing}`, summability claims) for
`(SRAG)_{\alpha_{k+1}}` with constant `α_k ≡ α ∈ [0, 1)` on a general real Hilbert space. -/
theorem srag_cor_const_rates {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s : ℕ → ℝ} (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hlp : IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ s k * condNoiseStd ℱ μ e k ω)) :
    let Y := fun k ω ↦ sragIterY f s (fun _ ↦ α) (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, Summable fun k ↦ s k * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun k ↦ ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (0 < ⨅ k, s k → ∀ᵐ ω ∂μ, Summable fun k ↦ ‖gradient f (Y k ω)‖ ^ 2) := by
  intro Y
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hk2p := const_regime_k2p (fun k ↦ (hs_mem k).1.le) hα hmd hlp
  have hα_mem : ∀ k ≥ 1, (fun _ : ℕ ↦ α) k ∈ Set.Icc 0 1 := fun _ _ ↦ ⟨hα.1, hα.2.le⟩
  obtain ⟨hsub, -, hdiff, -⟩ := srag_summable_and_isLittleO hf hy₀_sm hy₀_L2 hs_mem hs_anti
    hα_mem (satisfiesK0_const hα) (satisfiesK1Plus_const hα) hk2p
  refine ⟨?_, ?_, fun hs_inf ↦ ?_⟩
  · filter_upwards [hsub] with ω hω
    exact (hω.mul_left (1 - α)).congr fun k ↦ by
      rw [extrapWeight_const_of_one_le hα (Nat.le_add_left 1 k)]
      have hne : 1 - α ≠ 0 := h1α.ne'
      dsimp only [Y]; field_simp
  · filter_upwards [hdiff] with ω hω
    refine summable_of_le_mul_from (K₀ := 1) (1 - α) hω (fun _ _ ↦ sq_nonneg _)
      fun k hk ↦ by
        rw [extrapWeight_const_of_one_le hα hk]
        have hne : 1 - α ≠ 0 := h1α.ne'
        dsimp only [Y]; field_simp; rfl
  · have hgrad := srag_ae_summable_extrapWeight_sq_norm_gradient_sq_varStep hf hy₀_sm hy₀_L2
      hs_mem hs_anti hs_inf hα_mem (satisfiesK0_const hα) (satisfiesK1Plus_const hα) hk2p
    filter_upwards [hgrad] with ω hω
    exact (hω.mul_left ((1 - α) ^ 2)).congr fun k ↦ by
      rw [extrapWeight_const_of_one_le hα (Nat.le_add_left 1 k)]
      have hne : 1 - α ≠ 0 := h1α.ne'
      dsimp only [Y]; field_simp

/-- Corollary 5.5 (`\label{co.alpha_k_non-increasing}`, full statement including weak convergence on
a separable Borel real Hilbert space) for `(SRAG)_{\alpha_{k+1}}` with constant
`α_k ≡ α ∈ [0, 1)`. -/
theorem srag_cor_const [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s : ℕ → ℝ}
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hlp : IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ s k * condNoiseStd ℱ μ e k ω)) :
    let Y := fun k ω ↦ sragIterY f s (fun _ ↦ α) (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, Summable fun k ↦ s k * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, Summable fun k ↦ ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (0 < ⨅ k, s k →
        (∀ᵐ ω ∂μ, Summable fun k ↦ ‖gradient f (Y k ω)‖ ^ 2) ∧
        ∃ y_inf : Ω → H, Measurable y_inf ∧ (∀ ω, IsMinOn f Set.univ (y_inf ω)) ∧
          ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ H (Y k ω)) atTop
            (𝓝 (toWeakSpace ℝ H (y_inf ω)))) := by
  intro Y
  obtain ⟨h1, h2, h3⟩ := srag_cor_const_rates hf hs_mem hs_anti hα hy₀_sm hy₀_L2 hmd hlp
  refine ⟨h1, h2, fun hs_inf ↦ ⟨h3 hs_inf, ?_⟩⟩
  have hk2p := const_regime_k2p (fun k ↦ (hs_mem k).1.le) hα hmd hlp
  have hα_mem : ∀ k ≥ 1, (fun _ : ℕ ↦ α) k ∈ Set.Icc 0 1 := fun _ _ ↦ ⟨hα.1, hα.2.le⟩
  exact srag_ae_tendsto_toWeakSpace hf hy₀_sm hy₀_L2 hs_mem hs_anti hs_inf hα_mem
    (satisfiesK0_const hα) (satisfiesK1Plus_const hα) hk2p

end RegimeThree

end Papers.arxiv_2403_04860
