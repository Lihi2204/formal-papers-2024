module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Tolga M. Duman, "Capacity
   Bounds for the Poisson-Repeat Channel", arXiv:2410.02342 (v1),
   https://arxiv.org/abs/2410.02342. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2410_02342.OutputPartitioning

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Side-Information Chain Rule and Sub-Channel Mutual Information Bounds

Formalizes the general binary side-information conditioning identities and bounds from Section IV
of Mohammad Kazemi and Tolga M. Duman, *Capacity Bounds for the Poisson-Repeat Channel*
(`arXiv:2410.02342v1`):

- **Base-$2$ binary entropy $H_b(q)$**: reuses the canonical upstream carrier
  `InformationTheory.binEntropyBase2` (`PaperLib.InformationTheory.DeletionChannel.Capacity`).
- **Two-branch side-information joint channel (`sideInfoJointChannel`)**: for any input-independent
  binary side-information indicator $S \in \mathrm{Bool}$ with $P(S = 1) = q$
  (`deletionBernoulliPMF`) selecting between channels $W_1$ (when $S = \mathrm{true}$) and $W_0$
  (when $S = \mathrm{false}$), proves $I(X^L; S) = 0$ (`sideInfo_mutualInfo_eq_zero`),
  $$I(X^L; Y^{L'}, S) = q\, I(p, W_1) + (1 - q)\, I(p, W_0)$$
  (`countableChannelMutualInfo_sideInfoJointChannel`), and the chain rule
  $$I(X^L; Y^{L'}, S) = I(p, W) + I(X^L; S \mid Y^{L'})$$
  (`countableChannelMutualInfo_sideInfoJointChannel_eq_add`) for the intrinsically defined
  conditional mutual information
  $$I(X^L; S \mid Y^{L'}) = \sum_y Q(y)\, I(X^L; S \mid Y^{L'} = y)$$
  (`condMutualInfoSideInfoTerm`, `condMutualInfoSideInfo`).
- **Equations `\eqref{new1}` and `\eqref{new2}`**:
  - `countableChannelMutualInfo_eq_mix_sub_condMutualInfoSideInfo`:
    $I(p, W) = q\, I(p, W_1) + (1 - q)\, I(p, W_0) - I(X^L; S \mid Y^{L'})$.
  - `condMutualInfoSideInfo_nonneg` and `condMutualInfoSideInfo_le_binEntropyBase2`:
    $0 \le I(X^L; S \mid Y^{L'}) \le H_b(q)$.
  - `countableChannelMutualInfo_ge_mix_sub_binEntropyBase2` and
    `subchannel_mutualInfo_lower_bound`:
    $I(p, W) \ge q\, I(p, W_1) + (1 - q)\, I(p, W_0) - H_b(q) \ge q\, I(p, W_1) - H_b(q)$.
  - `subchannel_mutualInfo_upper_bound_entropy` and `subchannel_mutualInfo_upper_bound`:
    $I(p, W) \le q\, I(p, W_1) + (1 - q)\, H_2(p) \le q\, I(p, W_1) + (1 - q)\, \log_2 |X|$.

## Main declarations

- `Papers.arxiv_2410_02342.sideInfoJointChannel`,
  `Papers.arxiv_2410_02342.sideInfo_mutualInfo_eq_zero`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_sideInfoJointChannel`,
  `Papers.arxiv_2410_02342.condMutualInfoSideInfoTerm`,
  `Papers.arxiv_2410_02342.condMutualInfoSideInfo`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_sideInfoJointChannel_eq_add`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_eq_mix_sub_condMutualInfoSideInfo`,
  `Papers.arxiv_2410_02342.condMutualInfoSideInfo_nonneg`,
  `Papers.arxiv_2410_02342.condMutualInfoSideInfo_le_binEntropyBase2`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_ge_mix_sub_binEntropyBase2`,
  `Papers.arxiv_2410_02342.subchannel_mutualInfo_lower_bound`,
  `Papers.arxiv_2410_02342.subchannel_mutualInfo_upper_bound_entropy`,
  `Papers.arxiv_2410_02342.subchannel_mutualInfo_upper_bound`.

## Source correspondence

In `Mohammad_ISIT_2023_v13.tex` (`arXiv:2410.02342v1`):
- Section IV, Eq. `\eqref{new1}` (lines 330–338):
  `sideInfoJointChannel`, `sideInfo_mutualInfo_eq_zero`,
  `countableChannelMutualInfo_sideInfoJointChannel`, `condMutualInfoSideInfo`,
  `countableChannelMutualInfo_sideInfoJointChannel_eq_add`,
  `countableChannelMutualInfo_eq_mix_sub_condMutualInfoSideInfo`.
- Section IV, Eqs. `\eqref{new2}` and `\eqref{new4}` (lines 339–362):
  `condMutualInfoSideInfo_nonneg`, `condMutualInfoSideInfo_le_binEntropyBase2`,
  `countableChannelMutualInfo_ge_mix_sub_binEntropyBase2`, `subchannel_mutualInfo_lower_bound`,
  `subchannel_mutualInfo_upper_bound_entropy`, `subchannel_mutualInfo_upper_bound`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_02342

/-- Base-`2` binary entropy $H_b(p) = h(p) / \ln 2$. -/
def binEntropyBase2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `binEntropyBase2`. -/
lemma binEntropyBase2_def (p : ℝ) :
    binEntropyBase2 p = Real.binEntropy p / Real.log 2 := rfl

/-- Base-`2` binary entropy vanishes at `p = 1`. -/
@[simp]
theorem binEntropyBase2_one : binEntropyBase2 1 = 0 := by
  simp [binEntropyBase2_def]

/-- Bernoulli distribution on `Bool` with parameter `q ∈ [0, 1]`. -/
def deletionBernoulliPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q), by
    have hsum : (∑ b : Bool, if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Real-valued probability of `true` under `deletionBernoulliPMF`. -/
@[simp]
theorem toReal_deletionBernoulliPMF_true {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (deletionBernoulliPMF q hq0 hq1 true).toReal = q := by
  exact ENNReal.toReal_ofReal hq0

/-- Real-valued probability of `false` under `deletionBernoulliPMF`. -/
@[simp]
theorem toReal_deletionBernoulliPMF_false {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (deletionBernoulliPMF q hq0 hq1 false).toReal = 1 - q := by
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)

/-! ### General sub-channel and side-information conditioning bounds (Eqs. `\eqref{new1}`,
`\eqref{new2}`) -/

section SubchannelBounds

variable {X Y : Type*}

private lemma hasSum_ofReal_of_nonneg {α : Type*} {f : α → ℝ} {s : ℝ}
    (hf : ∀ a, 0 ≤ f a) (h : HasSum f s) :
    HasSum (fun a ↦ ENNReal.ofReal (f a)) (ENNReal.ofReal s) := by
  have hs : 0 ≤ s := h.nonneg hf
  have hnn : HasSum (fun a ↦ (⟨f a, hf a⟩ : ℝ≥0)) ⟨s, hs⟩ := NNReal.hasSum_coe.mp h
  have hcoe := ENNReal.hasSum_coe.mpr hnn
  convert hcoe using 1
  · ext a; exact ENNReal.ofReal_eq_coe_nnreal (hf a)
  · exact ENNReal.ofReal_eq_coe_nnreal hs

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma summable_toReal_pmf {α : Type*} (μ : PMF α) :
    Summable fun a : α ↦ (μ a).toReal :=
  ENNReal.summable_toReal (f := fun a : α ↦ μ a) (by simp [μ.tsum_coe])

private lemma hasSum_one_toReal_pmf {α : Type*} (μ : PMF α) :
    HasSum (fun a : α ↦ (μ a).toReal) 1 := by
  have hsum := summable_toReal_pmf μ
  have htot : (∑' a : α, (μ a).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a), μ.tsum_coe, ENNReal.toReal_one]
  exact htot ▸ hsum.hasSum

variable [Fintype X]

omit [Fintype X] in
private lemma channelOutputPMF_toReal_pos (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y)
    (hp : 0 < (p x).toReal) (hW : 0 < (W x y).toReal) :
    0 < (channelOutputPMF p W y).toReal := by
  have hp0 : p x ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hw0 : W x y ≠ 0 := (ENNReal.toReal_pos_iff.mp hW).1.ne'
  have hle : p x * W x y ≤ channelOutputPMF p W y := by
    rw [channelOutputPMF_def, PMF.bind_apply]
    exact le_tsum (fun x' ↦ p x' * W x' y) x
  exact ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.mul_pos hp0 hw0) hle).ne'
    ((channelOutputPMF p W).apply_ne_top y)

/-- Pointwise sub-channel upper bound on `outputInfoTerm`: if $0 < q \le 1$ and
$q W_1(y \mid x) \le W(y \mid x)$ for all $x \in X$, then
$$\mathrm{outputInfoTerm}(p, W, y) \le q\, \mathrm{outputInfoTerm}(p, W_1, y) +
  \sum_{x \in X} \bigl(W(y \mid x) - q W_1(y \mid x)\bigr)
  \frac{\mathrm{negMulLog}(p(x))}{\ln 2}.$$ -/
theorem outputInfoTerm_le_subchannel_add_residual (p : PMF X) (W W₁ : DiscreteChannel X Y)
    {q : ℝ} (hq : 0 < q) (y : Y) (hle : ∀ x : X, q * (W₁ x y).toReal ≤ (W x y).toReal) :
    outputInfoTerm p W y ≤
      q * outputInfoTerm p W₁ y +
        ∑ x : X, ((W x y).toReal - q * (W₁ x y).toReal) *
          (Real.negMulLog (p x).toReal / Real.log 2) := by
  set Q := (channelOutputPMF p W y).toReal
  set Q₁ := (channelOutputPMF p W₁ y).toReal
  set R := Q - q * Q₁
  have hR_eq : R = ∑ x : X, (p x).toReal * ((W x y).toReal - q * (W₁ x y).toReal) := by
    dsimp [R, Q, Q₁]
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hR_nn : 0 ≤ R := by
    rw [hR_eq]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle x))
  by_cases hQ0 : Q = 0
  · have h0 : outputInfoTerm p W y = 0 := by
      rw [outputInfoTerm_eq_sum_logb]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hpxw_le : (p x).toReal * (W x y).toReal ≤ Q := by
        dsimp [Q]; rw [toReal_channelOutputPMF_apply]
        exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
      have hpxw0 : (p x).toReal * (W x y).toReal = 0 :=
        le_antisymm (hpxw_le.trans_eq hQ0) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [hpxw0, zero_mul]
    rw [h0]
    refine add_nonneg (mul_nonneg hq.le (outputInfoTerm_nonneg p W₁ y))
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (sub_nonneg.mpr (hle x))
        (div_nonneg
          (Real.negMulLog_nonneg ENNReal.toReal_nonneg
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)))
          log_two_pos.le))
  have hQ_pos : 0 < Q := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ0)
  rw [outputInfoTerm_eq_sum_logb, outputInfoTerm_eq_sum_logb, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  set px := (p x).toReal
  set w := (W x y).toReal
  set w₁ := (W₁ x y).toReal
  set r := w - q * w₁
  have hr_nn : 0 ≤ r := sub_nonneg.mpr (hle x)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
  · simp [px, ← hpx0, Real.negMulLog_zero]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hw0 | hw_pos
  · have hw1_0 : w₁ = 0 := by
      have h1 : q * w₁ ≤ 0 := (hle x).trans_eq hw0.symm
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 hq) ENNReal.toReal_nonneg
    simp [w, w₁, r, ← hw0, hw1_0]
  have hclaim1 : q * w₁ * Real.log (w / Q) ≤
      q * w₁ * Real.log (w₁ / Q₁) + q * Q₁ * (w / Q) - q * w₁ := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₁ x y)) with hw1_0 | hw1_pos
    · simp only [w₁, ← hw1_0, mul_zero, zero_mul, sub_zero, zero_add]
      exact mul_nonneg (mul_nonneg hq.le ENNReal.toReal_nonneg) (div_pos hw_pos hQ_pos).le
    have hQ1_pos : 0 < Q₁ := channelOutputPMF_toReal_pos p W₁ x y hpx_pos hw1_pos
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (div_pos hw_pos hQ_pos) (div_pos hw1_pos hQ1_pos))
    rw [Real.log_div (div_pos hw_pos hQ_pos).ne' (div_pos hw1_pos hQ1_pos).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hq hw1_pos).le
    have hid : q * w₁ * ((w / Q) / (w₁ / Q₁) - 1) = q * Q₁ * (w / Q) - q * w₁ := by
      dsimp [w₁, w]; field_simp [hw1_pos.ne', hQ1_pos.ne']
    linarith
  have hclaim2 : px * r * Real.log (w / Q) ≤
      r * Real.negMulLog px + px * R * (w / Q) - px * r := by
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · simp only [← hr0, mul_zero, zero_mul, zero_add, sub_zero]
      exact mul_nonneg (mul_nonneg hpx_pos.le hR_nn) (div_pos hw_pos hQ_pos).le
    have hpxr_le_R : px * r ≤ R := by
      rw [hR_eq]
      exact Finset.single_le_sum (f := fun x' : X ↦
        (p x').toReal * ((W x' y).toReal - q * (W₁ x' y).toReal))
        (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle x')))
        (Finset.mem_univ x)
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hpx_pos (div_pos hw_pos hQ_pos))
    rw [Real.log_mul hpx_pos.ne' (div_pos hw_pos hQ_pos).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hpx_pos hr_pos).le
    have hle_R : px * r * (px * (w / Q)) ≤ px * R * (w / Q) := by
      calc px * r * (px * (w / Q)) = px * (px * r) * (w / Q) := by ring
        _ ≤ px * R * (w / Q) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpxr_le_R hpx_pos.le) (div_pos hw_pos hQ_pos).le
    have hneg : r * Real.negMulLog px = -(px * r * Real.log px) := by
      rw [Real.negMulLog]; ring
    linarith
  have hcomb : px * w * Real.log (w / Q) ≤
      q * (px * w₁ * Real.log (w₁ / Q₁)) + r * Real.negMulLog px := by
    have hmul1 := mul_le_mul_of_nonneg_left hclaim1 hpx_pos.le
    have hcancel : px * (q * Q₁ * (w / Q) - q * w₁) + (px * R * (w / Q) - px * r) = 0 := by
      have hQR : q * Q₁ + R = Q := add_sub_cancel _ _
      have hwr : q * w₁ + r = w := add_sub_cancel _ _
      calc px * (q * Q₁ * (w / Q) - q * w₁) + (px * R * (w / Q) - px * r)
          = px * ((q * Q₁ + R) * (w / Q) - (q * w₁ + r)) := by ring
        _ = px * (Q * (w / Q) - w) := by rw [hQR, hwr]
        _ = 0 := by rw [mul_div_cancel₀ _ hQ_pos.ne', sub_self, mul_zero]
    have hsplit : px * w * Real.log (w / Q) =
        px * (q * w₁ * Real.log (w / Q)) + px * r * Real.log (w / Q) := by
      dsimp [r]; ring
    linarith
  rw [Real.logb, Real.logb]
  have h1 : px * w * (Real.log (w / Q) / Real.log 2) =
      (px * w * Real.log (w / Q)) / Real.log 2 := by ring
  have h2 : q * (px * w₁ * (Real.log (w₁ / Q₁) / Real.log 2)) +
      r * (Real.negMulLog px / Real.log 2) =
      (q * (px * w₁ * Real.log (w₁ / Q₁)) + r * Real.negMulLog px) / Real.log 2 := by ring
  rw [h1, h2]
  exact div_le_div_of_nonneg_right hcomb log_two_pos.le

/-- **Tightened entropy form of the Section IV sub-channel upper bound**: if $0 < q \le 1$ and
$q W_1(y \mid x) \le W(y \mid x)$ for all $x \in X$ and $y \in Y$, then
$$I(p, W) \le q\, I(p, W_1) + (1 - q)\, H_2(p).$$ -/
theorem subchannel_mutualInfo_upper_bound_entropy (p : PMF X) (W W₁ : DiscreteChannel X Y)
    {q : ℝ} (hq : 0 < q) (hle : ∀ (x : X) (y : Y), q * (W₁ x y).toReal ≤ (W x y).toReal) :
    countableChannelMutualInfo p W ≤
      q * countableChannelMutualInfo p W₁ + (1 - q) * pmfEntropyBase 2 p := by
  rw [countableChannelMutualInfo_def, countableChannelMutualInfo_def, ← tsum_mul_left]
  have hres_hasSum : ∀ x : X,
      HasSum (fun y : Y ↦ (W x y).toReal - q * (W₁ x y).toReal) (1 - q) := fun x ↦ by
    simpa only [mul_one] using
      (hasSum_one_toReal_pmf (W x)).sub ((hasSum_one_toReal_pmf (W₁ x)).mul_left q)
  have hres_sum : Summable fun y : Y ↦
      ∑ x : X, ((W x y).toReal - q * (W₁ x y).toReal) *
        (Real.negMulLog (p x).toReal / Real.log 2) :=
    summable_sum fun x _ ↦ ((hres_hasSum x).summable).mul_right _
  have hrhs_sum : Summable fun y : Y ↦
      q * outputInfoTerm p W₁ y +
        ∑ x : X, ((W x y).toReal - q * (W₁ x y).toReal) *
          (Real.negMulLog (p x).toReal / Real.log 2) :=
    ((summable_outputInfoTerm p W₁).mul_left q).add hres_sum
  calc (∑' y : Y, outputInfoTerm p W y)
      ≤ ∑' y : Y, (q * outputInfoTerm p W₁ y +
          ∑ x : X, ((W x y).toReal - q * (W₁ x y).toReal) *
            (Real.negMulLog (p x).toReal / Real.log 2)) :=
        (summable_outputInfoTerm p W).tsum_le_tsum
          (fun y ↦ outputInfoTerm_le_subchannel_add_residual p W W₁ hq y (hle · y)) hrhs_sum
    _ = (∑' y : Y, q * outputInfoTerm p W₁ y) +
          ∑' y : Y, ∑ x : X, ((W x y).toReal - q * (W₁ x y).toReal) *
            (Real.negMulLog (p x).toReal / Real.log 2) :=
        ((summable_outputInfoTerm p W₁).mul_left q).tsum_add hres_sum
    _ = (∑' y : Y, q * outputInfoTerm p W₁ y) + (1 - q) * pmfEntropyBase 2 p := by
        congr 1
        rw [Summable.tsum_finsetSum fun x _ ↦ ((hres_hasSum x).summable).mul_right _]
        have h1 : (∑ x : X, ∑' y : Y, ((W x y).toReal - q * (W₁ x y).toReal) *
            (Real.negMulLog (p x).toReal / Real.log 2)) =
            ∑ x : X, (1 - q) * (Real.negMulLog (p x).toReal / Real.log 2) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [tsum_mul_right, (hres_hasSum x).tsum_eq]
        rw [h1, ← Finset.mul_sum, ← Finset.sum_div, pmfEntropyBase_def, Nat.cast_ofNat]

/-- **Section IV sub-channel upper bound (general alphabet)**: if $0 < q \le 1$ and
$q W_1(y \mid x) \le W(y \mid x)$ for all $x \in X$ and $y \in Y$, then
$$I(p, W) \le q\, I(p, W_1) + (1 - q)\, \log_2 |X|.$$ -/
theorem subchannel_mutualInfo_upper_bound (p : PMF X) (W W₁ : DiscreteChannel X Y)
    {q : ℝ} (hq : 0 < q) (hle : ∀ (x : X) (y : Y), q * (W₁ x y).toReal ≤ (W x y).toReal) :
    countableChannelMutualInfo p W ≤
      q * countableChannelMutualInfo p W₁ + (1 - q) * Real.logb 2 (Fintype.card X) := by
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have h1q : 0 ≤ 1 - q := by
    have hsum : HasSum (fun y : Y ↦ (W x₀ y).toReal - q * (W₁ x₀ y).toReal) (1 - q) := by
      simpa only [mul_one] using
        (hasSum_one_toReal_pmf (W x₀)).sub ((hasSum_one_toReal_pmf (W₁ x₀)).mul_left q)
    exact hsum.nonneg fun y ↦ sub_nonneg.mpr (hle x₀ y)
  have hent : pmfEntropyBase 2 p ≤ Real.logb 2 (Fintype.card X) := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Real.logb]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) log_two_pos.le
  exact (subchannel_mutualInfo_upper_bound_entropy p W W₁ hq hle).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hent h1q))

/-! ### Section IV, Eqs. `\eqref{new1}` & `\eqref{new2}`: Joint side-information channel and
intrinsic conditional mutual information $I(X^L; S \mid Y^{L'})$ -/

omit [Fintype X] in
/-- The joint channel $(X \mapsto (Y, S))$ induced by a binary side-information indicator
$S \sim \mathrm{Bernoulli}(q)$ independent of $X$, emitting from $W_1$ when $S = \mathrm{true}$
and from $W_0$ when $S = \mathrm{false}$ (Section IV, Eq. `\eqref{new1}`, lines 330–338). -/
def sideInfoJointChannel (W₁ W₀ : DiscreteChannel X Y) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    DiscreteChannel X (Y × Bool) :=
  fun x ↦
    (deletionBernoulliPMF q hq0 hq1).bind fun s ↦
      (if s then W₁ x else W₀ x).map fun y ↦ (y, s)

omit [Fintype X] in
/-- Definitional unfolding of `sideInfoJointChannel`. -/
lemma sideInfoJointChannel_def (W₁ W₀ : DiscreteChannel X Y) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    sideInfoJointChannel W₁ W₀ hq0 hq1 = fun x ↦
      (deletionBernoulliPMF q hq0 hq1).bind fun s ↦
        (if s then W₁ x else W₀ x).map fun y ↦ (y, s) := rfl

omit [Fintype X] in
/-- Real-valued transition probability of `sideInfoJointChannel` at `(y, true)`:
$W_{Y,S}(y, 1 \mid x) = q W_1(y \mid x)$. -/
@[simp, grind =]
theorem toReal_sideInfoJointChannel_apply_true (W₁ W₀ : DiscreteChannel X Y) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : X) (y : Y) :
    (sideInfoJointChannel W₁ W₀ hq0 hq1 x (y, true)).toReal = q * (W₁ x y).toReal := by
  classical
  rw [sideInfoJointChannel_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hfalse : ((W₀ x).map fun y' ↦ (y', false)) (y, true) = 0 := by
    rw [PMF.map_apply]
    simp
  have htrue : ((W₁ x).map fun y' ↦ (y', true)) (y, true) = W₁ x y := by
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      have hne : y ≠ y' := hy'.symm
      simp [hne]
  simp only [↓reduceIte, Bool.false_eq_true, htrue, hfalse, mul_zero, add_zero, ENNReal.toReal_mul,
    toReal_deletionBernoulliPMF_true]

omit [Fintype X] in
/-- Real-valued transition probability of `sideInfoJointChannel` at `(y, false)`:
$W_{Y,S}(y, 0 \mid x) = (1 - q) W_0(y \mid x)$. -/
@[simp, grind =]
theorem toReal_sideInfoJointChannel_apply_false (W₁ W₀ : DiscreteChannel X Y) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : X) (y : Y) :
    (sideInfoJointChannel W₁ W₀ hq0 hq1 x (y, false)).toReal = (1 - q) * (W₀ x y).toReal := by
  classical
  rw [sideInfoJointChannel_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have htrue : ((W₁ x).map fun y' ↦ (y', true)) (y, false) = 0 := by
    rw [PMF.map_apply]
    simp
  have hfalse : ((W₀ x).map fun y' ↦ (y', false)) (y, false) = W₀ x y := by
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      have hne : y ≠ y' := hy'.symm
      simp [hne]
  simp only [↓reduceIte, Bool.false_eq_true, htrue, hfalse, mul_zero, zero_add, ENNReal.toReal_mul,
    toReal_deletionBernoulliPMF_false]

omit [Fintype X] in
/-- The `Prod.snd` marginal of `sideInfoJointChannel` is the input-independent Bernoulli
distribution `deletionBernoulliPMF q hq0 hq1` (so $S$ is independent of $X^L$). -/
@[simp]
theorem map_snd_sideInfoJointChannel (W₁ W₀ : DiscreteChannel X Y) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : X) :
    (sideInfoJointChannel W₁ W₀ hq0 hq1 x).map Prod.snd = deletionBernoulliPMF q hq0 hq1 := by
  rw [sideInfoJointChannel_def, PMF.map_bind]
  have hinner : (fun s : Bool ↦ ((if s then W₁ x else W₀ x).map fun y ↦ (y, s)).map Prod.snd) =
      fun s ↦ PMF.pure s := by
    funext s
    rw [PMF.map_comp]
    ext b
    classical
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hbs : b = s
    · subst hbs; simp [(if b then W₁ x else W₀ x).tsum_coe]
    · simp [hbs]
  rw [hinner, PMF.bind_pure]

omit [Fintype X] in
/-- The `Prod.fst` marginal of `sideInfoJointChannel` recovers the mixture channel `W` whenever
$W(y \mid x) = q W_1(y \mid x) + (1 - q) W_0(y \mid x)$. -/
theorem map_fst_sideInfoJointChannel (W W₁ W₀ : DiscreteChannel X Y) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmix : ∀ (x : X) (y : Y),
      (W x y).toReal = q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) (x : X) :
    (sideInfoJointChannel W₁ W₀ hq0 hq1 x).map Prod.fst = W x := by
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff'
    (((sideInfoJointChannel W₁ W₀ hq0 hq1 x).map Prod.fst).apply_ne_top y)
    ((W x).apply_ne_top y)]
  rw [hmix x y]
  have hmap : (sideInfoJointChannel W₁ W₀ hq0 hq1 x).map Prod.fst y =
      sideInfoJointChannel W₁ W₀ hq0 hq1 x (y, true) +
        sideInfoJointChannel W₁ W₀ hq0 hq1 x (y, false) := by
    classical
    rw [PMF.map_apply, tsum_prod', tsum_eq_single y]
    · rw [tsum_fintype, Fintype.sum_bool]; simp
    · intro y' hy'; have hne : y ≠ y' := hy'.symm; simp [hne]
  rw [hmap, ENNReal.toReal_add ((sideInfoJointChannel W₁ W₀ hq0 hq1 x).apply_ne_top _)
      ((sideInfoJointChannel W₁ W₀ hq0 hq1 x).apply_ne_top _),
    toReal_sideInfoJointChannel_apply_true, toReal_sideInfoJointChannel_apply_false]

/-- **Independence of input and repetition side-information indicator ($I(X^L; S) = 0$, Section IV,
line 338)**: if a binary indicator channel `W_S : DiscreteChannel X Bool` assigns the same
distribution `μ_S : PMF Bool` to every input `x : X`, then its mutual information vanishes:
`channelMutualInfo p W_S = 0`. -/
theorem sideInfo_mutualInfo_eq_zero (p : PMF X) (μ_S : PMF Bool) :
    channelMutualInfo p (fun _ : X ↦ μ_S) = 0 := by
  rw [← countableChannelMutualInfo_eq_channelMutualInfo, countableChannelMutualInfo_def]
  have h0 : ∀ s : Bool, outputInfoTerm p (fun _ : X ↦ μ_S) s = 0 := fun s ↦ by
    have hout : (channelOutputPMF p (fun _ : X ↦ μ_S) s).toReal = (μ_S s).toReal := by
      rw [toReal_channelOutputPMF_apply, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    rw [outputInfoTerm_eq_sum_logb, hout]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hμ : (μ_S s).toReal = 0
    · simp [hμ]
    · rw [div_self hμ, Real.logb_one, mul_zero]
  simp [h0]

/-- **First half of the Section IV chain rule (Eq. `\eqref{new1}`, lines 331–338)**:
since $I(X^L; S) = 0$, the joint mutual information $I(X^L; Y^{L'}, S)$ of `sideInfoJointChannel`
equals the mixture of conditional mutual informations:
$$I(X^L; Y^{L'}, S) = q\, I(p, W_1) + (1 - q)\, I(p, W_0).$$ -/
theorem countableChannelMutualInfo_sideInfoJointChannel (p : PMF X)
    (W₁ W₀ : DiscreteChannel X Y) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    countableChannelMutualInfo p (sideInfoJointChannel W₁ W₀ hq0 hq1) =
      q * countableChannelMutualInfo p W₁ + (1 - q) * countableChannelMutualInfo p W₀ := by
  set W_J := sideInfoJointChannel W₁ W₀ hq0 hq1
  have hQ_true : ∀ y : Y,
      (channelOutputPMF p W_J (y, true)).toReal = q * (channelOutputPMF p W₁ y).toReal := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [toReal_sideInfoJointChannel_apply_true]; ring
  have hQ_false : ∀ y : Y,
      (channelOutputPMF p W_J (y, false)).toReal =
        (1 - q) * (channelOutputPMF p W₀ y).toReal := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [toReal_sideInfoJointChannel_apply_false]; ring
  have hterm_true : ∀ y : Y,
      outputInfoTerm p W_J (y, true) = q * outputInfoTerm p W₁ y := fun y ↦ by
    rw [outputInfoTerm_eq_sum_logb, outputInfoTerm_eq_sum_logb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [toReal_sideInfoJointChannel_apply_true, hQ_true]
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · simp
    · rw [mul_div_mul_left _ _ hq_pos.ne']; ring
  have hterm_false : ∀ y : Y,
      outputInfoTerm p W_J (y, false) = (1 - q) * outputInfoTerm p W₀ y := fun y ↦ by
    rw [outputInfoTerm_eq_sum_logb, outputInfoTerm_eq_sum_logb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [toReal_sideInfoJointChannel_apply_false, hQ_false]
    rcases eq_or_lt_of_le (sub_nonneg.mpr hq1) with h1q0 | h1q_pos
    · simp [← h1q0]
    · rw [mul_div_mul_left _ _ h1q_pos.ne']; ring
  rw [countableChannelMutualInfo_def, countableChannelMutualInfo_def,
    countableChannelMutualInfo_def,
    (summable_outputInfoTerm p W_J).tsum_prod' (fun _ ↦ Summable.of_finite)]
  simp_rw [tsum_fintype, Fintype.sum_bool, hterm_true, hterm_false]
  rw [((summable_outputInfoTerm p W₁).mul_left q).tsum_add
      ((summable_outputInfoTerm p W₀).mul_left (1 - q)),
    tsum_mul_left, tsum_mul_left]

/-- Intrinsic per-output conditional mutual information contribution
$Q(y) \cdot I(X^L; S \mid Y^{L'} = y)$ (in bits) between the input $X^L \sim p$ and the binary
side-information indicator $S \sim \mathrm{Bernoulli}(q)$ given the channel output $Y^{L'} = y$,
where $W_1, W_0$ are the conditional channels given $S = 1, 0$:
$$Q(y) I(X^L; S \mid Y^{L'} = y) = \sum_{x \in X} p(x) \left(
    q W_1(y \mid x) \log_2 \frac{W_1(y \mid x) Q(y)}{w(x, y) Q_1(y)} +
    (1 - q) W_0(y \mid x) \log_2 \frac{W_0(y \mid x) Q(y)}{w(x, y) Q_0(y)}
  \right)$$
with $w(x, y) = q W_1(y \mid x) + (1 - q) W_0(y \mid x)$ and
$Q(y) = q Q_1(y) + (1 - q) Q_0(y)$ (Section IV, Eq. `\eqref{new1}`). -/
def condMutualInfoSideInfoTerm (p : PMF X) (W₁ W₀ : DiscreteChannel X Y) (q : ℝ) (y : Y) : ℝ :=
  let Q₁ := (channelOutputPMF p W₁ y).toReal
  let Q₀ := (channelOutputPMF p W₀ y).toReal
  let Q := q * Q₁ + (1 - q) * Q₀
  ∑ x : X, (p x).toReal *
    (q * (W₁ x y).toReal *
        Real.logb 2 (((W₁ x y).toReal * Q) /
          ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁)) +
      (1 - q) * (W₀ x y).toReal *
        Real.logb 2 (((W₀ x y).toReal * Q) /
          ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀)))

/-- Definitional unfolding of `condMutualInfoSideInfoTerm`. -/
lemma condMutualInfoSideInfoTerm_def (p : PMF X) (W₁ W₀ : DiscreteChannel X Y) (q : ℝ) (y : Y) :
    condMutualInfoSideInfoTerm p W₁ W₀ q y =
      ∑ x : X, (p x).toReal *
        (q * (W₁ x y).toReal *
            Real.logb 2 (((W₁ x y).toReal *
              (q * (channelOutputPMF p W₁ y).toReal +
                (1 - q) * (channelOutputPMF p W₀ y).toReal)) /
              ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) *
                (channelOutputPMF p W₁ y).toReal)) +
          (1 - q) * (W₀ x y).toReal *
            Real.logb 2 (((W₀ x y).toReal *
              (q * (channelOutputPMF p W₁ y).toReal +
                (1 - q) * (channelOutputPMF p W₀ y).toReal)) /
              ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) *
                (channelOutputPMF p W₀ y).toReal))) := rfl

/-- The intrinsic conditional mutual information
$I(X^L; S \mid Y^{L'}) = \sum_y Q(y)\, I(X^L; S \mid Y^{L'} = y)$ (in bits) between the channel
input $X^L \sim p$ and the binary repetition event indicator $S \sim \mathrm{Bernoulli}(q)$ given
the channel output $Y^{L'}$ (Section IV, Eq. `\eqref{new1}`). -/
def condMutualInfoSideInfo (p : PMF X) (W₁ W₀ : DiscreteChannel X Y) (q : ℝ) : ℝ :=
  ∑' y : Y, condMutualInfoSideInfoTerm p W₁ W₀ q y

/-- Definitional unfolding of `condMutualInfoSideInfo`. -/
lemma condMutualInfoSideInfo_def (p : PMF X) (W₁ W₀ : DiscreteChannel X Y) (q : ℝ) :
    condMutualInfoSideInfo p W₁ W₀ q = ∑' y : Y, condMutualInfoSideInfoTerm p W₁ W₀ q y := rfl

/-- Pointwise chain-rule identity linking the intrinsic conditional mutual information term
`condMutualInfoSideInfoTerm` to the mixture of `outputInfoTerm`s:
$$Q(y)\, I(X^L; S \mid Y^{L'} = y) = q\, \mathrm{outputInfoTerm}(p, W_1, y) +
  (1 - q)\, \mathrm{outputInfoTerm}(p, W_0, y) - \mathrm{outputInfoTerm}(p, W, y).$$ -/
theorem condMutualInfoSideInfoTerm_eq_mix_sub (p : PMF X) (W W₁ W₀ : DiscreteChannel X Y)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmix : ∀ (x : X) (y : Y),
      (W x y).toReal = q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) (y : Y) :
    condMutualInfoSideInfoTerm p W₁ W₀ q y =
      q * outputInfoTerm p W₁ y + (1 - q) * outputInfoTerm p W₀ y - outputInfoTerm p W y := by
  set Q₁ := (channelOutputPMF p W₁ y).toReal
  set Q₀ := (channelOutputPMF p W₀ y).toReal
  set Q := (channelOutputPMF p W y).toReal
  have hQ_mix : Q = q * Q₁ + (1 - q) * Q₀ := by
    dsimp [Q, Q₁, Q₀]
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply,
      toReal_channelOutputPMF_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hmix x y]; ring
  rw [condMutualInfoSideInfoTerm_def, outputInfoTerm_eq_sum_logb, outputInfoTerm_eq_sum_logb,
    outputInfoTerm_eq_sum_logb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (p x).toReal *
      (q * (W₁ x y).toReal *
          Real.logb 2 (((W₁ x y).toReal * (q * Q₁ + (1 - q) * Q₀)) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁)) +
        (1 - q) * (W₀ x y).toReal *
          Real.logb 2 (((W₀ x y).toReal * (q * Q₁ + (1 - q) * Q₀)) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀))) =
    q * ((p x).toReal * (W₁ x y).toReal * Real.logb 2 ((W₁ x y).toReal / Q₁)) +
      (1 - q) * ((p x).toReal * (W₀ x y).toReal * Real.logb 2 ((W₀ x y).toReal / Q₀)) -
      (p x).toReal * (W x y).toReal * Real.logb 2 ((W x y).toReal / Q)
  rw [← hQ_mix, ← hmix x y]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
  · simp [← hpx0]
  have hterm1 : (p x).toReal * (q * (W₁ x y).toReal *
        Real.logb 2 (((W₁ x y).toReal * Q) / ((W x y).toReal * Q₁))) =
      q * ((p x).toReal * (W₁ x y).toReal * Real.logb 2 ((W₁ x y).toReal / Q₁)) -
        q * ((p x).toReal * (W₁ x y).toReal * Real.logb 2 ((W x y).toReal / Q)) := by
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · simp
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₁ x y)) with hw1_0 | hw1_pos
    · simp [← hw1_0]
    have hQ1_pos : 0 < Q₁ := channelOutputPMF_toReal_pos p W₁ x y hpx_pos hw1_pos
    have hw_pos : 0 < (W x y).toReal := by
      rw [hmix x y]
      exact lt_of_lt_of_le (mul_pos hq_pos hw1_pos)
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq1) ENNReal.toReal_nonneg))
    have hQ_pos : 0 < Q := by
      rw [hQ_mix]
      exact lt_of_lt_of_le (mul_pos hq_pos hQ1_pos)
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq1) ENNReal.toReal_nonneg))
    have hratio : ((W₁ x y).toReal * Q) / ((W x y).toReal * Q₁) =
        ((W₁ x y).toReal / Q₁) / ((W x y).toReal / Q) := by
      field_simp [hw_pos.ne', hQ1_pos.ne', hQ_pos.ne']
    rw [hratio, Real.logb_div (div_pos hw1_pos hQ1_pos).ne' (div_pos hw_pos hQ_pos).ne']
    ring
  have hterm0 : (p x).toReal * ((1 - q) * (W₀ x y).toReal *
        Real.logb 2 (((W₀ x y).toReal * Q) / ((W x y).toReal * Q₀))) =
      (1 - q) * ((p x).toReal * (W₀ x y).toReal * Real.logb 2 ((W₀ x y).toReal / Q₀)) -
        (1 - q) * ((p x).toReal * (W₀ x y).toReal * Real.logb 2 ((W x y).toReal / Q)) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hq1) with h1q0 | h1q_pos
    · simp [← h1q0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₀ x y)) with hw0_0 | hw0_pos
    · simp [← hw0_0]
    have hQ0_pos : 0 < Q₀ := channelOutputPMF_toReal_pos p W₀ x y hpx_pos hw0_pos
    have hw_pos : 0 < (W x y).toReal := by
      rw [hmix x y]
      exact lt_of_lt_of_le (mul_pos h1q_pos hw0_pos)
        (le_add_of_nonneg_left (mul_nonneg hq0 ENNReal.toReal_nonneg))
    have hQ_pos : 0 < Q := by
      rw [hQ_mix]
      exact lt_of_lt_of_le (mul_pos h1q_pos hQ0_pos)
        (le_add_of_nonneg_left (mul_nonneg hq0 ENNReal.toReal_nonneg))
    have hratio : ((W₀ x y).toReal * Q) / ((W x y).toReal * Q₀) =
        ((W₀ x y).toReal / Q₀) / ((W x y).toReal / Q) := by
      field_simp [hw_pos.ne', hQ0_pos.ne', hQ_pos.ne']
    rw [hratio, Real.logb_div (div_pos hw0_pos hQ0_pos).ne' (div_pos hw_pos hQ_pos).ne']
    ring
  rw [mul_add, hterm1, hterm0, hmix x y]
  ring

/-- Non-negativity of the intrinsic per-output conditional mutual information term
`0 ≤ condMutualInfoSideInfoTerm p W₁ W₀ q y` ($Q(y) I(X^L; S \mid Y^{L'} = y) \ge 0$,
Section IV, line 365). -/
theorem condMutualInfoSideInfoTerm_nonneg (p : PMF X) (W₁ W₀ : DiscreteChannel X Y)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : Y) :
    0 ≤ condMutualInfoSideInfoTerm p W₁ W₀ q y := by
  set Q₁ := (channelOutputPMF p W₁ y).toReal
  set Q₀ := (channelOutputPMF p W₀ y).toReal
  set Q := q * Q₁ + (1 - q) * Q₀
  rw [condMutualInfoSideInfoTerm_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  change 0 ≤ (p x).toReal *
    (q * (W₁ x y).toReal *
        Real.logb 2 (((W₁ x y).toReal * Q) /
          ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁)) +
      (1 - q) * (W₀ x y).toReal *
        Real.logb 2 (((W₀ x y).toReal * Q) /
          ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀)))
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
  · simp [← hpx0]
  set w₁ := (W₁ x y).toReal
  set w₀ := (W₀ x y).toReal
  set w := q * w₁ + (1 - q) * w₀
  have hw_nn : 0 ≤ w :=
    add_nonneg (mul_nonneg hq0 ENNReal.toReal_nonneg)
      (mul_nonneg (sub_nonneg.mpr hq1) ENNReal.toReal_nonneg)
  rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
  · have hqw1 : q * w₁ = 0 := by
      have h1 : q * w₁ ≤ w :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq1) ENNReal.toReal_nonneg)
      exact le_antisymm (h1.trans_eq hw0.symm) (mul_nonneg hq0 ENNReal.toReal_nonneg)
    have hqw0 : (1 - q) * w₀ = 0 := by
      have h1 : (1 - q) * w₀ ≤ w := le_add_of_nonneg_left (mul_nonneg hq0 ENNReal.toReal_nonneg)
      exact le_antisymm (h1.trans_eq hw0.symm)
        (mul_nonneg (sub_nonneg.mpr hq1) ENNReal.toReal_nonneg)
    change 0 ≤ (p x).toReal * (q * w₁ * _ + (1 - q) * w₀ * _)
    rw [hqw1, hqw0]; simp
  have hQ_pos : 0 < Q := by
    have hpxw_le : (p x).toReal * w ≤ Q := by
      dsimp [Q, Q₁, Q₀, w]
      rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : (p x).toReal * (q * w₁ + (1 - q) * w₀) =
          q * ((p x).toReal * w₁) + (1 - q) * ((p x).toReal * w₀) := by ring
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun x' : X ↦
          q * ((p x').toReal * (W₁ x' y).toReal) + (1 - q) * ((p x').toReal * (W₀ x' y).toReal))
        (fun _ _ ↦ add_nonneg
          (mul_nonneg hq0 (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
          (mul_nonneg (sub_nonneg.mpr hq1)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
        (Finset.mem_univ x)
    exact lt_of_lt_of_le (mul_pos hpx_pos hw_pos) hpxw_le
  have h1 : q * w₁ - q * Q₁ * (w / Q) ≤
      q * w₁ * Real.log ((w₁ * Q) / (w * Q₁)) := by
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · simp
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₁ x y)) with hw1_0 | hw1_pos
    · simp only [w₁, ← hw1_0, mul_zero, zero_mul, zero_sub, neg_nonpos]
      exact mul_nonneg (mul_nonneg hq_pos.le ENNReal.toReal_nonneg) (div_pos hw_pos hQ_pos).le
    have hQ1_pos : 0 < Q₁ := channelOutputPMF_toReal_pos p W₁ x y hpx_pos hw1_pos
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos hw_pos hQ1_pos) (mul_pos hw1_pos hQ_pos))
    have hinv : Real.log ((w * Q₁) / (w₁ * Q)) = -Real.log ((w₁ * Q) / (w * Q₁)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hq_pos hw1_pos).le
    have hid : q * w₁ * ((w * Q₁) / (w₁ * Q) - 1) = q * Q₁ * (w / Q) - q * w₁ := by
      dsimp only [w₁]; field_simp [hw1_pos.ne', hQ_pos.ne']
    linarith
  have h0 : (1 - q) * w₀ - (1 - q) * Q₀ * (w / Q) ≤
      (1 - q) * w₀ * Real.log ((w₀ * Q) / (w * Q₀)) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hq1) with h1q0 | h1q_pos
    · simp [← h1q0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₀ x y)) with hw0_0 | hw0_pos
    · simp only [w₀, ← hw0_0, mul_zero, zero_mul, zero_sub, neg_nonpos]
      exact mul_nonneg (mul_nonneg h1q_pos.le ENNReal.toReal_nonneg) (div_pos hw_pos hQ_pos).le
    have hQ0_pos : 0 < Q₀ := channelOutputPMF_toReal_pos p W₀ x y hpx_pos hw0_pos
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos hw_pos hQ0_pos) (mul_pos hw0_pos hQ_pos))
    have hinv : Real.log ((w * Q₀) / (w₀ * Q)) = -Real.log ((w₀ * Q) / (w * Q₀)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos h1q_pos hw0_pos).le
    have hid : (1 - q) * w₀ * ((w * Q₀) / (w₀ * Q) - 1) =
        (1 - q) * Q₀ * (w / Q) - (1 - q) * w₀ := by
      dsimp only [w₀]; field_simp [hw0_pos.ne', hQ_pos.ne']
    linarith
  have hcancel : (q * w₁ - q * Q₁ * (w / Q)) + ((1 - q) * w₀ - (1 - q) * Q₀ * (w / Q)) = 0 := by
    calc (q * w₁ - q * Q₁ * (w / Q)) + ((1 - q) * w₀ - (1 - q) * Q₀ * (w / Q))
        = (q * w₁ + (1 - q) * w₀) - (q * Q₁ + (1 - q) * Q₀) * (w / Q) := by ring
      _ = w - Q * (w / Q) := rfl
      _ = 0 := by rw [mul_div_cancel₀ _ hQ_pos.ne', sub_self]
  have hsum_nn : 0 ≤ q * w₁ * Real.log ((w₁ * Q) / (w * Q₁)) +
      (1 - q) * w₀ * Real.log ((w₀ * Q) / (w * Q₀)) := by linarith
  refine mul_nonneg hpx_pos.le ?_
  change 0 ≤ q * w₁ * Real.logb 2 ((w₁ * Q) / (w * Q₁)) +
    (1 - q) * w₀ * Real.logb 2 ((w₀ * Q) / (w * Q₀))
  rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_nonneg hsum_nn log_two_pos.le

/-- Pointwise upper bound on the intrinsic conditional mutual information term
$Q(y)\, I(X^L; S \mid Y^{L'} = y) \le \frac{Q_1(y)\, \mathrm{negMulLog}(q) +
Q_0(y)\, \mathrm{negMulLog}(1 - q)}{\ln 2}$, reflecting
$I(X^L; S \mid Y^{L'} = y) \le H(S \mid Y^{L'} = y)$ and concavity of binary entropy
(Section IV, line 354). -/
theorem condMutualInfoSideInfoTerm_le_binEntropyTerm (p : PMF X) (W₁ W₀ : DiscreteChannel X Y)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : Y) :
    condMutualInfoSideInfoTerm p W₁ W₀ q y ≤
      ((channelOutputPMF p W₁ y).toReal * Real.negMulLog q +
        (channelOutputPMF p W₀ y).toReal * Real.negMulLog (1 - q)) / Real.log 2 := by
  set Q₁ := (channelOutputPMF p W₁ y).toReal
  set Q₀ := (channelOutputPMF p W₀ y).toReal
  set Q := q * Q₁ + (1 - q) * Q₀
  rw [condMutualInfoSideInfoTerm_def]
  change (∑ x : X, (p x).toReal *
      (q * (W₁ x y).toReal *
          Real.logb 2 (((W₁ x y).toReal * Q) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁)) +
        (1 - q) * (W₀ x y).toReal *
          Real.logb 2 (((W₀ x y).toReal * Q) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀)))) ≤
    (Q₁ * Real.negMulLog q + Q₀ * Real.negMulLog (1 - q)) / Real.log 2
  have hQ_nn : 0 ≤ Q :=
    add_nonneg (mul_nonneg hq0 ENNReal.toReal_nonneg)
      (mul_nonneg (sub_nonneg.mpr hq1) ENNReal.toReal_nonneg)
  have hsplit : (∑ x : X, (p x).toReal *
        (q * (W₁ x y).toReal *
            Real.logb 2 (((W₁ x y).toReal * Q) /
              ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁)) +
          (1 - q) * (W₀ x y).toReal *
            Real.logb 2 (((W₀ x y).toReal * Q) /
              ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀)))) =
      (∑ x : X, (p x).toReal * (q * (W₁ x y).toReal *
          Real.logb 2 (((W₁ x y).toReal * Q) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁)))) +
        (∑ x : X, (p x).toReal * ((1 - q) * (W₀ x y).toReal *
          Real.logb 2 (((W₀ x y).toReal * Q) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ mul_add _ _ _
  have hS1 : (∑ x : X, (p x).toReal * (q * (W₁ x y).toReal *
        Real.logb 2 (((W₁ x y).toReal * Q) /
          ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁)))) ≤
      (Q₁ * Real.negMulLog q + q * (Q - Q₁)) / Real.log 2 := by
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · simp
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W₁ y)) with
      hQ1_0 | hQ1_pos
    · have h0 : ∀ x : X, (p x).toReal * (q * (W₁ x y).toReal *
          Real.logb 2 (((W₁ x y).toReal * Q) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁))) = 0 := fun x ↦ by
        have hle : (p x).toReal * (W₁ x y).toReal ≤ Q₁ := by
          dsimp [Q₁]; rw [toReal_channelOutputPMF_apply]
          exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W₁ x' y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
        have hpxw : (p x).toReal * (W₁ x y).toReal = 0 :=
          le_antisymm (hle.trans_eq hQ1_0.symm)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hrew : (p x).toReal * (q * (W₁ x y).toReal *
            Real.logb 2 (((W₁ x y).toReal * Q) /
              ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁))) =
            ((p x).toReal * (W₁ x y).toReal) * (q *
              Real.logb 2 (((W₁ x y).toReal * Q) /
                ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁))) := by ring
        rw [hrew, hpxw, zero_mul]
      rw [Finset.sum_eq_zero fun x _ ↦ h0 x]
      change 0 ≤ (Q₁ * Real.negMulLog q + q * (Q - Q₁)) / Real.log 2
      rw [show Q₁ = 0 from hQ1_0.symm]
      simpa using div_nonneg (mul_nonneg hq_pos.le hQ_nn) log_two_pos.le
    have hQ_pos : 0 < Q := lt_of_lt_of_le (mul_pos hq_pos hQ1_pos)
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq1) ENNReal.toReal_nonneg))
    have hpt : ∀ x : X,
        (p x).toReal * (q * (W₁ x y).toReal *
          Real.logb 2 (((W₁ x y).toReal * Q) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₁))) ≤
        (p x).toReal * (q * (W₁ x y).toReal * Real.logb 2 (Q / (q * Q₁))) := fun x ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
      · simp [← hpx0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₁ x y)) with hw1_0 | hw1_pos
      · simp [← hw1_0]
      set w := q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal
      have hw_ge : q * (W₁ x y).toReal ≤ w :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq1) ENNReal.toReal_nonneg)
      have hw_pos : 0 < w := lt_of_lt_of_le (mul_pos hq_pos hw1_pos) hw_ge
      have hratio_le : ((W₁ x y).toReal * Q) / (w * Q₁) ≤ Q / (q * Q₁) := by
        rw [div_le_div_iff₀ (mul_pos hw_pos hQ1_pos) (mul_pos hq_pos hQ1_pos)]
        have := mul_le_mul_of_nonneg_right hw_ge (mul_pos hQ_pos hQ1_pos).le
        linarith
      have hlog_le : Real.logb 2 (((W₁ x y).toReal * Q) / (w * Q₁)) ≤
          Real.logb 2 (Q / (q * Q₁)) :=
        Real.logb_le_logb_of_le (by norm_num)
          (div_pos (mul_pos hw1_pos hQ_pos) (mul_pos hw_pos hQ1_pos)) hratio_le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_le (mul_pos hq_pos hw1_pos).le) hpx_pos.le
    have hsum1 : (∑ x : X, (p x).toReal * (q * (W₁ x y).toReal *
          Real.logb 2 (Q / (q * Q₁)))) =
        q * Q₁ * Real.logb 2 (Q / (q * Q₁)) := by
      have hsum_w1 : (∑ x : X, (p x).toReal * (W₁ x y).toReal) = Q₁ :=
        (toReal_channelOutputPMF_apply p W₁ y).symm
      rw [← hsum_w1, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans (hsum1.le.trans ?_)
    have hlog_split : Real.log (Q / (q * Q₁)) = Real.log (Q / Q₁) - Real.log q := by
      rw [mul_comm q Q₁, ← div_div, Real.log_div (div_pos hQ_pos hQ1_pos).ne' hq_pos.ne']
    have hlog_le := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hQ_pos hQ1_pos)) (mul_pos hq_pos hQ1_pos).le
    have hid : q * Q₁ * (Q / Q₁ - 1) = q * (Q - Q₁) := by
      dsimp only [Q₁]; field_simp [hQ1_pos.ne']
    rw [Real.logb, hlog_split, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ log_two_pos.le
    rw [Real.negMulLog_def]
    linarith
  have hS0 : (∑ x : X, (p x).toReal * ((1 - q) * (W₀ x y).toReal *
        Real.logb 2 (((W₀ x y).toReal * Q) /
          ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀)))) ≤
      (Q₀ * Real.negMulLog (1 - q) + (1 - q) * (Q - Q₀)) / Real.log 2 := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hq1) with h1q0 | h1q_pos
    · simp [← h1q0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W₀ y)) with
      hQ0_0 | hQ0_pos
    · have h0 : ∀ x : X, (p x).toReal * ((1 - q) * (W₀ x y).toReal *
          Real.logb 2 (((W₀ x y).toReal * Q) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀))) = 0 := fun x ↦ by
        have hle : (p x).toReal * (W₀ x y).toReal ≤ Q₀ := by
          dsimp [Q₀]; rw [toReal_channelOutputPMF_apply]
          exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W₀ x' y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
        have hpxw : (p x).toReal * (W₀ x y).toReal = 0 :=
          le_antisymm (hle.trans_eq hQ0_0.symm)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hrew : (p x).toReal * ((1 - q) * (W₀ x y).toReal *
            Real.logb 2 (((W₀ x y).toReal * Q) /
              ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀))) =
            ((p x).toReal * (W₀ x y).toReal) * ((1 - q) *
              Real.logb 2 (((W₀ x y).toReal * Q) /
                ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀))) := by ring
        rw [hrew, hpxw, zero_mul]
      rw [Finset.sum_eq_zero fun x _ ↦ h0 x]
      change 0 ≤ (Q₀ * Real.negMulLog (1 - q) + (1 - q) * (Q - Q₀)) / Real.log 2
      rw [show Q₀ = 0 from hQ0_0.symm]
      simpa using div_nonneg (mul_nonneg h1q_pos.le hQ_nn) log_two_pos.le
    have hQ_pos : 0 < Q := lt_of_lt_of_le (mul_pos h1q_pos hQ0_pos)
      (le_add_of_nonneg_left (mul_nonneg hq0 ENNReal.toReal_nonneg))
    have hpt : ∀ x : X,
        (p x).toReal * ((1 - q) * (W₀ x y).toReal *
          Real.logb 2 (((W₀ x y).toReal * Q) /
            ((q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) * Q₀))) ≤
        (p x).toReal * ((1 - q) * (W₀ x y).toReal * Real.logb 2 (Q / ((1 - q) * Q₀))) := fun x ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
      · simp [← hpx0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₀ x y)) with hw0_0 | hw0_pos
      · simp [← hw0_0]
      set w := q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal
      have hw_ge : (1 - q) * (W₀ x y).toReal ≤ w :=
        le_add_of_nonneg_left (mul_nonneg hq0 ENNReal.toReal_nonneg)
      have hw_pos : 0 < w := lt_of_lt_of_le (mul_pos h1q_pos hw0_pos) hw_ge
      have hratio_le : ((W₀ x y).toReal * Q) / (w * Q₀) ≤ Q / ((1 - q) * Q₀) := by
        rw [div_le_div_iff₀ (mul_pos hw_pos hQ0_pos) (mul_pos h1q_pos hQ0_pos)]
        have := mul_le_mul_of_nonneg_right hw_ge (mul_pos hQ_pos hQ0_pos).le
        linarith
      have hlog_le : Real.logb 2 (((W₀ x y).toReal * Q) / (w * Q₀)) ≤
          Real.logb 2 (Q / ((1 - q) * Q₀)) :=
        Real.logb_le_logb_of_le (by norm_num)
          (div_pos (mul_pos hw0_pos hQ_pos) (mul_pos hw_pos hQ0_pos)) hratio_le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_le (mul_pos h1q_pos hw0_pos).le) hpx_pos.le
    have hsum0 : (∑ x : X, (p x).toReal * ((1 - q) * (W₀ x y).toReal *
          Real.logb 2 (Q / ((1 - q) * Q₀)))) =
        (1 - q) * Q₀ * Real.logb 2 (Q / ((1 - q) * Q₀)) := by
      have hsum_w0 : (∑ x : X, (p x).toReal * (W₀ x y).toReal) = Q₀ :=
        (toReal_channelOutputPMF_apply p W₀ y).symm
      rw [← hsum_w0, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans (hsum0.le.trans ?_)
    have hlog_split : Real.log (Q / ((1 - q) * Q₀)) = Real.log (Q / Q₀) - Real.log (1 - q) := by
      rw [mul_comm (1 - q) Q₀, ← div_div, Real.log_div (div_pos hQ_pos hQ0_pos).ne' h1q_pos.ne']
    have hlog_le := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hQ_pos hQ0_pos)) (mul_pos h1q_pos hQ0_pos).le
    have hid : (1 - q) * Q₀ * (Q / Q₀ - 1) = (1 - q) * (Q - Q₀) := by
      dsimp only [Q₀]; field_simp [hQ0_pos.ne']
    rw [Real.logb, hlog_split, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ log_two_pos.le
    rw [Real.negMulLog_def]
    linarith
  have hcancel : q * (Q - Q₁) + (1 - q) * (Q - Q₀) = 0 := by
    dsimp [Q]; ring
  rw [hsplit]
  have hadd := add_le_add hS1 hS0
  rw [← add_div] at hadd
  have hnum : (Q₁ * Real.negMulLog q + q * (Q - Q₁)) +
      (Q₀ * Real.negMulLog (1 - q) + (1 - q) * (Q - Q₀)) =
      Q₁ * Real.negMulLog q + Q₀ * Real.negMulLog (1 - q) := by linarith
  rwa [hnum] at hadd

/-- Summability of the intrinsic conditional mutual information series
`condMutualInfoSideInfoTerm p W₁ W₀ q` over any output alphabet `Y` when `0 ≤ q ≤ 1`. -/
theorem summable_condMutualInfoSideInfoTerm (p : PMF X) (W₁ W₀ : DiscreteChannel X Y)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Summable (condMutualInfoSideInfoTerm p W₁ W₀ q) := by
  have hdom : Summable fun y : Y ↦
      ((channelOutputPMF p W₁ y).toReal * Real.negMulLog q +
        (channelOutputPMF p W₀ y).toReal * Real.negMulLog (1 - q)) / Real.log 2 :=
    (((summable_toReal_pmf (channelOutputPMF p W₁)).mul_right _).add
      ((summable_toReal_pmf (channelOutputPMF p W₀)).mul_right _)).div_const _
  exact Summable.of_nonneg_of_le (condMutualInfoSideInfoTerm_nonneg p W₁ W₀ hq0 hq1)
    (condMutualInfoSideInfoTerm_le_binEntropyTerm p W₁ W₀ hq0 hq1) hdom

/-- Non-negativity of the intrinsic conditional mutual information
$I(X^L; S \mid Y^{L'}) \ge 0$ (Section IV, line 365). -/
theorem condMutualInfoSideInfo_nonneg (p : PMF X) (W₁ W₀ : DiscreteChannel X Y)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ condMutualInfoSideInfo p W₁ W₀ q :=
  tsum_nonneg (condMutualInfoSideInfoTerm_nonneg p W₁ W₀ hq0 hq1)

/-- **Genuine binary-entropy upper bound on conditional mutual information (Section IV, line 354)**:
$$I(X^L; S \mid Y^{L'}) \le H(S) = H_b(q).$$ -/
theorem condMutualInfoSideInfo_le_binEntropyBase2 (p : PMF X) (W₁ W₀ : DiscreteChannel X Y)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    condMutualInfoSideInfo p W₁ W₀ q ≤ binEntropyBase2 q := by
  have hdom : HasSum (fun y : Y ↦
      ((channelOutputPMF p W₁ y).toReal * Real.negMulLog q +
        (channelOutputPMF p W₀ y).toReal * Real.negMulLog (1 - q)) / Real.log 2)
      (binEntropyBase2 q) := by
    have h1 := (((hasSum_one_toReal_pmf (channelOutputPMF p W₁)).mul_right
      (Real.negMulLog q)).add
      ((hasSum_one_toReal_pmf (channelOutputPMF p W₀)).mul_right
        (Real.negMulLog (1 - q)))).div_const (Real.log 2)
    have hbin : (1 * Real.negMulLog q + 1 * Real.negMulLog (1 - q)) / Real.log 2 =
        binEntropyBase2 q := by
      rw [binEntropyBase2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, one_mul, one_mul]
    rwa [hbin] at h1
  rw [condMutualInfoSideInfo_def]
  exact ((summable_condMutualInfoSideInfoTerm p W₁ W₀ hq0 hq1).tsum_le_tsum
    (condMutualInfoSideInfoTerm_le_binEntropyTerm p W₁ W₀ hq0 hq1) hdom.summable).trans_eq
    hdom.tsum_eq

/-- **Section IV, Eq. `\eqref{new1}` (chain rule for countable-output channels, lines 331–338)**:
whenever $W(y \mid x) = q W_1(y \mid x) + (1 - q) W_0(y \mid x)$ with $0 \le q \le 1$,
$$I(X^L; Y^{L'}) = q\, I(X^L; Y^{L'} \mid S = 1) +
  (1 - q)\, I(X^L; Y^{L'} \mid S = 0) - I(X^L; S \mid Y^{L'}).$$ -/
theorem countableChannelMutualInfo_eq_mix_sub_condMutualInfoSideInfo (p : PMF X)
    (W W₁ W₀ : DiscreteChannel X Y) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmix : ∀ (x : X) (y : Y),
      (W x y).toReal = q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) :
    countableChannelMutualInfo p W =
      q * countableChannelMutualInfo p W₁ + (1 - q) * countableChannelMutualInfo p W₀ -
        condMutualInfoSideInfo p W₁ W₀ q := by
  have hcmi : condMutualInfoSideInfo p W₁ W₀ q =
      q * countableChannelMutualInfo p W₁ + (1 - q) * countableChannelMutualInfo p W₀ -
        countableChannelMutualInfo p W := by
    rw [condMutualInfoSideInfo_def, countableChannelMutualInfo_def, countableChannelMutualInfo_def,
      countableChannelMutualInfo_def, ← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_outputInfoTerm p W₁).mul_left q).tsum_add
        ((summable_outputInfoTerm p W₀).mul_left (1 - q)),
      ← (((summable_outputInfoTerm p W₁).mul_left q).add
        ((summable_outputInfoTerm p W₀).mul_left (1 - q))).tsum_sub
        (summable_outputInfoTerm p W)]
    exact tsum_congr (condMutualInfoSideInfoTerm_eq_mix_sub p W W₁ W₀ hq0 hq1 hmix)
  linarith

/-- **Second half of the Section IV chain rule (Eq. `\eqref{new1}`, lines 331–338)**:
$$I(X^L; Y^{L'}, S) = I(X^L; Y^{L'}) + I(X^L; S \mid Y^{L'}).$$ -/
theorem countableChannelMutualInfo_sideInfoJointChannel_eq_add (p : PMF X)
    (W W₁ W₀ : DiscreteChannel X Y) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmix : ∀ (x : X) (y : Y),
      (W x y).toReal = q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) :
    countableChannelMutualInfo p (sideInfoJointChannel W₁ W₀ hq0 hq1) =
      countableChannelMutualInfo p W + condMutualInfoSideInfo p W₁ W₀ q := by
  rw [countableChannelMutualInfo_sideInfoJointChannel p W₁ W₀ hq0 hq1,
    countableChannelMutualInfo_eq_mix_sub_condMutualInfoSideInfo p W W₁ W₀ hq0 hq1 hmix]
  ring

/-- **Section IV, Eq. `\eqref{new2}` (middle inequality, line 342)**:
$$I(X^L; Y^{L'}) \ge q\, I(X^L; Y^{L'} \mid S = 1) +
  (1 - q)\, I(X^L; Y^{L'} \mid S = 0) - H_b(q).$$ -/
theorem countableChannelMutualInfo_ge_mix_sub_binEntropyBase2 (p : PMF X)
    (W W₁ W₀ : DiscreteChannel X Y) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmix : ∀ (x : X) (y : Y),
      (W x y).toReal = q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal) :
    q * countableChannelMutualInfo p W₁ + (1 - q) * countableChannelMutualInfo p W₀ -
        binEntropyBase2 q ≤
      countableChannelMutualInfo p W := by
  linarith [countableChannelMutualInfo_eq_mix_sub_condMutualInfoSideInfo p W W₁ W₀ hq0 hq1 hmix,
    condMutualInfoSideInfo_le_binEntropyBase2 p W₁ W₀ hq0 hq1]

/-- **Section IV, Eq. `\eqref{new2}` (general sub-channel lower bound, line 343)**: if
$0 < q \le 1$ and $q W_1(y \mid x) \le W(y \mid x)$ for all $x \in X$ and $y \in Y$, then
$$I(p, W) \ge q\, I(p, W_1) - H_b(q).$$ -/
theorem subchannel_mutualInfo_lower_bound (p : PMF X) (W W₁ : DiscreteChannel X Y)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hle : ∀ (x : X) (y : Y), q * (W₁ x y).toReal ≤ (W x y).toReal) :
    q * countableChannelMutualInfo p W₁ - binEntropyBase2 q ≤
      countableChannelMutualInfo p W := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · have hW : W₁ = W := by
      funext x; ext y
      apply (ENNReal.toReal_eq_toReal_iff' ((W₁ x).apply_ne_top y) ((W x).apply_ne_top y)).mp
      have hres : HasSum (fun y' : Y ↦ (W x y').toReal - 1 * (W₁ x y').toReal) (1 - 1 * 1) :=
        (hasSum_one_toReal_pmf (W x)).sub ((hasSum_one_toReal_pmf (W₁ x)).mul_left 1)
      have hdiff0 : (W x y).toReal - 1 * (W₁ x y).toReal = 0 := by
        refine le_antisymm ?_ (sub_nonneg.mpr (hle x y))
        have hle_sum := hres.summable.le_tsum y fun y' _ ↦ sub_nonneg.mpr (hle x y')
        rw [hres.tsum_eq] at hle_sum
        linarith
      linarith
    simp [hW]
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  let W₀ : DiscreteChannel X Y := fun x ↦
    ⟨fun y ↦ ENNReal.ofReal (((W x y).toReal - q * (W₁ x y).toReal) / (1 - q)), by
      have hres : HasSum (fun y : Y ↦ ((W x y).toReal - q * (W₁ x y).toReal) / (1 - q)) 1 := by
        have h1 : HasSum (fun y : Y ↦ (W x y).toReal - q * (W₁ x y).toReal) (1 - q) := by
          simpa only [mul_one] using
            (hasSum_one_toReal_pmf (W x)).sub ((hasSum_one_toReal_pmf (W₁ x)).mul_left q)
        simpa [div_self h1q_pos.ne'] using h1.div_const (1 - q)
      have hnn : ∀ y : Y, 0 ≤ ((W x y).toReal - q * (W₁ x y).toReal) / (1 - q) := fun y ↦
        div_nonneg (sub_nonneg.mpr (hle x y)) h1q_pos.le
      simpa only [ENNReal.ofReal_one] using hasSum_ofReal_of_nonneg hnn hres⟩
  have hmix : ∀ (x : X) (y : Y),
      (W x y).toReal = q * (W₁ x y).toReal + (1 - q) * (W₀ x y).toReal := fun x y ↦ by
    have hnn : 0 ≤ ((W x y).toReal - q * (W₁ x y).toReal) / (1 - q) :=
      div_nonneg (sub_nonneg.mpr (hle x y)) h1q_pos.le
    change (W x y).toReal =
      q * (W₁ x y).toReal +
        (1 - q) * (ENNReal.ofReal (((W x y).toReal - q * (W₁ x y).toReal) / (1 - q))).toReal
    rw [ENNReal.toReal_ofReal hnn, mul_div_cancel₀ _ h1q_pos.ne']
    ring
  have hge := countableChannelMutualInfo_ge_mix_sub_binEntropyBase2 p W W₁ W₀ hq.le hq1 hmix
  have hnn0 : 0 ≤ (1 - q) * countableChannelMutualInfo p W₀ :=
    mul_nonneg h1q_pos.le (countableChannelMutualInfo_nonneg p W₀)
  linarith

end SubchannelBounds

end Papers.arxiv_2410_02342
