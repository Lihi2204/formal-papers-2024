module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan
   Liang, Xiao Ma, "Random Staircase Generator Matrix Codes: Performance Analysis and
   Construction", arXiv:2402.16245 (v1), https://arxiv.org/abs/2402.16245. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Papers.arxiv_2402_16245.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# BIOS Memoryless Channels, Partial Mutual Information, and Gallager Error Exponents

Information-theoretic foundations for binary-input output-symmetric (BIOS) discrete memoryless
channels used in the coding theorem for random staircase generator matrix codes (SGMCs):

- BIOS channel symmetry (`IsBIOSChannel`) via an involutive output permutation $\pi : Y \simeq Y$
  with $W(1, y) = W(0, \pi(y))$, instantiated on `binarySymmetricChannelZMod2`.
- Partial mutual informations $I_0(p)$ and $I_1(p)$ (`partialMutualInfoZero`,
  `partialMutualInfoOne`), symmetry $I_1(p) = I_0(1 - p)$, and channel capacity attainment
  `infoCapacity W = partialMutualInfoZero W (1 / 2)`.
- Gallager's asymmetric error-exponent function $E_0(p, \gamma)$ (`gallagerE0`), ordering
  $0 \le E_0(1/2, \gamma) \le E_0(1, \gamma)$ for $\gamma \in [0, 1]$, derivative at $\gamma = 0$
  equal to $I_0(1/2)$, and uniform positivity of the SGMC error exponent $E(w, \ell, W)$ below
  capacity (`exists_pos_sgmcExponent_of_lt_capacity`).
- Codeword symmetry of maximum-likelihood frame error probability for linear codes over BIOS
  channels (`IsBIOSChannel.avgMlErrProb_vecMul_eq_mlErrProb_zero`).

## Main declarations

- `Papers.arxiv_2402_16245.IsBIOSChannel`,
  `Papers.arxiv_2402_16245.binarySymmetricChannelZMod2`,
  `Papers.arxiv_2402_16245.isBIOSChannel_binarySymmetricChannelZMod2`.
- `Papers.arxiv_2402_16245.partialMutualInfoZero`,
  `Papers.arxiv_2402_16245.partialMutualInfoOne`,
  `Papers.arxiv_2402_16245.bernoulliMutualInfo`,
  `Papers.arxiv_2402_16245.IsBIOSChannel.partialMutualInfoOne_eq`,
  `Papers.arxiv_2402_16245.IsBIOSChannel.infoCapacity_eq_partialMutualInfoZero_half`,
  `Papers.arxiv_2402_16245.IsBIOSChannel.infoCapacity_pos_of_ne`.
- `Papers.arxiv_2402_16245.gallagerZ`, `Papers.arxiv_2402_16245.gallagerE0`,
  `Papers.arxiv_2402_16245.sgmcExponentAt`, `Papers.arxiv_2402_16245.sgmcExponent`,
  `Papers.arxiv_2402_16245.gallagerE0_half_le_one`,
  `Papers.arxiv_2402_16245.hasDerivAt_gallagerE0_half_zero`,
  `Papers.arxiv_2402_16245.exists_pos_sgmcExponent_of_lt_capacity`.
- `Papers.arxiv_2402_16245.IsBIOSChannel.avgMlErrProb_vecMul_eq_mlErrProb_zero`.

## Source correspondence

Corresponds to `Random_Staircase_Generator_Matrix_Code_Ensembles.tex`
(`arXiv:2402.16245v1`):
- Section II, Subsection A: BIOS channel definition (`IsBIOSChannel`) and channel
  capacity $C_{\mathrm{BIOS}}$.
- Section II, Subsection C: Eqs. (3)–(5) (`partialMutualInfoZero`,
  `partialMutualInfoOne`, `bernoulliMutualInfo`), Eqs. (7)–(8) (`sgmcExponent`, `gallagerE0`),
  derivative at $\gamma = 0$ in Eq. (17) (`hasDerivAt_gallagerE0_half_zero`), and ML error
  symmetry in Eq. (16) (`IsBIOSChannel.avgMlErrProb_vecMul_eq_mlErrProb_zero`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter InformationTheory Matrix ProbabilityTheory

namespace Papers.arxiv_2402_16245

/-! ### BIOS discrete channels -/

section BIOSDef

/-- A binary-input discrete channel `W : DiscreteChannel (ZMod 2) Y` is **binary-input
output-symmetric (BIOS)** if there exists an involutive permutation `π : Equiv.Perm Y` such that
`W 1 y = W 0 (π y)` for all `y : Y`. -/
def IsBIOSChannel {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) : Prop :=
  ∃ π : Equiv.Perm Y, (∀ y : Y, π (π y) = y) ∧ ∀ y : Y, W 1 y = W 0 (π y)

/-- Definitional unfolding of `IsBIOSChannel`. -/
lemma isBIOSChannel_def {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    IsBIOSChannel W =
      ∃ π : Equiv.Perm Y, (∀ y : Y, π (π y) = y) ∧ ∀ y : Y, W 1 y = W 0 (π y) := rfl

/-- Symmetry in the opposite direction: `W 0 y = W 1 (π y)` for an involutive BIOS symmetry `π`. -/
theorem apply_zero_eq_apply_one_symm {Y : Type*} {W : DiscreteChannel (ZMod 2) Y}
    {π : Equiv.Perm Y} (hinv : ∀ y : Y, π (π y) = y) (hsym : ∀ y : Y, W 1 y = W 0 (π y))
    (y : Y) : W 0 y = W 1 (π y) := by
  rw [hsym (π y), hinv y]

/-- Equivalence between `ZMod 2` and `Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def zmodTwoEquivBool : ZMod 2 ≃ Bool where
  toFun x := if x = 0 then false else true
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Binary symmetric channel `BSC(ε)` viewed with input alphabet `ZMod 2`. -/
def binarySymmetricChannelZMod2 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel (ZMod 2) Bool :=
  fun x ↦ binarySymmetricChannel ε hε0 hε1 (zmodTwoEquivBool x)

/-- Every binary symmetric channel `binarySymmetricChannelZMod2 ε hε0 hε1` is a BIOS channel. -/
theorem isBIOSChannel_binarySymmetricChannelZMod2 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsBIOSChannel (binarySymmetricChannelZMod2 ε hε0 hε1) := by
  refine ⟨Equiv.swap false true, fun y ↦ Equiv.swap_apply_self false true y, fun y ↦ ?_⟩
  cases y <;> simp [binarySymmetricChannelZMod2, zmodTwoEquivBool, binarySymmetricChannel_apply]

end BIOSDef

/-! ### Partial mutual information and channel capacity -/

section PartialMutualInfo

variable {Y : Type*} [Fintype Y]

private lemma eq_zero_or_eq_one_zmodTwo (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩
  interval_cases n <;> [left; right] <;> rfl

private lemma sum_zmodTwo {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 :=
  (Fintype.sum_equiv zmodTwoEquivBool f (fun b ↦ f (if b then 1 else 0)) fun x ↦ by
    rcases eq_zero_or_eq_one_zmodTwo x with rfl | rfl <;> rfl).trans
    ((Fintype.sum_bool _).trans (add_comm _ _))

/-- Binary input PMF on `ZMod 2` with `P(1) = p` and `P(0) = 1 - p` for `p ∈ [0, 1]`. -/
noncomputable def bernoulliZMod2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun x : ZMod 2 ↦ ENNReal.ofReal (if x = 0 then 1 - p else p))
    (by
      rw [sum_zmodTwo]
      simp [← ENNReal.ofReal_add, sub_nonneg.mpr hp1, hp0])

/-- Pointwise evaluation of `bernoulliZMod2` at `0`. -/
@[simp]
theorem toReal_bernoulliZMod2_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliZMod2 p hp0 hp1 0).toReal = 1 - p := by
  simp [bernoulliZMod2, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Pointwise evaluation of `bernoulliZMod2` at `1`. -/
@[simp]
theorem toReal_bernoulliZMod2_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliZMod2 p hp0 hp1 1).toReal = p := by
  simp [bernoulliZMod2, ENNReal.toReal_ofReal hp0]

/-- Marginal output probability `P(y) = (1 - p) W(0, y) + p W(1, y)` under input `P(1) = p`. -/
noncomputable def outputProbAt (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) (y : Y) : ℝ :=
  (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal

omit [Fintype Y] in
/-- Definitional unfolding of `outputProbAt`. -/
lemma outputProbAt_def (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) (y : Y) :
    outputProbAt W p y = (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal := rfl

omit [Fintype Y] in
/-- `outputProbAt W p y` agrees with `(channelOutputPMF (bernoulliZMod2 p hp0 hp1) W y).toReal`. -/
theorem toReal_channelOutputPMF_bernoulliZMod2 (W : DiscreteChannel (ZMod 2) Y) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Y) :
    (channelOutputPMF (bernoulliZMod2 p hp0 hp1) W y).toReal = outputProbAt W p y := by
  rw [toReal_channelOutputPMF_apply, sum_zmodTwo, toReal_bernoulliZMod2_zero,
    toReal_bernoulliZMod2_one, outputProbAt_def]

/-- Partial mutual information $I_0(p) = \sum_{y \in Y} W(0, y) \log_2(W(0, y) / P_p(y))$. -/
noncomputable def partialMutualInfoZero (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) : ℝ :=
  ∑ y : Y, (W 0 y).toReal * Real.logb 2 ((W 0 y).toReal / outputProbAt W p y)

/-- Definitional unfolding of `partialMutualInfoZero`. -/
lemma partialMutualInfoZero_def (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    partialMutualInfoZero W p =
      ∑ y : Y, (W 0 y).toReal * Real.logb 2 ((W 0 y).toReal / outputProbAt W p y) := rfl

/-- Partial mutual information $I_1(p) = \sum_{y \in Y} W(1, y) \log_2(W(1, y) / P_p(y))$. -/
noncomputable def partialMutualInfoOne (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) : ℝ :=
  ∑ y : Y, (W 1 y).toReal * Real.logb 2 ((W 1 y).toReal / outputProbAt W p y)

/-- Definitional unfolding of `partialMutualInfoOne`. -/
lemma partialMutualInfoOne_def (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    partialMutualInfoOne W p =
      ∑ y : Y, (W 1 y).toReal * Real.logb 2 ((W 1 y).toReal / outputProbAt W p y) := rfl

/-- Total mutual information $I(p) = (1 - p) I_0(p) + p I_1(p)$ for Bernoulli($p$) input. -/
noncomputable def bernoulliMutualInfo (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) : ℝ :=
  (1 - p) * partialMutualInfoZero W p + p * partialMutualInfoOne W p

/-- Definitional unfolding of `bernoulliMutualInfo`. -/
lemma bernoulliMutualInfo_def (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    bernoulliMutualInfo W p = (1 - p) * partialMutualInfoZero W p + p * partialMutualInfoOne W p :=
  rfl

/-- `bernoulliMutualInfo W p` equals `channelMutualInfo (bernoulliZMod2 p hp0 hp1) W`. -/
theorem bernoulliMutualInfo_eq_channelMutualInfo (W : DiscreteChannel (ZMod 2) Y) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliMutualInfo W p = channelMutualInfo (bernoulliZMod2 p hp0 hp1) W := by
  rw [channelMutualInfo_eq_sum, sum_zmodTwo, toReal_bernoulliZMod2_zero,
    toReal_bernoulliZMod2_one, bernoulliMutualInfo_def, partialMutualInfoZero_def,
    partialMutualInfoOne_def, mul_sum, mul_sum]
  simp_rw [toReal_channelOutputPMF_bernoulliZMod2, mul_assoc]

/-- For a BIOS channel, `partialMutualInfoOne W p = partialMutualInfoZero W (1 - p)`. -/
theorem IsBIOSChannel.partialMutualInfoOne_eq {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBIOSChannel W) (p : ℝ) :
    partialMutualInfoOne W p = partialMutualInfoZero W (1 - p) := by
  obtain ⟨π, hinv, hsym⟩ := hW
  rw [partialMutualInfoOne_def, partialMutualInfoZero_def]
  have hrew : ∀ y : Y,
      (W 1 y).toReal * Real.logb 2 ((W 1 y).toReal / outputProbAt W p y) =
        (W 0 (π y)).toReal * Real.logb 2 ((W 0 (π y)).toReal / outputProbAt W (1 - p) (π y)) := by
    intro y
    have hw1 : (W 1 y).toReal = (W 0 (π y)).toReal := by rw [hsym y]
    have hw0 : (W 0 y).toReal = (W 1 (π y)).toReal := by
      rw [apply_zero_eq_apply_one_symm hinv hsym y]
    have hout : outputProbAt W p y = outputProbAt W (1 - p) (π y) := by
      simp only [outputProbAt_def, hw1, hw0]
      ring
    rw [hw1, hout]
  simp_rw [hrew]
  exact Equiv.sum_comp π (fun y ↦
    (W 0 y).toReal * Real.logb 2 ((W 0 y).toReal / outputProbAt W (1 - p) y))

/-- At `p = 1 / 2`, `partialMutualInfoOne W (1 / 2) = partialMutualInfoZero W (1 / 2)` for every
BIOS channel. -/
theorem IsBIOSChannel.partialMutualInfoOne_half {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBIOSChannel W) :
    partialMutualInfoOne W (1 / 2) = partialMutualInfoZero W (1 / 2) := by
  rw [hW.partialMutualInfoOne_eq]
  norm_num

/-- For a BIOS channel, `channelMutualInfo (PMF.uniformFintype (ZMod 2)) W` equals
`partialMutualInfoZero W (1 / 2)`. -/
theorem IsBIOSChannel.channelMutualInfo_uniform_eq {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBIOSChannel W) :
    channelMutualInfo (PMF.uniformFintype (ZMod 2)) W = partialMutualInfoZero W (1 / 2) := by
  have hunif : PMF.uniformFintype (ZMod 2) =
      bernoulliZMod2 (1 / 2) (by norm_num) (by norm_num) := by
    ext x
    rcases eq_zero_or_eq_one_zmodTwo x with rfl | rfl <;>
      simp only [bernoulliZMod2, PMF.ofFintype_apply, PMF.uniformFintype_apply, ZMod.card,
        Nat.cast_ofNat, one_div, ↓reduceIte, one_ne_zero]
    · rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    · rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
  rw [hunif, ← bernoulliMutualInfo_eq_channelMutualInfo, bernoulliMutualInfo_def,
    hW.partialMutualInfoOne_half]
  ring

/-- **BIOS Channel Capacity Theorem**: for any BIOS discrete channel `W`, the information capacity
`infoCapacity W` equals `partialMutualInfoZero W (1 / 2)`. -/
theorem IsBIOSChannel.infoCapacity_eq_partialMutualInfoZero_half {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBIOSChannel W) :
    infoCapacity W = partialMutualInfoZero W (1 / 2) := by
  refine le_antisymm ?_ ?_
  · rw [infoCapacity_def]
    refine csSup_le ⟨_, ⟨PMF.uniformFintype (ZMod 2), rfl⟩⟩ ?_
    rintro _ ⟨q, rfl⟩
    let p : ℝ := (q 1).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hsum : (q 0).toReal + (q 1).toReal = 1 :=
      (sum_zmodTwo fun x ↦ (q x).toReal).symm.trans (PMF.sum_toReal_eq_one q)
    have hp1 : p ≤ 1 := by
      have h0 : 0 ≤ (q 0).toReal := ENNReal.toReal_nonneg
      dsimp [p]
      linarith
    have hq_eq : q = bernoulliZMod2 p hp0 hp1 := by
      ext x
      rcases eq_zero_or_eq_one_zmodTwo x with rfl | rfl
      · apply (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top 0)
          ((bernoulliZMod2 p hp0 hp1).apply_ne_top 0)).mp
        rw [toReal_bernoulliZMod2_zero]
        dsimp [p]
        linarith
      · apply (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top 1)
          ((bernoulliZMod2 p hp0 hp1).apply_ne_top 1)).mp
        rw [toReal_bernoulliZMod2_one]
    let qFlip : PMF (ZMod 2) := bernoulliZMod2 (1 - p) (sub_nonneg.mpr hp1) (by linarith)
    have hmix : q.mix (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1) qFlip =
        PMF.uniformFintype (ZMod 2) := by
      ext x
      apply (ENNReal.toReal_eq_toReal_iff' ((q.mix _ qFlip).apply_ne_top x)
        ((PMF.uniformFintype (ZMod 2)).apply_ne_top x)).mp
      rw [PMF.mix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (qFlip.apply_ne_top x)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, hq_eq]
      rcases eq_zero_or_eq_one_zmodTwo x with rfl | rfl <;>
        simp [qFlip, PMF.uniformFintype_apply, ZMod.card, ENNReal.toReal_inv] <;> ring
    have hflip_mi : channelMutualInfo qFlip W = channelMutualInfo q W := by
      rw [hq_eq, ← bernoulliMutualInfo_eq_channelMutualInfo,
        ← bernoulliMutualInfo_eq_channelMutualInfo]
      simp only [bernoulliMutualInfo_def, hW.partialMutualInfoOne_eq, sub_sub_cancel]
      ring
    have hconc := add_mul_channelMutualInfo_le_mix (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
      q qFlip W
    rw [hmix, hW.channelMutualInfo_uniform_eq, hflip_mi] at hconc
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hconc
    linarith
  · rw [← hW.channelMutualInfo_uniform_eq]
    exact channelMutualInfo_le_infoCapacity (PMF.uniformFintype (ZMod 2)) W

private lemma kl_term_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hb]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦ ha_pos.ne' (hba h.symm)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [← inv_div a b, Real.log_inv]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one, mul_neg] at hmul
    linarith

/-- Any non-degenerate BIOS channel (`W 0 ≠ W 1`) has strictly positive capacity
`0 < infoCapacity W`. -/
theorem IsBIOSChannel.infoCapacity_pos_of_ne {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBIOSChannel W) (hne : W 0 ≠ W 1) :
    0 < infoCapacity W := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hW.infoCapacity_eq_partialMutualInfoZero_half, partialMutualInfoZero_def]
  have hout_nn : ∀ y : Y, 0 ≤ outputProbAt W (1 / 2) y := fun y ↦
    add_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  have hout_zero : ∀ y : Y, outputProbAt W (1 / 2) y = 0 → (W 0 y).toReal = 0 := by
    intro y hy
    have h1 : 0 ≤ (1 - (1 / 2 : ℝ)) * (W 0 y).toReal :=
      mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    have h2 : 0 ≤ (1 / 2 : ℝ) * (W 1 y).toReal :=
      mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    rw [outputProbAt_def] at hy
    linarith
  have hsum_out : ∑ y : Y, outputProbAt W (1 / 2) y = 1 := by
    simp only [outputProbAt_def, sum_add_distrib, ← mul_sum,
      PMF.sum_toReal_eq_one (W 0), PMF.sum_toReal_eq_one (W 1)]
    norm_num
  have hsum_w0 : ∑ y : Y, (W 0 y).toReal = 1 := PMF.sum_toReal_eq_one (W 0)
  have hex_gt : ∃ y₁ : Y, outputProbAt W (1 / 2) y₁ < (W 0 y₁).toReal := by
    by_contra hall
    push Not at hall
    have heq_all : ∀ y : Y, (W 0 y).toReal = outputProbAt W (1 / 2) y := by
      have hdiff_sum : ∑ y : Y, (outputProbAt W (1 / 2) y - (W 0 y).toReal) = 0 := by
        rw [sum_sub_distrib, hsum_out, hsum_w0, sub_self]
      rw [sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr (hall y)] at hdiff_sum
      intro y
      exact (sub_eq_zero.mp (hdiff_sum y (mem_univ y))).symm
    apply hne
    ext y
    have hy := heq_all y
    rw [outputProbAt_def] at hy
    have hreal : (W 0 y).toReal = (W 1 y).toReal := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' ((W 0).apply_ne_top y) ((W 1).apply_ne_top y)).mp hreal
  obtain ⟨y₁, hy₁_lt⟩ := hex_gt
  have ha1_pos : 0 < (W 0 y₁).toReal := lt_of_le_of_lt (hout_nn y₁) hy₁_lt
  have hb1_pos : 0 < outputProbAt W (1 / 2) y₁ :=
    lt_of_le_of_ne (hout_nn y₁) fun h0 ↦ ha1_pos.ne' (hout_zero y₁ h0.symm)
  have hstrict : (W 0 y₁).toReal - outputProbAt W (1 / 2) y₁ <
      (W 0 y₁).toReal * Real.log ((W 0 y₁).toReal / outputProbAt W (1 / 2) y₁) := by
    have hne_div : outputProbAt W (1 / 2) y₁ / (W 0 y₁).toReal ≠ 1 := fun h ↦
      hy₁_lt.ne ((div_eq_one_iff_eq ha1_pos.ne').mp h)
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hb1_pos ha1_pos) hne_div
    have hinv : Real.log (outputProbAt W (1 / 2) y₁ / (W 0 y₁).toReal) =
        -Real.log ((W 0 y₁).toReal / outputProbAt W (1 / 2) y₁) := by
      rw [← inv_div (W 0 y₁).toReal (outputProbAt W (1 / 2) y₁), Real.log_inv]
    rw [hinv] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog ha1_pos
    rw [mul_sub, mul_div_cancel₀ _ ha1_pos.ne', mul_one, mul_neg] at hmul
    linarith
  have hsum_gt : 0 < ∑ y : Y,
      (W 0 y).toReal * Real.log ((W 0 y).toReal / outputProbAt W (1 / 2) y) := by
    have h0 : ∑ y : Y, ((W 0 y).toReal - outputProbAt W (1 / 2) y) = 0 := by
      rw [sum_sub_distrib, hsum_w0, hsum_out, sub_self]
    rw [← h0]
    exact sum_lt_sum
      (fun y _ ↦ kl_term_nonneg ENNReal.toReal_nonneg (hout_nn y) (hout_zero y))
      ⟨y₁, mem_univ y₁, hstrict⟩
  have hrew : ∑ y : Y,
      (W 0 y).toReal * Real.logb 2 ((W 0 y).toReal / outputProbAt W (1 / 2) y) =
      (∑ y : Y, (W 0 y).toReal * Real.log ((W 0 y).toReal / outputProbAt W (1 / 2) y)) /
        Real.log 2 := by
    rw [sum_div]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [Real.logb]
    ring
  rw [hrew]
  exact div_pos hsum_gt hlog2

end PartialMutualInfo

/-! ### Gallager error-exponent functions and SGMC random coding exponent -/

section ErrorExponents

variable {Y : Type*} [Fintype Y]

/-- Inner Gallager partition sum
`Z(p, γ) = ∑_{y ∈ Y} W(0, y)^{1/(1+γ)} ((1 - p) W(0, y)^{1/(1+γ)} + p W(1, y)^{1/(1+γ)})^γ`. -/
noncomputable def gallagerZ (W : DiscreteChannel (ZMod 2) Y) (p γ : ℝ) : ℝ :=
  ∑ y : Y, (W 0 y).toReal ^ (1 / (1 + γ)) *
    ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) + p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ

/-- Definitional unfolding of `gallagerZ`. -/
lemma gallagerZ_def (W : DiscreteChannel (ZMod 2) Y) (p γ : ℝ) :
    gallagerZ W p γ =
      ∑ y : Y, (W 0 y).toReal ^ (1 / (1 + γ)) *
        ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) + p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ := rfl

/-- Gallager's asymmetric error-exponent function $E_0(p, \gamma) = -\log_2 Z(p, \gamma)$
(Eq. (8)). -/
noncomputable def gallagerE0 (W : DiscreteChannel (ZMod 2) Y) (p γ : ℝ) : ℝ :=
  -Real.logb 2 (gallagerZ W p γ)

/-- Definitional unfolding of `gallagerE0`. -/
lemma gallagerE0_def (W : DiscreteChannel (ZMod 2) Y) (p γ : ℝ) :
    gallagerE0 W p γ = -Real.logb 2 (gallagerZ W p γ) := rfl

/-- Objective inside the SGMC layer error exponent for a fixed `γ ∈ [0, 1]` (Eq. (7)). -/
noncomputable def sgmcExponentAt (W : DiscreteChannel (ZMod 2) Y) {k : ℕ} (w : Fin k → ℕ)
    (ℓ : Fin k) (γ : ℝ) : ℝ :=
  ((staircaseStart w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W (1 / 2) γ +
    ((w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W 1 γ - γ * partialRate w ℓ

/-- Definitional unfolding of `sgmcExponentAt`. -/
lemma sgmcExponentAt_def (W : DiscreteChannel (ZMod 2) Y) {k : ℕ} (w : Fin k → ℕ)
    (ℓ : Fin k) (γ : ℝ) :
    sgmcExponentAt W w ℓ γ =
      ((staircaseStart w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W (1 / 2) γ +
        ((w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W 1 γ - γ * partialRate w ℓ := rfl

/-- SGMC layer error exponent $E(w_\ell, R_\ell) = \sup_{0 \le \gamma \le 1} \text{sgmcExponentAt}$
(Eq. (7)). -/
noncomputable def sgmcExponent (W : DiscreteChannel (ZMod 2) Y) {k : ℕ} (w : Fin k → ℕ)
    (ℓ : Fin k) : ℝ :=
  sSup (sgmcExponentAt W w ℓ '' Set.Icc 0 1)

/-- Definitional unfolding of `sgmcExponent`. -/
lemma sgmcExponent_def (W : DiscreteChannel (ZMod 2) Y) {k : ℕ} (w : Fin k → ℕ)
    (ℓ : Fin k) :
    sgmcExponent W w ℓ = sSup (sgmcExponentAt W w ℓ '' Set.Icc 0 1) := rfl

/-- `gallagerZ W p 0 = 1`. -/
@[simp]
theorem gallagerZ_zero (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    gallagerZ W p 0 = 1 := by
  simp only [gallagerZ, add_zero, div_one, Real.rpow_one, Real.rpow_zero, mul_one]
  exact PMF.sum_toReal_eq_one (W 0)

/-- `gallagerE0 W p 0 = 0`. -/
@[simp]
theorem gallagerE0_zero (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    gallagerE0 W p 0 = 0 := by
  simp [gallagerE0, gallagerZ_zero]

/-- For `0 ≤ γ`, `gallagerZ W 1 γ ≤ 1` (by Young's inequality). -/
theorem gallagerZ_one_le_one (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    gallagerZ W 1 γ ≤ 1 := by
  have h1γ_pos : 0 < 1 + γ := by linarith
  calc
    gallagerZ W 1 γ = ∑ y : Y, (W 0 y).toReal ^ (1 / (1 + γ)) *
        (W 1 y).toReal ^ (γ / (1 + γ)) := by
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [sub_self, zero_mul, zero_add, one_mul]
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div, inv_mul_eq_div]
    _ ≤ ∑ y : Y, ((1 / (1 + γ)) * (W 0 y).toReal + (γ / (1 + γ)) * (W 1 y).toReal) := by
      refine sum_le_sum fun y _ ↦ ?_
      rcases eq_or_lt_of_le hγ0 with rfl | hpos
      · simp
      · have hlt : 1 < 1 + γ := by linarith
        have hconj : (1 + γ).HolderConjugate ((1 + γ) / γ) := by
          rw [Real.holderConjugate_iff]
          refine ⟨hlt, ?_⟩
          field_simp
        have hyoung := Real.young_inequality_of_nonneg
          (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := W 0 y)) (1 / (1 + γ)))
          (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := W 1 y)) (γ / (1 + γ))) hconj
        have h1 : ((W 0 y).toReal ^ (1 / (1 + γ))) ^ (1 + γ) = (W 0 y).toReal := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel h1γ_pos.ne', Real.rpow_one]
        have h2 : ((W 1 y).toReal ^ (γ / (1 + γ))) ^ ((1 + γ) / γ) = (W 1 y).toReal := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg]
          have hexp : γ / (1 + γ) * ((1 + γ) / γ) = 1 := by field_simp
          rw [hexp, Real.rpow_one]
        rw [h1, h2] at hyoung
        have hrew : (W 0 y).toReal / (1 + γ) + (W 1 y).toReal / ((1 + γ) / γ) =
            1 / (1 + γ) * (W 0 y).toReal + γ / (1 + γ) * (W 1 y).toReal := by
          field_simp
        linarith
    _ = (1 / (1 + γ)) * (∑ y : Y, (W 0 y).toReal) +
          (γ / (1 + γ)) * (∑ y : Y, (W 1 y).toReal) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 1 := by
      rw [PMF.sum_toReal_eq_one (W 0), PMF.sum_toReal_eq_one (W 1)]
      field_simp

/-- For `0 ≤ γ ≤ 1`, `gallagerZ W 1 γ ≤ gallagerZ W (1 / 2) γ`. -/
theorem gallagerZ_one_le_half (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    gallagerZ W 1 γ ≤ gallagerZ W (1 / 2) γ := by
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hhalf_sum : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * gallagerZ W 1 γ ≤ gallagerZ W (1 / 2) γ := by
    have hw0_sum : ∑ y : Y, (W 0 y).toReal ^ (1 / (1 + γ)) *
        ((W 0 y).toReal ^ (1 / (1 + γ))) ^ γ = 1 := by
      have : ∀ y : Y, (W 0 y).toReal ^ (1 / (1 + γ)) *
          ((W 0 y).toReal ^ (1 / (1 + γ))) ^ γ = (W 0 y).toReal := fun y ↦ by
        have hexp : 1 / (1 + γ) + 1 / (1 + γ) * γ = 1 := by field_simp
        rw [← Real.rpow_mul ENNReal.toReal_nonneg,
          ← Real.rpow_add' ENNReal.toReal_nonneg (by rw [hexp]; exact one_ne_zero), hexp,
          Real.rpow_one]
      simp_rw [this]
      exact PMF.sum_toReal_eq_one (W 0)
    conv_lhs =>
      arg 1
      arg 2
      rw [← hw0_sum]
    rw [gallagerZ, gallagerZ, mul_sum, mul_sum, ← sum_add_distrib]
    simp only [one_div]
    refine sum_le_sum fun y _ ↦ ?_
    have ha : 0 ≤ (W 0 y).toReal ^ (1 + γ)⁻¹ := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hb : 0 ≤ (W 1 y).toReal ^ (1 + γ)⁻¹ := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hconc := (Real.concaveOn_rpow hγ0 hγ1).2
      (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    calc
      (2⁻¹ : ℝ) * ((W 0 y).toReal ^ (1 + γ)⁻¹ * ((W 0 y).toReal ^ (1 + γ)⁻¹) ^ γ) +
          (2⁻¹ : ℝ) * ((W 0 y).toReal ^ (1 + γ)⁻¹ *
            ((1 - 1) * (W 0 y).toReal ^ (1 + γ)⁻¹ + 1 * (W 1 y).toReal ^ (1 + γ)⁻¹) ^ γ)
        = (W 0 y).toReal ^ (1 + γ)⁻¹ *
            ((1 / 2 : ℝ) * ((W 0 y).toReal ^ (1 + γ)⁻¹) ^ γ +
             (1 / 2 : ℝ) * ((W 1 y).toReal ^ (1 + γ)⁻¹) ^ γ) := by ring
      _ ≤ (W 0 y).toReal ^ (1 + γ)⁻¹ *
            ((1 / 2 : ℝ) * (W 0 y).toReal ^ (1 + γ)⁻¹ +
             (1 / 2 : ℝ) * (W 1 y).toReal ^ (1 + γ)⁻¹) ^ γ :=
          mul_le_mul_of_nonneg_left hconc ha
      _ = (W 0 y).toReal ^ (1 + γ)⁻¹ *
            ((1 - (2⁻¹ : ℝ)) * (W 0 y).toReal ^ (1 + γ)⁻¹ +
             (2⁻¹ : ℝ) * (W 1 y).toReal ^ (1 + γ)⁻¹) ^ γ := by norm_num
  have h1 := gallagerZ_one_le_one W hγ0
  linarith

/-- For `0 ≤ γ ≤ 1`, `gallagerZ W (1 / 2) γ` is strictly positive and at most `1`. -/
theorem gallagerZ_half_pos_and_le_one (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    0 < gallagerZ W (1 / 2) γ ∧ gallagerZ W (1 / 2) γ ≤ 1 := by
  have h1γ_pos : 0 < 1 + γ := by linarith
  constructor
  · have hsum1 : ∑ y : Y, (W 0 y).toReal = 1 := PMF.sum_toReal_eq_one (W 0)
    have hex : ∃ y₀ : Y, 0 < (W 0 y₀).toReal := by
      by_contra hall
      push Not at hall
      have h0 : ∑ y : Y, (W 0 y).toReal = 0 :=
        sum_eq_zero fun y _ ↦ le_antisymm (hall y) ENNReal.toReal_nonneg
      linarith
    obtain ⟨y₀, hy₀⟩ := hex
    refine lt_of_lt_of_le ?_ (single_le_sum (fun y _ ↦ mul_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (add_nonneg
        (mul_nonneg (by norm_num) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg ENNReal.toReal_nonneg _))) _)) (mem_univ y₀))
    refine mul_pos (Real.rpow_pos_of_pos hy₀ _) (Real.rpow_pos_of_pos ?_ _)
    have h1 : 0 < (1 - (1 / 2 : ℝ)) * (W 0 y₀).toReal ^ (1 / (1 + γ)) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hy₀ _)
    have h2 : 0 ≤ (1 / 2 : ℝ) * (W 1 y₀).toReal ^ (1 / (1 + γ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    linarith
  · calc
      gallagerZ W (1 / 2) γ ≤
          ∑ y : Y, ((1 / (1 + γ)) * (W 0 y).toReal +
            (γ / (1 + γ)) * ((1 / 2 : ℝ) * (W 0 y).toReal + (1 / 2 : ℝ) * (W 1 y).toReal)) := by
        refine sum_le_sum fun y _ ↦ ?_
        have ha : 0 ≤ (W 0 y).toReal ^ (1 / (1 + γ)) := Real.rpow_nonneg ENNReal.toReal_nonneg _
        have hb : 0 ≤ (W 1 y).toReal ^ (1 / (1 + γ)) := Real.rpow_nonneg ENNReal.toReal_nonneg _
        let c : ℝ := (1 - (1 / 2 : ℝ)) * (W 0 y).toReal ^ (1 / (1 + γ)) +
          (1 / 2 : ℝ) * (W 1 y).toReal ^ (1 / (1 + γ))
        have hc : 0 ≤ c := add_nonneg (mul_nonneg (by norm_num) ha) (mul_nonneg (by norm_num) hb)
        have hconv : c ^ (1 + γ) ≤
            (1 / 2 : ℝ) * (W 0 y).toReal + (1 / 2 : ℝ) * (W 1 y).toReal := by
          have hcv := (convexOn_rpow (by linarith : (1 : ℝ) ≤ 1 + γ)).2
            (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          dsimp only at hcv
          have ha1 : ((W 0 y).toReal ^ (1 / (1 + γ))) ^ (1 + γ) = (W 0 y).toReal := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg,
              one_div_mul_cancel h1γ_pos.ne', Real.rpow_one]
          have hb1 : ((W 1 y).toReal ^ (1 / (1 + γ))) ^ (1 + γ) = (W 1 y).toReal := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg,
              one_div_mul_cancel h1γ_pos.ne', Real.rpow_one]
          have hceq : (1 / 2 : ℝ) • (W 0 y).toReal ^ (1 / (1 + γ)) +
              (1 / 2 : ℝ) • (W 1 y).toReal ^ (1 / (1 + γ)) = c := by
            simp only [c, smul_eq_mul]
            ring
          rw [hceq, smul_eq_mul, smul_eq_mul, ha1, hb1] at hcv
          exact hcv
        rcases eq_or_lt_of_le hγ0 with rfl | hpos
        · simp
        · have hlt : 1 < 1 + γ := by linarith
          have hconj : (1 + γ).HolderConjugate ((1 + γ) / γ) := by
            rw [Real.holderConjugate_iff]
            refine ⟨hlt, ?_⟩
            field_simp
          have hyoung := Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hc γ) hconj
          have ha1 : ((W 0 y).toReal ^ (1 / (1 + γ))) ^ (1 + γ) = (W 0 y).toReal := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg,
              one_div_mul_cancel h1γ_pos.ne', Real.rpow_one]
          have hc1 : (c ^ γ) ^ ((1 + γ) / γ) = c ^ (1 + γ) := by
            rw [← Real.rpow_mul hc]
            have hexp : γ * ((1 + γ) / γ) = 1 + γ := by field_simp
            rw [hexp]
          rw [ha1, hc1, div_eq_mul_inv, div_div_eq_mul_div, mul_comm (c ^ (1 + γ)) γ] at hyoung
          have hyoung' : (W 0 y).toReal ^ (1 / (1 + γ)) * c ^ γ ≤
              (1 / (1 + γ)) * (W 0 y).toReal + (γ / (1 + γ)) * c ^ (1 + γ) := by
            simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hyoung
          exact hyoung'.trans (add_le_add_right
            (mul_le_mul_of_nonneg_left hconv (div_nonneg hγ0 h1γ_pos.le)) _)
      _ = 1 := by
        simp only [sum_add_distrib, ← mul_sum]
        rw [PMF.sum_toReal_eq_one (W 0), PMF.sum_toReal_eq_one (W 1)]
        field_simp
        ring

/-- For `0 ≤ γ ≤ 1` and `0 < gallagerZ W 1 γ`, `gallagerE0 W (1 / 2) γ ≤ gallagerE0 W 1 γ`. -/
theorem gallagerE0_half_le_one (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hpos : 0 < gallagerZ W 1 γ) :
    gallagerE0 W (1 / 2) γ ≤ gallagerE0 W 1 γ := by
  rw [gallagerE0, gallagerE0, neg_le_neg_iff]
  exact Real.logb_le_logb_of_le (by norm_num) hpos (gallagerZ_one_le_half W hγ0 hγ1)

/-- For `0 ≤ γ ≤ 1`, `0 ≤ gallagerE0 W (1 / 2) γ`. -/
theorem gallagerE0_half_nonneg (W : DiscreteChannel (ZMod 2) Y) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    0 ≤ gallagerE0 W (1 / 2) γ := by
  obtain ⟨hpos, hle1⟩ := gallagerZ_half_pos_and_le_one W hγ0 hγ1
  rw [gallagerE0, Left.nonneg_neg_iff]
  exact Real.logb_nonpos (by norm_num) hpos.le hle1

private lemma hasDerivAt_mul_continuousAt_zero {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) :
    HasDerivAt (fun γ : ℝ ↦ γ * φ γ) (φ 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ φ t) (𝓝[≠] 0) (𝓝 (φ 0)) :=
    hφ.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp [smul_eq_mul, ht]

/-- Derivative of `gallagerE0 W (1 / 2)` at `γ = 0` equals `partialMutualInfoZero W (1 / 2)`. -/
theorem hasDerivAt_gallagerE0_half_zero (W : DiscreteChannel (ZMod 2) Y) :
    HasDerivAt (gallagerE0 W (1 / 2)) (partialMutualInfoZero W (1 / 2)) 0 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hterm : ∀ y : Y, HasDerivAt
      (fun γ : ℝ ↦ (W 0 y).toReal ^ (1 / (1 + γ)) *
        ((1 - (1 / 2 : ℝ)) * (W 0 y).toReal ^ (1 / (1 + γ)) +
          (1 / 2 : ℝ) * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ)
      (-(W 0 y).toReal * Real.log ((W 0 y).toReal / outputProbAt W (1 / 2) y)) 0 := by
    intro y
    let a : ℝ := (W 0 y).toReal
    let b : ℝ := (W 1 y).toReal
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W 0 y)) with ha0 | ha_pos
    · have ha0' : a = 0 := ha0.symm
      have hev : (fun γ : ℝ ↦ a ^ (1 / (1 + γ)) *
          ((1 - (1 / 2 : ℝ)) * a ^ (1 / (1 + γ)) +
            (1 / 2 : ℝ) * b ^ (1 / (1 + γ))) ^ γ) =ᶠ[𝓝 0] fun _ ↦ 0 := by
        filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with γ hγ
        have hpos_exp : 1 / (1 + γ) ≠ 0 := one_div_ne_zero (by linarith)
        rw [ha0', Real.zero_rpow hpos_exp, zero_mul]
      have h0 : HasDerivAt (fun γ : ℝ ↦ a ^ (1 / (1 + γ)) *
          ((1 - (1 / 2 : ℝ)) * a ^ (1 / (1 + γ)) +
            (1 / 2 : ℝ) * b ^ (1 / (1 + γ))) ^ γ) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
      convert h0 using 1
      simp [a, ha0']
    · have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
      have hinv1 : HasDerivAt (fun γ : ℝ ↦ 1 / (1 + γ)) (-1) 0 := by
        have h1 : HasDerivAt (fun γ : ℝ ↦ 1 + γ) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
        have h2 := h1.inv (by norm_num : (1 + (0 : ℝ)) ≠ 0)
        have h3 : (fun γ : ℝ ↦ 1 / (1 + γ)) = fun γ : ℝ ↦ (1 + γ)⁻¹ := by
          ext γ; exact one_div (1 + γ)
        rw [h3]
        convert h2 using 1
        norm_num
      have hpow_a : HasDerivAt (fun γ : ℝ ↦ a ^ (1 / (1 + γ))) (-a * Real.log a) 0 := by
        have hexp : HasDerivAt (fun γ : ℝ ↦ Real.exp ((1 / (1 + γ)) * Real.log a))
            (Real.exp ((1 / (1 + (0 : ℝ))) * Real.log a) * (-1 * Real.log a)) 0 :=
          (hinv1.mul_const (Real.log a)).exp
        have heq : (fun γ : ℝ ↦ a ^ (1 / (1 + γ))) =
            fun γ : ℝ ↦ Real.exp ((1 / (1 + γ)) * Real.log a) := by
          ext γ; rw [Real.rpow_def_of_pos ha_pos, mul_comm]
        rw [heq]
        convert hexp using 1
        have h10 : 1 / (1 + (0 : ℝ)) = 1 := by norm_num
        rw [h10, one_mul, Real.exp_log ha_pos]
        ring
      have hcont_b : ContinuousAt (fun γ : ℝ ↦ b ^ (1 / (1 + γ))) 0 := by
        have hexp_cont : ContinuousAt (fun γ : ℝ ↦ 1 / (1 + γ)) 0 :=
          continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
        refine ContinuousAt.rpow continuousAt_const hexp_cont (Or.inr ?_)
        norm_num
      let base : ℝ → ℝ := fun γ ↦
        (1 - (1 / 2 : ℝ)) * a ^ (1 / (1 + γ)) + (1 / 2 : ℝ) * b ^ (1 / (1 + γ))
      have hbase_cont : ContinuousAt base 0 :=
        (continuousAt_const.mul hpow_a.continuousAt).add (continuousAt_const.mul hcont_b)
      have hbase0 : base 0 = outputProbAt W (1 / 2) y := by
        simp [base, a, b, outputProbAt_def]
      have hbase0_pos : 0 < base 0 := by
        rw [hbase0, outputProbAt_def]
        have : 0 < (1 - (1 / 2 : ℝ)) * (W 0 y).toReal := mul_pos (by norm_num) ha_pos
        have : 0 ≤ (1 / 2 : ℝ) * (W 1 y).toReal := mul_nonneg (by norm_num) hb0
        linarith
      have hlog_cont : ContinuousAt (fun γ : ℝ ↦ Real.log (base γ)) 0 :=
        hbase_cont.log hbase0_pos.ne'
      have hexp_deriv : HasDerivAt (fun γ : ℝ ↦ Real.exp (γ * Real.log (base γ)))
          (Real.log (base 0)) 0 := by
        simpa using (hasDerivAt_mul_continuousAt_zero hlog_cont).exp
      have hbase_pow : HasDerivAt (fun γ : ℝ ↦ base γ ^ γ) (Real.log (base 0)) 0 := by
        refine hexp_deriv.congr_of_eventuallyEq ?_
        filter_upwards [hbase_cont.eventually (eventually_gt_nhds hbase0_pos)] with γ hγ
        rw [Real.rpow_def_of_pos hγ, mul_comm]
      have hprod := hpow_a.mul hbase_pow
      simp only [add_zero, div_one, Real.rpow_one, Real.rpow_zero, mul_one, hbase0] at hprod
      convert hprod using 1
      rw [Real.log_div ha_pos.ne' (hbase0 ▸ hbase0_pos).ne']
      dsimp [a]
      ring
  have hZ : HasDerivAt (gallagerZ W (1 / 2))
      (-(Real.log 2 * partialMutualInfoZero W (1 / 2))) 0 := by
    have hsum := HasDerivAt.fun_sum fun y (_ : y ∈ univ) ↦ hterm y
    unfold gallagerZ
    convert hsum using 1
    rw [partialMutualInfoZero_def, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [Real.logb]
    field_simp
  have hlogZ : HasDerivAt (fun γ : ℝ ↦ -(Real.log (gallagerZ W (1 / 2) γ) / Real.log 2))
      (partialMutualInfoZero W (1 / 2)) 0 := by
    have h1 := ((hZ.log (by simp [gallagerZ_zero])).div_const (Real.log 2)).neg
    simp only [gallagerZ_zero, div_one] at h1
    convert h1 using 1
    field_simp
  exact hlogZ

/-- **Uniform positive SGMC error exponent below capacity**: for any non-degenerate BIOS
channel `W` with `0 < gallagerZ W 1 1` and any rate cap `R_bound < infoCapacity W`, there exists
`E_star > 0` such that `E_star ≤ sgmcExponent W w ℓ` for every staircase profile `w` and layer
`ℓ` satisfying `partialRate w ℓ ≤ R_bound`. -/
theorem exists_pos_sgmcExponent_of_lt_capacity {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBIOSChannel W) (hZ1 : 0 < gallagerZ W 1 1) {R_bound : ℝ}
    (hR : R_bound < infoCapacity W) :
    ∃ E_star > 0, ∀ {n k : ℕ} {w : Fin k → ℕ}, IsStaircaseProfile n k w →
      ∀ ℓ : Fin k, partialRate w ℓ ≤ R_bound → E_star ≤ sgmcExponent W w ℓ := by
  let g : ℝ → ℝ := fun γ ↦ gallagerE0 W (1 / 2) γ - γ * R_bound
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : HasDerivAt g (infoCapacity W - R_bound) 0 := by
    rw [hW.infoCapacity_eq_partialMutualInfoZero_half]
    simpa [g] using
      (hasDerivAt_gallagerE0_half_zero W).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const R_bound)
  have hpos_deriv : 0 < infoCapacity W - R_bound := sub_pos.mpr hR
  have hlim : Tendsto (fun γ : ℝ ↦ (g γ - g 0) / γ) (𝓝[≠] 0)
      (𝓝 (infoCapacity W - R_bound)) := by
    simpa [zero_add, smul_eq_mul, inv_mul_eq_div] using hderiv.tendsto_slope_zero
  have hev_pos : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < g γ := by
    have hsub := hlim.mono_left
      (nhdsWithin_mono 0 fun (_ : ℝ) (hx : _ ∈ Set.Ioi 0) ↦ ne_of_gt hx)
    filter_upwards [hsub.eventually (eventually_gt_nhds hpos_deriv), self_mem_nhdsWithin] with
      γ h1 h2
    rw [hg0, sub_zero, div_pos_iff_of_pos_right h2] at h1
    exact h1
  obtain ⟨γ₀, hE_pos, hγ₀_pos, hγ₀_le1⟩ :=
    (hev_pos.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hex_y₀ : ∃ y₀ : Y, 0 < (W 0 y₀).toReal * (W 1 y₀).toReal := by
    by_contra hall
    push Not at hall
    have hzero1 : gallagerZ W 1 1 = 0 := by
      apply sum_eq_zero
      intro y _
      have hle0 := hall y
      have hnonneg : 0 ≤ (W 0 y).toReal * (W 1 y).toReal :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hmul0 : (W 0 y).toReal * (W 1 y).toReal = 0 := le_antisymm hle0 hnonneg
      rcases mul_eq_zero.mp hmul0 with h0 | h1
      · simp [h0]
      · simp [h1]
    linarith
  obtain ⟨y₀, hy₀⟩ := hex_y₀
  have ha0_y₀ : 0 < (W 0 y₀).toReal := pos_of_mul_pos_left hy₀ ENNReal.toReal_nonneg
  have hb0_y₀ : 0 < (W 1 y₀).toReal := pos_of_mul_pos_right hy₀ ENNReal.toReal_nonneg
  have hZ1_lb : ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 →
      (W 0 y₀).toReal * (W 1 y₀).toReal ≤ gallagerZ W 1 γ := by
    intro γ hγ0 hγ1
    have h1γ_pos : 0 < 1 + γ := by linarith
    have ha_le1 : (W 0 y₀).toReal ≤ 1 :=
      (single_le_sum (fun y' _ ↦ ENNReal.toReal_nonneg (a := W 0 y')) (mem_univ y₀)).trans_eq
        (PMF.sum_toReal_eq_one (W 0))
    have hb_le1 : (W 1 y₀).toReal ≤ 1 :=
      (single_le_sum (fun y' _ ↦ ENNReal.toReal_nonneg (a := W 1 y')) (mem_univ y₀)).trans_eq
        (PMF.sum_toReal_eq_one (W 1))
    have ha_pow : (W 0 y₀).toReal ≤ (W 0 y₀).toReal ^ (1 / (1 + γ)) := by
      have hle1 : (1 : ℝ) / (1 + γ) ≤ 1 := by
        rw [div_le_one h1γ_pos]
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_ge ha0_y₀ ha_le1 hle1
    have hb_pow : (W 1 y₀).toReal ≤ ((W 1 y₀).toReal ^ (1 / (1 + γ))) ^ γ := by
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_eq_div]
      have hle1 : γ / (1 + γ) ≤ 1 := by
        rw [div_le_one h1γ_pos]
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_ge hb0_y₀ hb_le1 hle1
    refine le_trans ?_ (single_le_sum (fun y _ ↦ mul_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (by
        simp only [sub_self, one_div, zero_mul, one_mul, zero_add]
        exact Real.rpow_nonneg ENNReal.toReal_nonneg _) _)) (mem_univ y₀))
    simp only [sub_self, zero_mul, zero_add, one_mul]
    exact mul_le_mul ha_pow hb_pow hb0_y₀.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hZ1_γ₀ : 0 < gallagerZ W 1 γ₀ := lt_of_lt_of_le hy₀ (hZ1_lb hγ₀_pos.le hγ₀_le1)
  refine ⟨g γ₀, hE_pos, ?_⟩
  intro n k w hw ℓ hRℓ
  have hE0_le : gallagerE0 W (1 / 2) γ₀ ≤ gallagerE0 W 1 γ₀ :=
    gallagerE0_half_le_one W hγ₀_pos.le hγ₀_le1 hZ1_γ₀
  let B : ℝ := -Real.logb 2 ((W 0 y₀).toReal * (W 1 y₀).toReal)
  have h_bdd : BddAbove (sgmcExponentAt W w ℓ '' Set.Icc 0 1) := by
    refine ⟨2 * B + 2, ?_⟩
    rintro _ ⟨γ, ⟨hγ0, hγ1⟩, rfl⟩
    have hn_pos : (0 : ℝ) < staircaseEnd w ℓ := Nat.cast_pos.mpr (staircaseEnd_pos hw ℓ)
    have hstart_le : (staircaseStart w ℓ : ℝ) ≤ staircaseEnd w ℓ := by
      exact_mod_cast
        (by rw [staircaseEnd_eq_start_add]; omega : staircaseStart w ℓ ≤ staircaseEnd w ℓ)
    have hw_le : (w ℓ : ℝ) ≤ staircaseEnd w ℓ := by
      exact_mod_cast (by rw [staircaseEnd_eq_start_add]; omega : w ℓ ≤ staircaseEnd w ℓ)
    have hZ1_γ : 0 < gallagerZ W 1 γ := lt_of_lt_of_le hy₀ (hZ1_lb hγ0 hγ1)
    have hE1_nonneg : 0 ≤ gallagerE0 W 1 γ := by
      rw [gallagerE0, Left.nonneg_neg_iff]
      exact Real.logb_nonpos (by norm_num) hZ1_γ.le (gallagerZ_one_le_one W hγ0)
    have hE0_le' : gallagerE0 W (1 / 2) γ ≤ gallagerE0 W 1 γ :=
      gallagerE0_half_le_one W hγ0 hγ1 hZ1_γ
    have hE0_nonneg : 0 ≤ gallagerE0 W (1 / 2) γ := gallagerE0_half_nonneg W hγ0 hγ1
    have hE1_le : gallagerE0 W 1 γ ≤ B := by
      rw [gallagerE0, neg_le_neg_iff]
      exact Real.logb_le_logb_of_le (by norm_num) hy₀ (hZ1_lb hγ0 hγ1)
    have hc1 : (staircaseStart w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr hstart_le
    have hc2 : (w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr hw_le
    have hR_nonneg : 0 ≤ γ * partialRate w ℓ :=
      mul_nonneg hγ0 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have h1 : (staircaseStart w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ) * gallagerE0 W (1 / 2) γ ≤
        gallagerE0 W (1 / 2) γ := by
      simpa using mul_le_mul_of_nonneg_right hc1 hE0_nonneg
    have h2 : (w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ) * gallagerE0 W 1 γ ≤ gallagerE0 W 1 γ := by
      simpa using mul_le_mul_of_nonneg_right hc2 hE1_nonneg
    rw [sgmcExponentAt]
    linarith [h1, h2, hR_nonneg]
  have hle_sup : sgmcExponentAt W w ℓ γ₀ ≤ sgmcExponent W w ℓ :=
    le_csSup h_bdd ⟨γ₀, ⟨hγ₀_pos.le, hγ₀_le1⟩, rfl⟩
  refine le_trans ?_ hle_sup
  rw [sgmcExponentAt]
  have hn_pos : (0 : ℝ) < staircaseEnd w ℓ := Nat.cast_pos.mpr (staircaseEnd_pos hw ℓ)
  have hw_nonneg : (0 : ℝ) ≤ (w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hsum_coeff : (staircaseStart w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ) +
      (w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, ← staircaseEnd_eq_start_add, div_self hn_pos.ne']
  have h1 : gallagerE0 W (1 / 2) γ₀ ≤
      ((staircaseStart w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W (1 / 2) γ₀ +
        ((w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W 1 γ₀ := by
    have hstep := mul_le_mul_of_nonneg_left hE0_le hw_nonneg
    have hid : gallagerE0 W (1 / 2) γ₀ =
        ((staircaseStart w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W (1 / 2) γ₀ +
          ((w ℓ : ℝ) / (staircaseEnd w ℓ : ℝ)) * gallagerE0 W (1 / 2) γ₀ := by
      rw [← add_mul, hsum_coeff, one_mul]
    linarith
  have h2 : γ₀ * partialRate w ℓ ≤ γ₀ * R_bound :=
    mul_le_mul_of_nonneg_left hRℓ hγ₀_pos.le
  dsimp [g]
  linarith

end ErrorExponents

/-! ### Codeword symmetry of ML error probability over BIOS channels -/

section BIOSErrorSymmetry

/-- Canonical bijection between `Fin (2 ^ k)` and binary message vectors `Fin k → ZMod 2`. -/
noncomputable def msgEquivFin (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

/-- Coordinate-wise BIOS output reflection `y ↦ (i ↦ if c i = 1 then π (y i) else y i)`. -/
def biosReflectWord {Y : Type*} {n : ℕ} (π : Equiv.Perm Y) (c : Fin n → ZMod 2) :
    (Fin n → Y) ≃ (Fin n → Y) where
  toFun y i := if c i = 1 then π (y i) else y i
  invFun y i := if c i = 1 then π.symm (y i) else y i
  left_inv y := by
    ext i
    dsimp only
    split_ifs <;> simp
  right_inv y := by
    ext i
    dsimp only
    split_ifs <;> simp

/-- Reflection along codeword `c` preserves memoryless BIOS channel likelihoods up to adding `c`. -/
theorem dmcExtend_biosReflectWord {Y : Type*} {n : ℕ} {W : DiscreteChannel (ZMod 2) Y}
    {π : Equiv.Perm Y} (hinv : ∀ y : Y, π (π y) = y) (hsym : ∀ y : Y, W 1 y = W 0 (π y))
    (c x : Fin n → ZMod 2) (y : Fin n → Y) :
    dmcExtend n W (x + c) (biosReflectWord π c y) = dmcExtend n W x y := by
  simp only [dmcExtend_apply]
  refine Finset.prod_congr (rfl : (univ : Finset (Fin n)) = univ) fun i _ ↦ ?_
  simp only [Pi.add_apply, biosReflectWord, Equiv.coe_fn_mk]
  rcases eq_zero_or_eq_one_zmodTwo (x i) with hxi | hxi <;>
    rcases eq_zero_or_eq_one_zmodTwo (c i) with hci | hci
  · simp [hxi, hci]
  · simp only [hxi, hci, zero_add, ↓reduceIte]
    exact (apply_zero_eq_apply_one_symm hinv hsym (y i)).symm
  · simp [hxi, hci]
  · simp only [hxi, hci, ↓reduceIte]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]
    exact (hsym (y i)).symm

/-- For any binary generator matrix `G` and any BIOS channel `W`, every message `m` has the same
pessimistic ML error probability as the all-zero message `0` (Eq. (19)). -/
theorem IsBIOSChannel.mlErrProb_vecMul_eq_zero {Y : Type*} [Fintype Y] {n k : ℕ}
    {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBIOSChannel W) (G : Matrix (Fin k) (Fin n) (ZMod 2)) (idx : Fin (2 ^ k)) :
    mlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G) idx =
      mlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G)
        ((msgEquivFin k).symm 0) := by
  classical
  obtain ⟨π, hinv, hsym⟩ := hW
  let m : Fin k → ZMod 2 := msgEquivFin k idx
  let refl := biosReflectWord π (m ᵥ* G)
  rw [mlErrProb_def, mlErrProb_def]
  refine (Equiv.sum_comp refl (fun y ↦
    @ite ℝ (∃ k' : Fin (2 ^ k), k' ≠ idx ∧
      dmcExtend n W (msgEquivFin k idx ᵥ* G) y ≤
        dmcExtend n W (msgEquivFin k k' ᵥ* G) y)
      (Classical.propDecidable _)
      (dmcExtend n W (msgEquivFin k idx ᵥ* G) y).toReal 0)).symm.trans ?_
  refine sum_congr rfl fun y _ ↦ ?_
  have hzero : dmcExtend n W (msgEquivFin k idx ᵥ* G) (refl y) =
      dmcExtend n W (msgEquivFin k ((msgEquivFin k).symm 0) ᵥ* G) y := by
    have hmm : m + m = 0 := by
      ext j
      rcases eq_zero_or_eq_one_zmodTwo (m j) with h | h
      · simp [h]
      · simp only [Pi.add_apply, Pi.zero_apply, h]
        decide
    have h0m : (0 : Fin k → ZMod 2) ᵥ* G + m ᵥ* G = m ᵥ* G := by simp
    have hstep := dmcExtend_biosReflectWord hinv hsym (m ᵥ* G) ((0 : Fin k → ZMod 2) ᵥ* G) y
    rw [h0m] at hstep
    rw [Equiv.apply_symm_apply]
    exact hstep
  rw [hzero]
  congr 1
  apply propext
  constructor
  · rintro ⟨u', hu', hle⟩
    let k' := msgEquivFin k u'
    have hk' : k' ≠ m := fun h ↦ hu' ((msgEquivFin k).injective (by simp [k', m, h]))
    refine ⟨(msgEquivFin k).symm (k' + m), fun h ↦ hk' (by
      have h1 := congr_arg (msgEquivFin k) h
      simp only [Equiv.apply_symm_apply] at h1
      ext j
      have hj := congr_fun h1 j
      simp only [Pi.add_apply, Pi.zero_apply] at hj
      rcases eq_zero_or_eq_one_zmodTwo (k' j) with hk | hk <;>
        rcases eq_zero_or_eq_one_zmodTwo (m j) with hm | hm <;> simp_all), ?_⟩
    simp only [Equiv.apply_symm_apply]
    have hkm : (k' + m) ᵥ* G + m ᵥ* G = k' ᵥ* G := by
      rw [← Matrix.add_vecMul, add_assoc]
      have hmm : m + m = 0 := by
        ext j
        rcases eq_zero_or_eq_one_zmodTwo (m j) with h | h
        · simp [h]
        · simp only [Pi.add_apply, Pi.zero_apply, h]
          decide
      rw [hmm, add_zero]
    have hstep := dmcExtend_biosReflectWord hinv hsym (m ᵥ* G) ((k' + m) ᵥ* G) y
    rw [hkm] at hstep
    rw [← hstep]
    simpa [k'] using hle
  · rintro ⟨u', hu', hle⟩
    let k' := msgEquivFin k u'
    have hk' : k' ≠ 0 := fun h ↦ hu' ((msgEquivFin k).injective (by simp [k', h]))
    refine ⟨(msgEquivFin k).symm (k' + m), fun h ↦ hk' (by
      have h1 := congr_arg (msgEquivFin k) h
      simp only [Equiv.apply_symm_apply] at h1
      change k' + m = m at h1
      simpa using h1), ?_⟩
    simp only [Equiv.apply_symm_apply]
    rw [Matrix.add_vecMul G k' m, dmcExtend_biosReflectWord hinv hsym (m ᵥ* G) (k' ᵥ* G) y]
    simpa [k'] using hle

/-- Average ML frame error probability over `Fin (2 ^ k)` equals `mlErrProb` at the all-zero
message for any linear code over a BIOS channel (Eq. (19)). -/
theorem IsBIOSChannel.avgMlErrProb_vecMul_eq_mlErrProb_zero {Y : Type*} [Fintype Y] {n k : ℕ}
    {W : DiscreteChannel (ZMod 2) Y} (hW : IsBIOSChannel W)
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    avgMlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G) =
      mlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G) ((msgEquivFin k).symm 0) := by
  rw [avgMlErrProb_def]
  simp_rw [hW.mlErrProb_vecMul_eq_zero G]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  field_simp [hpos.ne']

/-- Ensemble-average ML frame error probability over the random SGMC ensemble
`StaircaseEnsemble n k w`. -/
noncomputable def ensembleAvgMlErrProb {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (w : Fin k → ℕ) : ℝ :=
  (∑ G : StaircaseEnsemble n k w,
    avgMlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1)) /
      (Fintype.card (StaircaseEnsemble n k w) : ℝ)

/-- Definitional unfolding of `ensembleAvgMlErrProb`. -/
lemma ensembleAvgMlErrProb_def {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y)
    (n : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    ensembleAvgMlErrProb W n w =
      (∑ G : StaircaseEnsemble n k w,
        avgMlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1)) /
          (Fintype.card (StaircaseEnsemble n k w) : ℝ) := rfl

/-- Over a BIOS channel, `ensembleAvgMlErrProb W n w` reduces to the ensemble average of the
all-zero codeword ML error probability (Eqs. (10) & (19)). -/
theorem IsBIOSChannel.ensembleAvgMlErrProb_eq_mlErrProb_zero {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} (hW : IsBIOSChannel W) (n : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    ensembleAvgMlErrProb W n w =
      (∑ G : StaircaseEnsemble n k w,
        mlErrProb (dmcExtend n W) (fun u ↦ msgEquivFin k u ᵥ* G.1)
          ((msgEquivFin k).symm 0)) /
            (Fintype.card (StaircaseEnsemble n k w) : ℝ) := by
  rw [ensembleAvgMlErrProb_def]
  simp_rw [hW.avgMlErrProb_vecMul_eq_mlErrProb_zero]

end BIOSErrorSymmetry

end Papers.arxiv_2402_16245
