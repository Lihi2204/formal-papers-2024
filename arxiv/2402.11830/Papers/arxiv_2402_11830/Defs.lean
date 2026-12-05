module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Baron, Hrushikesh Pramod Patil,
   Huiyang Zhou, "Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single
   Correct Output", arXiv:2402.11830 (v1), https://arxiv.org/abs/2402.11830, DOI:
   https://doi.org/10.1109/QCE60285.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Likelihood Quantum Error Mitigation: Core Definitions

Core definitions and foundational properties for Baron, Patil, and Zhou,
*Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single Correct Output*
(`arXiv:2402.11830v1`), Sections II and III.

All probabilistic channels are formulated on the canonical `InformationTheory.DiscreteChannel`,
`InformationTheory.binarySymmetricChannel`, `InformationTheory.binaryAsymmetricChannel`,
`InformationTheory.dmcExtend`, `PMF.pi`, and `PMF.uniformFintype` carriers.

## Main declarations

- `modeCount`, `IsModeEstimator`: empirical shot count and mode estimator (Section II.C).
- `iidShotsChannel`, `mlLikelihood`, `IsMLEstimator`: $S$-shot i.i.d. measurement channel,
  maximum likelihood objective $f_{\mathrm{ML}}(x)$, and ML optimality (Section II.C).
- `mapPosterior`, `IsMAPEstimator`, `mapPosterior_eq_joint_div_output`,
  `isMAPEstimator_uniformFintype_iff`: Bayes' rule posterior $f_{\mathrm{MAP}}(x)$,
  MAP optimality, and equivalence with ML under a uniform prior (Section II.C).
- `symQubitChannel`, `asymQubitChannel`: $n$-qubit symmetric and asymmetric product channels
  (Sections III.A, III.C).
- `zeroCount`, `oneCount`, `qmvBit`, `qmv`: qubit-wise bit counts and qubit-wise majority vote
  (Section III.A).
- `singleQubitLikelihood`, `asymLogLikelihoodRatio`, `asymWeightedVote`: per-qubit likelihood
  and asymmetric weighted-vote estimator (Section III.C).
-/

public section

namespace Papers.arxiv_2402_11830

open scoped ENNReal BigOperators
open InformationTheory

/-! ### Section II.C: Mode, Maximum Likelihood, and Maximum a Posteriori Estimators -/

/-- Empirical frequency `f_M(x)` of bitstring `x` among `S` noisy shots `Y` (Section II.C). -/
def modeCount {n S : ℕ} (Y : Fin S → Fin n → Bool) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun s : Fin S ↦ Y s = x).card

/-- Unfolding lemma for `modeCount`. -/
lemma modeCount_def {n S : ℕ} (Y : Fin S → Fin n → Bool) (x : Fin n → Bool) :
    modeCount Y x = (Finset.univ.filter fun s : Fin S ↦ Y s = x).card := by
  rfl

/-- Indicator-sum representation `f_M(x) = ∑ s, 1_{y_s = x}` (Section II.C). -/
theorem modeCount_eq_sum_indicator {n S : ℕ} (Y : Fin S → Fin n → Bool) (x : Fin n → Bool) :
    modeCount Y x = ∑ s : Fin S, if Y s = x then 1 else 0 := by
  rw [modeCount_def, Finset.card_filter]

/-- `xHat` is a mode estimator if it maximizes `modeCount Y` over `{0, 1}^n` (eq. `xhat_mode`). -/
def IsModeEstimator {n S : ℕ} (Y : Fin S → Fin n → Bool) (xHat : Fin n → Bool) : Prop :=
  ∀ x : Fin n → Bool, modeCount Y x ≤ modeCount Y xHat

/-- Characterization of `IsModeEstimator`. -/
@[simp]
lemma isModeEstimator_iff {n S : ℕ} (Y : Fin S → Fin n → Bool) (xHat : Fin n → Bool) :
    IsModeEstimator Y xHat ↔ ∀ x : Fin n → Bool, modeCount Y x ≤ modeCount Y xHat := by
  rfl

/-- The `S`-shot i.i.d. measurement channel sending input `x` to the product distribution
`PMF.pi (fun _ : Fin S ↦ W x)` on `Fin S → Y` (Section II.A). -/
noncomputable def iidShotsChannel {X Y : Type*} (S : ℕ) (W : DiscreteChannel X Y) :
    DiscreteChannel X (Fin S → Y) :=
  fun x ↦ PMF.pi fun _ : Fin S ↦ W x

/-- Unfolding lemma for `iidShotsChannel`. -/
lemma iidShotsChannel_def {X Y : Type*} (S : ℕ) (W : DiscreteChannel X Y) :
    iidShotsChannel S W = fun x ↦ PMF.pi fun _ : Fin S ↦ W x := by
  rfl

/-- Pointwise evaluation of `iidShotsChannel` as a product over shots. -/
@[simp]
theorem iidShotsChannel_apply {X Y : Type*} (S : ℕ) (W : DiscreteChannel X Y)
    (x : X) (ys : Fin S → Y) :
    iidShotsChannel S W x ys = ∏ s : Fin S, W x (ys s) := by
  simp [iidShotsChannel_def, PMF.pi_apply]

/-- Real-valued pointwise probability of `S` i.i.d. shots under `W`. -/
theorem toReal_iidShotsChannel_apply {X Y : Type*} (S : ℕ) (W : DiscreteChannel X Y)
    (x : X) (ys : Fin S → Y) :
    (iidShotsChannel S W x ys).toReal = ∏ s : Fin S, (W x (ys s)).toReal := by
  rw [iidShotsChannel_apply, ENNReal.toReal_prod]

/-- The maximum likelihood objective `f_{ML}(x) = Pr(Y | x) = ∏_{s=1}^S Pr(y_s | x)`
(Section II.C, eq. `eq:ML`). -/
noncomputable def mlLikelihood {X Y : Type*} {S : ℕ} (W : DiscreteChannel X Y)
    (ys : Fin S → Y) (x : X) : ℝ :=
  (iidShotsChannel S W x ys).toReal

/-- Unfolding lemma for `mlLikelihood`. -/
lemma mlLikelihood_def {X Y : Type*} {S : ℕ} (W : DiscreteChannel X Y)
    (ys : Fin S → Y) (x : X) :
    mlLikelihood W ys x = (iidShotsChannel S W x ys).toReal := by
  rfl

/-- Product expansion `f_{ML}(x) = ∏ s, Pr(y_s | x)` (eq. `eq:ML`). -/
theorem mlLikelihood_eq_prod {X Y : Type*} {S : ℕ} (W : DiscreteChannel X Y)
    (ys : Fin S → Y) (x : X) :
    mlLikelihood W ys x = ∏ s : Fin S, (W x (ys s)).toReal :=
  toReal_iidShotsChannel_apply S W x ys

/-- The likelihood `mlLikelihood W ys x` is nonnegative. -/
theorem mlLikelihood_nonneg {X Y : Type*} {S : ℕ} (W : DiscreteChannel X Y)
    (ys : Fin S → Y) (x : X) :
    0 ≤ mlLikelihood W ys x :=
  ENNReal.toReal_nonneg

/-- `xHat` is a maximum likelihood (ML) estimator if it maximizes `mlLikelihood W ys`
(Section II.C, eq. `eq:xhat_ML`). -/
def IsMLEstimator {X Y : Type*} {S : ℕ} (W : DiscreteChannel X Y)
    (ys : Fin S → Y) (xHat : X) : Prop :=
  ∀ x : X, mlLikelihood W ys x ≤ mlLikelihood W ys xHat

/-- Characterization of `IsMLEstimator`. -/
@[simp]
lemma isMLEstimator_iff {X Y : Type*} {S : ℕ} (W : DiscreteChannel X Y)
    (ys : Fin S → Y) (xHat : X) :
    IsMLEstimator W ys xHat ↔ ∀ x : X, mlLikelihood W ys x ≤ mlLikelihood W ys xHat :=
  Iff.rfl

/-- Posterior probability `f_{MAP}(x) = Pr(x | Y)` given prior `prior` and channel `W`
(Section II.C, Bayes' rule). -/
noncomputable def mapPosterior {X Y : Type*} [Fintype X] {S : ℕ} (prior : PMF X)
    (W : DiscreteChannel X Y) (ys : Fin S → Y) (x : X) : ℝ :=
  (prior x).toReal * mlLikelihood W ys x /
    ∑ x' : X, (prior x').toReal * mlLikelihood W ys x'

/-- Unfolding lemma for `mapPosterior`. -/
lemma mapPosterior_def {X Y : Type*} [Fintype X] {S : ℕ} (prior : PMF X)
    (W : DiscreteChannel X Y) (ys : Fin S → Y) (x : X) :
    mapPosterior prior W ys x =
      (prior x).toReal * mlLikelihood W ys x /
        ∑ x' : X, (prior x').toReal * mlLikelihood W ys x' := by
  rfl

/-- The posterior `mapPosterior` is nonnegative. -/
theorem mapPosterior_nonneg {X Y : Type*} [Fintype X] {S : ℕ} (prior : PMF X)
    (W : DiscreteChannel X Y) (ys : Fin S → Y) (x : X) :
    0 ≤ mapPosterior prior W ys x := by
  rw [mapPosterior_def]
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (mlLikelihood_nonneg W ys x))
    (Finset.sum_nonneg fun x' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (mlLikelihood_nonneg W ys x'))

/-- Bayes' rule identity: `mapPosterior prior W ys x` equals the joint probability
`Pr(x, Y)` divided by the marginal output probability `Pr(Y)` (Section II.C). -/
theorem mapPosterior_eq_joint_div_output {X Y : Type*} [Fintype X] {S : ℕ} (prior : PMF X)
    (W : DiscreteChannel X Y) (ys : Fin S → Y) (x : X) :
    mapPosterior prior W ys x =
      (channelJointPMF prior (iidShotsChannel S W) (x, ys)).toReal /
        (channelOutputPMF prior (iidShotsChannel S W) ys).toReal := by
  rw [mapPosterior_def, channelJointPMF_apply, ENNReal.toReal_mul,
    toReal_channelOutputPMF_apply]
  rfl

/-- `xHat` is a maximum a posteriori (MAP) estimator if it maximizes `mapPosterior`
(Section II.C, eq. `eq:xhat_MAP`). -/
def IsMAPEstimator {X Y : Type*} [Fintype X] {S : ℕ} (prior : PMF X)
    (W : DiscreteChannel X Y) (ys : Fin S → Y) (xHat : X) : Prop :=
  ∀ x : X, mapPosterior prior W ys x ≤ mapPosterior prior W ys xHat

/-- Characterization of `IsMAPEstimator`. -/
@[simp]
lemma isMAPEstimator_iff {X Y : Type*} [Fintype X] {S : ℕ} (prior : PMF X)
    (W : DiscreteChannel X Y) (ys : Fin S → Y) (xHat : X) :
    IsMAPEstimator prior W ys xHat ↔
      ∀ x : X, mapPosterior prior W ys x ≤ mapPosterior prior W ys xHat := by
  rfl

/-- When the marginal probability `Pr(Y)` is strictly positive, MAP optimality is equivalent
to maximizing the unnormalized joint weight `Pr(x) f_{ML}(x)`. -/
theorem isMAPEstimator_iff_mul_le {X Y : Type*} [Fintype X] {S : ℕ} (prior : PMF X)
    (W : DiscreteChannel X Y) (ys : Fin S → Y) (xHat : X)
    (hpos : 0 < ∑ x' : X, (prior x').toReal * mlLikelihood W ys x') :
    IsMAPEstimator prior W ys xHat ↔
      ∀ x : X, (prior x).toReal * mlLikelihood W ys x ≤
        (prior xHat).toReal * mlLikelihood W ys xHat := by
  simp only [isMAPEstimator_iff, mapPosterior_def, div_le_div_iff_of_pos_right hpos]

/-- Under a uniform prior `PMF.uniformFintype X`, every ML estimator is a MAP estimator
(Section II.C). -/
theorem IsMLEstimator.isMAPEstimator_uniformFintype {X Y : Type*} [Fintype X] [Nonempty X]
    {S : ℕ} {W : DiscreteChannel X Y} {ys : Fin S → Y} {xHat : X}
    (h : IsMLEstimator W ys xHat) :
    IsMAPEstimator (PMF.uniformFintype X) W ys xHat := by
  intro x
  rw [mapPosterior_def, mapPosterior_def]
  have hden : 0 ≤ ∑ x' : X, (PMF.uniformFintype X x').toReal * mlLikelihood W ys x' :=
    Finset.sum_nonneg fun x' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (mlLikelihood_nonneg W ys x')
  refine div_le_div_of_nonneg_right ?_ hden
  simp only [PMF.uniformFintype_apply]
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

/-- Under a uniform prior `PMF.uniformFintype X` with positive total likelihood, MAP and ML
estimators coincide (Section II.C). -/
theorem isMAPEstimator_uniformFintype_iff {X Y : Type*} [Fintype X] [Nonempty X]
    {S : ℕ} (W : DiscreteChannel X Y) (ys : Fin S → Y) (xHat : X)
    (hpos : 0 < ∑ x' : X, mlLikelihood W ys x') :
    IsMAPEstimator (PMF.uniformFintype X) W ys xHat ↔ IsMLEstimator W ys xHat := by
  have hc : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have htoReal : ∀ x : X, (PMF.uniformFintype X x).toReal = (Fintype.card X : ℝ)⁻¹ := by
    intro x
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hden : 0 < ∑ x' : X, (PMF.uniformFintype X x').toReal * mlLikelihood W ys x' := by
    simp only [htoReal, ← Finset.mul_sum]
    exact mul_pos hc hpos
  rw [isMAPEstimator_iff_mul_le _ _ _ _ hden, isMLEstimator_iff]
  simp only [htoReal, mul_le_mul_iff_right₀ hc]

/-! ### Sections III.A & III.C: Symmetric and Asymmetric Binary Qubit Channels -/

/-- Independent `n`-qubit symmetric bit-flip measurement channel (Section III.A). -/
noncomputable def symQubitChannel (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    DiscreteChannel (Fin n → Bool) (Fin n → Bool) :=
  dmcExtend n (binarySymmetricChannel p hp0 hp1)

/-- Unfolding lemma for `symQubitChannel`. -/
lemma symQubitChannel_def (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    symQubitChannel n p hp0 hp1 = dmcExtend n (binarySymmetricChannel p hp0 hp1) := by
  rfl

/-- Pointwise real-valued transition probability of `symQubitChannel`. -/
theorem toReal_symQubitChannel_apply (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Bool) :
    (symQubitChannel n p hp0 hp1 x y).toReal =
      ∏ i : Fin n, if y i = x i then 1 - p else p := by
  rw [symQubitChannel_def, dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [binarySymmetricChannel_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (by linarith)
  · exact ENNReal.toReal_ofReal hp0

/-- Under `symQubitChannel`, the transition probability from `x` to `y` depends only on
the Hamming distance `hammingDist x y`: `Pr(y | x) = p^{d_H(x,y)} (1 - p)^{n - d_H(x,y)}`. -/
theorem toReal_symQubitChannel_eq_pow_hammingDist (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Bool) :
    (symQubitChannel n p hp0 hp1 x y).toReal =
      p ^ hammingDist x y * (1 - p) ^ (n - hammingDist x y) := by
  rw [toReal_symQubitChannel_apply, Finset.prod_ite]
  have h1 : (Finset.univ.filter fun i : Fin n ↦ ¬ y i = x i).card = hammingDist x y := by
    rw [hammingDist]
    congr 1
    ext i
    simp [eq_comm]
  have h2 : (Finset.univ.filter fun i : Fin n ↦ y i = x i).card = n - hammingDist x y := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ y i = x i)
    rw [Finset.card_univ, Fintype.card_fin, h1] at hsum
    omega
  rw [Finset.prod_const, Finset.prod_const, h1, h2, mul_comm]

/-- Independent `n`-qubit asymmetric bit-flip measurement channel (Section III.C). -/
noncomputable def asymQubitChannel (n : ℕ) (p01 p10 : ℝ)
    (hp01_0 : 0 ≤ p01) (hp01_1 : p01 ≤ 1)
    (hp10_0 : 0 ≤ p10) (hp10_1 : p10 ≤ 1) :
    DiscreteChannel (Fin n → Bool) (Fin n → Bool) :=
  dmcExtend n (binaryAsymmetricChannel p01 p10 hp01_0 hp01_1 hp10_0 hp10_1)

/-- Unfolding lemma for `asymQubitChannel`. -/
lemma asymQubitChannel_def (n : ℕ) (p01 p10 : ℝ)
    (hp01_0 : 0 ≤ p01) (hp01_1 : p01 ≤ 1)
    (hp10_0 : 0 ≤ p10) (hp10_1 : p10 ≤ 1) :
    asymQubitChannel n p01 p10 hp01_0 hp01_1 hp10_0 hp10_1 =
      dmcExtend n (binaryAsymmetricChannel p01 p10 hp01_0 hp01_1 hp10_0 hp10_1) := by
  rfl

/-- When `p01 = p10 = p`, `asymQubitChannel` coincides with `symQubitChannel`. -/
theorem asymQubitChannel_self_eq_symQubitChannel (n : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    asymQubitChannel n p p hp0 hp1 hp0 hp1 = symQubitChannel n p hp0 hp1 := by
  rw [asymQubitChannel_def, symQubitChannel_def, binaryAsymmetricChannel_diag]

/-! ### Sections III.A & III.C: Qubit-wise Majority Vote and Asymmetric Weighted Vote -/

/-- Number of shots `N_{0i}` in which qubit `i` is measured as `0` (`false`) (Section III.A). -/
def zeroCount {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun s : Fin S ↦ Y s i = false).card

/-- Unfolding lemma for `zeroCount`. -/
lemma zeroCount_def {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    zeroCount Y i = (Finset.univ.filter fun s : Fin S ↦ Y s i = false).card := by
  rfl

/-- Number of shots `N_{1i}` in which qubit `i` is measured as `1` (`true`) (Section III.A). -/
def oneCount {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun s : Fin S ↦ Y s i = true).card

/-- Unfolding lemma for `oneCount`. -/
lemma oneCount_def {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    oneCount Y i = (Finset.univ.filter fun s : Fin S ↦ Y s i = true).card := by
  rfl

/-- Conservation of shot counts per qubit: `N_{0i} + N_{1i} = S` (Section III.A). -/
theorem zeroCount_add_oneCount {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    zeroCount Y i + oneCount Y i = S := by
  rw [zeroCount_def, oneCount_def]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin S)))
    (p := fun s ↦ Y s i = false)
  have hnot : (Finset.univ.filter fun s : Fin S ↦ ¬ Y s i = false) =
      (Finset.univ.filter fun s : Fin S ↦ Y s i = true) := by
    ext s
    cases Y s i <;> simp
  rw [hnot, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Single-qubit majority vote on `S` measured bits: returns `0` (`false`) if strictly more
zeros than ones were measured, and `1` (`true`) otherwise (Section III.A). -/
def qmvBit {S : ℕ} (v : Fin S → Bool) : Bool :=
  decide ((Finset.univ.filter fun s : Fin S ↦ v s = false).card ≤
    (Finset.univ.filter fun s : Fin S ↦ v s = true).card)

/-- Unfolding lemma for `qmvBit`. -/
lemma qmvBit_def {S : ℕ} (v : Fin S → Bool) :
    qmvBit v = decide ((Finset.univ.filter fun s : Fin S ↦ v s = false).card ≤
      (Finset.univ.filter fun s : Fin S ↦ v s = true).card) := by
  rfl

/-- `qmvBit v = false` iff strictly more shots are `false` than `true`. -/
@[simp]
theorem qmvBit_eq_false_iff {S : ℕ} (v : Fin S → Bool) :
    qmvBit v = false ↔
      (Finset.univ.filter fun s : Fin S ↦ v s = true).card <
        (Finset.univ.filter fun s : Fin S ↦ v s = false).card := by
  rw [qmvBit_def, decide_eq_false_iff_not, not_le]

/-- `qmvBit v = true` iff at least as many shots are `true` as `false`. -/
@[simp]
theorem qmvBit_eq_true_iff {S : ℕ} (v : Fin S → Bool) :
    qmvBit v = true ↔
      (Finset.univ.filter fun s : Fin S ↦ v s = false).card ≤
        (Finset.univ.filter fun s : Fin S ↦ v s = true).card := by
  rw [qmvBit_def, decide_eq_true_eq]

/-- Qubit-wise majority vote (QMV) estimator on `S` shots of an `n`-qubit register:
declares `0` (`false`) on qubit `i` if `N_{0i} > N_{1i}`, else `1` (`true`) (Section III.A). -/
def qmv {n S : ℕ} (Y : Fin S → Fin n → Bool) : Fin n → Bool :=
  fun i ↦ qmvBit fun s ↦ Y s i

/-- Unfolding lemma for `qmv`. -/
lemma qmv_def {n S : ℕ} (Y : Fin S → Fin n → Bool) :
    qmv Y = fun i ↦ qmvBit fun s ↦ Y s i := by
  rfl

/-- Coordinatewise evaluation of `qmv`. -/
@[simp]
theorem qmv_apply {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    qmv Y i = qmvBit (fun s ↦ Y s i) := by
  rfl

/-- `qmv Y i = false` iff `N_{0i} > N_{1i}`. -/
theorem qmv_eq_false_iff {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    qmv Y i = false ↔ oneCount Y i < zeroCount Y i := by
  simp [qmv_apply, zeroCount_def, oneCount_def]

/-- `qmv Y i = true` iff `N_{0i} ≤ N_{1i}`. -/
theorem qmv_eq_true_iff {n S : ℕ} (Y : Fin S → Fin n → Bool) (i : Fin n) :
    qmv Y i = true ↔ zeroCount Y i ≤ oneCount Y i := by
  simp [qmv_apply, zeroCount_def, oneCount_def]

/-- Single-qubit likelihood `f_{ML}^{(i)}(b) = ∏_{s=1}^S Pr(y_{si} | z_i = b)`
(Sections III.C, IV.A). -/
noncomputable def singleQubitLikelihood {S : ℕ} (W : DiscreteChannel Bool Bool)
    (v : Fin S → Bool) (b : Bool) : ℝ :=
  mlLikelihood W v b

/-- Unfolding lemma for `singleQubitLikelihood`. -/
lemma singleQubitLikelihood_def {S : ℕ} (W : DiscreteChannel Bool Bool)
    (v : Fin S → Bool) (b : Bool) :
    singleQubitLikelihood W v b = mlLikelihood W v b := by
  rfl

/-- Product expansion of `singleQubitLikelihood`. -/
theorem singleQubitLikelihood_eq_prod {S : ℕ} (W : DiscreteChannel Bool Bool)
    (v : Fin S → Bool) (b : Bool) :
    singleQubitLikelihood W v b = ∏ s : Fin S, (W b (v s)).toReal :=
  mlLikelihood_eq_prod W v b

/-- Nonnegativity of `singleQubitLikelihood`. -/
theorem singleQubitLikelihood_nonneg {S : ℕ} (W : DiscreteChannel Bool Bool)
    (v : Fin S → Bool) (b : Bool) :
    0 ≤ singleQubitLikelihood W v b :=
  mlLikelihood_nonneg W v b

/-- Asymmetric log-likelihood ratio
`a ln(p_{10} / (1 - p_{01})) - b ln(p_{01} / (1 - p_{10}))` (Section III.C). -/
noncomputable def asymLogLikelihoodRatio (p01 p10 : ℝ) (a b : ℕ) : ℝ :=
  (a : ℝ) * Real.log (p10 / (1 - p01)) - (b : ℝ) * Real.log (p01 / (1 - p10))

/-- Unfolding lemma for `asymLogLikelihoodRatio`. -/
lemma asymLogLikelihoodRatio_def (p01 p10 : ℝ) (a b : ℕ) :
    asymLogLikelihoodRatio p01 p10 a b =
      (a : ℝ) * Real.log (p10 / (1 - p01)) - (b : ℝ) * Real.log (p01 / (1 - p10)) := by
  rfl

/-- Qubit-wise weighted-vote estimator for asymmetric bit-flip noise with flip probabilities
`p01 = Pr(1 | 0)` and `p10 = Pr(0 | 1)`: selects `1` on qubit `i` iff
`f_{ML}^{(i)}(0) ≤ f_{ML}^{(i)}(1)` (Section III.C). -/
noncomputable def asymWeightedVote {n S : ℕ} (p01 p10 : ℝ) (Y : Fin S → Fin n → Bool) :
    Fin n → Bool :=
  fun i ↦ by
    classical
    exact decide (p01 ^ oneCount Y i * (1 - p01) ^ zeroCount Y i ≤
      p10 ^ zeroCount Y i * (1 - p10) ^ oneCount Y i)

/-- Unfolding lemma for `asymWeightedVote`. -/
lemma asymWeightedVote_def {n S : ℕ} (p01 p10 : ℝ) (Y : Fin S → Fin n → Bool) (i : Fin n) :
    asymWeightedVote p01 p10 Y i =
      @decide (p01 ^ oneCount Y i * (1 - p01) ^ zeroCount Y i ≤
        p10 ^ zeroCount Y i * (1 - p10) ^ oneCount Y i) (Classical.propDecidable _) := by
  rfl

/-- `asymWeightedVote p01 p10 Y i = true` iff `f_{ML}^{(i)}(0) ≤ f_{ML}^{(i)}(1)`. -/
theorem asymWeightedVote_eq_true_iff {n S : ℕ} (p01 p10 : ℝ) (Y : Fin S → Fin n → Bool)
    (i : Fin n) :
    asymWeightedVote p01 p10 Y i = true ↔
      p01 ^ oneCount Y i * (1 - p01) ^ zeroCount Y i ≤
        p10 ^ zeroCount Y i * (1 - p10) ^ oneCount Y i := by
  rw [asymWeightedVote_def, decide_eq_true_eq]

/-- `asymWeightedVote p01 p10 Y i = false` iff `f_{ML}^{(i)}(1) < f_{ML}^{(i)}(0)`. -/
theorem asymWeightedVote_eq_false_iff {n S : ℕ} (p01 p10 : ℝ) (Y : Fin S → Fin n → Bool)
    (i : Fin n) :
    asymWeightedVote p01 p10 Y i = false ↔
      p10 ^ zeroCount Y i * (1 - p10) ^ oneCount Y i <
        p01 ^ oneCount Y i * (1 - p01) ^ zeroCount Y i := by
  rw [asymWeightedVote_def, decide_eq_false_iff_not, not_le]

end Papers.arxiv_2402_11830
