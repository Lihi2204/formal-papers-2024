module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Erez, Or Ordentlich, Shlomo Shamai,
   "Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input Channels,
   and for Information Combining", arXiv:2401.14710 (v1), https://arxiv.org/abs/2401.14710.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14710.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Erasure, BEC, and BSC Channels, Channel Partial Orders, and Strong Data Processing Inequalities

This module formalizes the channel models, channel comparison partial orders, and Strong Data
Processing Inequalities (SDPI) of Sections I and II of Uri Erez, Or Ordentlich, and Shlomo Shamai
(Shitz), *Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input
Channels, and for Information Combining* (`arXiv:2401.14710v1`):

1. **Erasure, BEC, and BSC channels on canonical `PaperLib` carriers**:
   - `erasureChannel`
     ($\mathrm{EC}_e : \mathcal{X} \to \mathrm{PMF}(\mathrm{Option}\,\mathcal{X})$),
   - `becChannel` (binary erasure channel $\mathrm{BEC}(t)$ of capacity $t$),
   - `bscCrossover` and `bscChannel` (binary symmetric channel of crossover probability $p$ and of
     capacity $t$),
   - $n$-fold memoryless mutual information `becMutualInfo` ($I_{\mathrm{BEC}}^{(t)}(X^n; Y^n)$)
     and `bscMutualInfo` ($I_{\mathrm{BSC}}^{(t)}(X^n; Y^n)$).
2. **Channel comparison orders and Strong Data Processing Inequality (SDPI)**:
   - `channelComp`, `IsDegraded`, `IsMoreNoisy`, `IsLessCapable`, and their hierarchy
     (`IsDegraded.isMoreNoisy`, `IsMoreNoisy.isLessCapable`, `IsDegraded.isLessCapable`),
   - erasure channel Markov scaling $I(U; \mathrm{EC}_e(X)) = (1 - e) I(U; X)$ and BEC Markov
     scaling $I(U; \mathrm{BEC}_t(X)) = t I(U; X)$,
   - BSC Strong Data Processing Inequality $I(U; \mathrm{BSC}_t(X)) \le \eta_t I(U; X)$ and
     `isMoreNoisy_bscChannel_becChannel`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti

namespace Papers.arxiv_2401_14710

/-! ### Section 1: Erasure, BEC, and BSC channels on canonical `PaperLib` carriers -/

/-- General-alphabet erasure channel
$\mathrm{EC}_e : \mathcal{X} \to \mathrm{PMF}(\mathrm{Option}\,\mathcal{X})$ that outputs `some x`
with probability $1 - e$ and `none` ($?$) with probability $e \in [0, 1]$ (Sections I and III). -/
def erasureChannel (X : Type*) [Fintype X] [DecidableEq X] (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    DiscreteChannel X (Option X) :=
  fun x ↦ PMF.ofFintype
    (fun y : Option X ↦ match y with
      | none => ENNReal.ofReal e
      | some x' => if x' = x then ENNReal.ofReal (1 - e) else 0)
    (by
      rw [Fintype.sum_option, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ x)),
        ← ENNReal.ofReal_add he0 (sub_nonneg.mpr he1), add_sub_cancel, ENNReal.ofReal_one])

@[simp] theorem erasureChannel_apply_none {X : Type*} [Fintype X] [DecidableEq X] (e : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x : X) :
    erasureChannel X e he0 he1 x none = ENNReal.ofReal e := rfl

@[simp] theorem erasureChannel_apply_some {X : Type*} [Fintype X] [DecidableEq X] (e : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x x' : X) :
    erasureChannel X e he0 he1 x (some x') = if x' = x then ENNReal.ofReal (1 - e) else 0 := rfl

theorem toReal_erasureChannel_apply_none {X : Type*} [Fintype X] [DecidableEq X] (e : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x : X) : (erasureChannel X e he0 he1 x none).toReal = e :=
  ENNReal.toReal_ofReal he0

theorem toReal_erasureChannel_apply_some {X : Type*} [Fintype X] [DecidableEq X] (e : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x x' : X) :
    (erasureChannel X e he0 he1 x (some x')).toReal = if x' = x then 1 - e else 0 := by
  rw [erasureChannel_apply_some]
  split_ifs <;> [exact ENNReal.toReal_ofReal (sub_nonneg.mpr he1); exact ENNReal.toReal_zero]

theorem toReal_channelOutputPMF_erasureChannel_none {X : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (channelOutputPMF p (erasureChannel X e he0 he1) none).toReal = e := by
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_erasureChannel_apply_none, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

theorem toReal_channelOutputPMF_erasureChannel_some {X : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (x : X) :
    (channelOutputPMF p (erasureChannel X e he0 he1) (some x)).toReal = (1 - e) * (p x).toReal := by
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_erasureChannel_apply_some]
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro x' _ hx'; simp [hx'.symm]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- Output Shannon entropy identity for the erasure channel $\mathrm{EC}_e$:
$H_{\mathbb{R}}(p\,\mathrm{EC}_e) = \mathrm{binEntropy}(e) + (1 - e) H_{\mathbb{R}}(p)$. -/
theorem pmfShannonEntropyReal_channelOutputPMF_erasureChannel {X : Type*} [Fintype X]
    [DecidableEq X] (p : PMF X) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    pmfShannonEntropyReal (channelOutputPMF p (erasureChannel X e he0 he1)) =
      Real.binEntropy e + (1 - e) * pmfShannonEntropyReal p := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_option,
    toReal_channelOutputPMF_erasureChannel_none]
  simp_rw [toReal_channelOutputPMF_erasureChannel_some, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, p.sum_toReal_eq_one, one_mul,
    ← pmfShannonEntropyReal_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

theorem pmfShannonEntropyReal_erasureChannel_apply {X : Type*} [Fintype X] [DecidableEq X]
    (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (x : X) :
    pmfShannonEntropyReal (erasureChannel X e he0 he1 x) = Real.binEntropy e := by
  simpa [channelOutputPMF_pure, pmfShannonEntropyReal_pure] using
    pmfShannonEntropyReal_channelOutputPMF_erasureChannel (PMF.pure x) e he0 he1

/-- Exact single-letter mutual information of the erasure channel $\mathrm{EC}_e$:
$I(p, \mathrm{EC}_e) = (1 - e) H_2(p)$. -/
theorem channelMutualInfo_erasureChannel {X : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    channelMutualInfo p (erasureChannel X e he0 he1) = (1 - e) * pmfEntropyBase 2 p := by
  rw [channelMutualInfo_def, pmfShannonEntropyReal_channelOutputPMF_erasureChannel]
  simp_rw [pmfShannonEntropyReal_erasureChannel_apply, ← Finset.sum_mul, p.sum_toReal_eq_one,
    one_mul, add_sub_cancel_left, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    mul_div_assoc]

/-- Binary erasure channel $\mathrm{BEC}(t)$ of capacity $t \in [0, 1]$ (erasure probability
$e = 1 - t$) on `ZMod 2`. -/
def becChannel (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DiscreteChannel (ZMod 2) (Option (ZMod 2)) :=
  erasureChannel (ZMod 2) (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)

theorem channelMutualInfo_becChannel (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : PMF (ZMod 2)) :
    channelMutualInfo p (becChannel t ht0 ht1) = t * pmfEntropyBase 2 p := by
  simpa [becChannel] using
    channelMutualInfo_erasureChannel p (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)

/-- Canonical equivalence between `ZMod 2` and `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Binary symmetric channel on `ZMod 2` with crossover probability $p \in [0, 1]$. -/
def bscCrossover (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    DiscreteChannel (ZMod 2) (ZMod 2) :=
  fun x ↦ (binarySymmetricChannel p hp0 hp1 (zmod2EquivBool x)).map zmod2EquivBool.symm

@[simp] theorem toReal_bscCrossover_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ZMod 2) :
    (bscCrossover p hp0 hp1 x y).toReal = if y = x then 1 - p else p := by
  rw [bscCrossover, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single (zmod2EquivBool y)]
  · simp [zmod2EquivBool.injective.eq_iff]
    split_ifs <;> linarith
  · intro b _ hb
    have hne : y ≠ zmod2EquivBool.symm b := fun h ↦ hb (by rw [h, Equiv.apply_symm_apply])
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem pmfShannonEntropyReal_bscCrossover_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ZMod 2) :
    pmfShannonEntropyReal (bscCrossover p hp0 hp1 x) = Real.log 2 * binEntropy2 p := by
  rw [bscCrossover, pmfShannonEntropyReal_map_of_injective _ zmod2EquivBool.symm.injective,
    pmfShannonEntropyReal_binarySymmetricChannel_apply, binEntropy2_def]

/-- Binary symmetric channel $\mathrm{BSC}^{(t)}$ of capacity $t \in [0, 1]$ on `ZMod 2`, i.e.,
with crossover probability $p = h^{-1}(1 - t) \in [0, 1/2]$. -/
def bscChannel (t : ℝ) : DiscreteChannel (ZMod 2) (ZMod 2) :=
  bscCrossover (invBinEntropy2 (1 - t)) (invBinEntropy2_nonneg _) (invBinEntropy2_le_one _)

theorem pmfShannonEntropyReal_bscChannel_apply {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ZMod 2) :
    pmfShannonEntropyReal (bscChannel t x) = Real.log 2 * (1 - t) := by
  rw [bscChannel, pmfShannonEntropyReal_bscCrossover_apply,
    binEntropy2_invBinEntropy2 (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)]

/-- Memoryless $n$-fold BEC mutual information $I_{\mathrm{BEC}}^{(t)}(X^n; Y^n)$ for an input
distribution $p$ on $\{0, 1\}^n$ (`Fin n → ZMod 2`). -/
def becMutualInfo (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : PMF (Fin n → ZMod 2)) : ℝ :=
  channelMutualInfo p (dmcExtend n (becChannel t ht0 ht1))

/-- Memoryless $n$-fold BSC mutual information $I_{\mathrm{BSC}}^{(t)}(X^n; Y^n)$ for an input
distribution $p$ on $\{0, 1\}^n$ (`Fin n → ZMod 2`). -/
def bscMutualInfo (n : ℕ) (t : ℝ) (p : PMF (Fin n → ZMod 2)) : ℝ :=
  channelMutualInfo p (dmcExtend n (bscChannel t))

/-! ### Section 2: Channel comparison partial orders and Strong Data Processing Inequality -/

/-- Sequential composition $W_2 \circ W_1$ of two discrete channels $W_1 : X \to \mathrm{PMF}\,Z$
and $W_2 : Z \to \mathrm{PMF}\,Y$. -/
def channelComp {X Y Z : Type*} (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    DiscreteChannel X Y :=
  fun x ↦ (W₁ x).bind W₂

@[simp] theorem channelOutputPMF_channelComp {X Y Z : Type*} (p : PMF X)
    (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    channelOutputPMF p (channelComp W₁ W₂) = channelOutputPMF (channelOutputPMF p W₁) W₂ :=
  (PMF.bind_bind p W₁ W₂).symm

/-- **Markov composition chain-rule identity** for discrete channel mutual information:
$I(p, W_1 \circ W_2) = I(p W_1, W_2) - \sum_{x \in X} p(x) I(W_1(x), W_2)$. -/
theorem channelMutualInfo_channelComp {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF X) (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    channelMutualInfo p (channelComp W₁ W₂) =
      channelMutualInfo (channelOutputPMF p W₁) W₂ -
        ∑ x : X, (p x).toReal * channelMutualInfo (W₁ x) W₂ := by
  simp only [channelMutualInfo_def, channelOutputPMF_channelComp]
  have hmid : (∑ z : Z, (channelOutputPMF p W₁ z).toReal * pmfShannonEntropyReal (W₂ z)) =
      ∑ x : X, (p x).toReal * ∑ z : Z, (W₁ x z).toReal * pmfShannonEntropyReal (W₂ z) := by
    simp_rw [toReal_channelOutputPMF_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  have hdiv : (∑ x : X, (p x).toReal *
      ((pmfShannonEntropyReal (channelOutputPMF (W₁ x) W₂) -
        ∑ z : Z, (W₁ x z).toReal * pmfShannonEntropyReal (W₂ z)) / Real.log 2)) =
      ((∑ x : X, (p x).toReal * pmfShannonEntropyReal (channelOutputPMF (W₁ x) W₂)) -
        ∑ x : X, (p x).toReal * ∑ z : Z, (W₁ x z).toReal * pmfShannonEntropyReal (W₂ z)) /
        Real.log 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hdiv, hmid, ← sub_div]
  congr 1
  change pmfShannonEntropyReal (channelOutputPMF (channelOutputPMF p W₁) W₂) -
      ∑ x : X, (p x).toReal * pmfShannonEntropyReal (channelOutputPMF (W₁ x) W₂) = _
  ring

/-- Channel $P : X \to \mathrm{PMF}\,Y$ is *degraded* with respect to $Q : X \to \mathrm{PMF}\,Z$
if there exists a channel $W : Z \to \mathrm{PMF}\,Y$ such that $P = W \circ Q$
(Section I, line 157). -/
def IsDegraded {X Y Z : Type*} (P : DiscreteChannel X Y) (Q : DiscreteChannel X Z) : Prop :=
  ∃ W : DiscreteChannel Z Y, P = channelComp Q W

/-- Channel $P : X \to \mathrm{PMF}\,Y$ is *more noisy* than $Q : X \to \mathrm{PMF}\,Z$ if for
every finite auxiliary alphabet $U$, input distribution $p_U : \mathrm{PMF}\,U$, and channel
$K : U \to \mathrm{PMF}\,X$ (forming Markov chains $U - X - Y$ and $U - X - Z$),
$I(U; Y) \le I(U; Z)$ (Section I, line 158). -/
def IsMoreNoisy {X Y Z : Type*} [Fintype Y] [Fintype Z]
    (P : DiscreteChannel X Y) (Q : DiscreteChannel X Z) : Prop :=
  ∀ (n : ℕ) (pU : PMF (Fin n)) (K : DiscreteChannel (Fin n) X),
    channelMutualInfo pU (channelComp K P) ≤ channelMutualInfo pU (channelComp K Q)

/-- Channel $P : X \to \mathrm{PMF}\,Y$ is *less capable* than $Q : X \to \mathrm{PMF}\,Z$ if for
every input distribution $p_X : \mathrm{PMF}\,X$, $I(p_X, P) \le I(p_X, Q)$
(Section I, line 159). -/
def IsLessCapable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : DiscreteChannel X Y) (Q : DiscreteChannel X Z) : Prop :=
  ∀ pX : PMF X, channelMutualInfo pX P ≤ channelMutualInfo pX Q

private lemma channelMutualInfo_map_equiv {U U' α : Type*} [Fintype U] [Fintype U'] [Fintype α]
    (e : U ≃ U') (pU : PMF U) (W : DiscreteChannel U α) :
    channelMutualInfo (pU.map e) (fun i ↦ W (e.symm i)) = channelMutualInfo pU W := by
  have hout : channelOutputPMF (pU.map e) (fun i ↦ W (e.symm i)) = channelOutputPMF pU W := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.bind_map]
    congr 1; funext u; simp [Function.comp]
  rw [channelMutualInfo_def, channelMutualInfo_def, hout]
  congr 2
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmap : (pU.map e) (e u) = pU u := by
    rw [PMF.map_apply, tsum_eq_single u]
    · simp
    · intro u' hu'; simp [e.injective.ne hu'.symm]
  simp [hmap]

/-- Any finite-alphabet Markov chain $U - X - Y$ under a channel satisfying `IsMoreNoisy P Q`
satisfies $I(U; Y) \le I(U; Z)$ for arbitrary finite type `U`. -/
theorem IsMoreNoisy.channelMutualInfo_comp_le {U X Y Z : Type*} [Fintype U]
    [Fintype Y] [Fintype Z] {P : DiscreteChannel X Y} {Q : DiscreteChannel X Z}
    (h : IsMoreNoisy P Q) (pU : PMF U) (K : DiscreteChannel U X) :
    channelMutualInfo pU (channelComp K P) ≤ channelMutualInfo pU (channelComp K Q) := by
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have h1 := h (Fintype.card U) (pU.map e) (fun i ↦ K (e.symm i))
  have hP : channelMutualInfo (pU.map e) (channelComp (fun i ↦ K (e.symm i)) P) =
      channelMutualInfo pU (channelComp K P) :=
    channelMutualInfo_map_equiv e pU (channelComp K P)
  have hQ : channelMutualInfo (pU.map e) (channelComp (fun i ↦ K (e.symm i)) Q) =
      channelMutualInfo pU (channelComp K Q) :=
    channelMutualInfo_map_equiv e pU (channelComp K Q)
  rwa [hP, hQ] at h1

/-- If $P$ is more noisy than $Q$, then $P$ is less capable than $Q$ (Section I, line 160). -/
theorem IsMoreNoisy.isLessCapable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {P : DiscreteChannel X Y} {Q : DiscreteChannel X Z} (h : IsMoreNoisy P Q) :
    IsLessCapable P Q := by
  intro pX
  have h1 := h.channelMutualInfo_comp_le pX PMF.pure
  have hcompP : channelComp PMF.pure P = P := funext fun x ↦ PMF.pure_bind x P
  have hcompQ : channelComp PMF.pure Q = Q := funext fun x ↦ PMF.pure_bind x Q
  rwa [hcompP, hcompQ] at h1

/-- Data processing inequality for sequential channel composition:
$I(p, W_1 \circ W_2) \le I(p, W_1)$. -/
theorem channelMutualInfo_channelComp_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF X) (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    channelMutualInfo p (channelComp W₁ W₂) ≤ channelMutualInfo p W₁ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [channelMutualInfo_eq_sum_discreteKLDiv, channelMutualInfo_eq_sum_discreteKLDiv]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
  · simp [← hpx0]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hlog2.le) hpx_pos.le
  let a : Z → ℝ := fun z ↦ (W₁ x z).toReal
  let b : Z → ℝ := fun z ↦ (channelOutputPMF p W₁ z).toReal
  let A : Y → ℝ := fun y ↦ (channelComp W₁ W₂ x y).toReal
  let B : Y → ℝ := fun y ↦ (channelOutputPMF p (channelComp W₁ W₂) y).toReal
  change discreteKLDiv A B ≤ discreteKLDiv a b
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  have hA : ∀ y : Y, A y = ∑ z : Z, a z * (W₂ z y).toReal := fun y ↦
    toReal_channelOutputPMF_apply (W₁ x) W₂ y
  have hB : ∀ y : Y, B y = ∑ z : Z, b z * (W₂ z y).toReal := fun y ↦ by
    rw [show B y = (channelOutputPMF (channelOutputPMF p W₁) W₂ y).toReal by
      dsimp [B]; rw [channelOutputPMF_channelComp]]
    exact toReal_channelOutputPMF_apply (channelOutputPMF p W₁) W₂ y
  have hab_pos : ∀ {z : Z}, 0 < a z → 0 < b z := fun {z} haz ↦ by
    dsimp [b]; rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le (mul_pos hpx_pos haz)
      (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W₁ x' z).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
  have hAB_pos : ∀ {y : Y}, 0 < A y → 0 < B y := fun {y} hAy ↦ by
    have h1 : 0 < (p x).toReal * A y := mul_pos hpx_pos hAy
    dsimp [B]; rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (channelComp W₁ W₂ x' y).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
  have hpoint : ∀ (z : Z) (y : Y),
      a z * (W₂ z y).toReal - b z * (W₂ z y).toReal * (A y / B y) ≤
        a z * (W₂ z y).toReal * (Real.log (a z / b z) - Real.log (A y / B y)) := fun z y ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₁ x z)) with haz0 | haz
    · have h0 : a z = 0 := haz0.symm
      rw [h0, zero_mul, zero_sub, zero_mul, neg_nonpos]
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₂ z y)) with hwy0 | hwy
    · have h0 : (W₂ z y).toReal = 0 := hwy0.symm
      simp [h0]
    have hbz : 0 < b z := hab_pos haz
    have hAy : 0 < A y := by
      rw [hA y]
      exact lt_of_lt_of_le (mul_pos haz hwy)
        (Finset.single_le_sum (f := fun z' : Z ↦ a z' * (W₂ z' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ z))
    have hBy : 0 < B y := hAB_pos hAy
    let r : ℝ := (b z * A y) / (a z * B y)
    have hr : 0 < r := div_pos (mul_pos hbz hAy) (mul_pos haz hBy)
    have haz_ne : a z ≠ 0 := haz.ne'
    have hBy_ne : B y ≠ 0 := hBy.ne'
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr)
      (mul_pos (show 0 < a z from haz) hwy).le
    have hlog_eq : a z * (W₂ z y).toReal * Real.log r =
        a z * (W₂ z y).toReal * (Real.log (A y / B y) - Real.log (a z / b z)) := by
      congr 1
      dsimp [r]
      rw [Real.log_div (mul_pos hbz hAy).ne' (mul_pos haz hBy).ne',
        Real.log_mul hbz.ne' hAy.ne', Real.log_mul haz.ne' hBy.ne',
        Real.log_div hAy.ne' hBy.ne', Real.log_div haz.ne' hbz.ne']
      ring
    have halg : a z * (W₂ z y).toReal * (r - 1) =
        b z * (W₂ z y).toReal * (A y / B y) - a z * (W₂ z y).toReal := by
      dsimp [r]; field_simp [haz_ne, hBy_ne]
    linarith
  have hsum_le := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpoint z y
  have hLHS : (∑ z : Z, ∑ y : Y,
      (a z * (W₂ z y).toReal - b z * (W₂ z y).toReal * (A y / B y))) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun z y ↦ b z * (W₂ z y).toReal * (A y / B y))]
    have h1 : (∑ z : Z, ∑ y : Y, a z * (W₂ z y).toReal) = 1 := by
      simp_rw [← Finset.mul_sum, (W₂ _).sum_toReal_eq_one, mul_one]
      exact (W₁ x).sum_toReal_eq_one
    have h2 : (∑ y : Y, ∑ z : Z, b z * (W₂ z y).toReal * (A y / B y)) = 1 := by
      have hy : ∀ y : Y, (∑ z : Z, b z * (W₂ z y).toReal * (A y / B y)) = A y := fun y ↦ by
        rw [← Finset.sum_mul, ← hB y]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelComp W₁ W₂ x y)) with hAy0 | hAy
        · have h0 : A y = 0 := hAy0.symm
          simp [h0]
        · exact mul_div_cancel₀ (A y) (hAB_pos hAy).ne'
      simp_rw [hy]
      exact (channelComp W₁ W₂ x).sum_toReal_eq_one
    linarith
  have hRHS : (∑ z : Z, ∑ y : Y,
      a z * (W₂ z y).toReal * (Real.log (a z / b z) - Real.log (A y / B y))) =
      (∑ z : Z, a z * Real.log (a z / b z)) - ∑ y : Y, A y * Real.log (A y / B y) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, (W₂ z).sum_toReal_eq_one, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, ← hA y]
  linarith

/-- If $P$ is degraded with respect to $Q$, then $P$ is more noisy than $Q$
(Section I, line 160). -/
theorem IsDegraded.isMoreNoisy {X Y Z : Type*} [Fintype Y] [Fintype Z]
    {P : DiscreteChannel X Y} {Q : DiscreteChannel X Z} (h : IsDegraded P Q) :
    IsMoreNoisy P Q := by
  rcases h with ⟨W, rfl⟩
  intro n pU K
  have hassoc : channelComp K (channelComp Q W) = channelComp (channelComp K Q) W :=
    funext fun u ↦ (PMF.bind_bind (K u) Q W).symm
  rw [hassoc]
  exact channelMutualInfo_channelComp_le pU (channelComp K Q) W

/-- If $P$ is degraded with respect to $Q$, then $P$ is less capable than $Q$
(Section I, line 160). -/
theorem IsDegraded.isLessCapable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {P : DiscreteChannel X Y} {Q : DiscreteChannel X Z} (h : IsDegraded P Q) :
    IsLessCapable P Q :=
  h.isMoreNoisy.isLessCapable

/-- **Erasure channel Markov scaling**: for any Markov chain
$U \xrightarrow{K} X \xrightarrow{\mathrm{EC}_e} Z$,
$I(U; Z) = (1 - e) I(U; X)$ (Section I, line 163, and Section II, Eq. (12)). -/
theorem channelMutualInfo_channelComp_erasureChannel {U X : Type*} [Fintype U] [Fintype X]
    [DecidableEq X] (pU : PMF U) (K : DiscreteChannel U X) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    channelMutualInfo pU (channelComp K (erasureChannel X e he0 he1)) =
      (1 - e) * channelMutualInfo pU K := by
  rw [channelMutualInfo_channelComp]
  simp_rw [channelMutualInfo_erasureChannel, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def]
  rw [channelMutualInfo_def]
  have hsum : (∑ u : U, (pU u).toReal *
      ((1 - e) * (pmfShannonEntropyReal (K u) / Real.log 2))) =
      (1 - e) * ((∑ u : U, (pU u).toReal * pmfShannonEntropyReal (K u)) / Real.log 2) := by
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hsum]
  ring

/-- **BEC Markov scaling**: for any Markov chain
$U \xrightarrow{K} X \xrightarrow{\mathrm{BEC}(t)} Z$,
$I(U; Z) = t \cdot I(U; X)$ (Section II, Eq. (12)). -/
theorem channelMutualInfo_channelComp_becChannel {U : Type*} [Fintype U]
    (pU : PMF U) (K : DiscreteChannel U (ZMod 2)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    channelMutualInfo pU (channelComp K (becChannel t ht0 ht1)) =
      t * channelMutualInfo pU K := by
  simpa [becChannel] using
    channelMutualInfo_channelComp_erasureChannel pU K (1 - t)
      (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)

/-! #### Binary PMF parametrization and BSC Strong Data Processing Inequality -/

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

theorem pmf_zmod2_apply_zero (q : PMF (ZMod 2)) :
    (q 0).toReal = 1 - (q 1).toReal := by
  have h := q.sum_toReal_eq_one
  rw [sum_zmod2] at h
  linarith

theorem pmf_zmod2_toReal_mem_Icc (q : PMF (ZMod 2)) (x : ZMod 2) :
    (q x).toReal ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := q.sum_toReal_eq_one
  exact (Finset.single_le_sum (f := fun x' : ZMod 2 ↦ (q x').toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)).trans_eq h

theorem pmfShannonEntropyReal_zmod2 (q : PMF (ZMod 2)) :
    pmfShannonEntropyReal q = Real.binEntropy (q 1).toReal := by
  rw [pmfShannonEntropyReal_def, sum_zmod2, pmf_zmod2_apply_zero q,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

theorem toReal_channelOutputPMF_bscCrossover_one (q : PMF (ZMod 2)) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    (channelOutputPMF q (bscCrossover r hr0 hr1) 1).toReal = binConv (q 1).toReal r := by
  rw [toReal_channelOutputPMF_apply, sum_zmod2, toReal_bscCrossover_apply,
    toReal_bscCrossover_apply, pmf_zmod2_apply_zero, binConv_def]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]
  ring

theorem pmfShannonEntropyReal_channelOutputPMF_bscCrossover (q : PMF (ZMod 2)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    pmfShannonEntropyReal (channelOutputPMF q (bscCrossover r hr0 hr1)) =
      Real.binEntropy (binConv (q 1).toReal r) := by
  rw [pmfShannonEntropyReal_zmod2, toReal_channelOutputPMF_bscCrossover_one]

theorem channelMutualInfo_bscCrossover (q : PMF (ZMod 2)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    channelMutualInfo q (bscCrossover r hr0 hr1) =
      binEntropy2 (binConv (q 1).toReal r) - binEntropy2 r := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [channelMutualInfo_def, pmfShannonEntropyReal_channelOutputPMF_bscCrossover]
  simp_rw [pmfShannonEntropyReal_bscCrossover_apply, ← Finset.sum_mul, q.sum_toReal_eq_one,
    one_mul]
  rw [sub_div, mul_div_cancel_left₀ _ hlog2, ← binEntropy2_eq_binEntropy_div_log_two]

theorem channelMutualInfo_bscChannel (q : PMF (ZMod 2)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    channelMutualInfo q (bscChannel t) =
      binEntropy2 (binConv (q 1).toReal (invBinEntropy2 (1 - t))) - (1 - t) := by
  rw [bscChannel, channelMutualInfo_bscCrossover,
    binEntropy2_invBinEntropy2 (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)]

private def bscSdpiGap (r s : ℝ) : ℝ :=
  (1 - 2 * r) ^ 2 * Real.binEntropy s - Real.binEntropy (binConv s r)

private def bscSdpiGapDeriv (r s : ℝ) : ℝ :=
  (1 - 2 * r) ^ 2 * (Real.log (1 - s) - Real.log s) -
    (1 - 2 * r) * (Real.log (1 - binConv s r) - Real.log (binConv s r))

private lemma binConv_pos_of_mem_Ioo {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 < s)
    (hs1 : s < 1) : 0 < binConv s r := by
  rw [binConv_def]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · linarith
  · have : 0 ≤ s * (1 - r) := mul_nonneg hs0.le (by linarith)
    have : 0 < r * (1 - s) := mul_pos hr_pos (by linarith)
    linarith

private lemma binConv_lt_one_of_mem_Ioo {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 < s)
    (hs1 : s < 1) : binConv s r < 1 := by
  have h : 1 - binConv s r = binConv (1 - s) r := by rw [binConv_def, binConv_def]; ring
  have hpos : 0 < binConv (1 - s) r :=
    binConv_pos_of_mem_Ioo hr0 hr1 (by linarith) (by linarith)
  linarith

private lemma hasDerivAt_bscSdpiGap {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 < s)
    (hs1 : s < 1) : HasDerivAt (bscSdpiGap r) (bscSdpiGapDeriv r s) s := by
  have hconv0 : 0 < binConv s r := binConv_pos_of_mem_Ioo hr0 hr1 hs0 hs1
  have hconv1 : binConv s r < 1 := binConv_lt_one_of_mem_Ioo hr0 hr1 hs0 hs1
  have hd1 : HasDerivAt (fun y : ℝ ↦ (1 - 2 * r) ^ 2 * Real.binEntropy y)
      ((1 - 2 * r) ^ 2 * (Real.log (1 - s) - Real.log s)) s :=
    (Real.hasDerivAt_binEntropy hs0.ne' hs1.ne).const_mul ((1 - 2 * r) ^ 2)
  have hlin : HasDerivAt (fun y : ℝ ↦ binConv y r) (1 - 2 * r) s := by
    have h1 : (fun y : ℝ ↦ binConv y r) = fun y : ℝ ↦ y * (1 - 2 * r) + r := by
      funext y; rw [binConv_def]; ring
    rw [h1]
    simpa using ((hasDerivAt_id s).mul_const (1 - 2 * r)).add_const r
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.binEntropy (binConv y r))
      ((Real.log (1 - binConv s r) - Real.log (binConv s r)) * (1 - 2 * r)) s :=
    (Real.hasDerivAt_binEntropy hconv0.ne' hconv1.ne).comp s hlin
  exact (hd1.sub hd2).congr_deriv (by unfold bscSdpiGapDeriv; ring)

private lemma hasDerivAt_bscSdpiGapDeriv {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 < s)
    (hs1 : s < 1) :
    HasDerivAt (bscSdpiGapDeriv r)
      ((1 - 2 * r) ^ 2 * (1 / (binConv s r * (1 - binConv s r)) - 1 / (s * (1 - s)))) s := by
  have hconv0 : 0 < binConv s r := binConv_pos_of_mem_Ioo hr0 hr1 hs0 hs1
  have hconv1 : binConv s r < 1 := binConv_lt_one_of_mem_Ioo hr0 hr1 hs0 hs1
  have hs1_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hconv1_pos : 0 < 1 - binConv s r := sub_pos.mpr hconv1
  have hlog_s : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y) - Real.log y)
      (-1 / (1 - s) - 1 / s) s := by
    have ha : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) s := (hasDerivAt_id s).const_sub 1
    have hb : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - s)) s :=
      (ha.log hs1_pos.ne').congr_deriv (by ring)
    have hc : HasDerivAt Real.log (1 / s) s := by
      simpa [one_div] using Real.hasDerivAt_log hs0.ne'
    exact hb.sub hc
  have hlin : HasDerivAt (fun y : ℝ ↦ binConv y r) (1 - 2 * r) s := by
    have h1 : (fun y : ℝ ↦ binConv y r) = fun y : ℝ ↦ y * (1 - 2 * r) + r := by
      funext y; rw [binConv_def]; ring
    rw [h1]
    simpa using ((hasDerivAt_id s).mul_const (1 - 2 * r)).add_const r
  have hlog_c : HasDerivAt (fun y : ℝ ↦ Real.log (1 - binConv y r) - Real.log (binConv y r))
      ((-1 / (1 - binConv s r) - 1 / binConv s r) * (1 - 2 * r)) s := by
    have ha : HasDerivAt (fun y : ℝ ↦ 1 - binConv y r) (-(1 - 2 * r)) s := by
      simpa using hlin.const_sub 1
    have hb : HasDerivAt (fun y : ℝ ↦ Real.log (1 - binConv y r))
        (-(1 - 2 * r) / (1 - binConv s r)) s := ha.log hconv1_pos.ne'
    have hc : HasDerivAt (fun y : ℝ ↦ Real.log (binConv y r))
        ((1 - 2 * r) / binConv s r) s := hlin.log hconv0.ne'
    exact (hb.sub hc).congr_deriv (by ring)
  have htot := (hlog_s.const_mul ((1 - 2 * r) ^ 2)).sub (hlog_c.const_mul (1 - 2 * r))
  refine htot.congr_deriv ?_
  have hne1 : s * (1 - s) ≠ 0 := mul_ne_zero hs0.ne' hs1_pos.ne'
  have hne2 : binConv s r * (1 - binConv s r) ≠ 0 := mul_ne_zero hconv0.ne' hconv1_pos.ne'
  field_simp [hs0.ne', hs1_pos.ne', hconv0.ne', hconv1_pos.ne', hne1, hne2]
  ring

private lemma antitoneOn_bscSdpiGapDeriv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    AntitoneOn (bscSdpiGapDeriv r) (Ioo 0 1) := by
  have hcont : ContinuousOn (bscSdpiGapDeriv r) (Ioo 0 1) := by
    intro s ⟨hs0, hs1⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hconv0 : binConv s r ≠ 0 := (binConv_pos_of_mem_Ioo hr0 hr1 hs0 hs1).ne'
    have hconv1 : 1 - binConv s r ≠ 0 :=
      (sub_pos.mpr (binConv_lt_one_of_mem_Ioo hr0 hr1 hs0 hs1)).ne'
    have hs0' : s ≠ 0 := hs0.ne'
    have hs1' : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
    unfold bscSdpiGapDeriv at *
    simp only [binConv_def] at *
    fun_prop (disch := assumption)
  have hdiff : DifferentiableOn ℝ (bscSdpiGapDeriv r) (interior (Ioo 0 1)) := by
    rw [interior_Ioo]
    exact fun s hs ↦
      (hasDerivAt_bscSdpiGapDeriv hr0 hr1 hs.1 hs.2).differentiableAt.differentiableWithinAt
  have hnp : ∀ s ∈ interior (Ioo 0 1), deriv (bscSdpiGapDeriv r) s ≤ 0 := by
    rw [interior_Ioo]
    intro s ⟨hs0, hs1⟩
    rw [(hasDerivAt_bscSdpiGapDeriv hr0 hr1 hs0 hs1).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
    have hpos1 : 0 < s * (1 - s) := mul_pos hs0 (sub_pos.mpr hs1)
    have hle : s * (1 - s) ≤ binConv s r * (1 - binConv s r) := by
      have hdiff_eq := binConv_mul_one_sub_sub s r
      have hnn : 0 ≤ 4 * r * (1 - r) * (s - 1 / 2) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      linarith
    exact sub_nonpos.mpr (one_div_le_one_div_of_le hpos1 hle)
  exact antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) hcont hdiff hnp

private lemma bscSdpiGap_le_add_deriv_mul {r s c : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) :
    bscSdpiGap r s ≤ bscSdpiGap r c + bscSdpiGapDeriv r c * (s - c) := by
  have hcont : Continuous (bscSdpiGap r) := by
    unfold bscSdpiGap
    simp only [binConv_def]
    fun_prop
  rcases lt_trichotomy s c with hsc | rfl | hcs
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (bscSdpiGap r) (bscSdpiGapDeriv r) hsc
      hcont.continuousOn fun z hz ↦
        hasDerivAt_bscSdpiGap hr0 hr1 (hs.1.trans_lt hz.1) (hz.2.trans hc.2)
    have hξ_mem : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt hξ.1, hξ.2.trans hc.2⟩
    have hant := antitoneOn_bscSdpiGapDeriv hr0 hr1 hξ_mem hc hξ.2.le
    have hcs_pos : 0 < c - s := sub_pos.mpr hsc
    rw [eq_div_iff hcs_pos.ne'] at hslope
    have hmul := mul_le_mul_of_nonneg_right hant hcs_pos.le
    linarith
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (bscSdpiGap r) (bscSdpiGapDeriv r) hcs
      hcont.continuousOn fun z hz ↦
        hasDerivAt_bscSdpiGap hr0 hr1 (hc.1.trans hz.1) (hz.2.trans_le hs.2)
    have hξ_mem : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hc.1.trans hξ.1, hξ.2.trans_le hs.2⟩
    have hant := antitoneOn_bscSdpiGapDeriv hr0 hr1 hc hξ_mem hξ.1.le
    have hsc_pos : 0 < s - c := sub_pos.mpr hcs
    rw [eq_div_iff hsc_pos.ne'] at hslope
    have hmul := mul_le_mul_of_nonneg_right hant hsc_pos.le
    linarith

private lemma sum_mul_bscSdpiGap_le {U : Type*} [Fintype U] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (pU : PMF U) (s : U → ℝ) (hs : ∀ u, s u ∈ Icc (0 : ℝ) 1) :
    ∑ u : U, (pU u).toReal * bscSdpiGap r (s u) ≤
      bscSdpiGap r (∑ u : U, (pU u).toReal * s u) := by
  let c : ℝ := ∑ u : U, (pU u).toReal * s u
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun u _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hs u).1
  have hc1 : c ≤ 1 := by
    calc c ≤ ∑ u : U, (pU u).toReal * 1 :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hs u).2 ENNReal.toReal_nonneg
      _ = 1 := by simp [pU.sum_toReal_eq_one]
  rcases eq_or_lt_of_le hc0 with hc_eq0 | hc_pos
  · have hzero : ∀ u : U, (pU u).toReal * s u = 0 := fun u ↦
      le_antisymm ((Finset.single_le_sum (f := fun u' ↦ (pU u').toReal * s u')
        (fun u' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hs u').1)
        (Finset.mem_univ u)).trans_eq hc_eq0.symm)
        (mul_nonneg ENNReal.toReal_nonneg (hs u).1)
    have hterm : ∀ u : U, (pU u).toReal * bscSdpiGap r (s u) =
        (pU u).toReal * bscSdpiGap r 0 := fun u ↦ by
      rcases mul_eq_zero.mp (hzero u) with hpu | hsu
      · simp [hpu]
      · rw [hsu]
    simp_rw [hterm, ← Finset.sum_mul, pU.sum_toReal_eq_one, one_mul]
    rw [show (∑ u : U, (pU u).toReal * s u) = 0 from hc_eq0.symm]
  rcases eq_or_lt_of_le hc1 with hc_eq1 | hc_lt1
  · have hdiff0 : ∑ u : U, (pU u).toReal * (1 - s u) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, pU.sum_toReal_eq_one]
      dsimp [c] at hc_eq1; linarith
    have hone : ∀ u : U, (pU u).toReal * (1 - s u) = 0 := fun u ↦
      le_antisymm ((Finset.single_le_sum (f := fun u' ↦ (pU u').toReal * (1 - s u'))
        (fun u' _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hs u').2))
        (Finset.mem_univ u)).trans_eq hdiff0)
        (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hs u).2))
    have hterm : ∀ u : U, (pU u).toReal * bscSdpiGap r (s u) =
        (pU u).toReal * bscSdpiGap r 1 := fun u ↦ by
      rcases mul_eq_zero.mp (hone u) with hpu | hsu
      · simp [hpu]
      · rw [(sub_eq_zero.mp hsu).symm]
    simp_rw [hterm, ← Finset.sum_mul, pU.sum_toReal_eq_one, one_mul]
    rw [show (∑ u : U, (pU u).toReal * s u) = 1 from hc_eq1]
  · have hbound : ∀ u : U, (pU u).toReal * bscSdpiGap r (s u) ≤
        (pU u).toReal * bscSdpiGap r c +
          bscSdpiGapDeriv r c * ((pU u).toReal * s u - (pU u).toReal * c) := fun u ↦ by
      have h := mul_le_mul_of_nonneg_left
        (bscSdpiGap_le_add_deriv_mul hr0 hr1 (hs u) ⟨hc_pos, hc_lt1⟩)
        (ENNReal.toReal_nonneg (a := pU u))
      have hring : (pU u).toReal * (bscSdpiGap r c + bscSdpiGapDeriv r c * (s u - c)) =
          (pU u).toReal * bscSdpiGap r c +
            bscSdpiGapDeriv r c * ((pU u).toReal * s u - (pU u).toReal * c) := by ring
      rwa [hring] at h
    refine (Finset.sum_le_sum fun u _ ↦ hbound u).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, pU.sum_toReal_eq_one]
    dsimp [c]; ring

/-- **Strong Data Processing Inequality (SDPI) for $\mathrm{BSC}(r)$**: for any Markov chain
$U \xrightarrow{K} X \xrightarrow{\mathrm{BSC}(r)} Y$,
$I(U; Y) \le (1 - 2r)^2 I(U; X)$ (Ahlswede–Gács 1976; Section II, line 329). -/
theorem channelMutualInfo_channelComp_bscCrossover_le {U : Type*} [Fintype U]
    (pU : PMF U) (K : DiscreteChannel U (ZMod 2)) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    channelMutualInfo pU (channelComp K (bscCrossover r hr0 hr1)) ≤
      (1 - 2 * r) ^ 2 * channelMutualInfo pU K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [channelMutualInfo_channelComp]
  simp_rw [channelMutualInfo_bscCrossover]
  rw [channelMutualInfo_def, pmfShannonEntropyReal_zmod2]
  simp_rw [pmfShannonEntropyReal_zmod2 (K _)]
  let s : U → ℝ := fun u ↦ (K u 1).toReal
  have hs_bar : (channelOutputPMF pU K 1).toReal = ∑ u : U, (pU u).toReal * s u :=
    toReal_channelOutputPMF_apply pU K 1
  have hjensen := sum_mul_bscSdpiGap_le hr0 hr1 pU s fun u ↦ pmf_zmod2_toReal_mem_Icc (K u) 1
  rw [← hs_bar] at hjensen
  have hdiv := div_le_div_of_nonneg_right hjensen hlog2.le
  have hgap_bar : bscSdpiGap r (channelOutputPMF pU K 1).toReal / Real.log 2 =
      (1 - 2 * r) ^ 2 * (Real.binEntropy (channelOutputPMF pU K 1).toReal / Real.log 2) -
        binEntropy2 (binConv (channelOutputPMF pU K 1).toReal r) := by
    unfold bscSdpiGap
    rw [binEntropy2_eq_binEntropy_div_log_two, sub_div, mul_div_assoc]
  have hgap_sum : (∑ u : U, (pU u).toReal * bscSdpiGap r (s u)) / Real.log 2 =
      (1 - 2 * r) ^ 2 * ((∑ u : U, (pU u).toReal * Real.binEntropy (s u)) / Real.log 2) -
        ∑ u : U, (pU u).toReal * binEntropy2 (binConv (s u) r) := by
    unfold bscSdpiGap
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div,
      binEntropy2_eq_binEntropy_div_log_two]
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun u _ ↦ by ring
    · exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hconst : ∑ u : U, (pU u).toReal * (binEntropy2 (binConv (s u) r) - binEntropy2 r) =
      (∑ u : U, (pU u).toReal * binEntropy2 (binConv (s u) r)) - binEntropy2 r := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pU.sum_toReal_eq_one, one_mul]
  change (binEntropy2 (binConv (channelOutputPMF pU K 1).toReal r) - binEntropy2 r) -
      ∑ u : U, (pU u).toReal * (binEntropy2 (binConv (s u) r) - binEntropy2 r) ≤
    (1 - 2 * r) ^ 2 * ((Real.binEntropy (channelOutputPMF pU K 1).toReal -
      ∑ u : U, (pU u).toReal * Real.binEntropy (s u)) / Real.log 2)
  rw [hconst, sub_div, mul_sub]
  linarith

/-- **Strong Data Processing Inequality (SDPI) for $\mathrm{BSC}^{(t)}$**: for any Markov chain
$U \xrightarrow{K} X \xrightarrow{\mathrm{BSC}^{(t)}} Y$,
$I(U; Y) \le \eta_t I(U; X)$ (Section II, line 329). -/
theorem channelMutualInfo_channelComp_bscChannel_le {U : Type*} [Fintype U]
    (pU : PMF U) (K : DiscreteChannel U (ZMod 2)) (t : ℝ) :
    channelMutualInfo pU (channelComp K (bscChannel t)) ≤
      bscSdpiCoeff t * channelMutualInfo pU K := by
  exact channelMutualInfo_channelComp_bscCrossover_le pU K (invBinEntropy2 (1 - t))
    (invBinEntropy2_nonneg _) (invBinEntropy2_le_one _)

/-- A binary symmetric channel with capacity $t \in [0, 1]$ is more noisy than a binary erasure
channel with capacity $t_1 \ge \eta_t$ (Section I, line 176 & line 189). -/
theorem isMoreNoisy_bscChannel_becChannel {t t₁ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (hη : bscSdpiCoeff t ≤ t₁) :
    IsMoreNoisy (bscChannel t) (becChannel t₁ ht₁0 ht₁1) := by
  intro n pU K
  calc channelMutualInfo pU (channelComp K (bscChannel t))
      ≤ bscSdpiCoeff t * channelMutualInfo pU K :=
        channelMutualInfo_channelComp_bscChannel_le pU K t
    _ ≤ t₁ * channelMutualInfo pU K :=
        mul_le_mul_of_nonneg_right hη (channelMutualInfo_nonneg pU K)
    _ = channelMutualInfo pU (channelComp K (becChannel t₁ ht₁0 ht₁1)) :=
        (channelMutualInfo_channelComp_becChannel pU K t₁ ht₁0 ht₁1).symm

end Papers.arxiv_2401_14710

end
