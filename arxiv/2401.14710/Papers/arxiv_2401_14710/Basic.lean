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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Preliminaries: Binary Entropy Inversion, BSC/BEC/Erasure Channels, and SDPI

This module formalizes the foundational definitions and analytical/information-theoretic lemmas of
Sections I and II of Uri Erez, Or Ordentlich, and Shlomo Shamai (Shitz), *Lower Bounds on Mutual
Information for Linear Codes Transmitted over Binary Input Channels, and for Information Combining*
(`arXiv:2401.14710v1`):

1. **Base-$2$ binary entropy $h(p)$, inverse $h^{-1}$, $\eta_t$, and $\alpha_t$**:
   - `binEntropy2` ($h(p) = -p \log_2 p - (1-p) \log_2(1-p)$ via `Real.qaryEntropyBase 2`),
   - `invBinEntropy2` ($h^{-1} : [0, 1] \to [0, 1/2]$),
   - `bscSdpiCoeff` ($\eta_t = (1 - 2 h^{-1}(1 - t))^2$, Eq. (6)) and
     `bscCapSdpiRatio` ($\alpha_t = t / \eta_t$, Eq. (7)),
   - exact capacity-SDPI inversion $t = 1 - h((1 - \sqrt{\eta_t}) / 2)$ and
     $\eta_{1 - h((1 - \sqrt{R}) / 2)} = R$,
   - analytical bounds $t \le \eta_t$, $\alpha_t \le 1$ on $[0, 1]$, and
     $\alpha_t > \frac{\log_2 e}{2}$ on $(0, 1]$.
2. **Binary convolution and Mrs. Gerber's Lemma functions**:
   - `binConv` ($a \star b = a(1-b) + b(1-a)$), `mglPhi` ($\varphi_t(x)$),
     `mglPsi` ($\psi_t(x) = \varphi_t(x) - (1-t)$), and `mglPsiEnvelope` ($\bar{\psi}_t(x) = t x$).
3. **Erasure, BEC, and BSC channels on canonical `PaperLib` carriers**:
   - `erasureChannel`
     ($\mathrm{EC}_e : \mathcal{X} \to \mathrm{PMF}(\mathrm{Option}\,\mathcal{X})$),
   - `becChannel` (binary erasure channel of capacity $t$),
   - `bscCrossover` and `bscChannel` (binary symmetric channel of crossover probability $p$ and of
     capacity $t$), together with the equivalence to `InformationTheory.binarySymmetricChannel`,
   - $n$-fold memoryless mutual information `becMutualInfo` ($I_{\mathrm{BEC}}^{(t)}(X^n; Y^n)$)
     and `bscMutualInfo` ($I_{\mathrm{BSC}}^{(t)}(X^n; Y^n)$).
4. **Channel comparison orders and Strong Data Processing Inequality (SDPI)**:
   - `IsDegraded`, `IsMoreNoisy`, `IsLessCapable`, their hierarchy (`IsDegraded.isMoreNoisy`,
     `IsMoreNoisy.isLessCapable`),
   - erasure channel Markov scaling $I(U; \mathrm{EC}_e(X)) = (1 - e) I(U; X)$,
   - BSC Strong Data Processing Inequality $I(U; \mathrm{BSC}_t(X)) \le \eta_t I(U; X)$ and
     `isMoreNoisy_bscChannel_becChannel`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti

namespace Papers.arxiv_2401_14710

/-! ### Section 1: Base-2 binary entropy $h(p)$ and its inverse $h^{-1}$ on $[0, 1/2]$ -/

/-- Base-$2$ binary entropy function $h(p) = -p \log_2 p - (1-p)\log_2(1-p)$, defined as the
canonical `Real.qaryEntropyBase 2 p`. -/
def binEntropy2 (p : ℝ) : ℝ := Real.qaryEntropyBase 2 p

/-- Definitional unfolding of `binEntropy2`. -/
lemma binEntropy2_def (p : ℝ) : binEntropy2 p = Real.qaryEntropyBase 2 p := rfl

/-- Expression of `binEntropy2` in terms of `Real.binEntropy` and `Real.log 2`. -/
theorem binEntropy2_eq_binEntropy_div_log_two (p : ℝ) :
    binEntropy2 p = Real.binEntropy p / Real.log 2 := by
  rw [binEntropy2_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]

/-- Expression of `binEntropy2` in base-$2$ logarithms `Real.logb 2`. -/
theorem binEntropy2_eq_logb (p : ℝ) :
    binEntropy2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropy2_def, Real.qaryEntropyBase_eq_logb]
  norm_num

@[simp] theorem binEntropy2_zero : binEntropy2 0 = 0 := Real.qaryEntropyBase_zero 2

@[simp] theorem binEntropy2_one : binEntropy2 1 = 0 := by
  rw [binEntropy2_eq_binEntropy_div_log_two, Real.binEntropy_one, zero_div]

theorem binEntropy2_half : binEntropy2 (1 / 2) = 1 := Real.qaryEntropyBase_two_half

theorem binEntropy2_one_sub (p : ℝ) : binEntropy2 (1 - p) = binEntropy2 p := by
  rw [binEntropy2_eq_binEntropy_div_log_two, binEntropy2_eq_binEntropy_div_log_two,
    Real.binEntropy_one_sub]

theorem binEntropy2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropy2 p :=
  Real.qaryEntropyBase_nonneg 2 hp0 hp1

theorem binEntropy2_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binEntropy2 p ≤ 1 :=
  Real.qaryEntropyBase_le_one (by decide) hp0 hp1

theorem binEntropy2_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hne : p ≠ 1 / 2) :
    binEntropy2 p < 1 := by
  have h := Real.qaryEntropyBase_lt_one (q := 2) (by decide) hp0 hp1
  norm_num at h
  exact h hne

@[fun_prop] theorem binEntropy2_continuous : Continuous binEntropy2 :=
  Real.qaryEntropyBase_continuous 2

theorem binEntropy2_strictMonoOn : StrictMonoOn binEntropy2 (Icc 0 (1 / 2)) := by
  have h := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  norm_num at h
  exact h

theorem binEntropy2_strictAntiOn : StrictAntiOn binEntropy2 (Icc (1 / 2) 1) := by
  have h := Real.qaryEntropyBase_strictAntiOn (q := 2) (by decide)
  norm_num at h
  exact h

theorem strictConcaveOn_binEntropy2 : StrictConcaveOn ℝ (Icc 0 1) binEntropy2 :=
  Real.strictConcaveOn_qaryEntropyBase (by decide)

/-- Every value $y \in [0, 1]$ is attained by `binEntropy2` at some $p \in [0, 1/2]$. -/
theorem exists_binEntropy2_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ p ∈ Icc (0 : ℝ) (1 / 2), binEntropy2 p = y := by
  have hcont : ContinuousOn binEntropy2 (Icc 0 (1 / 2)) := binEntropy2_continuous.continuousOn
  have hsub : Icc (binEntropy2 0) (binEntropy2 (1 / 2)) ⊆ binEntropy2 '' Icc 0 (1 / 2) :=
    intermediate_value_Icc (by norm_num) hcont
  rw [binEntropy2_zero, binEntropy2_half] at hsub
  exact hsub ⟨hy0, hy1⟩

/-- Inverse binary entropy function $h^{-1} : \mathbb{R} \to [0, 1/2]$, returning for $y \in [0, 1]$
the unique $p \in [0, 1/2]$ such that $h(p) = y$ (and clamped to $0$ for $y < 0$ and $1/2$ for
$y > 1$). -/
def invBinEntropy2 (y : ℝ) : ℝ :=
  if hy0 : 0 ≤ y then
    if hy1 : y ≤ 1 then Classical.choose (exists_binEntropy2_eq hy0 hy1)
    else 1 / 2
  else 0

theorem invBinEntropy2_mem_Icc (y : ℝ) : invBinEntropy2 y ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold invBinEntropy2
  split_ifs with hy0 hy1
  · exact (Classical.choose_spec (exists_binEntropy2_eq hy0 hy1)).1
  · constructor <;> norm_num
  · constructor <;> norm_num

theorem invBinEntropy2_nonneg (y : ℝ) : 0 ≤ invBinEntropy2 y := (invBinEntropy2_mem_Icc y).1

theorem invBinEntropy2_le_half (y : ℝ) : invBinEntropy2 y ≤ 1 / 2 := (invBinEntropy2_mem_Icc y).2

theorem invBinEntropy2_le_one (y : ℝ) : invBinEntropy2 y ≤ 1 :=
  (invBinEntropy2_le_half y).trans (by norm_num)

/-- Right-inverse identity $h(h^{-1}(y)) = y$ for $y \in [0, 1]$. -/
@[simp] theorem binEntropy2_invBinEntropy2 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binEntropy2 (invBinEntropy2 y) = y := by
  unfold invBinEntropy2
  split_ifs
  exact (Classical.choose_spec (exists_binEntropy2_eq hy0 hy1)).2

/-- Left-inverse identity $h^{-1}(h(p)) = p$ for $p \in [0, 1/2]$. -/
theorem invBinEntropy2_binEntropy2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    invBinEntropy2 (binEntropy2 p) = p := by
  have hp_one : p ≤ 1 := hp1.trans (by norm_num)
  have hy0 : 0 ≤ binEntropy2 p := binEntropy2_nonneg hp0 hp_one
  have hy1 : binEntropy2 p ≤ 1 := binEntropy2_le_one hp0 hp_one
  exact binEntropy2_strictMonoOn.injOn (invBinEntropy2_mem_Icc _) ⟨hp0, hp1⟩
    (binEntropy2_invBinEntropy2 hy0 hy1)

@[simp] theorem invBinEntropy2_zero : invBinEntropy2 0 = 0 := by
  conv_lhs => rw [← binEntropy2_zero]
  exact invBinEntropy2_binEntropy2 le_rfl (by norm_num)

@[simp] theorem invBinEntropy2_one : invBinEntropy2 1 = 1 / 2 := by
  conv_lhs => rw [← binEntropy2_half]
  exact invBinEntropy2_binEntropy2 (by norm_num) le_rfl

/-- Strict monotonicity of $h^{-1}$ on $[0, 1]$. -/
theorem invBinEntropy2_strictMonoOn : StrictMonoOn invBinEntropy2 (Icc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra! hle
  have hmono := binEntropy2_strictMonoOn.monotoneOn
    (invBinEntropy2_mem_Icc y₂) (invBinEntropy2_mem_Icc y₁) hle
  rw [binEntropy2_invBinEntropy2 hy₂.1 hy₂.2, binEntropy2_invBinEntropy2 hy₁.1 hy₁.2] at hmono
  linarith

theorem invBinEntropy2_monoOn : MonotoneOn invBinEntropy2 (Icc 0 1) :=
  invBinEntropy2_strictMonoOn.monotoneOn

/-! ### Section 2: BSC SDPI coefficient $\eta_t$, ratio $\alpha_t$, and analytical bounds -/

/-- The strong data processing inequality (SDPI) coefficient of a binary symmetric channel with
capacity $t \in [0, 1]$ (Eq. (6)): $\eta_t = (1 - 2 h^{-1}(1 - t))^2$. -/
def bscSdpiCoeff (t : ℝ) : ℝ := (1 - 2 * invBinEntropy2 (1 - t)) ^ 2

lemma bscSdpiCoeff_def (t : ℝ) : bscSdpiCoeff t = (1 - 2 * invBinEntropy2 (1 - t)) ^ 2 := rfl

/-- The capacity-to-SDPI ratio $\alpha_t = t / \eta_t$ for a BSC of capacity $t$ (Eq. (7)). -/
def bscCapSdpiRatio (t : ℝ) : ℝ := t / bscSdpiCoeff t

lemma bscCapSdpiRatio_def (t : ℝ) : bscCapSdpiRatio t = t / bscSdpiCoeff t := rfl

@[simp] theorem bscSdpiCoeff_zero : bscSdpiCoeff 0 = 0 := by
  simp [bscSdpiCoeff_def]

@[simp] theorem bscSdpiCoeff_one : bscSdpiCoeff 1 = 1 := by
  simp [bscSdpiCoeff_def]

@[simp] theorem bscCapSdpiRatio_one : bscCapSdpiRatio 1 = 1 := by
  simp [bscCapSdpiRatio_def]

theorem bscSdpiCoeff_nonneg (t : ℝ) : 0 ≤ bscSdpiCoeff t := sq_nonneg _

theorem bscSdpiCoeff_le_one (t : ℝ) : bscSdpiCoeff t ≤ 1 := by
  rw [bscSdpiCoeff_def]
  have h0 := invBinEntropy2_nonneg (1 - t)
  have h1 := invBinEntropy2_le_half (1 - t)
  nlinarith

theorem bscSdpiCoeff_mem_Icc (t : ℝ) : bscSdpiCoeff t ∈ Icc (0 : ℝ) 1 :=
  ⟨bscSdpiCoeff_nonneg t, bscSdpiCoeff_le_one t⟩

theorem sqrt_bscSdpiCoeff (t : ℝ) :
    Real.sqrt (bscSdpiCoeff t) = 1 - 2 * invBinEntropy2 (1 - t) := by
  rw [bscSdpiCoeff_def, Real.sqrt_sq]
  linarith [invBinEntropy2_le_half (1 - t)]

/-- Closed-form inversion of $\eta_t$: for $t \in [0, 1]$,
$t = 1 - h((1 - \sqrt{\eta_t}) / 2)$. -/
theorem eq_one_sub_binEntropy2_of_bscSdpiCoeff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - binEntropy2 ((1 - Real.sqrt (bscSdpiCoeff t)) / 2) = t := by
  rw [sqrt_bscSdpiCoeff]
  have harg : (1 - (1 - 2 * invBinEntropy2 (1 - t))) / 2 = invBinEntropy2 (1 - t) := by ring
  rw [harg, binEntropy2_invBinEntropy2 (by linarith) (by linarith)]
  ring

/-- For any rate $R \in [0, 1]$, choosing $t^* = 1 - h((1 - \sqrt{R}) / 2)$ yields
$\eta_{t^*} = R$ (used in the proof of Theorem 3). -/
theorem bscSdpiCoeff_one_sub_binEntropy2 {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    bscSdpiCoeff (1 - binEntropy2 ((1 - Real.sqrt R) / 2)) = R := by
  have hs0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have hs1 : Real.sqrt R ≤ 1 := Real.sqrt_le_one.mpr hR1
  have hp0 : 0 ≤ (1 - Real.sqrt R) / 2 := by linarith
  have hp1 : (1 - Real.sqrt R) / 2 ≤ 1 / 2 := by linarith
  rw [bscSdpiCoeff_def, sub_sub_cancel, invBinEntropy2_binEntropy2 hp0 hp1]
  have halg : 1 - 2 * ((1 - Real.sqrt R) / 2) = Real.sqrt R := by ring
  rw [halg, Real.sq_sqrt hR0]

theorem bscSdpiCoeff_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : 0 < bscSdpiCoeff t := by
  rw [bscSdpiCoeff_def]
  have hlt : invBinEntropy2 (1 - t) < 1 / 2 := by
    rw [← invBinEntropy2_one]
    exact invBinEntropy2_strictMonoOn ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith)
  have hpos : 0 < 1 - 2 * invBinEntropy2 (1 - t) := by linarith
  exact sq_pos_of_pos hpos

theorem bscSdpiCoeff_strictMonoOn : StrictMonoOn bscSdpiCoeff (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ ht
  rw [bscSdpiCoeff_def, bscSdpiCoeff_def]
  have hlt : invBinEntropy2 (1 - t₂) < invBinEntropy2 (1 - t₁) :=
    invBinEntropy2_strictMonoOn ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
      ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith)
  have h2 : 0 ≤ 1 - 2 * invBinEntropy2 (1 - t₁) := by linarith [invBinEntropy2_le_half (1 - t₁)]
  have hdiff : 1 - 2 * invBinEntropy2 (1 - t₁) < 1 - 2 * invBinEntropy2 (1 - t₂) := by linarith
  nlinarith

theorem bscSdpiCoeff_monoOn : MonotoneOn bscSdpiCoeff (Icc 0 1) :=
  bscSdpiCoeff_strictMonoOn.monotoneOn

/-! #### Calculus proof of $\frac{\log_2 e}{2} < \alpha_t \le 1$ and $t \le \eta_t$ -/

private def phiNat (x : ℝ) : ℝ :=
  (1 + x) / 2 * Real.log (1 + x) + (1 - x) / 2 * Real.log (1 - x)

private lemma phiNat_zero : phiNat 0 = 0 := by simp [phiNat]

private lemma phiNat_one : phiNat 1 = Real.log 2 := by
  unfold phiNat; norm_num

private lemma continuous_phiNat : Continuous phiNat := by
  have hc1 : Continuous (fun y : ℝ ↦ (1 + y) * Real.log (1 + y)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have hc2 : Continuous (fun y : ℝ ↦ (1 - y) * Real.log (1 - y)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hsum : Continuous (fun y : ℝ ↦
      (1 + y) * Real.log (1 + y) / 2 + (1 - y) * Real.log (1 - y) / 2) :=
    (hc1.div_const 2).add (hc2.div_const 2)
  exact hsum.congr fun y ↦ by unfold phiNat; ring

private lemma phiNat_eq_log_two_mul_one_sub_binEntropy2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    phiNat x = Real.log 2 * (1 - binEntropy2 ((1 - x) / 2)) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binEntropy2_eq_binEntropy_div_log_two, mul_sub, mul_one, mul_div_cancel₀ _ hlog2,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, phiNat]
  have hsub : 1 - (1 - x) / 2 = (1 + x) / 2 := by ring
  rw [hsub]
  rcases eq_or_lt_of_le hx1 with rfl | hlt1
  · norm_num
  · have hpos1 : 0 < 1 - x := sub_pos.mpr hlt1
    have hpos2 : 0 < 1 + x := by linarith
    rw [Real.log_div hpos1.ne' (by norm_num), Real.log_div hpos2.ne' (by norm_num)]
    ring

private lemma hasDerivAt_log_one_add {x : ℝ} (h1 : 0 < 1 + x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
  have ha : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have hc : HasDerivAt (Real.log ∘ fun y : ℝ ↦ 1 + y) ((1 + x)⁻¹ * 1) x :=
    (Real.hasDerivAt_log h1.ne').comp x ha
  exact hc.congr_deriv (by ring)

private lemma hasDerivAt_log_one_sub {x : ℝ} (h2 : 0 < 1 - x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := by
  have ha : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hc : HasDerivAt (Real.log ∘ fun y : ℝ ↦ 1 - y) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h2.ne').comp x ha
  exact hc.congr_deriv (by ring)

private lemma hasDerivAt_phiNat {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt phiNat ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have hb1 : HasDerivAt (fun y : ℝ ↦ (1 + y) / 2) (1 / 2) x :=
    ((hasDerivAt_id x).const_add 1).div_const 2
  have hb2 : HasDerivAt (fun y : ℝ ↦ (1 - y) / 2) (-1 / 2) x := by
    simpa [neg_div] using ((hasDerivAt_id x).const_sub 1).div_const 2
  have hd1 := hb1.mul (hasDerivAt_log_one_add h1)
  have hd2 := hb2.mul (hasDerivAt_log_one_sub h2)
  have hsum : HasDerivAt (fun y : ℝ ↦
      (1 + y) / 2 * Real.log (1 + y) + (1 - y) / 2 * Real.log (1 - y))
      ((1 / 2 * Real.log (1 + x) + (1 + x) / 2 * (1 / (1 + x))) +
        (-1 / 2 * Real.log (1 - x) + (1 - x) / 2 * (-1 / (1 - x)))) x := hd1.add hd2
  refine hsum.congr_deriv ?_
  field_simp [h1.ne', h2.ne']
  ring

private lemma hasDerivAt_phiNat_deriv {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt (fun y : ℝ ↦ (Real.log (1 + y) - Real.log (1 - y)) / 2)
      (1 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have hsub := ((hasDerivAt_log_one_add h1).sub (hasDerivAt_log_one_sub h2)).div_const 2
  refine hsub.congr_deriv ?_
  have hprod : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring
  have hne : 1 - x ^ 2 ≠ 0 := by rw [← hprod]; exact mul_ne_zero h1.ne' h2.ne'
  field_simp [h1.ne', h2.ne', hne]
  ring

private lemma half_sq_lt_phiNat {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ 2 / 2 < phiNat x := by
  let g1 : ℝ → ℝ := fun y ↦ (Real.log (1 + y) - Real.log (1 - y)) / 2 - y
  have hg1_pos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < g1 y := by
    intro y ⟨hy0, hy1⟩
    have hcont : ContinuousOn g1 (Icc 0 y) := by
      intro z ⟨hz0, hzy⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : 1 + z ≠ 0 := by linarith
      have h2 : 1 - z ≠ 0 := by linarith
      dsimp [g1]; fun_prop (disch := assumption)
    have hderiv : ∀ z ∈ interior (Icc 0 y), HasDerivAt g1 (1 / (1 - z ^ 2) - 1) z := by
      intro z hz
      rw [interior_Icc] at hz
      exact (hasDerivAt_phiNat_deriv (by linarith [hz.1])
        (by linarith [hz.2])).sub (hasDerivAt_id z)
    have hpos : ∀ z ∈ interior (Icc 0 y), 0 < deriv g1 z := by
      intro z hz
      rw [(hderiv z hz).deriv]
      rw [interior_Icc] at hz
      have hz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have hlt : 1 - z ^ 2 < 1 := by nlinarith [hz.1]
      rw [sub_pos, one_lt_div hz2]
      exact hlt
    have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 y) hcont hpos
    have hg10 : g1 0 = 0 := by simp [g1]
    simpa [hg10] using hsm ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0
  let g0 : ℝ → ℝ := fun y ↦ phiNat y - y ^ 2 / 2
  have hcont0 : ContinuousOn g0 (Icc 0 x) :=
    (continuous_phiNat.sub ((continuous_pow 2).div_const 2)).continuousOn
  have hderiv0 : ∀ z ∈ interior (Icc 0 x), HasDerivAt g0 (g1 z) z := by
    intro z hz
    rw [interior_Icc] at hz
    have hd_sq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) z z := by
      convert (hasDerivAt_pow 2 z).div_const 2 using 1; ring
    exact (hasDerivAt_phiNat (by linarith [hz.1]) (by linarith [hz.2, hx1])).sub hd_sq
  have hpos0 : ∀ z ∈ interior (Icc 0 x), 0 < deriv g0 z := by
    intro z hz
    rw [(hderiv0 z hz).deriv]
    rw [interior_Icc] at hz
    exact hg1_pos z ⟨hz.1, hz.2.trans_le hx1⟩
  have hsm0 := strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont0 hpos0
  have hg00 : g0 0 = 0 := by simp [g0, phiNat_zero]
  have hlt := hsm0 ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  dsimp [g0] at hlt hg00
  linarith

private lemma phiNat_le_log_two_mul_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    phiNat x ≤ Real.log 2 * x ^ 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [phiNat_zero]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · simp [phiNat_one]
  let dPhi : ℝ → ℝ := fun y ↦ (Real.log (1 + y) - Real.log (1 - y)) / 2
  let q : ℝ → ℝ := fun y ↦ y * dPhi y - 2 * phiNat y
  let dq : ℝ → ℝ := fun y ↦ y / (1 - y ^ 2) - dPhi y
  have hdq_nonneg : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ dq y := by
    intro y ⟨hy0, hy1⟩
    have hcont : ContinuousOn dq (Icc 0 y) := by
      intro z ⟨hz0, hzy⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : 1 + z ≠ 0 := by linarith
      have h2 : 1 - z ≠ 0 := by linarith
      have h3 : 1 - z ^ 2 ≠ 0 := by nlinarith
      dsimp [dq, dPhi]; fun_prop (disch := assumption)
    have hderiv : ∀ z ∈ interior (Icc 0 y),
        HasDerivAt dq (2 * z ^ 2 / (1 - z ^ 2) ^ 2) z := by
      intro z hz
      rw [interior_Icc] at hz
      have hz2 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
      have hnum : HasDerivAt (fun w : ℝ ↦ w) 1 z := hasDerivAt_id z
      have hden : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-2 * z) z := by
        convert (hasDerivAt_pow 2 z).const_sub 1 using 1; ring
      have hquot : HasDerivAt (fun w : ℝ ↦ w / (1 - w ^ 2))
          ((1 * (1 - z ^ 2) - z * (-2 * z)) / (1 - z ^ 2) ^ 2) z :=
        hnum.div hden hz2
      convert hquot.sub (hasDerivAt_phiNat_deriv (by linarith [hz.1]) (by linarith [hz.2])) using 1
      field_simp [hz2]
      ring
    have hdiff : DifferentiableOn ℝ dq (interior (Icc 0 y)) := fun z hz ↦
      (hderiv z hz).differentiableAt.differentiableWithinAt
    have hnn : ∀ z ∈ interior (Icc 0 y), 0 ≤ deriv dq z := by
      intro z hz
      rw [(hderiv z hz).deriv]
      positivity
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 y) hcont hdiff hnn
    have hdq0 : dq 0 = 0 := by simp [dq, dPhi]
    simpa [hdq0] using hm ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0.le
  have hq_nonneg : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ q y := by
    intro y ⟨hy0, hy1⟩
    have hcont : ContinuousOn q (Icc 0 y) := by
      intro z ⟨hz0, hzy⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : 1 + z ≠ 0 := by linarith
      have h2 : 1 - z ≠ 0 := by linarith
      dsimp [q, dPhi, phiNat]; fun_prop (disch := assumption)
    have hderiv : ∀ z ∈ interior (Icc 0 y), HasDerivAt q (dq z) z := by
      intro z hz
      rw [interior_Icc] at hz
      have h1 : -1 < z := by linarith [hz.1]
      have h2 : z < 1 := by linarith [hz.2]
      have hmul : HasDerivAt (fun w : ℝ ↦ w * dPhi w)
          (1 * dPhi z + z * (1 / (1 - z ^ 2))) z :=
        (hasDerivAt_id z).mul (hasDerivAt_phiNat_deriv h1 h2)
      have hsub := hmul.sub ((hasDerivAt_phiNat h1 h2).const_mul 2)
      convert hsub using 1
      dsimp [dq, dPhi]
      ring
    have hdiff : DifferentiableOn ℝ q (interior (Icc 0 y)) := fun z hz ↦
      (hderiv z hz).differentiableAt.differentiableWithinAt
    have hnn : ∀ z ∈ interior (Icc 0 y), 0 ≤ deriv q z := by
      intro z hz
      rw [(hderiv z hz).deriv]
      rw [interior_Icc] at hz
      exact hdq_nonneg z ⟨hz.1, hz.2.trans hy1⟩
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 y) hcont hdiff hnn
    have hq0 : q 0 = 0 := by simp [q, dPhi, phiNat_zero]
    simpa [hq0] using hm ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0.le
  let r : ℝ → ℝ := fun y ↦ phiNat y / y ^ 2
  have hcontr : ContinuousOn r (Icc x 1) := by
    intro z ⟨hzx, hz1⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hz_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    exact continuous_phiNat.continuousAt.div ((continuous_pow 2).continuousAt) hz_ne
  have hderivr : ∀ z ∈ interior (Icc x 1), HasDerivAt r (q z / z ^ 3) z := by
    intro z hz
    rw [interior_Icc] at hz
    have hz_pos : 0 < z := hx_pos.trans hz.1
    have hquot := (hasDerivAt_phiNat (by linarith) hz.2).div (hasDerivAt_pow 2 z)
      (pow_ne_zero 2 hz_pos.ne')
    refine hquot.congr_deriv ?_
    dsimp [q, dPhi]
    field_simp [hz_pos.ne']
  have hdiffr : DifferentiableOn ℝ r (interior (Icc x 1)) := fun z hz ↦
    (hderivr z hz).differentiableAt.differentiableWithinAt
  have hnnr : ∀ z ∈ interior (Icc x 1), 0 ≤ deriv r z := by
    intro z hz
    rw [(hderivr z hz).deriv]
    rw [interior_Icc] at hz
    have hz_pos : 0 < z := hx_pos.trans hz.1
    exact div_nonneg (hq_nonneg z ⟨hz_pos, hz.2⟩) (by positivity)
  have hmr := monotoneOn_of_deriv_nonneg (convex_Icc x 1) hcontr hdiffr hnnr
  have hle := hmr ⟨le_rfl, hx_lt.le⟩ ⟨hx_lt.le, le_rfl⟩ hx_lt.le
  dsimp [r] at hle
  rw [phiNat_one, one_pow, div_one, div_le_iff₀ (pow_pos hx_pos 2)] at hle
  exact hle

/-- For all $t \in [0, 1]$, the BSC capacity is bounded above by its SDPI coefficient:
$t \le \eta_t$ (Section II, line 227). -/
theorem le_bscSdpiCoeff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ bscSdpiCoeff t := by
  let x : ℝ := 1 - 2 * invBinEntropy2 (1 - t)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [invBinEntropy2_le_half (1 - t)]
  have hx1 : x ≤ 1 := by dsimp [x]; linarith [invBinEntropy2_nonneg (1 - t)]
  have hphi := phiNat_le_log_two_mul_sq hx0 hx1
  rw [phiNat_eq_log_two_mul_one_sub_binEntropy2 hx0 hx1] at hphi
  have harg : (1 - x) / 2 = invBinEntropy2 (1 - t) := by dsimp [x]; ring
  rw [harg, binEntropy2_invBinEntropy2 (by linarith) (by linarith), sub_sub_cancel] at hphi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact le_of_mul_le_mul_left hphi hlog2

/-- For all $t \in (0, 1]$, the capacity-to-SDPI ratio satisfies $\alpha_t \le 1$
(Section II, line 227; at $t = 0$, $\eta_0 = 0$ makes $t / \eta_t$ indeterminate). -/
theorem bscCapSdpiRatio_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : bscCapSdpiRatio t ≤ 1 := by
  rw [bscCapSdpiRatio_def]
  exact (div_le_one (bscSdpiCoeff_pos ht0 ht1)).mpr (le_bscSdpiCoeff ht0.le ht1)

/-- For all $t \in (0, 1]$, $\alpha_t > \frac{\log_2(e)}{2}$ (Section II, line 229). -/
theorem half_logb_exp_lt_bscCapSdpiRatio {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.logb 2 (Real.exp 1) / 2 < bscCapSdpiRatio t := by
  let x : ℝ := 1 - 2 * invBinEntropy2 (1 - t)
  have hx_sq : x ^ 2 = bscSdpiCoeff t := rfl
  have hx_pos : 0 < x := by
    have h0 : 0 ≤ x := by dsimp [x]; linarith [invBinEntropy2_le_half (1 - t)]
    have hsq_pos : 0 < x ^ 2 := hx_sq ▸ bscSdpiCoeff_pos ht0 ht1
    nlinarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith [invBinEntropy2_nonneg (1 - t)]
  have hphi := half_sq_lt_phiNat hx_pos hx1
  rw [phiNat_eq_log_two_mul_one_sub_binEntropy2 hx_pos.le hx1] at hphi
  have harg : (1 - x) / 2 = invBinEntropy2 (1 - t) := by dsimp [x]; ring
  rw [harg, binEntropy2_invBinEntropy2 (by linarith) (by linarith), sub_sub_cancel, hx_sq] at hphi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heta_pos : 0 < bscSdpiCoeff t := bscSdpiCoeff_pos ht0 ht1
  rw [bscCapSdpiRatio_def, Real.logb, Real.log_exp, div_div,
    div_lt_div_iff₀ (mul_pos hlog2 two_pos) heta_pos]
  linarith

/-- For all $t \in (0, 1]$, the capacity-to-SDPI ratio satisfies $0 \le \alpha_t$. -/
theorem bscCapSdpiRatio_nonneg {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : 0 ≤ bscCapSdpiRatio t :=
  div_nonneg ht0.le (bscSdpiCoeff_pos ht0 ht1).le

/-! ### Section 3: Binary convolution $a \star b$ and Mrs. Gerber's Lemma functions -/

/-- Binary convolution $a \star b = a(1 - b) + b(1 - a)$ for $a, b \in \mathbb{R}$ (Remark 2). -/
def binConv (a b : ℝ) : ℝ := a * (1 - b) + b * (1 - a)

lemma binConv_def (a b : ℝ) : binConv a b = a * (1 - b) + b * (1 - a) := rfl

theorem binConv_comm (a b : ℝ) : binConv a b = binConv b a := by unfold binConv; ring

@[simp] theorem binConv_zero_left (b : ℝ) : binConv 0 b = b := by unfold binConv; ring

@[simp] theorem binConv_zero_right (a : ℝ) : binConv a 0 = a := by unfold binConv; ring

@[simp] theorem binConv_one_left (b : ℝ) : binConv 1 b = 1 - b := by unfold binConv; ring

@[simp] theorem binConv_one_right (a : ℝ) : binConv a 1 = 1 - a := by unfold binConv; ring

theorem binConv_half_left (b : ℝ) : binConv (1 / 2) b = 1 / 2 := by unfold binConv; ring

theorem binConv_half_right (a : ℝ) : binConv a (1 / 2) = 1 / 2 := by unfold binConv; ring

theorem one_sub_two_mul_binConv (a b : ℝ) :
    1 - 2 * binConv a b = (1 - 2 * a) * (1 - 2 * b) := by unfold binConv; ring

theorem binConv_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    binConv a b ∈ Icc (0 : ℝ) 1 := by
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  constructor <;> unfold binConv <;> nlinarith

theorem binConv_le_half {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Icc (0 : ℝ) (1 / 2)) : binConv a b ≤ 1 / 2 := by
  have h := one_sub_two_mul_binConv a b
  have hpos : 0 ≤ (1 - 2 * a) * (1 - 2 * b) := mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])
  linarith

/-- Variance increase identity under binary convolution:
$(r \star p)(1 - r \star p) - r(1 - r) = 4 p(1 - p)(r - 1 / 2)^2$. -/
theorem binConv_mul_one_sub_sub (r p : ℝ) :
    binConv r p * (1 - binConv r p) - r * (1 - r) = 4 * p * (1 - p) * (r - 1 / 2) ^ 2 := by
  unfold binConv; ring

/-- Mrs. Gerber's Lemma function $\varphi_t(x) = h(h^{-1}(1 - t) \star h^{-1}(x))$ (Remark 2,
line 256). -/
def mglPhi (t x : ℝ) : ℝ :=
  binEntropy2 (binConv (invBinEntropy2 (1 - t)) (invBinEntropy2 x))

/-- Samorodnitsky's mutual information lower-bound function $\psi_t(x) = \varphi_t(x) - (1 - t)$
(Eq. (2) and Remark 2, line 262). -/
def mglPsi (t x : ℝ) : ℝ := mglPhi t x - (1 - t)

/-- The upper concave envelope $\bar{\psi}_t(x) = t \cdot x$ of $\psi_t(x)$ on $[0, 1]$
(Section I, line 199). -/
def mglPsiEnvelope (t x : ℝ) : ℝ := t * x

@[simp] theorem mglPhi_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : mglPhi t 0 = 1 - t := by
  simp [mglPhi, binEntropy2_invBinEntropy2 (sub_nonneg.mpr ht1) (by linarith)]

@[simp] theorem mglPhi_one (t : ℝ) : mglPhi t 1 = 1 := by
  rw [mglPhi, invBinEntropy2_one, binConv_half_right, binEntropy2_half]

@[simp] theorem mglPsi_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : mglPsi t 0 = 0 := by
  simp [mglPsi, mglPhi_zero ht0 ht1]

@[simp] theorem mglPsi_one (t : ℝ) : mglPsi t 1 = t := by
  unfold mglPsi; rw [mglPhi_one]; ring

end Papers.arxiv_2401_14710

end
